import Lean
import Std.Data.HashSet
import Quasiperfect.Kernel.Schema
import Quasiperfect.Kernel.StreamChecker
import Validator.Sha256
import Validator.JsonDecode

open Lean
open UALBF.Certificate

namespace Validator

/-- Reject absolute paths, empty paths, and parent-directory traversal (`..`) in bundle manifest file references. -/
def isSafeRelativeBundlePath (relPath : String) : Bool :=
  if relPath.isEmpty || relPath.startsWith "/" || relPath.startsWith "\\" then
    false
  else
    let parts := relPath.splitOn "/"
    parts.all fun seg => seg != ".." && !seg.isEmpty

def resolveBundleMemberPath (manifestPath : String) (relFile : String) :
    Except String System.FilePath :=
  if !isSafeRelativeBundlePath relFile then
    Except.error s!"ERROR: Unsafe relative path '{relFile}' in bundle manifest '{manifestPath}'."
  else
    let mPath : System.FilePath := manifestPath
    match mPath.parent with
    | some dir => Except.ok (dir / relFile)
    | none => Except.ok relFile

/-! ## Streaming Shard Reader & Incremental SHA-256 Verifier -/

structure ShardStreamState where
  handle : IO.FS.Handle
  sha : Sha256State := Sha256State.init
  buf : ByteArray := ByteArray.empty
  pos : Nat := 0
  eof : Bool := false
  chunkSize : USize := 65536
  utf8Rem : Nat := 0
  utf8Invalid : Bool := false

def updateUtf8Chunk (rem : Nat) (invalid : Bool) (chunk : ByteArray) : Nat × Bool := Id.run do
  if invalid then
    return (0, true)
  let mut r := rem
  for i in [:chunk.size] do
    let b := chunk[i]!
    if r > 0 then
      if (b &&& 0xc0) == 0x80 then
        r := r - 1
      else
        return (0, true)
    else if b < 0x80 then
      r := 0
    else if 0xc2 <= b && b <= 0xdf then
      r := 1
    else if 0xe0 <= b && b <= 0xef then
      r := 2
    else if 0xf0 <= b && b <= 0xf4 then
      r := 3
    else
      return (0, true)
  return (r, false)

private def streamRefill (ref : IO.Ref ShardStreamState) : IO Unit := do
  let st ← ref.get
  if st.eof || st.pos < st.buf.size then
    return
  let chunk ← st.handle.read st.chunkSize
  if chunk.size == 0 then
    ref.set { st with buf := ByteArray.empty, pos := 0, eof := true, utf8Invalid := st.utf8Invalid || st.utf8Rem != 0 }
  else
    let sha' := st.sha.update chunk
    let (rem', inv') := updateUtf8Chunk st.utf8Rem st.utf8Invalid chunk
    ref.set { st with sha := sha', buf := chunk, pos := 0, eof := false, utf8Rem := rem', utf8Invalid := inv' }

private def streamPeekByte (ref : IO.Ref ShardStreamState) : IO (Option UInt8) := do
  streamRefill ref
  let st ← ref.get
  if st.pos < st.buf.size then
    return some st.buf[st.pos]!
  else
    return none

private def streamNextByte (ref : IO.Ref ShardStreamState) : IO (Option UInt8) := do
  streamRefill ref
  let st ← ref.get
  if st.pos < st.buf.size then
    let b := st.buf[st.pos]!
    ref.set { st with pos := st.pos + 1 }
    return some b
  else
    return none

private def streamDrainSha256 (ref : IO.Ref ShardStreamState) : IO String := do
  repeat do
    let st ← ref.get
    if st.eof then
      break
    let chunk ← st.handle.read st.chunkSize
    if chunk.size == 0 then
      ref.set { st with buf := ByteArray.empty, pos := 0, eof := true, utf8Invalid := st.utf8Invalid || st.utf8Rem != 0 }
      break
    else
      let (rem', inv') := updateUtf8Chunk st.utf8Rem st.utf8Invalid chunk
      ref.set { st with sha := st.sha.update chunk, buf := ByteArray.empty, pos := 0, utf8Rem := rem', utf8Invalid := inv' }
  let st ← ref.get
  return st.sha.finalize

private def isJsonWs (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d

private def streamSkipWs (ref : IO.Ref ShardStreamState) : IO Unit := do
  repeat do
    match ← streamPeekByte ref with
    | some b =>
      if isJsonWs b then
        let _ ← streamNextByte ref
      else
        break
    | none => break

private def streamExpectByte (ref : IO.Ref ShardStreamState) (expected : UInt8) (ctxMsg : String) :
    IO (Except String Unit) := do
  streamSkipWs ref
  match ← streamNextByte ref with
  | some b =>
    if b == expected then
      return Except.ok ()
    else
      return Except.error s!"Expected '{Char.ofNat expected.toNat}' ({ctxMsg}), got byte {b}"
  | none =>
    return Except.error s!"Unexpected EOF while expecting '{Char.ofNat expected.toNat}' ({ctxMsg})"

private def hexDigitVal (b : UInt8) : Option Nat :=
  if 0x30 <= b && b <= 0x39 then some (b.toNat - 0x30)
  else if 0x61 <= b && b <= 0x66 then some (b.toNat - 0x61 + 10)
  else if 0x41 <= b && b <= 0x46 then some (b.toNat - 0x41 + 10)
  else none

private def streamParseString (ref : IO.Ref ShardStreamState) : IO (Except String String) := do
  streamSkipWs ref
  match ← streamNextByte ref with
  | some 0x22 =>
    let mut bytes : ByteArray := ByteArray.empty
    repeat do
      match ← streamNextByte ref with
      | none => return Except.error "Unexpected EOF inside JSON string"
      | some 0x22 =>
        match String.fromUTF8? bytes with
        | some s => return Except.ok s
        | none => return Except.error "Invalid UTF-8 inside JSON string"
      | some 0x5c =>
        match ← streamNextByte ref with
        | none => return Except.error "Unexpected EOF after backslash in JSON string"
        | some 0x22 => bytes := bytes.push 0x22
        | some 0x5c => bytes := bytes.push 0x5c
        | some 0x2f => bytes := bytes.push 0x2f
        | some 0x62 => bytes := bytes.push 0x08
        | some 0x66 => bytes := bytes.push 0x0c
        | some 0x6e => bytes := bytes.push 0x0a
        | some 0x72 => bytes := bytes.push 0x0d
        | some 0x74 => bytes := bytes.push 0x09
        | some 0x75 =>
          let mut code : Nat := 0
          for _ in [:4] do
            match ← streamNextByte ref with
            | none => return Except.error "Unexpected EOF in \\u escape"
            | some hb =>
              match hexDigitVal hb with
              | some v => code := code * 16 + v
              | none => return Except.error "Invalid hex digit in \\u escape"
          let c := Char.ofNat code
          bytes := bytes ++ c.toString.toUTF8
        | some other => return Except.error s!"Invalid escape byte {other} in JSON string"
      | some b =>
        bytes := bytes.push b
    return Except.error "Unreachable end of JSON string loop"
  | some other => return Except.error s!"Expected JSON string '\"', got byte {other}"
  | none => return Except.error "Unexpected EOF while expecting JSON string"

private def streamParseNat (ref : IO.Ref ShardStreamState) : IO (Except String Nat) := do
  streamSkipWs ref
  match ← streamPeekByte ref with
  | none => return Except.error "Unexpected EOF while expecting non-negative integer"
  | some 0x22 =>
    match ← streamParseString ref with
    | Except.error err => return Except.error err
    | Except.ok s =>
      match s.toNat? with
      | some v => return Except.ok v
      | none => return Except.error s!"Expected non-negative integer string, got '{s}'"
  | some b =>
    if !(0x30 <= b && b <= 0x39) then
      return Except.error s!"Expected non-negative integer, got byte {b}"
    let mut val : Nat := 0
    repeat do
      match ← streamPeekByte ref with
      | some d =>
        if 0x30 <= d && d <= 0x39 then
          let _ ← streamNextByte ref
          val := val * 10 + (d.toNat - 0x30)
        else
          break
      | none => break
    return Except.ok val

/-- Read a small JSON value (such as `BranchCtx`, `LeafReason`, `PrimalityCert`, or `FactorizationWitness`)
    into a `Lean.Json` value. Never called on large subtrees in canonical shard format. -/
partial def streamReadSmallJsonBytes (ref : IO.Ref ShardStreamState) :
    IO (Except String ByteArray) := do
  streamSkipWs ref
  match ← streamPeekByte ref with
  | none => return Except.error "Unexpected EOF while reading JSON value"
  | some b =>
    if b == 0x7b || b == 0x5b then
      let mut out : ByteArray := ByteArray.empty
      let mut depth : Nat := 0
      let mut inStr := false
      let mut escaped := false
      repeat do
        match ← streamNextByte ref with
        | none => return Except.error "Unexpected EOF inside JSON composite value"
        | some c =>
          out := out.push c
          if inStr then
            if escaped then
              escaped := false
            else if c == 0x5c then
              escaped := true
            else if c == 0x22 then
              inStr := false
          else
            if c == 0x22 then
              inStr := true
            else if c == 0x7b || c == 0x5b then
              depth := depth + 1
            else if c == 0x7d || c == 0x5d then
              if depth == 0 then
                return Except.error "Unbalanced closing delimiter in JSON"
              depth := depth - 1
              if depth == 0 then
                return Except.ok out
      return Except.error "Unreachable"
    else if b == 0x22 then
      let mut out : ByteArray := ByteArray.empty
      let _ ← streamNextByte ref
      out := out.push 0x22
      let mut escaped := false
      repeat do
        match ← streamNextByte ref with
        | none => return Except.error "Unexpected EOF inside JSON string literal"
        | some c =>
          out := out.push c
          if escaped then
            escaped := false
          else if c == 0x5c then
            escaped := true
          else if c == 0x22 then
            return Except.ok out
      return Except.error "Unreachable"
    else
      let mut out : ByteArray := ByteArray.empty
      repeat do
        match ← streamPeekByte ref with
        | none => break
        | some c =>
          if isJsonWs c || c == 0x2c || c == 0x7d || c == 0x5d then
            break
          let _ ← streamNextByte ref
          out := out.push c
      if out.size == 0 then
        return Except.error "Empty JSON scalar value"
      return Except.ok out

private def streamParseSmallJson (ref : IO.Ref ShardStreamState) : IO (Except String Json) := do
  match ← streamReadSmallJsonBytes ref with
  | Except.error err => return Except.error err
  | Except.ok bytes =>
    match String.fromUTF8? bytes with
    | none => return Except.error "Invalid UTF-8 in JSON value"
    | some s => return Json.parse s

/-- Skip any JSON value without retaining it in memory (used for unused `not_div` branches
    or unknown metadata fields). -/
private def streamSkipJsonValue (ref : IO.Ref ShardStreamState) : IO (Except String Unit) := do
  streamSkipWs ref
  match ← streamPeekByte ref with
  | none => return Except.error "Unexpected EOF while skipping JSON value"
  | some b =>
    if b == 0x7b || b == 0x5b then
      let mut depth : Nat := 0
      let mut inStr := false
      let mut escaped := false
      repeat do
        match ← streamNextByte ref with
        | none => return Except.error "Unexpected EOF inside skipped JSON value"
        | some c =>
          if inStr then
            if escaped then
              escaped := false
            else if c == 0x5c then
              escaped := true
            else if c == 0x22 then
              inStr := false
          else
            if c == 0x22 then
              inStr := true
            else if c == 0x7b || c == 0x5b then
              depth := depth + 1
            else if c == 0x7d || c == 0x5d then
              if depth == 0 then
                return Except.error "Unbalanced closing delimiter in skipped JSON"
              depth := depth - 1
              if depth == 0 then
                return Except.ok ()
      return Except.error "Unreachable"
    else if b == 0x22 then
      let _ ← streamNextByte ref
      let mut escaped := false
      repeat do
        match ← streamNextByte ref with
        | none => return Except.error "Unexpected EOF inside skipped JSON string"
        | some c =>
          if escaped then
            escaped := false
          else if c == 0x5c then
            escaped := true
          else if c == 0x22 then
            return Except.ok ()
      return Except.error "Unreachable"
    else
      let mut count : Nat := 0
      repeat do
        match ← streamPeekByte ref with
        | none => break
        | some c =>
          if isJsonWs c || c == 0x2c || c == 0x7d || c == 0x5d then
            break
          let _ ← streamNextByte ref
          count := count + 1
      if count == 0 then
        return Except.error "Empty skipped JSON scalar value"
      return Except.ok ()

/-- Feed a single `ShardEvent` into the verified `UALBF.Certificate.StreamChecker.stepStream`
    state machine, updating `stRef` or returning a contextual error. -/
private def emitStreamEvent (cfg : StreamChecker.StreamConfig)
    (stRef : IO.Ref StreamChecker.StreamState) (path : String)
    (ev : StreamChecker.ShardEvent) : IO (Except String Unit) := do
  match StreamChecker.stepStream cfg (← stRef.get) ev with
  | Except.error err => return Except.error s!"{path}: {err}"
  | Except.ok st' =>
    stRef.set st'
    return Except.ok ()

/-- Minimal IO byte-stream tokenizer for a `CertTree` JSON object.
    Translates bytes from `ref` into typed `StreamChecker.ShardEvent`s and feeds them directly
    into `UALBF.Certificate.StreamChecker.stepStream`, enforcing unique keys per JSON object and
    canonical parameter-before-children layout with bounded `O(depth)` stack memory. -/
private partial def tokenizeCertTreeNode (ref : IO.Ref ShardStreamState)
    (cfg : StreamChecker.StreamConfig) (stRef : IO.Ref StreamChecker.StreamState)
    (path : String) : IO (Except String Unit) := do
  match ← streamExpectByte ref 0x7b s!"CertTree object at {path}" with
  | Except.error err => return Except.error err
  | Except.ok () => pure ()
  streamSkipWs ref
  match ← streamPeekByte ref with
  | some 0x7d => return Except.error s!"Empty CertTree object at {path}"
  | _ => pure ()
  let firstKey ← match ← streamParseString ref with
    | Except.error err => return Except.error err
    | Except.ok k => pure k
  match ← streamExpectByte ref 0x3a s!"':' after '{firstKey}' at {path}" with
  | Except.error err => return Except.error err
  | Except.ok () => pure ()
  if firstKey != "node" then
    return Except.error s!"{path}: expected canonical key 'node' first in CertTree object, got '{firstKey}'"
  let nodeKind ← match ← streamParseString ref with
    | Except.error err => return Except.error err
    | Except.ok k => pure k
  let mut seenKeys : Std.HashSet String := Std.HashSet.emptyWithCapacity 8
  seenKeys := seenKeys.insert "node"
  match nodeKind with
  | "leaf" =>
    match ← emitStreamEvent cfg stRef path .startLeaf with
    | Except.error err => return Except.error err
    | Except.ok () => pure ()
    repeat do
      streamSkipWs ref
      match ← streamNextByte ref with
      | some 0x7d => break
      | some 0x2c =>
        let k ← match ← streamParseString ref with
          | Except.error err => return Except.error err
          | Except.ok k => pure k
        if seenKeys.contains k then
          return Except.error s!"{path}: duplicate key '{k}' in leaf"
        seenKeys := seenKeys.insert k
        match ← streamExpectByte ref 0x3a s!"':' after '{k}' in leaf at {path}" with
        | Except.error err => return Except.error err
        | Except.ok () => pure ()
        if k == "reason" then
          let rJson ← match ← streamParseSmallJson ref with
            | Except.error err => return Except.error err
            | Except.ok j => pure j
          match (fromJson? rJson : Except String LeafReason) with
          | Except.error err => return Except.error s!"Invalid leaf reason at {path}: {err}"
          | Except.ok r =>
            match ← emitStreamEvent cfg stRef path (.setLeafReason r) with
            | Except.error err => return Except.error err
            | Except.ok () => pure ()
        else
          match ← streamSkipJsonValue ref with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
      | other => return Except.error s!"Expected ',' or '}}' in leaf at {path}, got {other}"
    emitStreamEvent cfg stRef path .endNode
  | "shard_ref" =>
    match ← emitStreamEvent cfg stRef path .startShardRef with
    | Except.error err => return Except.error err
    | Except.ok () => pure ()
    repeat do
      streamSkipWs ref
      match ← streamNextByte ref with
      | some 0x7d => break
      | some 0x2c =>
        let k ← match ← streamParseString ref with
          | Except.error err => return Except.error err
          | Except.ok k => pure k
        if seenKeys.contains k then
          return Except.error s!"{path}: duplicate key '{k}' in shard_ref"
        seenKeys := seenKeys.insert k
        match ← streamExpectByte ref 0x3a s!"':' after '{k}' in shard_ref at {path}" with
        | Except.error err => return Except.error err
        | Except.ok () => pure ()
        if k == "shard_id" then
          let sid ← match ← streamParseString ref with
            | Except.error err => return Except.error err
            | Except.ok s => pure s
          match ← emitStreamEvent cfg stRef path (.setShardId sid) with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        else
          match ← streamSkipJsonValue ref with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
      | other => return Except.error s!"Expected ',' or '}}' in shard_ref at {path}, got {other}"
    emitStreamEvent cfg stRef path .endNode
  | "split_prime_power" =>
    match ← emitStreamEvent cfg stRef path .startSplitPrimePower with
    | Except.error err => return Except.error err
    | Except.ok () => pure ()
    repeat do
      streamSkipWs ref
      match ← streamNextByte ref with
      | some 0x7d => break
      | some 0x2c =>
        let k ← match ← streamParseString ref with
          | Except.error err => return Except.error err
          | Except.ok k => pure k
        if seenKeys.contains k then
          return Except.error s!"{path}: duplicate key '{k}' in split_prime_power"
        seenKeys := seenKeys.insert k
        match ← streamExpectByte ref 0x3a s!"':' after '{k}' in split_prime_power at {path}" with
        | Except.error err => return Except.error err
        | Except.ok () => pure ()
        match k with
        | "p" =>
          let v ← match ← streamParseNat ref with
            | Except.error err => return Except.error err
            | Except.ok v => pure v
          match ← emitStreamEvent cfg stRef path (.setPrimeP v) with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | "e" =>
          let v ← match ← streamParseNat ref with
            | Except.error err => return Except.error err
            | Except.ok v => pure v
          match ← emitStreamEvent cfg stRef path (.setPrimeE v) with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | "p_cert" =>
          let j ← match ← streamParseSmallJson ref with
            | Except.error err => return Except.error err
            | Except.ok j => pure j
          let certVal ← match j with
            | Json.null => pure none
            | _ =>
              match primalityCertFromJson j with
              | Except.error err => return Except.error s!"Invalid p_cert at {path}: {err}"
              | Except.ok c => pure (some c)
          match ← emitStreamEvent cfg stRef path (.setPrimeCert certVal) with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | "not_div" =>
          if (← stRef.get).shouldSkipNotDiv then
            match ← streamSkipJsonValue ref with
            | Except.error err => return Except.error err
            | Except.ok () => pure ()
            match ← emitStreamEvent cfg stRef path .skipNotDiv with
            | Except.error err => return Except.error err
            | Except.ok () => pure ()
          else
            match ← emitStreamEvent cfg stRef path .beginNotDiv with
            | Except.error err => return Except.error err
            | Except.ok () => pure ()
            match ← tokenizeCertTreeNode ref cfg stRef s!"{path}.not_div" with
            | Except.error err => return Except.error err
            | Except.ok () => pure ()
        | "exact" =>
          match ← emitStreamEvent cfg stRef path .beginExact with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
          match ← tokenizeCertTreeNode ref cfg stRef s!"{path}.exact" with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | "higher" =>
          match ← emitStreamEvent cfg stRef path .beginHigher with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
          match ← tokenizeCertTreeNode ref cfg stRef s!"{path}.higher" with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | _ =>
          match ← streamSkipJsonValue ref with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
      | other => return Except.error s!"Expected ',' or '}}' in split_prime_power at {path}, got {other}"
    emitStreamEvent cfg stRef path .endNode
  | "split_min_prime" | "branch_next_prime" =>
    let mpKind : StreamChecker.MinPrimeKind :=
      if nodeKind == "split_min_prime" then .splitMinPrime else .branchNextPrime
    match ← emitStreamEvent cfg stRef path (.startMinPrime mpKind) with
    | Except.error err => return Except.error err
    | Except.ok () => pure ()
    repeat do
      streamSkipWs ref
      match ← streamNextByte ref with
      | some 0x7d => break
      | some 0x2c =>
        let k ← match ← streamParseString ref with
          | Except.error err => return Except.error err
          | Except.ok k => pure k
        if seenKeys.contains k then
          return Except.error s!"{path}: duplicate key '{k}' in {nodeKind}"
        seenKeys := seenKeys.insert k
        match ← streamExpectByte ref 0x3a s!"':' after '{k}' in {nodeKind} at {path}" with
        | Except.error err => return Except.error err
        | Except.ok () => pure ()
        match k with
        | "p_max" =>
          let v ← match ← streamParseNat ref with
            | Except.error err => return Except.error err
            | Except.ok v => pure v
          match ← emitStreamEvent cfg stRef path (.setPMax v) with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | "no_more" =>
          match ← emitStreamEvent cfg stRef path .beginNoMore with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
          match ← tokenizeCertTreeNode ref cfg stRef s!"{path}.no_more" with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | "children" =>
          match ← emitStreamEvent cfg stRef path .beginMinPrimeChildren with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
          match ← streamExpectByte ref 0x5b s!"'[' for children in {nodeKind} at {path}" with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
          streamSkipWs ref
          match ← streamPeekByte ref with
          | some 0x5d =>
            let _ ← streamNextByte ref
          | _ =>
            repeat do
              match ← emitStreamEvent cfg stRef path .startMinPrimeChild with
              | Except.error err => return Except.error err
              | Except.ok () => pure ()
              match ← streamExpectByte ref 0x7b s!"child object in {nodeKind} at {path}" with
              | Except.error err => return Except.error err
              | Except.ok () => pure ()
              let mut childSeen : Std.HashSet String := Std.HashSet.emptyWithCapacity 4
              repeat do
                streamSkipWs ref
                match ← streamPeekByte ref with
                | some 0x7d =>
                  let _ ← streamNextByte ref
                  break
                | _ => pure ()
                let ck ← match ← streamParseString ref with
                  | Except.error err => return Except.error err
                  | Except.ok s => pure s
                if childSeen.contains ck then
                  return Except.error s!"{path}: duplicate key '{ck}' in {nodeKind} child"
                childSeen := childSeen.insert ck
                match ← streamExpectByte ref 0x3a s!"':' after '{ck}' in {nodeKind} child at {path}" with
                | Except.error err => return Except.error err
                | Except.ok () => pure ()
                if ck == "p" then
                  let v ← match ← streamParseNat ref with
                    | Except.error err => return Except.error err
                    | Except.ok v => pure v
                  match ← emitStreamEvent cfg stRef path (.setChildP v) with
                  | Except.error err => return Except.error err
                  | Except.ok () => pure ()
                else if ck == "tree" then
                  match ← emitStreamEvent cfg stRef path .beginMinPrimeChildTree with
                  | Except.error err => return Except.error err
                  | Except.ok () => pure ()
                  match ← tokenizeCertTreeNode ref cfg stRef s!"{path}.child" with
                  | Except.error err => return Except.error err
                  | Except.ok () => pure ()
                else
                  match ← streamSkipJsonValue ref with
                  | Except.error err => return Except.error err
                  | Except.ok () => pure ()
                streamSkipWs ref
                match ← streamNextByte ref with
                | some 0x2c => pure ()
                | some 0x7d => break
                | other => return Except.error s!"Expected ',' or '}}' in {nodeKind} child at {path}, got {other}"
              match ← emitStreamEvent cfg stRef path .endMinPrimeChild with
              | Except.error err => return Except.error err
              | Except.ok () => pure ()
              streamSkipWs ref
              match ← streamNextByte ref with
              | some 0x2c => pure ()
              | some 0x5d => break
              | other => return Except.error s!"Expected ',' or ']' in {nodeKind} children at {path}, got {other}"
          match ← emitStreamEvent cfg stRef path .endMinPrimeChildren with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | "tail" =>
          match ← emitStreamEvent cfg stRef path .beginTail with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
          match ← tokenizeCertTreeNode ref cfg stRef s!"{path}.tail" with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | _ =>
          match ← streamSkipJsonValue ref with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
      | other => return Except.error s!"Expected ',' or '}}' in {nodeKind} at {path}, got {other}"
    emitStreamEvent cfg stRef path .endNode
  | "split_bipartition" =>
    match ← emitStreamEvent cfg stRef path .startSplitBipartition with
    | Except.error err => return Except.error err
    | Except.ok () => pure ()
    repeat do
      streamSkipWs ref
      match ← streamNextByte ref with
      | some 0x7d => break
      | some 0x2c =>
        let k ← match ← streamParseString ref with
          | Except.error err => return Except.error err
          | Except.ok k => pure k
        if seenKeys.contains k then
          return Except.error s!"{path}: duplicate key '{k}' in split_bipartition"
        seenKeys := seenKeys.insert k
        match ← streamExpectByte ref 0x3a s!"':' after '{k}' in split_bipartition at {path}" with
        | Except.error err => return Except.error err
        | Except.ok () => pure ()
        match k with
        | "z_max" =>
          let v ← match ← streamParseNat ref with
            | Except.error err => return Except.error err
            | Except.ok v => pure v
          match ← emitStreamEvent cfg stRef path (.setZMax v) with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | "children" =>
          match ← emitStreamEvent cfg stRef path .beginBipartitionChildren with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
          match ← streamExpectByte ref 0x5b s!"'[' for children in split_bipartition at {path}" with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
          streamSkipWs ref
          match ← streamPeekByte ref with
          | some 0x5d =>
            let _ ← streamNextByte ref
          | _ =>
            repeat do
              match ← emitStreamEvent cfg stRef path .startBipartitionChild with
              | Except.error err => return Except.error err
              | Except.ok () => pure ()
              match ← streamExpectByte ref 0x7b s!"child object in split_bipartition at {path}" with
              | Except.error err => return Except.error err
              | Except.ok () => pure ()
              let mut childSeen : Std.HashSet String := Std.HashSet.emptyWithCapacity 4
              repeat do
                streamSkipWs ref
                match ← streamPeekByte ref with
                | some 0x7d =>
                  let _ ← streamNextByte ref
                  break
                | _ => pure ()
                let ck ← match ← streamParseString ref with
                  | Except.error err => return Except.error err
                  | Except.ok s => pure s
                if childSeen.contains ck then
                  return Except.error s!"{path}: duplicate key '{ck}' in split_bipartition child"
                childSeen := childSeen.insert ck
                match ← streamExpectByte ref 0x3a s!"':' after '{ck}' in split_bipartition child at {path}" with
                | Except.error err => return Except.error err
                | Except.ok () => pure ()
                if ck == "z" then
                  let v ← match ← streamParseNat ref with
                    | Except.error err => return Except.error err
                    | Except.ok v => pure v
                  match ← emitStreamEvent cfg stRef path (.setChildZ v) with
                  | Except.error err => return Except.error err
                  | Except.ok () => pure ()
                else if ck == "tree" then
                  match ← emitStreamEvent cfg stRef path .beginBipartitionChildTree with
                  | Except.error err => return Except.error err
                  | Except.ok () => pure ()
                  match ← tokenizeCertTreeNode ref cfg stRef s!"{path}.child" with
                  | Except.error err => return Except.error err
                  | Except.ok () => pure ()
                else
                  match ← streamSkipJsonValue ref with
                  | Except.error err => return Except.error err
                  | Except.ok () => pure ()
                streamSkipWs ref
                match ← streamNextByte ref with
                | some 0x2c => pure ()
                | some 0x7d => break
                | other => return Except.error s!"Expected ',' or '}}' in split_bipartition child at {path}, got {other}"
              match ← emitStreamEvent cfg stRef path .endBipartitionChild with
              | Except.error err => return Except.error err
              | Except.ok () => pure ()
              streamSkipWs ref
              match ← streamNextByte ref with
              | some 0x2c => pure ()
              | some 0x5d => break
              | other => return Except.error s!"Expected ',' or ']' in split_bipartition children at {path}, got {other}"
          match ← emitStreamEvent cfg stRef path .endBipartitionChildren with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | _ =>
          match ← streamSkipJsonValue ref with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
      | other => return Except.error s!"Expected ',' or '}}' in split_bipartition at {path}, got {other}"
    emitStreamEvent cfg stRef path .endNode
  | other =>
    return Except.error s!"{path}: unknown proof-tree node type '{other}'"

/-- Stream-verify a `CertTree` node directly from `ref` against `(ctx, bound, sortedSpecs, level)`
    by tokenizing JSON bytes into `StreamChecker.ShardEvent`s and driving the machine-checked
    `UALBF.Certificate.StreamChecker.stepStream` state machine with bounded `O(depth)` memory. -/
def verifyCertTreeStream (ref : IO.Ref ShardStreamState)
    (ctx : BranchCtx) (bound : Nat) (sortedSpecs : Array ShardSpec) (level : Nat)
    (path : String) : IO (Except String Unit) := do
  let cfg : StreamChecker.StreamConfig := {
    bound := bound
    sortedSpecs := sortedSpecs
    level := level
  }
  let stRef ← IO.mkRef (StreamChecker.StreamState.init ctx)
  match ← tokenizeCertTreeNode ref cfg stRef path with
  | Except.error err => return Except.error err
  | Except.ok () =>
    match (← stRef.get).finish with
    | Except.error err => return Except.error s!"{path}: {err}"
    | Except.ok () => return Except.ok ()

/-- Stream-verify a single shard file in a single pass with incremental SHA-256 hashing
    and bounded `O(chunk + depth)` memory (no full-file `Json.parse` DOM). -/
def verifyShardSpecStreamingIO (manifestPath : String) (manifest : BundleManifest)
    (sortedSpecs : Array ShardSpec) (spec : ShardSpec) : IO (Except String String) := do
  match resolveBundleMemberPath manifestPath spec.file with
  | Except.error err => return Except.error err
  | Except.ok shardPath =>
    if !(← shardPath.pathExists) then
      return Except.error s!"ERROR: Shard file not found for '{spec.shardId}': {shardPath}"
    let handle ←
      try
        IO.FS.Handle.mk shardPath IO.FS.Mode.read
      catch e =>
        return Except.error s!"ERROR: Failed to open shard '{shardPath}': {e}"
    let ref ← IO.mkRef { handle := handle : ShardStreamState }
    let parseResult : Except String Unit ← (do
      match ← streamExpectByte ref 0x7b s!"ShardFile root object in '{shardPath}'" with
      | Except.error err => return Except.error err
      | Except.ok () => pure ()
      let mut shardIdOpt : Option String := none
      let mut boundOpt : Option Nat := none
      let mut ctxOpt : Option BranchCtx := none
      let mut checkedTree := false
      let mut firstField := true
      let mut seenKeys : Std.HashSet String := Std.HashSet.emptyWithCapacity 8
      repeat do
        streamSkipWs ref
        match ← streamPeekByte ref with
        | some 0x7d =>
          let _ ← streamNextByte ref
          break
        | _ => pure ()
        if !firstField then
          match ← streamExpectByte ref 0x2c s!"',' between ShardFile fields in '{shardPath}'" with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        firstField := false
        let k ← match ← streamParseString ref with
          | Except.error err => return Except.error err
          | Except.ok k => pure k
        if seenKeys.contains k then
          return Except.error s!"ERROR: Duplicate key '{k}' in ShardFile '{shardPath}'."
        seenKeys := seenKeys.insert k
        match ← streamExpectByte ref 0x3a s!"':' after '{k}' in ShardFile '{shardPath}'" with
        | Except.error err => return Except.error err
        | Except.ok () => pure ()
        match k with
        | "shard_id" =>
          match ← streamParseString ref with
          | Except.error err => return Except.error err
          | Except.ok sid =>
            if sid != spec.shardId then
              return Except.error s!"ERROR: Shard file shard_id '{sid}' does not match manifest shard_id '{spec.shardId}'."
            shardIdOpt := some sid
        | "bound" =>
          match ← streamParseNat ref with
          | Except.error err => return Except.error err
          | Except.ok b =>
            if b != manifest.bound then
              return Except.error s!"ERROR: Shard '{spec.shardId}' bound ({b}) does not match manifest bound ({manifest.bound})."
            boundOpt := some b
        | "ctx" =>
          let j ← match ← streamParseSmallJson ref with
            | Except.error err => return Except.error err
            | Except.ok j => pure j
          match (fromJson? j : Except String BranchCtx) with
          | Except.error err => return Except.error s!"ERROR: Failed to decode shard ctx in '{shardPath}': {err}"
          | Except.ok c =>
            if c != spec.expectedCtx then
              return Except.error s!"ERROR: Shard '{spec.shardId}' branch context does not match manifest expected_ctx."
            ctxOpt := some c
        | "tree" =>
          match ← verifyCertTreeStream ref spec.expectedCtx manifest.bound sortedSpecs spec.level spec.shardId with
          | Except.error err => return Except.error s!"ERROR: Shard '{spec.shardId}' rejected at {err}"
          | Except.ok () => checkedTree := true
        | _ =>
          match ← streamSkipJsonValue ref with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
      if shardIdOpt.isNone then
        return Except.error s!"ERROR: Shard '{spec.shardId}' missing 'shard_id' field."
      if boundOpt.isNone then
        return Except.error s!"ERROR: Shard '{spec.shardId}' missing 'bound' field."
      if ctxOpt.isNone then
        return Except.error s!"ERROR: Shard '{spec.shardId}' missing 'ctx' field."
      if !checkedTree then
        return Except.error s!"ERROR: Shard '{spec.shardId}' missing 'tree' field."
      streamSkipWs ref
      match ← streamPeekByte ref with
      | some b =>
        return Except.error s!"ERROR: Trailing garbage byte {b} after ShardFile JSON in '{shardPath}'."
      | none =>
        return Except.ok ())
    let computedSha ← streamDrainSha256 ref
    if computedSha != spec.sha256 then
      return Except.error s!"ERROR: Shard '{spec.shardId}' SHA-256 mismatch. Expected: {spec.sha256}, Computed: {computedSha}"
    if (← ref.get).utf8Invalid then
      return Except.error s!"ERROR: Invalid UTF-8 encoding in shard '{shardPath}'."
    match parseResult with
    | Except.error err => return Except.error err
    | Except.ok () =>
      return Except.ok s!"✓ Shard '{spec.shardId}' verified for N ≤ {manifest.bound} (sha256={computedSha})."

end Validator
