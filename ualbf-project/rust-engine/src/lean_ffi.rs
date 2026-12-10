#[cfg(unverified_build)]
use crate::types::{Int, IntExt};
use crate::types::{Uint, UintExt};
use std::ffi::c_void;
use std::sync::atomic::{AtomicBool, Ordering};

pub static STARTUP_COMPLETE: AtomicBool = AtomicBool::new(false);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FfiError {
    NullPointer,
    InvalidLayout,
    UnverifiedConstant(String),
    PlatformTruncation,
    ArithmeticOverflow,
    DivisionByZero,
}

pub trait TryFromLean: Sized {
    type Error;
    fn try_from_lean(obj: *mut lean_object) -> Result<Self, Self::Error>;
}

pub fn check_platform_limit(val: u64) -> Result<usize, FfiError> {
    if val > usize::MAX as u64 {
        return Err(FfiError::PlatformTruncation);
    }
    Ok(val as usize)
}

pub fn check_verified_bit(val: u64, bit: u8, name: &str) -> Result<(), FfiError> {
    if (val & (1 << bit)) == 0 {
        return Err(FfiError::UnverifiedConstant(name.to_string()));
    }
    Ok(())
}

pub fn handle_verified_bit_err(err: FfiError) {
    if !STARTUP_COMPLETE.load(Ordering::SeqCst) {
        eprintln!("FATAL: {:?}", err);
        std::process::exit(1);
    } else {
        eprintln!("ERROR: {:?}", err);
    }
}

#[repr(C)]
pub struct lean_object {
    _priv: [u8; 0],
}

#[repr(C)]
pub struct lean_external_class {
    _priv: [u8; 0],
}

extern "C" {
    fn lean_initialize_runtime_module();
    fn lean_initialize_thread();

    pub fn lean_register_external_class(
        finalize: extern "C" fn(*mut c_void),
        foreach: extern "C" fn(*mut c_void, usize),
    ) -> *mut lean_external_class;

    pub fn rs_lean_alloc_external(
        cls: *mut lean_external_class,
        data: *mut c_void,
    ) -> *mut lean_object;

    pub fn rs_lean_get_external_data(obj: *mut lean_object) -> *mut c_void;
    pub fn rs_lean_dec(obj: *mut lean_object);
    pub fn rs_lean_is_scalar(obj: *mut lean_object) -> bool;
    pub fn rs_lean_ctor_get(obj: *mut lean_object, idx: u32) -> *mut lean_object;
    pub fn initialize_ualbf_UALBF(builtin: u8) -> *mut lean_object;
    pub fn lean_string_cstr(str: *mut lean_object) -> *const std::ffi::c_char;

    pub fn rs_lean_io_result_mk_ok(a: *mut lean_object) -> *mut lean_object;
    pub fn rs_lean_box_uint32(v: u32) -> *mut lean_object;
    pub fn rs_lean_box_bool(v: bool) -> *mut lean_object;
    pub fn rs_lean_box_unit() -> *mut lean_object;
    pub fn ualbf_mod_inverse_raw(
        a_limbs: *const u64,
        a_neg: u8,
        m_limbs: *const u64,
        out_limbs: *mut u64,
    ) -> bool;
}

// Auto-generated Lean C-FFI declarations; not every exported Lean symbol is invoked directly by Rust.
#[allow(dead_code)]
mod ffi_generated {
    include!("ffi_generated.rs");
}
pub use ffi_generated::*;

const _: () = {
    // Check 256-bit integer layout
    if std::mem::size_of::<[u64; 4]>() != 32 {
        panic!("Lean 256-bit integer must be exactly 32 bytes");
    }
    if std::mem::align_of::<[u64; 4]>() != 8 {
        panic!("Lean 256-bit integer must have 8-byte alignment");
    }

    // Check 512-bit integer layout (external object data size and alignment)
    if std::mem::size_of::<crate::lean_ffi::U512Data>() != crate::lean_ffi::LIMB_COUNT * 8 {
        panic!("U512 representation must be exactly correct size in bytes");
    }
    if std::mem::align_of::<crate::lean_ffi::U512Data>() != 8 {
        panic!("U512 representation must have 8-byte alignment");
    }

    // Check Rust engine Uint (512-bit) size
    if std::mem::size_of::<crate::types::Uint>() != crate::lean_ffi::LIMB_COUNT * 8 {
        panic!("Rust engine Uint must be exactly correct size in bytes");
    }
};

pub struct LeanObjectWrapper(pub *mut lean_object);

impl LeanObjectWrapper {
    pub fn new(obj: *mut lean_object) -> Self {
        Self(obj)
    }

    #[cfg(test)]
    pub fn as_ptr(&self) -> *mut lean_object {
        self.0
    }

    pub fn into_raw(self) -> *mut lean_object {
        let ptr = self.0;
        std::mem::forget(self);
        ptr
    }
}

impl Drop for LeanObjectWrapper {
    fn drop(&mut self) {
        if !self.0.is_null() {
            initialize_lean_runtime();
            unsafe {
                rs_lean_dec(self.0);
            }
        }
    }
}

pub trait ToLean {
    fn to_lean(&self) -> LeanObjectWrapper;
}

pub fn words_to_bytes<const N: usize, const B: usize>(w: &[u64; N]) -> [u8; B] {
    let mut bytes = [0u8; B];
    for (i, &word) in w.iter().enumerate() {
        let start = i * 8;
        if start >= B {
            break;
        }
        let end = std::cmp::min(start + 8, B);
        let chunk = word.to_le_bytes();
        bytes[start..end].copy_from_slice(&chunk[..end - start]);
    }
    bytes
}

pub fn bytes_to_words<const B: usize, const N: usize>(bytes: &[u8; B]) -> [u64; N] {
    let mut w = [0u64; N];
    for (i, slot) in w.iter_mut().enumerate() {
        let start = i * 8;
        if start < B {
            let mut b = [0u8; 8];
            let end = std::cmp::min(start + 8, B);
            b[..end - start].copy_from_slice(&bytes[start..end]);
            *slot = u64::from_le_bytes(b);
        }
    }
    w
}

impl TryFromLean for Uint {
    type Error = FfiError;
    fn try_from_lean(obj: *mut lean_object) -> Result<Self, Self::Error> {
        if obj.is_null() {
            return Err(FfiError::NullPointer);
        }
        let w = get_u512_ptr(obj).ok_or(FfiError::InvalidLayout)?;
        let bytes = words_to_bytes::<8, 64>(w);
        Uint::from_le_slice(&bytes).ok_or(FfiError::InvalidLayout)
    }
}

impl ToLean for Uint {
    fn to_lean(&self) -> LeanObjectWrapper {
        let bytes = self.to_le_bytes();
        let w = bytes_to_words::<64, 8>(&bytes);
        LeanObjectWrapper::new(alloc_u512(w))
    }
}

static mut U512_CLASS: *mut lean_external_class = std::ptr::null_mut();

extern "C" fn u512_finalize(ptr: *mut c_void) {
    unsafe {
        let _ = Box::from_raw(ptr as *mut crate::lean_ffi::U512Data);
    }
}

extern "C" fn u512_foreach(_ptr: *mut c_void, _fn: usize) {}

fn init_u512_class() {
    unsafe {
        U512_CLASS = lean_register_external_class(u512_finalize, u512_foreach);
    }
}

pub const ZERO_U512: crate::lean_ffi::U512Data = [0; crate::lean_ffi::LIMB_COUNT];

pub fn alloc_u512(data: crate::lean_ffi::U512Data) -> *mut lean_object {
    initialize_lean_runtime();
    unsafe {
        let ptr = Box::into_raw(Box::new(data));
        rs_lean_alloc_external(U512_CLASS, ptr as *mut c_void)
    }
}

pub fn get_u512_ptr(obj: *mut lean_object) -> Option<&'static crate::lean_ffi::U512Data> {
    if obj.is_null() || unsafe { rs_lean_is_scalar(obj) } {
        return None;
    }
    initialize_lean_runtime();
    let ptr = unsafe { rs_lean_get_external_data(obj) as *const crate::lean_ffi::U512Data };
    if ptr.is_null()
        || !(ptr as usize).is_multiple_of(std::mem::align_of::<crate::lean_ffi::U512Data>())
    {
        return None;
    }
    unsafe { ptr.as_ref() }
}

#[inline(always)]
pub fn is_none(obj: *mut lean_object) -> bool {
    if obj.is_null() {
        return true;
    }
    unsafe { rs_lean_is_scalar(obj) }
}

#[inline(always)]
pub fn get_some(obj: *mut lean_object) -> *mut lean_object {
    unsafe { rs_lean_ctor_get(obj, 0) }
}

static LEAN_INIT_STATE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
static LOGIC_HASH_CACHE: std::sync::OnceLock<String> = std::sync::OnceLock::new();

pub fn get_logic_hash() -> String {
    LOGIC_HASH_CACHE
        .get_or_init(|| {
            initialize_lean_runtime();
            unsafe {
                let obj = ualbf_logic_hash;
                let cstr = lean_string_cstr(obj);
                std::ffi::CStr::from_ptr(cstr)
                    .to_string_lossy()
                    .into_owned()
            }
        })
        .clone()
}

pub fn is_unverified_stub_runtime() -> bool {
    cfg!(feature = "allow-unverified-stub-fallback") && get_logic_hash() == "dummy_hash"
}

#[cfg(test)]
pub(crate) static ENV_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

pub fn run_runtime_parity_check() {
    let mode = crate::policy::get_proof_mode();
    let baseline_proof_val = get_baseline_min_prime_factors_proof_bound() as u32;
    let baseline_val = get_baseline_min_prime_factors() as u32;
    let prasad_sunitha = get_prasad_sunitha_bound() as u32;
    let div_5_coprime_3 = get_div_5_coprime_3_bound() as u32;

    let ffi_baseline_combined = unsafe {
        let val = ualbf_baseline_min_prime_factors;
        if let Err(e) = check_verified_bit(val, 63, "get_baseline_min_prime_factors") {
            handle_verified_bit_err(e);
        }
        (val & !(1 << 63)) as u32
    };
    let ffi_div_5_bound = unsafe {
        let val = ualbf_div_5_coprime_3_bound;
        if let Err(e) = check_verified_bit(val, 63, "get_div_5_coprime_3_bound") {
            handle_verified_bit_err(e);
        }
        (val & !(1 << 63)) as u32
    };

    if div_5_coprime_3 != ffi_div_5_bound {
        panic!(
            "FATAL: div_5_coprime_3 bound ({}) must equal Lean-proved FFI bound ({}).",
            div_5_coprime_3, ffi_div_5_bound
        );
    }

    if mode == "pure" {
        // In pure mode, the baseline bound must fall back to the Lean-proved 3-factor bound.
        if baseline_val != baseline_proof_val {
            panic!(
                "FATAL: In pure mode, baseline bound ({}) must equal the Lean-proved baseline bound ({}).",
                baseline_val, baseline_proof_val
            );
        }
    } else {
        // In axiomatic mode, the baseline bound must equal the combined Hagis-Cohen bound from FFI.
        if baseline_val != ffi_baseline_combined {
            panic!(
                "FATAL: In axiomatic mode, baseline bound ({}) must equal FFI bound ({}).",
                baseline_val, ffi_baseline_combined
            );
        }
    }

    for i in 0..16u32 {
        let c3 = (i & 1) as u8;
        let c5 = ((i >> 1) & 1) as u8;
        let s3 = ((i >> 2) & 1) as u8;
        let s5 = ((i >> 3) & 1) as u8;

        let ffi_res = unsafe { ualbf_evaluate_baseline_min_ffi(c3, c5, s3, s5) };
        // Determine the expected FFI result from the manifest bounds
        let ffi_expected = if (i & 3) == 0 && (i & 12) == 12 {
            prasad_sunitha
        } else if (i & 1) == 0 && (i & 4) != 0 {
            // Coprime to 3: Lean-proved 7-factor bound
            ffi_div_5_bound
        } else {
            ffi_baseline_combined
        };

        if ffi_res != ffi_expected {
            panic!(
                "FATAL: FFI evaluation mismatch at info_mask {}! FFI: {}, Expected: {}",
                i, ffi_res, ffi_expected
            );
        }
    }

    // Active Mathematical Boundary Fuzzing at Startup
    if try_scale_bound_ceil(10, 0) != Err(FfiError::DivisionByZero)
        || try_scale_bound_ceil(10, 1) != Err(FfiError::DivisionByZero)
        || try_scale_bound_ceil(u128::MAX, 2) != Err(FfiError::ArithmeticOverflow)
    {
        std::process::exit(1);
    }

    if Uint::try_from_lean(std::ptr::null_mut()) != Err(FfiError::NullPointer) {
        std::process::exit(1);
    }

    if check_verified_bit(0, 63, "mock_test").is_ok() {
        std::process::exit(1);
    }
    // 0. Verify manifest hash parity
    {
        let expected_hash = crate::manifest_constants::MANIFEST_HASH;
        let actual_hash = get_logic_hash();
        if actual_hash != expected_hash {
            if cfg!(feature = "allow-unverified-stub-fallback") && actual_hash == "dummy_hash" {
                eprintln!(
                    "WARNING: UNVERIFIED STUB FALLBACK ACTIVE (logic_hash = \"dummy_hash\").\n\
                     Bypassing MANIFEST_HASH parity check against '{}'.\n\
                     Exhaustion certificate signing is disabled for this build.",
                    expected_hash
                );
            } else {
                panic!(
                    "FATAL: Mathematical Bound Synchronization Guardrail Triggered!\n\
                        The running Lean logic binary was compiled with a different bounds manifest.\n\
                        Expected (Engine): {}\n\
                        Actual (Lean)  : {}",
                    expected_hash, actual_hash
                );
            }
        }
    }

    // 1. Verify 512-bit integer word ordering
    let mut bytes_n = [0u8; 64];
    for i in 0..8 {
        let mut w = 0x1111111111111111u64 * (i as u64 + 1);
        if i == 7 {
            w &= 0x0FFFFFFFFFFFFFFF;
        } // Prevent overflow when multiplying by 2
        bytes_n[i * 8..(i + 1) * 8].copy_from_slice(&w.to_le_bytes());
    }
    let n = crate::types::Uint::from_le_slice(&bytes_n).unwrap();
    let x = crate::types::Uint::from_u32(1);
    let s = (n * crate::types::Uint::from_u32(2)) + crate::types::Uint::from_u32(1);
    if !verify_identity_lean(&n, &x, false, &s) {
        panic!("FATAL: Initialization failed due to 512-bit integer word-order mismatch.");
    }

    // 1.5 Verify Modulo-1155 CRT step FFI
    let test_z = crate::types::Uint::from_u32(2);
    let test_xl_match = crate::types::Uint::from_u32(4);
    let test_xl_mismatch = crate::types::Uint::from_u32(5);
    if !check_crt_1155(&test_z, &test_xl_match) {
        panic!("FATAL: check_crt_1155 failed to match valid residue 4 for z = 2.");
    }
    if check_crt_1155(&test_z, &test_xl_mismatch) {
        panic!("FATAL: check_crt_1155 succeeded on invalid residue 5 for z = 2.");
    }

    // 2. Validate fixed-point scaling factor
    {
        let expected_k0 = 1u128 << 64;
        let expected_k1 = ((1u128 << 64) as f64 * 3.0 / 2.0).ceil() as u128;
        if get_static_suffix_bound(0) != expected_k0 || get_static_suffix_bound(1) != expected_k1 {
            panic!("FATAL: Initialization failed due to fixed-point scaling factor mismatch.");
        }
    }

    // 3. Differential fuzz testing for native cyclotomic evaluation logic
    run_cyclotomic_differential_fuzzing();

    // 4. Differential parity testing for native modular obstruction functions
    run_obstruction_differential_fuzzing();
}

thread_local! {
    static IS_LEAN_THREAD_INIT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub fn initialize_lean_runtime() {
    if IS_LEAN_THREAD_INIT.with(|init| init.get()) {
        return;
    }
    match LEAN_INIT_STATE.compare_exchange(
        0,
        1,
        std::sync::atomic::Ordering::SeqCst,
        std::sync::atomic::Ordering::Acquire,
    ) {
        Ok(_) => unsafe {
            lean_initialize_runtime_module();
            lean_initialize_thread();
            IS_LEAN_THREAD_INIT.with(|init| init.set(true));
            init_u512_class();
            let res = initialize_ualbf_UALBF(1);
            rs_lean_dec(res);
            LEAN_INIT_STATE.store(2, std::sync::atomic::Ordering::Release);
        },
        Err(_) => {
            // Another thread is initializing the runtime and the UALBF module.
            // Calling into Lean before it finishes would read uninitialized
            // module state, so wait until it is done.
            while LEAN_INIT_STATE.load(std::sync::atomic::Ordering::Acquire) != 2 {
                std::thread::yield_now();
            }
            unsafe {
                lean_initialize_thread();
            }
            IS_LEAN_THREAD_INIT.with(|init| init.set(true));
        }
    }
}

pub fn initialize_lean_worker_thread() {
    initialize_lean_runtime();
}

pub fn check_mod_8(q: u64) -> bool {
    initialize_lean_runtime();
    unsafe { ualbf_check_mod_8(q) != 0 }
}

pub fn check_mod_3(p: u64, two_e: u32) -> bool {
    initialize_lean_runtime();
    unsafe { ualbf_check_mod_3(p, two_e) != 0 }
}

pub fn check_mod_5(p: u64, two_e: u32) -> bool {
    initialize_lean_runtime();
    unsafe { ualbf_check_mod_5(p, two_e) != 0 }
}

pub fn check_mod_9(p: u64, two_e: u32) -> bool {
    initialize_lean_runtime();
    unsafe { ualbf_check_mod_9(p, two_e) != 0 }
}

pub fn check_touchard(p: u64, two_e: u32) -> bool {
    initialize_lean_runtime();
    unsafe { ualbf_check_touchard(p, two_e) != 0 }
}

pub fn try_scale_bound_ceil(bound: u128, p: u128) -> Result<u128, FfiError> {
    if p <= 1 {
        return Err(FfiError::DivisionByZero);
    }
    let p_minus_1 = p - 1;
    let num_add = p.checked_sub(2).ok_or(FfiError::ArithmeticOverflow)?;
    let numerator = bound
        .checked_add(num_add)
        .ok_or(FfiError::ArithmeticOverflow)?;
    let division = numerator
        .checked_div(p_minus_1)
        .ok_or(FfiError::DivisionByZero)?;
    let result = bound
        .checked_add(division)
        .ok_or(FfiError::ArithmeticOverflow)?;
    Ok(result)
}

pub fn get_static_suffix_bound(k: u32) -> u128 {
    initialize_lean_runtime();
    let w0 = unsafe { ualbf_static_suffix_bound_w0(k) };
    let w1 = unsafe { ualbf_static_suffix_bound_w1(k) };
    ((w1 as u128) << 64) | (w0 as u128)
}

pub fn get_static_suffix_bound_from(offset: u32, k: u32) -> u128 {
    initialize_lean_runtime();
    let w0 = unsafe { ualbf_static_suffix_bound_from_w0(offset, k) };
    let w1 = unsafe { ualbf_static_suffix_bound_from_w1(offset, k) };
    ((w1 as u128) << 64) | (w0 as u128)
}

pub fn get_euler_ceiling() -> (Uint, Uint) {
    initialize_lean_runtime();
    unsafe {
        use crate::types::UintExt;
        let num = ualbf_euler_ceiling_num;
        let den = ualbf_euler_ceiling_den;
        if let Err(e) = check_verified_bit(num, 63, "euler_ceiling_num") {
            handle_verified_bit_err(e);
        }
        if let Err(e) = check_verified_bit(den, 63, "euler_ceiling_den") {
            handle_verified_bit_err(e);
        }
        (
            Uint::from_u64(num & !(1 << 63)),
            Uint::from_u64(den & !(1 << 63)),
        )
    }
}

pub fn get_euler_ceiling_div_5_coprime_3() -> (Uint, Uint) {
    initialize_lean_runtime();
    unsafe {
        use crate::types::UintExt;
        let num = ualbf_euler_ceiling_div_5_coprime_3_num;
        let den = ualbf_euler_ceiling_div_5_coprime_3_den;
        if let Err(e) = check_verified_bit(num, 63, "euler_ceiling_div_5_coprime_3_num") {
            handle_verified_bit_err(e);
        }
        if let Err(e) = check_verified_bit(den, 63, "euler_ceiling_div_5_coprime_3_den") {
            handle_verified_bit_err(e);
        }
        (
            Uint::from_u64(num & !(1 << 63)),
            Uint::from_u64(den & !(1 << 63)),
        )
    }
}

pub fn get_euler_ceiling_div_3() -> (Uint, Uint) {
    initialize_lean_runtime();
    unsafe {
        use crate::types::UintExt;
        let num = ualbf_euler_ceiling_div_3_num;
        let den = ualbf_euler_ceiling_div_3_den;
        if let Err(e) = check_verified_bit(num, 63, "euler_ceiling_div_3_num") {
            handle_verified_bit_err(e);
        }
        if let Err(e) = check_verified_bit(den, 63, "euler_ceiling_div_3_den") {
            handle_verified_bit_err(e);
        }
        (
            Uint::from_u64(num & !(1 << 63)),
            Uint::from_u64(den & !(1 << 63)),
        )
    }
}

pub fn verify_identity_lean(n_l: &Uint, x_l_abs: &Uint, x_l_neg: bool, s_l: &Uint) -> bool {
    initialize_lean_runtime();
    let n_l_obj = n_l.to_lean();
    let x_l_obj = x_l_abs.to_lean();
    let s_l_obj = s_l.to_lean();

    // The compiled Lean export consumes its object arguments (it decrements
    // them before returning), so ownership passes to Lean here. Keeping the
    // wrappers alive would decrement each object a second time.
    unsafe {
        let ok = ualbf_verify_identity(
            n_l_obj.into_raw(),
            x_l_obj.into_raw(),
            if x_l_neg { 1 } else { 0 },
            s_l_obj.into_raw(),
        );
        ok != 0
    }
}

pub fn check_crt_1155(z_val: &Uint, x_l_val: &Uint) -> bool {
    initialize_lean_runtime();
    let z_words = bytes_to_words::<64, 8>(&z_val.to_le_bytes());
    let xl_words = bytes_to_words::<64, 8>(&x_l_val.to_le_bytes());
    unsafe {
        ualbf_check_crt_1155_limbs(
            z_words[0],
            z_words[1],
            z_words[2],
            z_words[3],
            z_words[4],
            z_words[5],
            z_words[6],
            z_words[7],
            xl_words[0],
            xl_words[1],
            xl_words[2],
            xl_words[3],
            xl_words[4],
            xl_words[5],
            xl_words[6],
            xl_words[7],
        ) != 0
    }
}

macro_rules! define_verified_getter {
    ($fn_name:ident, $static_name:ident, bit: $bit:literal, usize) => {
        pub fn $fn_name() -> usize {
            initialize_lean_runtime();
            unsafe {
                let val = $static_name;
                if let Err(e) = check_verified_bit(val as u64, $bit, stringify!($fn_name)) {
                    handle_verified_bit_err(e);
                }
                let unmasked = val & !(1 << $bit);
                match check_platform_limit(unmasked as u64) {
                    Ok(v) => v,
                    Err(e) => {
                        handle_verified_bit_err(e);
                        usize::MAX
                    }
                }
            }
        }
    };
    ($fn_name:ident, $static_name:ident, bit: $bit:literal, usize, pure_fallback: $fallback:expr) => {
        pub fn $fn_name() -> usize {
            initialize_lean_runtime();
            if crate::policy::is_pure_proof_mode() {
                return $fallback;
            }
            unsafe {
                let val = $static_name;
                if let Err(e) = check_verified_bit(val as u64, $bit, stringify!($fn_name)) {
                    handle_verified_bit_err(e);
                }
                let unmasked = val & !(1 << $bit);
                match check_platform_limit(unmasked as u64) {
                    Ok(v) => v,
                    Err(e) => {
                        handle_verified_bit_err(e);
                        usize::MAX
                    }
                }
            }
        }
    };
    ($fn_name:ident, $static_name:ident, bit: $bit:literal, bool) => {
        pub fn $fn_name() -> bool {
            initialize_lean_runtime();
            unsafe {
                let val = $static_name;
                if let Err(e) = check_verified_bit(val as u64, $bit, stringify!($fn_name)) {
                    handle_verified_bit_err(e);
                }
                let unmasked = val & !(1 << $bit);
                unmasked != 0
            }
        }
    };
    ($fn_name:ident, $static_name:ident, bit: $bit:literal, $ret_ty:ty) => {
        pub fn $fn_name() -> $ret_ty {
            initialize_lean_runtime();
            unsafe {
                let val = $static_name;
                if let Err(e) = check_verified_bit(val as u64, $bit, stringify!($fn_name)) {
                    handle_verified_bit_err(e);
                }
                let unmasked = val & !(1 << $bit);
                unmasked as $ret_ty
            }
        }
    };
}

define_verified_getter!(
    get_baseline_min_prime_factors_proof_bound,
    ualbf_baseline_min_prime_factors_proof_bound,
    bit: 63,
    usize
);
define_verified_getter!(
    get_baseline_min_prime_factors,
    ualbf_baseline_min_prime_factors,
    bit: 63,
    usize,
    pure_fallback: get_baseline_min_prime_factors_proof_bound()
);
define_verified_getter!(
    get_prasad_sunitha_bound,
    ualbf_prasad_sunitha_bound,
    bit: 63,
    usize
);
define_verified_getter!(
    get_div_5_coprime_3_bound,
    ualbf_div_5_coprime_3_bound,
    bit: 63,
    usize
);
define_verified_getter!(
    get_target_abundance_num,
    ualbf_target_abundance_num,
    bit: 63,
    u64
);
define_verified_getter!(
    get_target_abundance_den,
    ualbf_target_abundance_den,
    bit: 63,
    u64
);

pub fn compute_sigma(p: u64, pow: u32) -> Uint {
    compute_sigma_checked(p, pow).unwrap_or_else(|| {
        panic!(
            "compute_sigma overflow: σ({}^{}) does not fit in 256 bits",
            p, pow
        )
    })
}

pub fn compute_sigma_checked(p: u64, pow: u32) -> Option<Uint> {
    initialize_lean_runtime();
    if p > 1 && (pow as f64) * (p as f64).log2() >= 512.0 {
        return None;
    }
    unsafe {
        let opt_obj = ualbf_compute_sigma(p, pow as u64);
        if !is_none(opt_obj) {
            let obj = get_some(opt_obj);
            #[cfg(not(unverified_build))]
            let w = *get_u512_ptr(obj).unwrap_or_else(|| {
                rs_lean_dec(opt_obj);
                panic!("FATAL: ualbf_compute_sigma returned malformed U512 object");
            });
            #[cfg(unverified_build)]
            let w = get_u512_ptr(obj).copied().unwrap_or(ZERO_U512);
            rs_lean_dec(opt_obj);
            let b = words_to_bytes::<8, 64>(&w);
            Some(Uint::from_le_slice(&b).unwrap())
        } else {
            #[cfg(unverified_build)]
            {
                let mut sum = Uint::one();
                let mut current = Uint::one();
                let p_uint = Uint::from_u64(p);
                for _ in 1..=pow {
                    let next = current.checked_mul(p_uint)?;
                    current = next;
                    let next_sum = sum.checked_add(current)?;
                    sum = next_sum;
                }
                Some(sum)
            }
            #[cfg(not(unverified_build))]
            {
                None
            }
        }
    }
}

#[cfg(test)]
thread_local! {
    pub(crate) static TEST_MOD_INVERSE_CALL_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub fn compute_mod_inverse(a_abs: &Uint, a_neg: bool, m: &Uint) -> Option<Uint> {
    #[cfg(test)]
    TEST_MOD_INVERSE_CALL_COUNT.with(|c| c.set(c.get() + 1));

    initialize_lean_runtime();
    let a_words = bytes_to_words::<64, 8>(&a_abs.to_le_bytes());
    let m_words = bytes_to_words::<64, 8>(&m.to_le_bytes());
    let mut out_words = [0u64; 8];

    unsafe {
        if ualbf_mod_inverse_raw(
            a_words.as_ptr(),
            if a_neg { 1 } else { 0 },
            m_words.as_ptr(),
            out_words.as_mut_ptr(),
        ) {
            let b = words_to_bytes::<8, 64>(&out_words);
            Some(Uint::from_le_slice(&b).unwrap())
        } else {
            #[cfg(unverified_build)]
            {
                if m <= &Uint::one() {
                    return None;
                }
                let m_int = m.as_int();
                let mut a_int = a_abs.as_int();
                if a_neg {
                    a_int = -a_int;
                }
                a_int = ((a_int % m_int) + m_int) % m_int;
                if a_int == Int::zero() {
                    return None;
                }

                let mut t = Int::zero();
                let mut new_t = Int::one();
                let mut r = m_int;
                let mut new_r = a_int;

                while new_r != Int::zero() {
                    let quotient = r / new_r;
                    let temp_t = t - quotient * new_t;
                    t = new_t;
                    new_t = temp_t;

                    let temp_r = r - quotient * new_r;
                    r = new_r;
                    new_r = temp_r;
                }

                if r > Int::one() {
                    return None;
                }
                if t < Int::zero() {
                    t += m_int;
                }
                Some(t.as_uint())
            }
            #[cfg(not(unverified_build))]
            {
                None
            }
        }
    }
}

fn eval_cyclotomic_divisor_table(n: u32, p: &Uint, max_div: u32) -> Option<Vec<(u32, Uint)>> {
    if n == 0 {
        return None;
    }

    let divisors = crate::math::factorization::small_divisors_pub(n);
    let mut table: Vec<(u32, Uint)> = Vec::with_capacity(divisors.len());

    for a in divisors {
        if a > max_div {
            break;
        }
        let val = if a == 1 {
            if *p >= Uint::one() {
                p.checked_sub(Uint::one())?
            } else {
                Uint::zero()
            }
        } else {
            let num = match p.checked_pow(a) {
                Some(v) => v,
                None => {
                    crate::sieve::log_overflow(*p, a);
                    return None;
                }
            };
            let num_sub = if num >= Uint::one() {
                match num.checked_sub(Uint::one()) {
                    Some(sub) => sub,
                    None => {
                        crate::sieve::log_overflow(*p, a);
                        return None;
                    }
                }
            } else {
                Uint::zero()
            };
            let mut den = Uint::one();
            for &(prev_d, prev_val) in &table {
                if a.is_multiple_of(prev_d) {
                    den = match den.checked_mul(prev_val) {
                        Some(prod) => prod,
                        None => {
                            crate::sieve::log_overflow(*p, a);
                            return None;
                        }
                    };
                }
            }
            if den == Uint::zero() {
                return None;
            }
            let (q, r) = num_integer::Integer::div_rem(&num_sub, &den);
            if r != Uint::zero() {
                return None;
            }
            q
        };
        table.push((a, val));
    }

    Some(table)
}

#[cfg_attr(not(test), allow(dead_code))]
pub fn native_cyclotomic_eval_aux(d: u32, p: &Uint, div: u32) -> Option<Uint> {
    if div >= d {
        Some(Uint::zero())
    } else if div == 0 {
        Some(Uint::one())
    } else {
        let table = eval_cyclotomic_divisor_table(d, p, div)?;
        let mut prod = Uint::one();
        for &(_, val) in &table {
            prod = prod.checked_mul(val)?;
        }
        Some(prod)
    }
}

pub fn native_cyclotomic_eval(d: u32, p: &Uint) -> Option<Uint> {
    if d == 0 {
        None
    } else if d == 1 {
        if *p >= Uint::one() {
            p.checked_sub(Uint::one())
        } else {
            Some(Uint::zero())
        }
    } else {
        if p.checked_pow(d).is_none() {
            crate::sieve::log_overflow(*p, d);
            return None;
        }
        let table = eval_cyclotomic_divisor_table(d, p, d)?;
        table.last().map(|&(_, val)| val)
    }
}

/// Evaluates `Phi_d(p)` for every divisor `d | n` with `d > 1` in ascending order,
/// sharing one local bottom-up divisor table across all divisors.
pub fn native_cyclotomic_eval_all_divisors(n: u32, p: &Uint) -> Option<Vec<Uint>> {
    let table = eval_cyclotomic_divisor_table(n, p, n)?;
    Some(
        table
            .into_iter()
            .filter_map(|(d, val)| (d > 1).then_some(val))
            .collect(),
    )
}

pub fn run_cyclotomic_differential_fuzzing() {
    println!("Running startup differential fuzz checks for native cyclotomic evaluation...");
    let test_cases = [
        (2, 10, 11u128),
        (2, 11, 2047u128),
        (2, 13, 8191u128),
        (2, 14, 43u128),
        (2, 15, 151u128),
        (3, 3, 13u128),
        (3, 4, 10u128),
        (5, 2, 6u128),
        (5, 3, 31u128),
    ];
    for &(p_val, d, expected) in &test_cases {
        let p = Uint::from_u64(p_val as u64);
        let native_res = native_cyclotomic_eval(d, &p);
        let expected_uint = Uint::from_u128(expected);
        if native_res != Some(expected_uint) {
            panic!(
                "FATAL: Native cyclotomic evaluation mismatch! d = {}, p = {}. Native: {:?}, Expected: {:?}",
                d, p_val, native_res, expected
            );
        }
    }

    if is_unverified_stub_runtime() {
        eprintln!(
            "WARNING: Skipping Lean FFI cyclotomic differential fuzzing under unverified stub fallback."
        );
    } else {
        for p_val in 2..=50 {
            let p = Uint::from_u64(p_val as u64);
            for d in 1..=15 {
                let ffi_res = unsafe {
                    let p_obj = p.to_lean();
                    // Lean consumes `p`; see verify_identity_lean.
                    let opt_obj = ualbf_cyclotomic_eval_pub(d, p_obj.into_raw());
                    if !is_none(opt_obj) {
                        let obj = get_some(opt_obj);
                        let w = get_u512_ptr(obj).copied().unwrap_or(ZERO_U512);
                        rs_lean_dec(opt_obj);
                        let b = words_to_bytes::<8, 64>(&w);
                        Some(Uint::from_le_slice(&b).unwrap())
                    } else {
                        None
                    }
                };
                let native_res = native_cyclotomic_eval(d, &p);
                if ffi_res != native_res {
                    panic!(
                        "FATAL: Differential fuzzing mismatch between Native and Lean FFI! d = {}, p = {}. Native: {:?}, FFI: {:?}",
                        d, p_val, native_res, ffi_res
                    );
                }
            }
        }
    }
    println!("Differential fuzzing checks passed successfully. Native cyclotomic matches verified outcomes.");
}

pub fn run_obstruction_differential_fuzzing() {
    println!("Running startup differential parity checks for native obstruction functions...");

    // 1. Modulo 3
    for p in 2..=100u64 {
        for two_e in 1..=20u32 {
            let native = crate::obstruction::check_mod_3_native(p, two_e);
            let ffi = check_mod_3(p, two_e);
            if native != ffi {
                panic!(
                    "FATAL: Differential parity check failed for check_mod_3 at p={}, two_e={}: native={}, ffi={}",
                    p, two_e, native, ffi
                );
            }
        }
    }

    // 2. Modulo 5
    for p in 2..=100u64 {
        for two_e in 1..=20u32 {
            let native = crate::obstruction::check_mod_5_native(p, two_e);
            let ffi = check_mod_5(p, two_e);
            if native != ffi {
                panic!(
                    "FATAL: Differential parity check failed for check_mod_5 at p={}, two_e={}: native={}, ffi={}",
                    p, two_e, native, ffi
                );
            }
        }
    }

    // 3. Modulo 8 factor check
    for q in 1..=200u64 {
        let native_valid = !crate::obstruction::check_mod_8_factor_native(q);
        let ffi_valid = check_mod_8(q);
        if native_valid != ffi_valid {
            panic!(
                "FATAL: Differential parity check failed for check_mod_8 at q={}: native_valid={}, ffi_valid={}",
                q, native_valid, ffi_valid
            );
        }
    }

    // 4. Modulo 9
    for p in 2..=100u64 {
        for two_e in 1..=20u32 {
            let native = crate::obstruction::check_mod_9_native(p, two_e);
            let ffi = check_mod_9(p, two_e);
            if native != ffi {
                panic!(
                    "FATAL: Differential parity check failed for check_mod_9 at p={}, two_e={}: native={}, ffi={}",
                    p, two_e, native, ffi
                );
            }
        }
    }

    // 5. Touchard
    for p in 2..=100u64 {
        for two_e in 1..=20u32 {
            let native = crate::obstruction::check_touchard_native(p, two_e);
            let ffi = check_touchard(p, two_e);
            if native != ffi {
                panic!(
                    "FATAL: Differential parity check failed for check_touchard at p={}, two_e={}: native={}, ffi={}",
                    p, two_e, native, ffi
                );
            }
        }
    }

    println!(
        "Differential parity checks passed successfully for all modular obstruction functions."
    );
}

#[cfg(test)]
pub fn cyclotomic_eval(n: u32, p: Uint) -> Option<Uint> {
    #[cfg(not(unverified_build))]
    {
        initialize_lean_runtime();
        unsafe {
            let p_obj = p.to_lean();
            let opt_obj = ualbf_cyclotomic_eval_pub(n, p_obj.into_raw());
            if !is_none(opt_obj) {
                let obj = get_some(opt_obj);
                let w = *get_u512_ptr(obj).unwrap_or_else(|| {
                    rs_lean_dec(opt_obj);
                    panic!("FATAL: ualbf_cyclotomic_eval_pub returned malformed U512 object");
                });
                rs_lean_dec(opt_obj);
                let b = words_to_bytes::<8, 64>(&w);
                Some(Uint::from_le_slice(&b).unwrap())
            } else {
                None
            }
        }
    }
    #[cfg(unverified_build)]
    {
        native_cyclotomic_eval(n, &p)
    }
}

#[cfg(test)]
pub fn check_starvation_kill_lean(s_l: u128, n_l: u128, best_num: u128, best_den: u128) -> bool {
    initialize_lean_runtime();
    unsafe {
        ualbf_check_starvation_kill(
            s_l as u64,
            (s_l >> 64) as u64,
            n_l as u64,
            (n_l >> 64) as u64,
            best_num as u64,
            (best_num >> 64) as u64,
            best_den as u64,
            (best_den >> 64) as u64,
        ) != 0
    }
}

#[cfg(test)]
pub fn check_cdg_forced_kill_lean(
    s_l: u128,
    n_l: u128,
    forced_num: u128,
    forced_den: u128,
    target_num: u64,
    target_den: u64,
) -> bool {
    initialize_lean_runtime();
    unsafe {
        ualbf_check_cdg_forced_kill(
            s_l as u64,
            (s_l >> 64) as u64,
            n_l as u64,
            (n_l >> 64) as u64,
            forced_num as u64,
            (forced_num >> 64) as u64,
            forced_den as u64,
            (forced_den >> 64) as u64,
            target_num,
            target_den,
        ) != 0
    }
}

#[cfg(test)]
#[path = "lean_ffi_tests.rs"]
mod tests;

define_verified_getter!(
    get_pollard_rho_iteration_limit,
    ualbf_pollard_rho_iteration_limit,
    bit: 31,
    u32
);
define_verified_getter!(
    get_target_min_log10,
    ualbf_target_min_log10,
    bit: 31,
    u32
);
define_verified_getter!(
    get_target_max_log10,
    ualbf_target_max_log10,
    bit: 31,
    u32
);
define_verified_getter!(get_sieve_limit, ualbf_sieve_limit, bit: 63, usize);
define_verified_getter!(get_max_exponent, ualbf_max_exponent, bit: 31, u32);
define_verified_getter!(
    get_prefix_stop_threshold,
    ualbf_prefix_stop_threshold,
    bit: 63,
    u64
);
define_verified_getter!(
    get_raycast_chunk_size,
    ualbf_raycast_chunk_size,
    bit: 31,
    usize
);
define_verified_getter!(
    get_conjectural_active,
    ualbf_conjectural_active,
    bit: 31,
    bool
);
define_verified_getter!(
    get_conjectural_max_log10_ceiling,
    ualbf_conjectural_max_log10_ceiling,
    bit: 31,
    u32
);

pub fn is_conjectural_active() -> bool {
    #[cfg(test)]
    {
        if crate::policy::is_pure_proof_mode() {
            false
        } else {
            get_conjectural_active()
        }
    }
    #[cfg(not(test))]
    {
        static IS_CONJECTURAL_ACTIVE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *IS_CONJECTURAL_ACTIVE.get_or_init(|| {
            if crate::policy::is_pure_proof_mode() {
                false
            } else {
                get_conjectural_active()
            }
        })
    }
}
