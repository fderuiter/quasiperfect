#![allow(clippy::unnecessary_cast)]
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

    #[allow(dead_code)] // Used by #[lean_ffi_export] macro expansion (currently test-only).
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
        if let Err(e) = check_verified_bit(val as u64, 63, "get_baseline_min_prime_factors") {
            handle_verified_bit_err(e);
        }
        (val & !(1 << 63)) as u32
    };
    let ffi_div_5_bound = unsafe {
        let val = ualbf_div_5_coprime_3_bound;
        if let Err(e) = check_verified_bit(val as u64, 63, "get_div_5_coprime_3_bound") {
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
            panic!(
                "FATAL: Mathematical Bound Synchronization Guardrail Triggered!\n\
                    The running Lean logic binary was compiled with a different bounds manifest.\n\
                    Expected (Engine): {}\n\
                    Actual (Lean)  : {}",
                expected_hash, actual_hash
            );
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
            if crate::policy::get_proof_mode() == "pure" {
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

pub fn native_cyclotomic_eval_aux(d: u32, p: &Uint, div: u32) -> Option<Uint> {
    if div >= d {
        Some(Uint::zero())
    } else if div == 0 {
        Some(Uint::one())
    } else if d.is_multiple_of(div) {
        let prev = native_cyclotomic_eval_aux(d, p, div - 1)?;
        let term = native_cyclotomic_eval(div, p)?;
        prev.checked_mul(term)
    } else {
        native_cyclotomic_eval_aux(d, p, div - 1)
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
        let num = match p.checked_pow(d) {
            Some(n) => n,
            None => {
                crate::sieve::log_overflow(*p, d);
                return None;
            }
        };
        let num_sub = if num >= Uint::one() {
            match num.checked_sub(Uint::one()) {
                Some(sub) => sub,
                None => {
                    crate::sieve::log_overflow(*p, d);
                    return None;
                }
            }
        } else {
            Uint::zero()
        };
        let den = match native_cyclotomic_eval_aux(d, p, d - 1) {
            Some(dn) => dn,
            None => {
                crate::sieve::log_overflow(*p, d);
                return None;
            }
        };
        if den > Uint::zero() && num_sub % den == Uint::zero() {
            Some(num_sub / den)
        } else {
            None
        }
    }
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

    {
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

#[allow(dead_code)]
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

#[allow(dead_code)]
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

#[allow(dead_code)]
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
mod tests {
    use super::*;
    use ualbf_macros::lean_ffi_export;

    #[lean_ffi_export]
    pub fn rust_dummy_macro_test(a: Uint, b: Uint) -> Uint {
        a + b
    }

    fn setup() {
        initialize_lean_runtime();
        initialize_lean_worker_thread();
    }

    #[test]
    fn test_obstruction_differential_fuzzing() {
        setup();
        run_obstruction_differential_fuzzing();
    }

    #[test]
    fn test_512bit_cyclotomic_eval_overflow_logging() {
        setup();
        let test_log = "test_512bit_eval_overflow_sidecar.log";
        crate::sieve::init_sidecar_logger(test_log).unwrap();

        // 512-bit prime value > u64::MAX (2^100 + 1)
        let p_512 = (Uint::one() << 100) + Uint::one();
        let eval_res = native_cyclotomic_eval(10, &p_512);
        assert_eq!(eval_res, None);

        crate::sieve::finalize_sidecar_logger();

        let content = std::fs::read_to_string(test_log).unwrap();
        assert!(content.contains(&p_512.to_string()));

        assert!(crate::sieve::run_offline_verification(test_log).is_ok());

        let _ = std::fs::remove_file(test_log);
    }

    #[test]
    fn test_signature_and_alignment_guarantees() {
        setup();
        assert_eq!(
            std::mem::size_of::<[u64; 4]>(),
            32,
            "Lean 256-bit integer must be exactly 32 bytes"
        );
        assert_eq!(
            std::mem::align_of::<[u64; 4]>(),
            8,
            "Lean 256-bit integer must have 8-byte alignment"
        );

        // Native rust engine Uint mapping (bnum U512 is an array of bytes, align 1)
        assert_eq!(
            std::mem::size_of::<Uint>(),
            64,
            "Rust engine Uint (512-bit) must be exactly 64 bytes"
        );
        assert!(
            std::mem::align_of::<Uint>() >= 1,
            "Rust engine Uint alignment is sufficient"
        );
    }

    /// get_baseline_min_prime_factors must return a positive value.
    /// When built without Lean (dummy_ffi.c), the stub returns 7.
    #[test]
    fn test_get_baseline_min_prime_factors_nonzero() {
        setup();
        let value = get_baseline_min_prime_factors();
        assert!(
            value > 0,
            "baseline_min_prime_factors must be positive, got {}",
            value
        );
    }

    /// get_prasad_sunitha_bound must return a positive value.
    /// When built without Lean (dummy_ffi.c), the stub returns 15.
    #[test]
    fn test_get_prasad_sunitha_bound_nonzero() {
        setup();
        let value = get_prasad_sunitha_bound();
        assert!(
            value > 0,
            "prasad_sunitha_bound must be positive, got {}",
            value
        );
    }

    /// The Prasad-Sunitha bound must exceed the baseline minimum prime factors.
    /// This invariant reflects the mathematical requirement that the Prasad-Sunitha
    /// result (coprime-to-15 case) forces a strictly higher prime count floor.
    #[test]
    fn test_prasad_sunitha_bound_exceeds_baseline() {
        setup();
        let baseline = get_baseline_min_prime_factors();
        let ps_bound = get_prasad_sunitha_bound();
        assert!(
            ps_bound > baseline,
            "prasad_sunitha_bound ({}) must be strictly greater than baseline_min_prime_factors ({})",
            ps_bound,
            baseline
        );
    }

    /// Verify the dummy stub value for baseline_min_prime_factors.
    /// When Lean is not present, dummy_ffi.c provides the return value 7 in axiomatic mode.
    #[test]
    fn test_dummy_baseline_min_prime_factors_value() {
        let _guard = ENV_LOCK.lock().unwrap();
        setup();
        std::env::remove_var("UALBF_PROOF_MODE");
        let value = get_baseline_min_prime_factors();
        // The dummy stub (dummy_ffi.c) returns 7 in axiomatic mode. The real Lean proof also exports 7.
        assert_eq!(
            value, 7,
            "expected baseline_min_prime_factors == 7, got {}",
            value
        );
    }

    /// Verify the dummy stub value for prasad_sunitha_bound.
    #[test]
    fn test_dummy_prasad_sunitha_bound_value() {
        setup();
        let value = get_prasad_sunitha_bound();
        assert_eq!(value, 15, "expected prasad_sunitha_bound to match 15");
    }

    /// Verify the dummy stub value for div_5_coprime_3_bound.
    #[test]
    fn test_dummy_div_5_coprime_3_bound_value() {
        let _guard = ENV_LOCK.lock().unwrap();
        setup();
        let value = get_div_5_coprime_3_bound();
        assert_eq!(
            value,
            crate::manifest_constants::DIV_5_COPRIME_3_PROOF_BOUND as usize,
            "expected div_5_coprime_3_bound to match the manifest proof bound"
        );
    }

    /// Repeated calls to get_baseline_min_prime_factors must return the same value,
    /// since the result comes from a constant C export (or a Lean proof constant).
    #[test]
    fn test_get_baseline_min_prime_factors_idempotent() {
        let _guard = ENV_LOCK.lock().unwrap();
        setup();
        let first = get_baseline_min_prime_factors();
        let second = get_baseline_min_prime_factors();
        assert_eq!(
            first, second,
            "get_baseline_min_prime_factors must be deterministic"
        );
    }

    /// Repeated calls to get_prasad_sunitha_bound must return the same value.
    #[test]
    fn test_get_prasad_sunitha_bound_idempotent() {
        setup();
        let first = get_prasad_sunitha_bound();
        let second = get_prasad_sunitha_bound();
        assert_eq!(
            first, second,
            "get_prasad_sunitha_bound must be deterministic"
        );
    }

    /// Repeated calls to get_div_5_coprime_3_bound must return the same value.
    #[test]
    fn test_get_div_5_coprime_3_bound_idempotent() {
        let _guard = ENV_LOCK.lock().unwrap();
        setup();
        let first = get_div_5_coprime_3_bound();
        let second = get_div_5_coprime_3_bound();
        assert_eq!(
            first, second,
            "get_div_5_coprime_3_bound must be deterministic"
        );
    }

    // -----------------------------------------------------------------------
    // Tests for get_static_suffix_bound (PR change: now computes locally)
    // -----------------------------------------------------------------------

    /// k=0 means no primes accumulated; the bound is just ceil(2^64), which as
    /// a u128 value equals 2^64.
    #[test]
    fn test_static_suffix_bound_k0() {
        setup();
        let bound = get_static_suffix_bound(0);
        // With no primes, bound = ceil(2^64 as f64) = 2^64
        assert_eq!(bound, 1u128 << 64);
    }

    /// k=1: only the first odd prime (3) is collected.
    /// bound = ceil(2^64 * 3/2) = ceil(27670116110564327424.0) = 27670116110564327424
    #[test]
    fn test_static_suffix_bound_k1() {
        setup();
        let bound = get_static_suffix_bound(1);
        let expected = ((1u128 << 64) as f64 * 3.0 / 2.0).ceil() as u128;
        assert_eq!(bound, expected);
        // Must be strictly larger than 2^64
        assert!(bound > 1u128 << 64);
    }

    /// k=2: primes [3, 5].
    /// bound = ceil(2^64 * 3/2 * 5/4)
    #[test]
    fn test_static_suffix_bound_k2() {
        setup();
        let bound = get_static_suffix_bound(2);
        let expected = ((1u128 << 64) as f64 * 3.0 / 2.0 * 5.0 / 4.0).ceil() as u128;
        assert_eq!(bound, expected);
        assert!(bound > get_static_suffix_bound(1));
    }

    /// k=3: primes [3, 5, 7].
    #[test]
    fn test_static_suffix_bound_k3() {
        setup();
        let bound = get_static_suffix_bound(3);
        let expected = ((1u128 << 64) as f64 * 3.0 / 2.0 * 5.0 / 4.0 * 7.0 / 6.0).ceil() as u128;
        assert_eq!(bound, expected);
        assert!(bound > get_static_suffix_bound(2));
    }

    /// The function skips 2 (starts at 3) so collected primes are odd primes.
    /// For k=4, primes should be [3, 5, 7, 11].
    #[test]
    fn test_static_suffix_bound_k4_uses_odd_primes_starting_at_3() {
        setup();
        let bound = get_static_suffix_bound(4);
        // Primes collected: 3, 5, 7, 11 (not 2)
        let expected =
            ((1u128 << 64) as f64 * 3.0 / 2.0 * 5.0 / 4.0 * 7.0 / 6.0 * 11.0 / 10.0).ceil() as u128;
        assert_eq!(bound, expected);
    }

    /// The bound must be monotonically non-decreasing as k grows, because each
    /// additional prime p contributes a factor p/(p-1) >= 1.
    #[test]

    fn test_static_suffix_bound_monotone_increasing() {
        setup();
        let bounds: Vec<u128> = (0..=8).map(get_static_suffix_bound).collect();
        for w in bounds.windows(2) {
            assert!(
                w[1] >= w[0],
                "bound should be non-decreasing: bounds[k+1]={} < bounds[k]={}",
                w[1],
                w[0]
            );
        }
    }

    /// Each factor p/(p-1) is strictly > 1 for any prime p >= 2, so bounds are
    /// strictly increasing.
    #[test]
    fn test_static_suffix_bound_strictly_increasing_for_k_gt_0() {
        setup();
        for k in 1..=6u32 {
            assert!(
                get_static_suffix_bound(k) > get_static_suffix_bound(k - 1),
                "bound(k={}) should be strictly greater than bound(k={})",
                k,
                k - 1
            );
        }
    }

    /// check_mod_8 edge cases covering mod-8 residues 5 and 7 (the "difficult" cases).
    #[test]
    fn test_check_mod_8_returns_true_for_1_mod_8() {
        setup();
        assert!(check_mod_8(1)); // 1 % 8 = 1
        assert!(check_mod_8(9)); // 9 % 8 = 1
        assert!(check_mod_8(17)); // 17 % 8 = 1
    }

    #[test]
    fn test_check_mod_8_returns_true_for_3_mod_8() {
        setup();
        assert!(check_mod_8(3)); // 3 % 8 = 3
        assert!(check_mod_8(11)); // 11 % 8 = 3
        assert!(check_mod_8(19)); // 19 % 8 = 3
    }

    #[test]
    fn test_check_mod_8_returns_false_for_other_residues() {
        setup();
        assert!(!check_mod_8(5)); // 5 % 8 = 5
        assert!(!check_mod_8(2)); // 2 % 8 = 2
        assert!(!check_mod_8(7)); // 7 % 8 = 7
        assert!(!check_mod_8(8)); // 8 % 8 = 0
        assert!(!check_mod_8(13)); // 13 % 8 = 5
        assert!(!check_mod_8(15)); // 15 % 8 = 7
    }

    #[test]
    fn test_check_mod_8_boundary_zero() {
        setup();
        assert!(!check_mod_8(0)); // 0 % 8 = 0
    }

    #[test]
    fn test_cyclotomic_eval_arbitrary_degrees() {
        setup();
        use crate::types::UintExt;
        // Test evaluation for degrees > 9 outside the original {3, 5, 7, 9} set.
        let p = Uint::from_u128(2);
        // Phi_10(2) = 2^4 - 2^3 + 2^2 - 2 + 1 = 16 - 8 + 4 - 2 + 1 = 11
        assert_eq!(cyclotomic_eval(10, p).unwrap(), Uint::from_u128(11));
        // Phi_11(2) = 2^10 + 2^9 + ... + 1 = 2047
        assert_eq!(cyclotomic_eval(11, p).unwrap(), Uint::from_u128(2047));
        // Phi_13(2) = 2^12 + ... + 1 = 8191
        assert_eq!(cyclotomic_eval(13, p).unwrap(), Uint::from_u128(8191));
        // Phi_14(2) = 2^6 - 2^5 + 2^3 - 2^2 + 1? No, Phi_14 is cyclotomic(14). Phi_14(x) = X^6 - X^5 + X^4 - X^3 + X^2 - X + 1
        // For x=2: 64 - 32 + 16 - 8 + 4 - 2 + 1 = 43
        assert_eq!(cyclotomic_eval(14, p).unwrap(), Uint::from_u128(43));
        // Phi_15(2) = X^8 - X^7 + X^5 - X^4 + X^3 - X + 1
        // For x=2: 256 - 128 + 32 - 16 + 8 - 2 + 1 = 151
        assert_eq!(cyclotomic_eval(15, p).unwrap(), Uint::from_u128(151));
    }

    #[test]
    #[should_panic(expected = "compute_sigma overflow")]
    fn test_compute_sigma_overflow_sentinel() {
        setup();
        // Trigger the FFI overflow sentinel by requesting sigma of a value that exceeds 256-bits.
        // u64::MAX ^ 100 heavily exceeds 256 bits, triggering the FFI None sentinel.
        let p = u64::MAX;
        let pow = 100;
        let _ = compute_sigma(p, pow);
    }

    #[test]
    fn test_check_touchard_cases() {
        setup();
        // 1. p = 3, 2e = 2 => sigma(3^2) = 13 % 24 = 13.
        // sum % 2 != 0 and sum != 9. Should return false (not forbidden).
        assert!(!check_touchard(3, 2));

        // 2. p = 5, 2e = 2 => sigma(5^2) = 31 % 24 = 7.
        // Should return false (not forbidden).
        assert!(!check_touchard(5, 2));

        // 3. p = 3, 2e = 1 => sigma(3^1) = 4 % 24 = 4.
        // sum % 2 == 0. Should return true (forbidden).
        assert!(check_touchard(3, 1));

        // 4. p = 7, 2e = 2 => sigma(7^2) = 57 % 24 = 9.
        // Since 9 is odd, it should return false (not forbidden).
        assert!(!check_touchard(7, 2));
    }

    #[test]
    fn test_dynamic_bounds_under_proof_modes() {
        let _guard = ENV_LOCK.lock().unwrap();
        setup();
        std::env::remove_var("UALBF_PROOF_MODE");
        assert_eq!(
            get_baseline_min_prime_factors_proof_bound(),
            crate::manifest_constants::BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND as usize
        );
        assert_eq!(
            get_baseline_min_prime_factors(),
            crate::manifest_constants::BASELINE_MIN_PRIME_FACTORS as usize
        );
        let div_5_bound_axiomatic = get_div_5_coprime_3_bound();
        assert_eq!(
            div_5_bound_axiomatic,
            crate::manifest_constants::DIV_5_COPRIME_3_PROOF_BOUND as usize
        );
        assert_eq!(get_prasad_sunitha_bound(), 15);

        std::env::set_var("UALBF_PROOF_MODE", "pure");
        let baseline_pure = get_baseline_min_prime_factors();
        let baseline_proof_pure = get_baseline_min_prime_factors_proof_bound();
        let div_5_bound_pure = get_div_5_coprime_3_bound();
        let ps_bound_pure = get_prasad_sunitha_bound();
        std::env::remove_var("UALBF_PROOF_MODE");

        assert_eq!(baseline_pure, 7);
        assert_eq!(baseline_proof_pure, 7);
        assert_eq!(div_5_bound_pure, 7);
        assert_eq!(ps_bound_pure, 15);

        // Verify all 16 masks of ualbf_evaluate_baseline_min_ffi match manifest bounds
        for i in 0..16u32 {
            let c3 = (i & 1) as u8;
            let c5 = ((i >> 1) & 1) as u8;
            let s3 = ((i >> 2) & 1) as u8;
            let s5 = ((i >> 3) & 1) as u8;
            let ffi_res = unsafe { ualbf_evaluate_baseline_min_ffi(c3, c5, s3, s5) };
            let expected = if (i & 3) == 0 && (i & 12) == 12 {
                crate::manifest_constants::PRASAD_SUNITHA_BOUND_NO_3_5 as u32
            } else if (i & 1) == 0 && (i & 4) != 0 {
                crate::manifest_constants::DIV_5_COPRIME_3_BOUND as u32
            } else {
                crate::manifest_constants::BASELINE_MIN_PRIME_FACTORS as u32
            };
            assert_eq!(ffi_res, expected, "FFI mismatch at mask {}", i);
        }
    }

    #[test]
    fn test_lean_ffi_export_null_and_panic_safety() {
        let res = rust_dummy_macro_test(std::ptr::null_mut(), std::ptr::null_mut());
        assert!(res.is_null());
    }

    #[test]
    fn test_get_logic_hash_caching_and_concurrency() {
        setup();
        let hash1 = get_logic_hash();
        assert!(!hash1.is_empty());

        let hash2 = get_logic_hash();
        assert_eq!(hash1, hash2);

        let handles: Vec<_> = (0..10)
            .map(|_| std::thread::spawn(get_logic_hash))
            .collect();

        for h in handles {
            let thread_hash = h.join().expect("Thread panicked");
            assert_eq!(thread_hash, hash1);
        }
    }

    #[test]
    fn test_get_u512_ptr_scalar_and_null_safety() {
        setup();

        // 1. Null pointer
        let null_obj: *mut lean_object = std::ptr::null_mut();
        assert_eq!(get_u512_ptr(null_obj), None);
        assert_eq!(rust_u512_get_w0(null_obj), 0);
        assert_eq!(rust_u512_get_w1(null_obj), 0);
        assert_eq!(rust_u512_get_w2(null_obj), 0);
        assert_eq!(rust_u512_get_w3(null_obj), 0);
        assert_eq!(rust_u512_get_w4(null_obj), 0);
        assert_eq!(rust_u512_get_w5(null_obj), 0);
        assert_eq!(rust_u512_get_w6(null_obj), 0);
        assert_eq!(rust_u512_get_w7(null_obj), 0);

        // 2. Scalar handles (lean_box(0) == 1, tagged scalars with LSB set)
        let scalar_obj_0: *mut lean_object = std::ptr::dangling_mut::<lean_object>();
        assert_eq!(get_u512_ptr(scalar_obj_0), None);
        assert_eq!(rust_u512_get_w0(scalar_obj_0), 0);
        assert_eq!(rust_u512_get_w1(scalar_obj_0), 0);
        assert_eq!(rust_u512_get_w2(scalar_obj_0), 0);
        assert_eq!(rust_u512_get_w3(scalar_obj_0), 0);
        assert_eq!(rust_u512_get_w4(scalar_obj_0), 0);
        assert_eq!(rust_u512_get_w5(scalar_obj_0), 0);
        assert_eq!(rust_u512_get_w6(scalar_obj_0), 0);
        assert_eq!(rust_u512_get_w7(scalar_obj_0), 0);

        let scalar_obj_42: *mut lean_object = ((42 << 1) | 1) as *mut lean_object;
        assert_eq!(get_u512_ptr(scalar_obj_42), None);
        assert_eq!(rust_u512_get_w0(scalar_obj_42), 0);
        assert_eq!(rust_u512_get_w7(scalar_obj_42), 0);

        // 3. Valid allocated U512 object
        let data: crate::lean_ffi::U512Data = [10, 20, 30, 40, 50, 60, 70, 80];
        let valid_obj = alloc_u512(data);
        assert!(!valid_obj.is_null());
        let ptr_res = get_u512_ptr(valid_obj);
        assert_eq!(ptr_res, Some(&data));

        assert_eq!(rust_u512_get_w0(valid_obj), 10);
        assert_eq!(rust_u512_get_w1(valid_obj), 20);
        assert_eq!(rust_u512_get_w2(valid_obj), 30);
        assert_eq!(rust_u512_get_w3(valid_obj), 40);
        assert_eq!(rust_u512_get_w4(valid_obj), 50);
        assert_eq!(rust_u512_get_w5(valid_obj), 60);
        assert_eq!(rust_u512_get_w6(valid_obj), 70);
        assert_eq!(rust_u512_get_w7(valid_obj), 80);
    }

    #[test]
    fn test_target_abundance_constants_separate_from_euler_ceiling() {
        setup();
        assert_eq!(get_target_abundance_num(), 2);
        assert_eq!(get_target_abundance_den(), 1);
        let (euler_num, euler_den) = get_euler_ceiling();
        assert_eq!(
            euler_num,
            Uint::from_u64(crate::manifest_constants::EULER_CEILING_NUM)
        );
        assert_eq!(
            euler_den,
            Uint::from_u64(crate::manifest_constants::EULER_CEILING_DEN)
        );
        assert_ne!(
            (
                Uint::from_u64(get_target_abundance_num()),
                Uint::from_u64(get_target_abundance_den()),
            ),
            (euler_num, euler_den)
        );
    }

    #[test]
    fn test_pruning_checks_differential_parity_with_lean() {
        setup();
        let starvation_cases = [
            (10u128, 10u128, 1u128 << 63, 1u128 << 63),
            (10, 10, 3 << 63, 1 << 63),
            (10, 10, 2 << 63, 1 << 63),
            (13, 9, 1000, 700),
            (31, 25, 5000, 3000),
            (1 << 40, 1 << 40, (1 << 40) + 1, 1 << 39),
        ];
        for (sl, nl, bnum, bden) in starvation_cases {
            let rust_res = crate::pruning_dispatch::check_starvation_kill(sl, nl, bnum, bden);
            let lean_res = check_starvation_kill_lean(sl, nl, bnum, bden);
            assert_eq!(
                rust_res, lean_res,
                "Starvation parity mismatch for ({}, {}, {}, {})",
                sl, nl, bnum, bden
            );
        }

        let cdg_cases = [
            (10u128, 10u128, 3u128, 1u128, 2u64, 1u64),
            (10, 10, 2, 1, 2, 1),
            (10, 10, 1, 1, 2, 1),
            (13, 9, 31, 25, 2, 1),
            (57, 49, 13, 9, 20442, 10000),
            (1 << 40, 1 << 40, 20443, 10000, 20442, 10000),
        ];
        for (sl, nl, fnum, fden, tnum, tden) in cdg_cases {
            let rust_res = crate::pruning_dispatch::check_cdg_forced_kill(
                sl,
                nl,
                fnum,
                fden,
                tnum as u128,
                tden as u128,
            );
            let lean_res = check_cdg_forced_kill_lean(sl, nl, fnum, fden, tnum, tden);
            assert_eq!(
                rust_res, lean_res,
                "CDG forced pruning parity mismatch for ({}, {}, {}, {}, {}, {})",
                sl, nl, fnum, fden, tnum, tden
            );
        }
    }
}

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
    if crate::policy::get_proof_mode() == "pure" {
        false
    } else {
        get_conjectural_active()
    }
}
