// AUTO-GENERATED from Lean metadata. DO NOT EDIT.

pub const EXPORTED_SCHEMA_MANIFEST_HASH: &str =
    "ce7d8946be98803db0a465b33948d0470229bbcd9c361a79b44319f2e01d7ab6";

pub const LIMB_COUNT: usize = 8;

pub type U512Data = [u64; 8];

extern "C" {
    pub fn ualbf_verify_identity(
        n_l: *mut crate::lean_ffi::lean_object,
        x_l_abs: *mut crate::lean_ffi::lean_object,
        x_l_neg: u8,
        s_l: *mut crate::lean_ffi::lean_object,
    ) -> u8;
    pub fn ualbf_check_mod_8(q: u64) -> u8;
    pub fn ualbf_check_mod_3(p: u64, two_e: u32) -> u8;
    pub fn ualbf_check_mod_5(p: u64, two_e: u32) -> u8;
    pub fn ualbf_check_touchard(p: u64, two_e: u32) -> u8;
    pub fn ualbf_check_mod_9(p: u64, two_e: u32) -> u8;
    pub fn ualbf_compute_sigma(p: u64, pow: u64) -> *mut crate::lean_ffi::lean_object;
    pub fn ualbf_mod_inverse_opt(
        a0: u64,
        a1: u64,
        a2: u64,
        a3: u64,
        a4: u64,
        a5: u64,
        a6: u64,
        a7: u64,
        a_neg: u8,
        m0: u64,
        m1: u64,
        m2: u64,
        m3: u64,
        m4: u64,
        m5: u64,
        m6: u64,
        m7: u64,
    ) -> *mut crate::lean_ffi::lean_object;
    pub fn ualbf_mod_inverse_ok_limbs(
        a0: u64,
        a1: u64,
        a2: u64,
        a3: u64,
        a4: u64,
        a5: u64,
        a6: u64,
        a7: u64,
        a_neg: u8,
        m0: u64,
        m1: u64,
        m2: u64,
        m3: u64,
        m4: u64,
        m5: u64,
        m6: u64,
        m7: u64,
    ) -> u8;
    pub fn ualbf_mod_inverse_limb(
        a0: u64,
        a1: u64,
        a2: u64,
        a3: u64,
        a4: u64,
        a5: u64,
        a6: u64,
        a7: u64,
        a_neg: u8,
        m0: u64,
        m1: u64,
        m2: u64,
        m3: u64,
        m4: u64,
        m5: u64,
        m6: u64,
        m7: u64,
        limb_idx: u32,
    ) -> u64;
    pub fn ualbf_cyclotomic_eval_pub(
        d: u32,
        p: *mut crate::lean_ffi::lean_object,
    ) -> *mut crate::lean_ffi::lean_object;
    pub fn ualbf_static_suffix_bound_w0(k: u32) -> u64;
    pub fn ualbf_static_suffix_bound_w1(k: u32) -> u64;
    pub fn ualbf_static_suffix_bound_from_w0(offset: u32, k: u32) -> u64;
    pub fn ualbf_static_suffix_bound_from_w1(offset: u32, k: u32) -> u64;
    pub fn ualbf_dfs_loop(
        ctx: u64,
        w: *mut crate::lean_ffi::lean_object,
    ) -> *mut crate::lean_ffi::lean_object;
    pub fn ualbf_evaluate_baseline_min_ffi(
        contains_3: u8,
        contains_5: u8,
        skipped_3: u8,
        skipped_5: u8,
    ) -> u32;
    pub static ualbf_euler_ceiling_num: u64;
    pub static ualbf_euler_ceiling_den: u64;
    pub static ualbf_euler_ceiling_div_5_coprime_3_num: u64;
    pub static ualbf_euler_ceiling_div_5_coprime_3_den: u64;
    pub static ualbf_euler_ceiling_div_3_num: u64;
    pub static ualbf_euler_ceiling_div_3_den: u64;
    pub static ualbf_baseline_min_prime_factors_proof_bound: u64;
    pub static ualbf_baseline_min_prime_factors: u64;
    pub static ualbf_prasad_sunitha_bound: u64;
    pub static ualbf_div_5_coprime_3_bound: u64;
    pub static ualbf_target_abundance_num: u64;
    pub static ualbf_target_abundance_den: u64;
    pub static ualbf_pollard_rho_iteration_limit: u32;
    pub static ualbf_target_min_log10: u32;
    pub static ualbf_target_max_log10: u32;
    pub static ualbf_sieve_limit: u64;
    pub static ualbf_max_exponent: u32;
    pub static ualbf_prefix_stop_threshold: u64;
    pub static ualbf_raycast_chunk_size: u32;
    pub fn ualbf_check_crt_1155(
        z_val: *mut crate::lean_ffi::lean_object,
        x_l_val: *mut crate::lean_ffi::lean_object,
    ) -> u8;
    pub fn ualbf_check_crt_1155_limbs(
        z0: u64,
        z1: u64,
        z2: u64,
        z3: u64,
        z4: u64,
        z5: u64,
        z6: u64,
        z7: u64,
        xl0: u64,
        xl1: u64,
        xl2: u64,
        xl3: u64,
        xl4: u64,
        xl5: u64,
        xl6: u64,
        xl7: u64,
    ) -> u8;
    pub static ualbf_logic_hash: *mut crate::lean_ffi::lean_object;
    pub static ualbf_conjectural_active: u32;
    pub static ualbf_conjectural_max_log10_ceiling: u32;
    pub fn ualbf_check_starvation_kill(
        sl_lo: u64,
        sl_hi: u64,
        nl_lo: u64,
        nl_hi: u64,
        bnum_lo: u64,
        bnum_hi: u64,
        bden_lo: u64,
        bden_hi: u64,
    ) -> u8;
    pub fn ualbf_check_cdg_forced_kill(
        sl_lo: u64,
        sl_hi: u64,
        nl_lo: u64,
        nl_hi: u64,
        fnum_lo: u64,
        fnum_hi: u64,
        fden_lo: u64,
        fden_hi: u64,
        tnum: u64,
        tden: u64,
    ) -> u8;
}

#[no_mangle]
pub extern "C" fn rust_u512_get_w0(obj: *mut crate::lean_ffi::lean_object) -> u64 {
    crate::ffi_boundary::catch_ffi_panic(0, || {
        crate::lean_ffi::get_u512_ptr(obj)
            .map(|data| data[0])
            .unwrap_or(0)
    })
}

#[no_mangle]
pub extern "C" fn rust_u512_get_w1(obj: *mut crate::lean_ffi::lean_object) -> u64 {
    crate::ffi_boundary::catch_ffi_panic(0, || {
        crate::lean_ffi::get_u512_ptr(obj)
            .map(|data| data[1])
            .unwrap_or(0)
    })
}

#[no_mangle]
pub extern "C" fn rust_u512_get_w2(obj: *mut crate::lean_ffi::lean_object) -> u64 {
    crate::ffi_boundary::catch_ffi_panic(0, || {
        crate::lean_ffi::get_u512_ptr(obj)
            .map(|data| data[2])
            .unwrap_or(0)
    })
}

#[no_mangle]
pub extern "C" fn rust_u512_get_w3(obj: *mut crate::lean_ffi::lean_object) -> u64 {
    crate::ffi_boundary::catch_ffi_panic(0, || {
        crate::lean_ffi::get_u512_ptr(obj)
            .map(|data| data[3])
            .unwrap_or(0)
    })
}

#[no_mangle]
pub extern "C" fn rust_u512_get_w4(obj: *mut crate::lean_ffi::lean_object) -> u64 {
    crate::ffi_boundary::catch_ffi_panic(0, || {
        crate::lean_ffi::get_u512_ptr(obj)
            .map(|data| data[4])
            .unwrap_or(0)
    })
}

#[no_mangle]
pub extern "C" fn rust_u512_get_w5(obj: *mut crate::lean_ffi::lean_object) -> u64 {
    crate::ffi_boundary::catch_ffi_panic(0, || {
        crate::lean_ffi::get_u512_ptr(obj)
            .map(|data| data[5])
            .unwrap_or(0)
    })
}

#[no_mangle]
pub extern "C" fn rust_u512_get_w6(obj: *mut crate::lean_ffi::lean_object) -> u64 {
    crate::ffi_boundary::catch_ffi_panic(0, || {
        crate::lean_ffi::get_u512_ptr(obj)
            .map(|data| data[6])
            .unwrap_or(0)
    })
}

#[no_mangle]
pub extern "C" fn rust_u512_get_w7(obj: *mut crate::lean_ffi::lean_object) -> u64 {
    crate::ffi_boundary::catch_ffi_panic(0, || {
        crate::lean_ffi::get_u512_ptr(obj)
            .map(|data| data[7])
            .unwrap_or(0)
    })
}

#[no_mangle]
pub extern "C" fn rust_u512_mk(
    w0: u64,
    w1: u64,
    w2: u64,
    w3: u64,
    w4: u64,
    w5: u64,
    w6: u64,
    w7: u64,
) -> *mut crate::lean_ffi::lean_object {
    crate::lean_ffi::alloc_u512([w0, w1, w2, w3, w4, w5, w6, w7])
}
