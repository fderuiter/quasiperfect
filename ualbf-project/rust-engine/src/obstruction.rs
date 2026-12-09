use crate::lean_ffi::{check_mod_3, check_mod_5, check_mod_9, check_touchard};
use crate::types::Uint;
use serde::{Deserialize, Serialize};

/// Disjoint modulo-3 search partition for quasiperfect number candidates `N`.
///
/// - `DivisibleBy3`: `3 | N` (`N % 3 = 0`), where `σ(N) = 2N + 1 ≡ 1 (mod 3)`, so no
///   prime-power component may satisfy `3 | σ(p^(2e))` (`rust_sieve_soundness_mod_3`).
/// - `CoprimeTo3`: `3 ∤ N` (`N % 3 ≠ 0`), where `p = 3` is excluded and `N = m^2 ≡ 1 (mod 3)`
///   implies `σ(N) = 2N + 1 ≡ 0 (mod 3)`, so at least one component must satisfy `3 | σ(p^(2e))`
///   (`coprime_3_reachability_soundness`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Mod3Partition {
    #[serde(rename = "divisible_by_3")]
    DivisibleBy3,
    #[serde(rename = "coprime_to_3")]
    CoprimeTo3,
}

impl Mod3Partition {
    pub const ALL: [Mod3Partition; 2] = [Self::DivisibleBy3, Self::CoprimeTo3];

    pub fn as_str(&self) -> &'static str {
        match self {
            Self::DivisibleBy3 => "divisible_by_3",
            Self::CoprimeTo3 => "coprime_to_3",
        }
    }
}

impl std::fmt::Display for Mod3Partition {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StaticRejectionReason {
    Mod3,
    Mod5,
    Mod8,
    #[cfg_attr(not(test), allow(dead_code))]
    Mod9,
    Touchard,
}

impl StaticRejectionReason {
    pub fn rule_name(&self) -> &'static str {
        match self {
            Self::Mod3 => "mod3",
            Self::Mod5 => "mod5",
            Self::Mod8 => "mod8",
            Self::Mod9 => "mod9",
            Self::Touchard => "touchard",
        }
    }

    pub fn lean_theorem_tag(&self) -> &'static str {
        match self {
            Self::Mod3 => "lean: UALBF.Engine.Mod3Bridge.ualbf_check_mod_3_soundness_ffi",
            Self::Mod5 => "lean: UALBF.Engine.Mod5Bridge.ualbf_check_mod_5_soundness_ffi",
            Self::Mod8 => "lean: UALBF.Engine.SieveSoundness.rust_sieve_soundness",
            Self::Mod9 => "lean: UALBF.Engine.SieveSoundness.rust_sieve_soundness_mod_9",
            Self::Touchard => "lean: UALBF.Engine.TouchardBridge.touchard_bridge",
        }
    }
}

pub fn get_component_static_rejection(
    p: u64,
    two_e: u32,
    partition: Mod3Partition,
) -> Option<StaticRejectionReason> {
    if partition == Mod3Partition::DivisibleBy3 && check_mod_3_native(p, two_e) {
        Some(StaticRejectionReason::Mod3)
    } else if check_mod_5_native(p, two_e) {
        Some(StaticRejectionReason::Mod5)
    } else if check_mod_8_native(p, two_e) {
        Some(StaticRejectionReason::Mod8)
    } else if check_touchard_native(p, two_e) {
        Some(StaticRejectionReason::Touchard)
    } else {
        None
    }
}

/// Native inline Rust function for Modulo 3 obstruction check.
/// Evaluates the geometric sum polynomial $\sigma(p^{2e}) = \sum_{k=0}^{2e} p^k \pmod 3$.
/// Returns `true` (obstructed) if the sum evaluates to `0`.
#[inline(always)]
pub fn check_mod_3_native(p: u64, two_e: u32) -> bool {
    let p_mod = p % 3;
    let mut term = 1u64;
    let mut sum = 0u64;
    for _ in 0..=two_e {
        sum = (sum + term) % 3;
        term = (term * p_mod) % 3;
    }
    sum == 0
}

/// Native inline Rust function for Modulo 5 Abbott-Aull obstruction check.
/// Checks whether $p \equiv 1 \pmod 5$ and $e \equiv 2 \pmod 5$ (where $2e$ is the power exponent).
/// Returns `true` (obstructed) if condition holds.
#[inline(always)]
pub fn check_mod_5_native(p: u64, two_e: u32) -> bool {
    let e = two_e / 2;
    (p % 5 == 1) && (e % 5 == 2)
}

/// Native inline Rust function for Modulo 8 component obstruction check.
/// Evaluates the geometric sum polynomial $\sigma(p^{2e}) = \sum_{k=0}^{2e} p^k \pmod 8$.
/// Returns `true` (obstructed) if the sum is NOT congruent to 1 or 3 modulo 8.
#[inline(always)]
pub fn check_mod_8_native(p: u64, two_e: u32) -> bool {
    let p_mod = p & 7;
    let mut sum = 0u64;
    let mut term = 1u64;
    for _ in 0..=two_e {
        sum = (sum + term) & 7;
        term = (term * p_mod) & 7;
    }
    !(sum == 1 || sum == 3)
}

/// Native inline Rust function for prime factor Modulo 8 obstruction check.
/// Returns `true` (obstructed / forbidden) if $q \not\equiv 1, 3 \pmod 8$.
#[inline(always)]
pub fn check_mod_8_factor_native(q: u64) -> bool {
    let rem = q & 7;
    !(rem == 1 || rem == 3)
}

/// Native inline Rust function for Modulo 9 obstruction check.
/// Evaluates the geometric sum polynomial $\sigma(p^{2e}) = \sum_{k=0}^{2e} p^k \pmod 9$.
/// Returns `true` (obstructed) if the sum modulo 9 is a multiple of 3 (`sum % 3 == 0`).
#[inline(always)]
pub fn check_mod_9_native(p: u64, two_e: u32) -> bool {
    let p_mod = p % 9;
    let mut term = 1u64;
    let mut sum = 0u64;
    for _ in 0..=two_e {
        sum = (sum + term) % 9;
        term = (term * p_mod) % 9;
    }
    sum.is_multiple_of(3)
}

/// Native inline Rust function for Touchard obstruction check.
/// Returns `true` (obstructed) if $2e$ is odd and $p$ is odd.
#[inline(always)]
pub fn check_touchard_native(p: u64, two_e: u32) -> bool {
    (two_e % 2 == 1) && (p % 2 == 1)
}

/// Combined inline check for whether component $(p, 2e)$ is statically rejected by any obstruction.
#[inline(always)]
pub fn is_component_statically_rejected(p: u64, two_e: u32, partition: Mod3Partition) -> bool {
    get_component_static_rejection(p, two_e, partition).is_some()
}

pub trait Obstruction: Sync + Send {
    /// Check if a prime factor `q` of `sigma(p^{2e})` is forbidden.
    fn check_prime_factor(&self, _q: &Uint) -> bool {
        false
    }

    /// Statically check if a component `p^{2e}` is forbidden based on its base and exponent.
    fn check_component(&self, _p: u64, _two_e: u32) -> bool {
        false
    }
}

pub struct Mod8Obstruction;
impl Obstruction for Mod8Obstruction {
    fn check_prime_factor(&self, q: &Uint) -> bool {
        let low_word = u64::from_le_bytes(q.to_le_bytes()[..8].try_into().unwrap());
        check_mod_8_factor_native(low_word)
    }

    fn check_component(&self, p: u64, two_e: u32) -> bool {
        check_mod_8_native(p, two_e)
    }
}

pub struct Mod3Obstruction;
impl Obstruction for Mod3Obstruction {
    /// Evaluates the geometric sum polynomial $\sigma(p^{2e}) = \sum_{k=0}^{2e} p^k \pmod 3$.
    ///
    /// Since for a QPN $\sigma(N) \equiv 1 \pmod 3$, $\sigma(N)$ cannot be a multiple of 3.
    /// Because $\sigma(N) = \prod \sigma(p^{2e})$, no single component can have $\sigma(p^{2e}) \equiv 0 \pmod 3$.
    /// Returns `true` (obstruction) if the sum evaluates to `0`.
    ///
    /// # Examples
    ///
    /// ```
    /// use ualbf_engine::obstruction::{Obstruction, Mod3Obstruction};
    /// let ob = Mod3Obstruction;
    /// assert_eq!(ob.check_component(7, 4), false);
    /// assert_eq!(ob.check_component(7, 2), true);
    /// ```
    fn check_component(&self, p: u64, two_e: u32) -> bool {
        check_mod_3(p, two_e)
    }
}

pub struct Mod5Obstruction;
impl Obstruction for Mod5Obstruction {
    fn check_component(&self, p: u64, two_e: u32) -> bool {
        check_mod_5(p, two_e)
    }
}

pub struct Mod9Obstruction;
impl Obstruction for Mod9Obstruction {
    /// Evaluates the geometric sum polynomial $\sigma(p^{2e}) = \sum_{k=0}^{2e} p^k \pmod 9$.
    ///
    /// Since $\sigma(N) \equiv 1 \pmod 9$, $\sigma(N)$ cannot evaluate to a multiple of 3 (i.e. it cannot be 0, 3, or 6 modulo 9).
    /// If any single component has $\sigma(p^{2e}) \equiv 0, 3, \text{ or } 6 \pmod 9$, it forces the total product $\sigma(N)$ to be a multiple of 3,
    /// violating the strict $\sigma(N) \equiv 1 \pmod 9$ requirement.
    /// Returns `true` (obstruction) if the sum modulo 9 is a multiple of 3 (i.e. `sum % 3 == 0`).
    ///
    /// # Examples
    ///
    /// ```
    /// use ualbf_engine::obstruction::{Obstruction, Mod9Obstruction};
    /// let ob = Mod9Obstruction;
    /// assert_eq!(ob.check_component(13, 8), true);
    /// assert_eq!(ob.check_component(13, 2), true);
    /// ```
    fn check_component(&self, p: u64, two_e: u32) -> bool {
        check_mod_9(p, two_e)
    }
}

pub struct TouchardObstruction;
impl Obstruction for TouchardObstruction {
    /// Evaluates Touchard obstruction constraints.
    fn check_component(&self, p: u64, two_e: u32) -> bool {
        check_touchard(p, two_e)
    }
}

/// Deep Divisibility Chains
/// Recursively verifies that prime factors generated by $\sigma$ propagate their constraints.
/// For Odd Perfect Numbers (OPN), factors must be *present* in the candidate set.
/// For Quasiperfect Numbers (QPN), factors must be *disjoint* from the candidate set.
pub fn verify_deep_divisibility_chain(
    candidate_factors: &[u64],
    sigma_factors: &[u64],
    must_be_present: bool,
) -> bool {
    if must_be_present {
        // Transitive factor inclusion for OPN
        for &sf in sigma_factors {
            if !candidate_factors.contains(&sf) {
                return false;
            }
        }
        true
    } else {
        // Transitive factor exclusion for QPN
        for &sf in sigma_factors {
            if candidate_factors.contains(&sf) {
                return false;
            }
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::UintExt;

    #[test]
    fn test_mod5_abbott_aull_obstruction() {
        let filter = Mod5Obstruction;
        // p = 11 (1 mod 5), 2e = 4 => e = 2.
        // sigma(11^4) = 16105, which is divisible by 5.
        assert!(filter.check_component(11, 4));
        // p = 11, 2e = 2 => e = 1.
        // sigma(11^2) = 133, not divisible by 5.
        assert!(!filter.check_component(11, 2));
    }

    #[test]
    fn test_mod8_obstruction() {
        let filter = Mod8Obstruction;
        assert!(filter.check_prime_factor(&Uint::from_u64(5)));
        assert!(filter.check_prime_factor(&Uint::from_u64(7)));
        assert!(!filter.check_prime_factor(&Uint::from_u64(3)));
        assert!(!filter.check_prime_factor(&Uint::from_u64(17))); // 17 % 8 = 1, valid, so not forbidden
    }

    #[test]
    fn test_mod3_and_mod9_obstructions() {
        let mod3 = Mod3Obstruction;
        let mod9 = Mod9Obstruction;

        assert!(!mod3.check_component(7, 4));
        assert!(mod3.check_component(7, 2));

        assert!(mod9.check_component(13, 8));
        assert!(mod9.check_component(13, 2));
    }

    #[test]
    fn test_touchard_obstruction() {
        let touchard = TouchardObstruction;
        // In order to call FFI without panic, we initialize lean runtime.
        crate::lean_ffi::initialize_lean_runtime();
        crate::lean_ffi::initialize_lean_worker_thread();

        assert!(!touchard.check_component(3, 2));
        assert!(!touchard.check_component(5, 2));
        assert!(touchard.check_component(3, 1));
        assert!(!touchard.check_component(7, 2));
    }

    #[test]
    fn test_partitioned_static_rejection_mod3_and_mod9() {
        crate::lean_ffi::initialize_lean_runtime();
        crate::lean_ffi::initialize_lean_worker_thread();

        // p = 7, 2e = 2: sigma(7^2) = 57 = 3 * 19; 57 % 3 == 0, 57 % 8 == 1, 57 % 5 == 2.
        // DivisibleBy3 must reject via Mod3; CoprimeTo3 must retain it!
        assert_eq!(
            get_component_static_rejection(7, 2, Mod3Partition::DivisibleBy3),
            Some(StaticRejectionReason::Mod3)
        );
        assert_eq!(
            get_component_static_rejection(7, 2, Mod3Partition::CoprimeTo3),
            None
        );

        // p = 13, 2e = 2: sigma(13^2) = 183 = 3 * 61; 183 % 8 == 7 (rejected by Mod8 in CoprimeTo3,
        // rejected by Mod3 in DivisibleBy3 — never Mod9).
        assert_eq!(
            get_component_static_rejection(13, 2, Mod3Partition::DivisibleBy3),
            Some(StaticRejectionReason::Mod3)
        );
        assert_eq!(
            get_component_static_rejection(13, 2, Mod3Partition::CoprimeTo3),
            Some(StaticRejectionReason::Mod8)
        );

        // p = 11, 2e = 4: sigma(11^4) = 16105 = 5 * 3221; rejected by Mod5 in both partitions.
        assert_eq!(
            get_component_static_rejection(11, 4, Mod3Partition::DivisibleBy3),
            Some(StaticRejectionReason::Mod5)
        );
        assert_eq!(
            get_component_static_rejection(11, 4, Mod3Partition::CoprimeTo3),
            Some(StaticRejectionReason::Mod5)
        );
    }

    #[test]
    fn test_static_rejection_lean_theorem_tags_are_proven_names() {
        assert_eq!(
            StaticRejectionReason::Mod3.lean_theorem_tag(),
            "lean: UALBF.Engine.Mod3Bridge.ualbf_check_mod_3_soundness_ffi"
        );
        assert_eq!(
            StaticRejectionReason::Mod5.lean_theorem_tag(),
            "lean: UALBF.Engine.Mod5Bridge.ualbf_check_mod_5_soundness_ffi"
        );
        assert_eq!(
            StaticRejectionReason::Mod8.lean_theorem_tag(),
            "lean: UALBF.Engine.SieveSoundness.rust_sieve_soundness"
        );
        assert_eq!(
            StaticRejectionReason::Mod9.lean_theorem_tag(),
            "lean: UALBF.Engine.SieveSoundness.rust_sieve_soundness_mod_9"
        );
        assert_eq!(
            StaticRejectionReason::Touchard.lean_theorem_tag(),
            "lean: UALBF.Engine.TouchardBridge.touchard_bridge"
        );
    }

    #[test]
    fn test_static_rejection_and_mod8_factor_parity_with_lean_ffi() {
        crate::lean_ffi::initialize_lean_runtime();
        crate::lean_ffi::initialize_lean_worker_thread();

        let boundary_primes: &[u64] = &[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 97, 101];
        let boundary_exponents: &[u32] = &[1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 20];

        for &p in boundary_primes {
            for &two_e in boundary_exponents {
                for partition in Mod3Partition::ALL {
                    let expected_ffi = if partition == Mod3Partition::DivisibleBy3
                        && crate::lean_ffi::check_mod_3(p, two_e)
                    {
                        Some(StaticRejectionReason::Mod3)
                    } else if crate::lean_ffi::check_mod_5(p, two_e) {
                        Some(StaticRejectionReason::Mod5)
                    } else if check_mod_8_native(p, two_e) {
                        Some(StaticRejectionReason::Mod8)
                    } else if crate::lean_ffi::check_touchard(p, two_e) {
                        Some(StaticRejectionReason::Touchard)
                    } else {
                        None
                    };
                    assert_eq!(
                        get_component_static_rejection(p, two_e, partition),
                        expected_ffi,
                        "Parity mismatch for get_component_static_rejection(p={}, two_e={}, partition={:?})",
                        p,
                        two_e,
                        partition
                    );
                }
            }
        }

        let mod8 = Mod8Obstruction;
        for q in 1..=256u64 {
            let native_forbidden = mod8.check_prime_factor(&Uint::from_u64(q));
            let ffi_forbidden = !crate::lean_ffi::check_mod_8(q);
            assert_eq!(
                native_forbidden, ffi_forbidden,
                "Mod8Obstruction::check_prime_factor parity mismatch at q={}",
                q
            );
        }
    }
}
