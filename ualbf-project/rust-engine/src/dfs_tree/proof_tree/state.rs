use super::math::{cert_is_prime, cert_next_odd, cert_sigma_prime_pow};
use super::ProofTreeError;
use crate::types::{Uint, UintExt};

#[derive(Clone, Debug)]
pub struct CertBranchState {
    pub(super) exact_vals: Vec<(u64, u32)>,
    pub(in crate::dfs_tree) prefix_prod: Uint,
    pub(super) sigma_prefix: Uint,
    pub(super) excluded: Vec<u64>,
    pub(in crate::dfs_tree) higher_divs: Vec<(u64, u32)>,
    pub(in crate::dfs_tree) min_prime: u64,
}

impl CertBranchState {
    pub fn root() -> Self {
        Self {
            exact_vals: Vec::new(),
            prefix_prod: Uint::one(),
            sigma_prefix: Uint::one(),
            excluded: Vec::new(),
            higher_divs: Vec::new(),
            min_prime: 3,
        }
    }

    pub fn from_cert_branch_ctx(
        ctx: &crate::proof_tree_io::CertBranchCtx,
    ) -> Result<Self, ProofTreeError> {
        let prefix_prod = ctx
            .prefix_prod
            .parse::<Uint>()
            .map_err(|_| ProofTreeError::IoError {
                message: format!("invalid prefix_prod '{}' in CertBranchCtx", ctx.prefix_prod),
            })?;
        let sigma_prefix =
            ctx.sigma_prefix
                .parse::<Uint>()
                .map_err(|_| ProofTreeError::IoError {
                    message: format!(
                        "invalid sigma_prefix '{}' in CertBranchCtx",
                        ctx.sigma_prefix
                    ),
                })?;
        Ok(Self {
            exact_vals: ctx.exact_vals.clone(),
            prefix_prod,
            sigma_prefix,
            excluded: ctx.excluded.clone(),
            higher_divs: ctx.higher_divs.clone(),
            min_prime: ctx.min_prime,
        })
    }

    pub fn to_cert_branch_ctx(&self) -> crate::proof_tree_io::CertBranchCtx {
        crate::proof_tree_io::CertBranchCtx {
            exact_vals: self.exact_vals.clone(),
            prefix_prod: self.prefix_prod.to_string(),
            sigma_prefix: self.sigma_prefix.to_string(),
            excluded: self.excluded.clone(),
            higher_divs: self.higher_divs.clone(),
            min_prime: self.min_prime,
            fixed_suffix: None,
        }
    }

    pub(in crate::dfs_tree) fn forced_div(&self) -> Option<Uint> {
        let mut acc = self.prefix_prod;
        for &(p, k) in &self.higher_divs {
            let pk = Uint::from_u64(p).checked_pow(k)?;
            acc = acc.checked_mul(pk)?;
        }
        Some(acc)
    }

    pub(super) fn has_exact_prime(&self, p: u64) -> bool {
        self.exact_vals.iter().any(|&(q, _)| q == p)
    }

    fn has_any_higher_prime(&self, p: u64) -> bool {
        self.higher_divs.iter().any(|&(q, _)| q == p)
    }

    pub(super) fn has_excluded(&self, p: u64) -> bool {
        self.excluded.contains(&p)
    }

    pub(super) fn prime_divides(&self, p: u64) -> bool {
        self.has_exact_prime(p) || self.has_any_higher_prime(p)
    }

    fn all_odd_primes_decided_below(&self, p: u64) -> bool {
        let mut q = cert_next_odd(self.min_prime);
        while q < p {
            if cert_is_prime(q)
                && !self.has_exact_prime(q)
                && !self.has_any_higher_prime(q)
                && !self.has_excluded(q)
            {
                return false;
            }
            match q.checked_add(2) {
                Some(nq) => q = nq,
                None => break,
            }
        }
        true
    }

    fn advance_min_prime(&self, p: u64) -> u64 {
        if p >= self.min_prime && self.all_odd_primes_decided_below(p) {
            p.saturating_add(2)
        } else {
            self.min_prime
        }
    }

    pub(in crate::dfs_tree) fn with_excluded(&self, p: u64) -> Self {
        let mut next = self.clone();
        next.min_prime = self.advance_min_prime(p);
        // Prepend to match Lean 4 `p :: ctx.excluded`.
        next.excluded.insert(0, p);
        next
    }

    pub(in crate::dfs_tree) fn with_exact(&self, p: u64, e: u32) -> Result<Self, ProofTreeError> {
        let two_e = e.checked_mul(2).ok_or(ProofTreeError::ArithmeticOverflow {
            context: "with_exact exponent 2*e",
        })?;
        let p_pow =
            Uint::from_u64(p)
                .checked_pow(two_e)
                .ok_or(ProofTreeError::ArithmeticOverflow {
                    context: "with_exact p^(2e)",
                })?;
        let prefix_prod =
            self.prefix_prod
                .checked_mul(p_pow)
                .ok_or(ProofTreeError::ArithmeticOverflow {
                    context: "with_exact prefix_prod * p^(2e)",
                })?;
        let sigma_pe =
            cert_sigma_prime_pow(p, two_e).ok_or(ProofTreeError::ArithmeticOverflow {
                context: "with_exact sigma(p^(2e))",
            })?;
        let sigma_prefix =
            self.sigma_prefix
                .checked_mul(sigma_pe)
                .ok_or(ProofTreeError::ArithmeticOverflow {
                    context: "with_exact sigma_prefix * sigma(p^(2e))",
                })?;

        let mut next = self.clone();
        next.min_prime = self.advance_min_prime(p);
        // Prepend to match Lean 4 `(p, e) :: ctx.exactVals`.
        next.exact_vals.insert(0, (p, e));
        next.prefix_prod = prefix_prod;
        next.sigma_prefix = sigma_prefix;
        next.higher_divs.retain(|&(q, _)| q != p);
        Ok(next)
    }

    pub(in crate::dfs_tree) fn with_higher(&self, p: u64, e: u32) -> Result<Self, ProofTreeError> {
        let next_exp = e.checked_mul(2).and_then(|v| v.checked_add(2)).ok_or(
            ProofTreeError::ArithmeticOverflow {
                context: "with_higher exponent 2*e + 2",
            },
        )?;
        let mut next = self.clone();
        next.min_prime = self.advance_min_prime(p);
        next.higher_divs.retain(|&(q, _)| q != p);
        // Prepend to match Lean 4 `setHigherDiv`.
        next.higher_divs.insert(0, (p, next_exp));
        Ok(next)
    }

    pub(super) fn with_min_prime_choice(&self, p: u64) -> Self {
        let mut next = self.clone();
        next.higher_divs.retain(|&(q, _)| q != p);
        // Prepend to match Lean 4 `setHigherDiv`.
        next.higher_divs.insert(0, (p, 2));
        next.min_prime = self.min_prime.max(p.saturating_add(2));
        next
    }

    pub(in crate::dfs_tree) fn with_min_prime(&self, new_min: u64) -> Self {
        let mut next = self.clone();
        next.min_prime = self.min_prime.max(new_min);
        next
    }
}
