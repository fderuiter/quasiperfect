//! Faithful Rust mirror of `UALBF/QPN/HagisCohenCore.lean`.

use super::model::{AbundancyState, ExpWitness, MultilinearLift, OmegaCert, OmegaEntry, P6Witness};
use super::CATTANEO_PRIME_CHECK_BOUND;
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};

pub fn check_div6(n: u64, d: u64) -> bool {
    if n < d.saturating_mul(d) {
        return false;
    }
    if n.is_multiple_of(d) {
        return d < n;
    }
    let d2 = d + 2;
    if n.is_multiple_of(d2) {
        return d2 < n;
    }
    false
}

pub fn has_div_tree(n: u64, k: u32, d: u64) -> bool {
    if k == 0 {
        return check_div6(n, d);
    }
    if n < d.saturating_mul(d) {
        return false;
    }
    if has_div_tree(n, k - 1, d) {
        return true;
    }
    has_div_tree(n, k - 1, d + 6 * (1u64 << (k - 1)))
}

pub fn is_composite(n: u64) -> bool {
    if n <= 1 {
        return true;
    }
    if n == 2 {
        return false;
    }
    if n.is_multiple_of(2) {
        return true;
    }
    if n == 3 {
        return false;
    }
    if n.is_multiple_of(3) {
        return true;
    }
    has_div_tree(n, 7, 5)
}

pub fn is_small_comp(n: u64) -> bool {
    if n <= 13 {
        return false;
    }
    n.is_multiple_of(2)
        || n.is_multiple_of(3)
        || n.is_multiple_of(5)
        || n.is_multiple_of(7)
        || n.is_multiple_of(11)
        || n.is_multiple_of(13)
}

pub fn is_small_comp_wheel(n: u64) -> bool {
    if n <= 13 {
        return false;
    }
    n.is_multiple_of(7) || n.is_multiple_of(11) || n.is_multiple_of(13)
}

fn no_div_range(n: u64, k: u32, d: u64) -> bool {
    if k == 0 {
        if n < d.saturating_mul(d) {
            return true;
        }
        return !n.is_multiple_of(d);
    }
    if n < d.saturating_mul(d) {
        return true;
    }
    no_div_range(n, k - 1, d) && no_div_range(n, k - 1, d + (1u64 << (k - 1)))
}

pub fn is_prime_check(q: u64) -> bool {
    if q <= 1 {
        return false;
    }
    if q == 2 {
        return true;
    }
    if q >= CATTANEO_PRIME_CHECK_BOUND {
        return false;
    }
    no_div_range(q, 10, 2)
}

pub fn sigma_pp(p: u64, e: u32) -> BigUint {
    let pb = BigUint::from(p);
    let num = pb.pow(e + 1) - BigUint::one();
    let den = BigUint::from(p - 1);
    num / den
}

/// Fast modular computation of `sigma(p^e) mod m` without allocating `BigUint`.
pub fn sigma_pp_mod(p: u64, e: u32, m: u64) -> u64 {
    if m <= 1 {
        return 0;
    }
    let m128 = u128::from(m);
    let p128 = u128::from(p) % m128;
    let mut sum: u128 = 1 % m128;
    let mut term: u128 = 1 % m128;
    for _ in 0..e {
        term = (term * p128) % m128;
        sum += term;
        if sum >= m128 {
            sum -= m128;
        }
    }
    sum as u64
}

pub fn has_prime(p: u64, es: &[OmegaEntry]) -> bool {
    es.iter().any(|x| x.p == p)
}

pub fn update_entry(es: &[OmegaEntry], idx: usize, e_new: u32, fixed_new: bool) -> Vec<OmegaEntry> {
    let mut out = es.to_vec();
    if let Some(slot) = out.get_mut(idx) {
        slot.e = e_new;
        slot.fixed = fixed_new;
    }
    out
}

pub(crate) fn prepend_entry(es: &[OmegaEntry], p: u64, e: u32) -> Vec<OmegaEntry> {
    let mut child_es = Vec::with_capacity(es.len() + 1);
    child_es.push(OmegaEntry { p, e, fixed: false });
    child_es.extend_from_slice(es);
    child_es
}

pub(crate) fn prime_window_products(qs: &[u64]) -> (BigUint, BigUint) {
    let prod_q = qs
        .iter()
        .fold(BigUint::one(), |acc, &q| acc * BigUint::from(q));
    let prod_qm1 = qs
        .iter()
        .fold(BigUint::one(), |acc, &q| acc * BigUint::from(q - 1));
    (prod_q, prod_qm1)
}

pub fn is_abundant_nat(l_num: &BigUint, l_den: &BigUint, p_min: &BigUint) -> bool {
    let two_den = l_den << 1usize;
    if &two_den < l_num {
        let diff = l_num - two_den;
        l_den < &(diff * p_min)
    } else {
        false
    }
}

pub fn check_exp_wit(es: &[OmegaEntry], p: u64, k: u32, w: &ExpWitness) -> bool {
    match w {
        ExpWitness::Mod8 => {
            let m8 = p % 8;
            (m8 == 3 && !k.is_multiple_of(4))
                || (m8 == 5 && !k.is_multiple_of(8) && k % 8 != 6)
                || (m8 == 1 && !k.is_multiple_of(8) && k % 8 != 2)
        }
        ExpWitness::Mod3 => {
            has_prime(3, es)
                && ((p % 3 == 1 && (k + 1).is_multiple_of(3)) || sigma_pp_mod(p, k, 3) == 0)
        }
        ExpWitness::Cattaneo { q } => {
            is_prime_check(*q)
                && *q != 2
                && (*q % 8 == 5 || *q % 8 == 7)
                && sigma_pp_mod(p, k, *q) == 0
        }
        ExpWitness::Coprime { q } => has_prime(*q, es) && sigma_pp_mod(p, k, *q) == 0,
    }
}

fn check_even_range(
    es: &[OmegaEntry],
    p: u64,
    wits: &[(u32, ExpWitness)],
    steps: u32,
    start: u32,
) -> bool {
    let mut k = start;
    for _ in 0..steps {
        let Some((_, w)) = wits.iter().find(|(k_w, _)| *k_w == k) else {
            return false;
        };
        if !check_exp_wit(es, p, k, w) {
            return false;
        }
        k += 2;
    }
    true
}

fn check_comp_outside(allowed: &[u64], steps: u64, start: u64) -> bool {
    for offset in 0..steps {
        let x = start + offset;
        if !allowed.contains(&x) && !is_composite(x) {
            return false;
        }
    }
    true
}

pub fn all_fixed(es: &[OmegaEntry]) -> bool {
    es.iter().all(|x| x.fixed)
}

pub fn sigma_mod_list(x: u64, es: &[OmegaEntry]) -> u64 {
    let mut acc = 1u64 % x;
    let x128 = u128::from(x);
    for e in es {
        let s = u128::from(sigma_pp_mod(e.p, e.e, x));
        acc = ((u128::from(acc) * s) % x128) as u64;
    }
    acc
}

pub(crate) fn is_abundant_with_x2(
    l_num: &BigUint,
    l_den: &BigUint,
    p_min: &BigUint,
    x: u64,
) -> bool {
    let xb = BigUint::from(x);
    let x2 = &xb * &xb;
    let s2 = &x2 + &xb + BigUint::one();
    is_abundant_nat(&(l_num * &s2), &(l_den * &x2), p_min)
}

fn sigma4_pair(x: u64) -> (BigUint, BigUint) {
    let xb = BigUint::from(x);
    let x2 = &xb * &xb;
    let x4 = &x2 * &x2;
    let s4 = &x4 + &x2 * &xb + &x2 + &xb + BigUint::one();
    (s4, x4)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn check_p6_wit(
    es: &[OmegaEntry],
    l_num: &BigUint,
    l_den: &BigUint,
    u_num: &BigUint,
    u_den: &BigUint,
    p_min: &BigUint,
    x: u64,
    w: &P6Witness,
) -> bool {
    match w {
        P6Witness::Comp { d } => *d > 1 && *d < x && x.is_multiple_of(*d),
        P6Witness::MinExp => {
            let m8 = x % 8;
            let m3 = x % 3;
            let c = m8 == 3 || m8 == 5 || (has_prime(3, es) && m3 == 1);
            let (s4, x4) = sigma4_pair(x);
            c && is_abundant_nat(&(l_num * &s4), &(l_den * &x4), p_min)
        }
        P6Witness::Split2 => {
            let xb = BigUint::from(x);
            let x2 = &xb * &xb;
            let s2 = &x2 + &xb + BigUint::one();
            let (s4, x4) = sigma4_pair(x);
            u_num * &s2 <= (u_den << 1usize) * &x2
                && is_abundant_nat(&(l_num * &s4), &(l_den * &x4), p_min)
        }
        P6Witness::ModM => all_fixed(es) && x > 1 && sigma_mod_list(x, es) != 1,
        P6Witness::Disc { s } => {
            let Ok(sb) = s.parse::<BigUint>() else {
                return false;
            };
            let m = l_den;
            let sv = l_num;
            let two_m = m << 1usize;
            if !all_fixed(es) || sv >= &two_m || sv < &BigUint::one() {
                return false;
            }
            let d = sv * sv + BigUint::from(4u32) * (&two_m - sv) * (sv - BigUint::one());
            let s1 = &sb + BigUint::one();
            let (s4, x4) = sigma4_pair(x);
            &sb * &sb < d && d < &s1 * &s1 && is_abundant_nat(&(l_num * &s4), &(l_den * &x4), p_min)
        }
    }
}

fn check_hi_loop(
    l5n: &BigUint,
    l5d: &BigUint,
    p_min: &BigUint,
    x: u64,
    mut hi: u64,
    steps: u32,
) -> bool {
    for _ in 0..steps {
        if hi <= x {
            return true;
        }
        if is_abundant_with_x2(l5n, l5d, p_min, hi) {
            return true;
        }
        if is_small_comp(hi) {
            hi -= 1;
        } else {
            return false;
        }
    }
    false
}

fn check_range_lu(
    l5n: &BigUint,
    l5d: &BigUint,
    u5n: &BigUint,
    u5d: &BigUint,
    p_min: &BigUint,
    x: u64,
) -> bool {
    if is_abundant_nat(l5n, l5d, p_min) {
        return true;
    }
    let u5d2 = u5d << 1usize;
    if &u5d2 <= u5n {
        return false;
    }
    let hi_big = (&u5d2 - BigUint::one()) / (&u5d2 - u5n);
    let Some(hi) = hi_big.to_u64() else {
        return false;
    };
    check_hi_loop(l5n, l5d, p_min, x, hi, 12)
}

pub fn check_p5_fast(
    div3: bool,
    ln: &BigUint,
    ld: &BigUint,
    un: &BigUint,
    ud: &BigUint,
    p_min: &BigUint,
    x: u64,
) -> bool {
    if is_small_comp_wheel(x) {
        return true;
    }
    let xb = BigUint::from(x);
    let xm1 = BigUint::from(x - 1);
    let x2 = &xb * &xb;
    let m8 = x % 8;
    let m3 = x % 3;
    if (m8 == 1 || m8 == 7) && (!div3 || m3 == 2) {
        let s2 = &x2 + &xb + BigUint::one();
        if check_range_lu(
            &(ln * &s2),
            &(ld * &x2),
            &(un * &xb),
            &(ud * &xm1),
            p_min,
            x,
        ) {
            return true;
        }
        if is_composite(x) {
            return true;
        }
        if check_range_lu(&(ln * &s2), &(ld * &x2), &(un * &s2), &(ud * &x2), p_min, x) {
            let x4 = &x2 * &x2;
            let s4 = &x4 + &x2 * &xb + &x2 + &xb + BigUint::one();
            check_range_lu(
                &(ln * &s4),
                &(ld * &x4),
                &(un * &xb),
                &(ud * &xm1),
                p_min,
                x,
            )
        } else {
            false
        }
    } else {
        let x4 = &x2 * &x2;
        let s4 = &x4 + &x2 * &xb + &x2 + &xb + BigUint::one();
        if check_range_lu(
            &(ln * &s4),
            &(ld * &x4),
            &(un * &xb),
            &(ud * &xm1),
            p_min,
            x,
        ) {
            return true;
        }
        is_composite(x)
    }
}

pub(crate) fn p5_pmin_cap(l_den: &BigUint) -> BigUint {
    let t1 = BigUint::from(1_000_000_000_000_000_000u64);
    let t2 = BigUint::from(1_000_000_000_000u64);
    let t3 = BigUint::from(2_000_000u64);
    if l_den > &t1 {
        t1
    } else if l_den > &t2 {
        t2
    } else if l_den > &t3 {
        t3
    } else {
        BigUint::one()
    }
}

fn apply_multilinear_lifts_with_state(
    lifts: &[MultilinearLift],
    es: &[OmegaEntry],
    state: &AbundancyState,
) -> Option<(Vec<OmegaEntry>, AbundancyState)> {
    let mut cur = es.to_vec();
    let mut cur_state = state.clone();
    for (idx, e_next, wits) in lifts {
        let x = cur.get(*idx)?;
        if x.fixed
            || !x.e.is_multiple_of(2)
            || !(*e_next).is_multiple_of(2)
            || x.e >= *e_next
            || !check_even_range(&cur, x.p, wits, (e_next - x.e) / 2, x.e)
        {
            return None;
        }
        let updated = OmegaEntry {
            p: x.p,
            e: *e_next,
            fixed: false,
        };
        cur[*idx] = updated.clone();
        cur_state.update_in_place(*idx, &updated);
    }
    Some((cur, cur_state))
}

/// Faithful Rust mirror of `UALBF.QPN.HagisCohen.verifyCert`.
pub fn verify_cert(
    fuel: usize,
    cert: &OmegaCert,
    es: &[OmegaEntry],
    last_p: u64,
    rem: usize,
) -> bool {
    let state = AbundancyState::from_entries(es);
    verify_cert_with_state(fuel, cert, es, &state, last_p, rem)
}

fn verify_cert_with_state(
    fuel: usize,
    cert: &OmegaCert,
    es: &[OmegaEntry],
    state: &AbundancyState,
    last_p: u64,
    rem: usize,
) -> bool {
    if fuel == 0 {
        return false;
    }
    let next_fuel = fuel - 1;
    match cert {
        OmegaCert::Abundant => is_abundant_nat(&state.l_num, &state.l_den, &state.l_den),
        OmegaCert::Deficient { qs, t } => {
            if qs.len() != rem || last_p >= *t {
                return false;
            }
            if !qs.iter().all(|&q| last_p < q && q < *t) {
                return false;
            }
            if !check_comp_outside(qs, t - last_p - 1, last_p + 1) {
                return false;
            }
            let (prod_q, prod_qm1) = prime_window_products(qs);
            &state.u_num * prod_q <= (&state.u_den << 1usize) * prod_qm1
        }
        OmegaCert::SplitExp {
            idx,
            e_next,
            wits,
            c_eq,
            c_ge,
        } => {
            let Some(x) = es.get(*idx) else {
                return false;
            };
            if x.fixed || !x.e.is_multiple_of(2) || !(*e_next).is_multiple_of(2) || x.e >= *e_next {
                return false;
            }
            let steps = (e_next - x.e) / 2 - 1;
            if !check_even_range(es, x.p, wits, steps, x.e + 2) {
                return false;
            }
            let es_eq = update_entry(es, *idx, x.e, true);
            let es_ge = update_entry(es, *idx, *e_next, false);
            let state_eq = state.with_updated(*idx, &es_eq[*idx]);
            let state_ge = state.with_updated(*idx, &es_ge[*idx]);
            verify_cert_with_state(next_fuel, c_eq, &es_eq, &state_eq, last_p, rem)
                && verify_cert_with_state(next_fuel, c_ge, &es_ge, &state_ge, last_p, rem)
        }
        OmegaCert::BranchNext { ps, t, c_tail } => {
            if rem < 1 || state.u_num > (&state.u_den << 1usize) || last_p >= *t {
                return false;
            }
            let allowed: Vec<u64> = ps.iter().map(|c| c.p).collect();
            if !check_comp_outside(&allowed, t - last_p - 1, last_p + 1) {
                return false;
            }
            for child in ps {
                if !(last_p < child.p
                    && child.p < *t
                    && child.e_init.is_multiple_of(2)
                    && child.e_init >= 2
                    && check_even_range(es, child.p, &child.wits, (child.e_init - 2) / 2, 2))
                {
                    return false;
                }
                let child_es = prepend_entry(es, child.p, child.e_init);
                let child_state = state.with_prepended(&child_es[0]);
                if !verify_cert_with_state(
                    next_fuel,
                    &child.child,
                    &child_es,
                    &child_state,
                    child.p,
                    rem - 1,
                ) {
                    return false;
                }
            }
            verify_cert_with_state(next_fuel, c_tail, es, state, t - 1, rem)
        }
        OmegaCert::LastPrimeRange { lo, hi, wits } => {
            let l_num = &state.l_num;
            let l_den = &state.l_den;
            let u_num = &state.u_num;
            let u_den = &state.u_den;
            if rem > 1
                || *u_num > (u_den << 1usize)
                || last_p >= *lo
                || u_num * BigUint::from(hi + 1) > (u_den << 1usize) * BigUint::from(*hi)
            {
                return false;
            }
            if hi < lo {
                *hi <= last_p || is_abundant_with_x2(l_num, l_den, l_den, *hi)
            } else {
                let lm = lo - 1;
                if lm > last_p && !is_abundant_with_x2(l_num, l_den, l_den, lm) {
                    return false;
                }
                for x in *lo..=*hi {
                    if is_small_comp(x) || is_composite(x) {
                        continue;
                    }
                    let Some((_, w)) = wits.iter().find(|(xw, _)| *xw == x) else {
                        return false;
                    };
                    if !check_p6_wit(es, l_num, l_den, u_num, u_den, l_den, x, w) {
                        return false;
                    }
                }
                true
            }
        }
        OmegaCert::P5Sweep {
            ln,
            ld,
            un,
            ud,
            lo,
            hi,
            depth,
            exceptions,
        } => {
            let (Ok(ln_b), Ok(ld_b), Ok(un_b), Ok(ud_b)) = (
                ln.parse::<BigUint>(),
                ld.parse::<BigUint>(),
                un.parse::<BigUint>(),
                ud.parse::<BigUint>(),
            ) else {
                return false;
            };
            let l_num = &state.l_num;
            let l_den = &state.l_den;
            let u_num = &state.u_num;
            let u_den = &state.u_den;
            let lm = lo - 1;
            let base0 = 30 * (lo / 30);
            let div3 = has_prime(3, es);
            if rem > 2
                || *lo < 7
                || ld_b.is_zero()
                || ud_b.is_zero()
                || &ln_b * l_den > l_num * &ld_b
                || u_num * &ud_b > &un_b * u_den
                || *u_num > (u_den << 1usize)
                || last_p >= *lo
                || lo > hi
            {
                return false;
            }
            let lo_ok = lm <= last_p || is_abundant_with_x2(&ln_b, &ld_b, l_den, lm);
            let hi_ok = &un_b * BigUint::from(hi + 1) * BigUint::from(hi + 1)
                <= (&ud_b << 1usize) * BigUint::from(*hi) * BigUint::from(*hi);
            let span_ok = *hi < base0 + 30 * (1u64 << (*depth));
            if !lo_ok || !hi_ok || !span_ok {
                return false;
            }
            let p_min = p5_pmin_cap(l_den);
            let wheel_offsets = [1u64, 7, 11, 13, 17, 19, 23, 29];
            let blocks = 1u64 << (*depth);
            for b in 0..blocks {
                let base = base0 + 30 * b;
                if base > *hi {
                    break;
                }
                for &off in &wheel_offsets {
                    let x = base + off;
                    if x < *lo || x > *hi {
                        continue;
                    }
                    if check_p5_fast(div3, &ln_b, &ld_b, &un_b, &ud_b, &p_min, x) {
                        continue;
                    }
                    let Some((e_init, wits, child)) = exceptions.lookup(x) else {
                        return false;
                    };
                    if !((*e_init).is_multiple_of(2)
                        && *e_init >= 2
                        && check_even_range(es, x, wits, (e_init - 2) / 2, 2))
                    {
                        return false;
                    }
                    let child_es = prepend_entry(es, x, *e_init);
                    let child_state = state.with_prepended(&child_es[0]);
                    if !verify_cert_with_state(
                        next_fuel,
                        child,
                        &child_es,
                        &child_state,
                        x,
                        rem - 1,
                    ) {
                        return false;
                    }
                }
            }
            true
        }
        OmegaCert::MultilinearResolve { lifts } => {
            let Some((_es_next, next_state)) = apply_multilinear_lifts_with_state(lifts, es, state)
            else {
                return false;
            };
            is_abundant_nat(&next_state.l_num, &next_state.l_den, &next_state.l_den)
        }
    }
}
