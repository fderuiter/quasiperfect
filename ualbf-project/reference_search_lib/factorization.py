"""Exact deterministic primality, verified factorization, and sigma helpers."""

from __future__ import annotations

import math
from collections.abc import Callable, Iterable

# Deterministic Miller-Rabin bases proven exact for all n < 3_317_044_064_679_887_385_961_981
# (Sorenson & Webster, 2015). Above this threshold we fail closed rather than
# relying on a probabilistic primality test.
_DETERMINISTIC_MR_BASES: tuple[int, ...] = (
    2,
    3,
    5,
    7,
    11,
    13,
    17,
    19,
    23,
    29,
    31,
    37,
)
DETERMINISTIC_PRIMALITY_LIMIT: int = 3_317_044_064_679_887_385_961_981

# Default step limit for verified factorization of sigma(p^(2e)).
DEFAULT_MAX_FACTOR_STEPS: int = 200_000


class ReferenceSearchError(RuntimeError):
    """Base error raised by the exact reference search on fail-closed abort."""


class FactorizationError(ReferenceSearchError):
    """Raised when `sigma(p^(2e))` factorization fails or cannot be certified."""

    def __init__(
        self,
        message: str,
        *,
        value: int,
        remainder: int,
        prefix: str = "1",
    ) -> None:
        self.value = value
        self.remainder = remainder
        self.prefix = prefix
        super().__init__(
            f"{message} (unfactored_integer={value}, remainder={remainder}, "
            f"branch_prefix={prefix})"
        )


class ResourceLimitError(ReferenceSearchError):
    """Raised when a configured search resource limit (e.g. node budget) is exceeded."""

    def __init__(
        self,
        message: str,
        *,
        limit: int,
        prefix: str = "1",
    ) -> None:
        self.limit = limit
        self.prefix = prefix
        super().__init__(f"{message} (limit={limit}, branch_prefix={prefix})")


def format_branch_prefix(exact_vals: Iterable[tuple[int, int]]) -> str:
    """Format an exact prime-power assignment list as a readable prefix string."""
    items = sorted(exact_vals)
    if not items:
        return "1"
    return " * ".join(f"{p}^{2 * e}" for p, e in items)


def is_prime_deterministic(n: int, *, prefix: str = "1") -> bool:
    """
    Deterministic primality test for non-negative integers.

    Uses trial division for small values and the proven 12-base deterministic
    Miller-Rabin test for `n < DETERMINISTIC_PRIMALITY_LIMIT`. Fails closed
    with `FactorizationError` if `n >= DETERMINISTIC_PRIMALITY_LIMIT`.
    """
    if n < 2:
        return False
    for small in _DETERMINISTIC_MR_BASES:
        if n == small:
            return True
        if n % small == 0:
            return False
    if n < 41 * 41:
        return True
    if n >= DETERMINISTIC_PRIMALITY_LIMIT:
        raise FactorizationError(
            "Cannot deterministically certify primality above 12-base Miller-Rabin bound",
            value=n,
            remainder=n,
            prefix=prefix,
        )

    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1

    for a in _DETERMINISTIC_MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        witness_composite = True
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                witness_composite = False
                break
        if witness_composite:
            return False
    return True


def sieve_odd_primes(limit: int) -> list[int]:
    """Return all odd primes `p <= limit` in ascending order using an exact sieve."""
    if limit < 3:
        return []
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = 0
    is_p[1] = 0
    root = math.isqrt(limit)
    for i in range(2, root + 1):
        if is_p[i]:
            start = i * i
            is_p[start : limit + 1 : i] = b"\x00" * ((limit - start) // i + 1)
    return [p for p in range(3, limit + 1, 2) if is_p[p]]


def sigma_prime_power(p: int, k: int) -> int:
    """Compute `sigma(p^k) = 1 + p + ... + p^k` via exact Horner evaluation."""
    if p < 2 or k < 0:
        raise ValueError(f"Invalid prime power arguments: p={p}, k={k}")
    acc = 1
    for _ in range(k):
        acc = acc * p + 1
    return acc


def _pollard_rho_brent(
    n: int,
    *,
    remaining_steps: list[int],
    original_value: int,
    prefix: str,
) -> int:
    """Find a non-trivial factor of composite odd `n` using Brent's Pollard rho."""
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3

    def _consume_step(
        message: str = "Factorization step budget exhausted during Pollard rho",
        *,
        decrement: bool = True,
    ) -> None:
        if decrement:
            remaining_steps[0] -= 1
        if remaining_steps[0] <= 0:
            raise FactorizationError(
                message,
                value=original_value,
                remainder=n,
                prefix=prefix,
            )

    c = 1
    while c < n:
        _consume_step(decrement=False)
        y = 2
        r = 1
        q = 1
        g = 1
        ys = y
        x = y
        m = 128

        while g == 1:
            x = y
            for _ in range(r):
                _consume_step()
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                step_count = min(m, r - k)
                for _ in range(step_count):
                    _consume_step()
                    y = (y * y + c) % n
                    q = (q * abs(x - y)) % n
                g = math.gcd(q, n)
                k += m
            r <<= 1

        if g == n:
            while True:
                _consume_step(
                    "Factorization step budget exhausted during Pollard rho backtrack"
                )
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
                if g > 1:
                    break

        if 1 < g < n:
            return g
        c += 1

    raise FactorizationError(
        "Pollard rho failed to split composite integer",
        value=original_value,
        remainder=n,
        prefix=prefix,
    )


def factor_integer_verified(
    n: int,
    *,
    max_steps: int = DEFAULT_MAX_FACTOR_STEPS,
    trial_limit: int = 10_000,
    prefix: str = "1",
) -> dict[int, int]:
    """
    Completely factor positive integer `n` and verify every factor.

    Verification guarantees:
    1. Every emitted prime factor `q` divides `n` exactly (`n % q == 0`).
    2. Every emitted prime factor `q` passes `is_prime_deterministic(q)`.
    3. The exact product `prod(q ** a)` equals `n`.

    Raises `FactorizationError` immediately on any unfactored remainder or
    resource limit breach.
    """
    if n < 1:
        raise ValueError(f"Cannot factor non-positive integer {n}")
    if max_steps < 1:
        raise FactorizationError(
            "Invalid non-positive factorization step budget",
            value=n,
            remainder=n,
            prefix=prefix,
        )
    if n == 1:
        return {}

    remaining_steps = [max_steps]
    factors: dict[int, int] = {}
    rem = n

    # Trial division by 2 and odd divisors up to trial_limit.
    while rem % 2 == 0:
        factors[2] = factors.get(2, 0) + 1
        rem //= 2

    d = 3
    while d <= trial_limit and d * d <= rem:
        remaining_steps[0] -= 1
        if remaining_steps[0] <= 0:
            raise FactorizationError(
                "Factorization step budget exhausted during trial division",
                value=n,
                remainder=rem,
                prefix=prefix,
            )
        if rem % d == 0:
            exp = 0
            while rem % d == 0:
                rem //= d
                exp += 1
            factors[d] = factors.get(d, 0) + exp
        d += 2

    # Recursively split any remaining composite cofactor with Pollard's rho.
    pending: list[int] = [rem] if rem > 1 else []
    while pending:
        curr = pending.pop()
        if curr == 1:
            continue
        if is_prime_deterministic(curr, prefix=prefix):
            factors[curr] = factors.get(curr, 0) + 1
            continue
        divisor = _pollard_rho_brent(
            curr,
            remaining_steps=remaining_steps,
            original_value=n,
            prefix=prefix,
        )
        if divisor <= 1 or divisor >= curr or curr % divisor != 0:
            raise FactorizationError(
                "Internal factorizer produced invalid divisor",
                value=n,
                remainder=curr,
                prefix=prefix,
            )
        pending.append(divisor)
        pending.append(curr // divisor)

    # Mandatory independent verification of every prime factor and exact product.
    reconstructed = 1
    for prime, exp in factors.items():
        if exp < 1 or n % prime != 0:
            raise FactorizationError(
                "Factor verification failed exact divisibility check",
                value=n,
                remainder=prime,
                prefix=prefix,
            )
        if not is_prime_deterministic(prime, prefix=prefix):
            raise FactorizationError(
                "Factor verification failed deterministic primality check",
                value=n,
                remainder=prime,
                prefix=prefix,
            )
        reconstructed *= prime**exp

    if reconstructed != n:
        raise FactorizationError(
            "Factor verification failed exact product reconstruction",
            value=n,
            remainder=n // math.gcd(n, reconstructed),
            prefix=prefix,
        )

    return dict(sorted(factors.items()))


def sigma_int_verified(
    n: int,
    *,
    max_steps: int = DEFAULT_MAX_FACTOR_STEPS,
    prefix: str = "1",
) -> int:
    """Compute exact `sigma(n)` via verified prime factorization."""
    if n < 1:
        raise ValueError(f"sigma requires positive integer, got {n}")
    if n == 1:
        return 1
    factors = factor_integer_verified(n, max_steps=max_steps, prefix=prefix)
    total = 1
    for p, exp in factors.items():
        total *= sigma_prime_power(p, exp)
    return total


def find_bad_mod8_prime_factor_verified(
    s: int,
    *,
    max_steps: int = DEFAULT_MAX_FACTOR_STEPS,
    prefix: str = "1",
    factor_fn: Callable[..., dict[int, int]] = factor_integer_verified,
) -> int | None:
    """
    Factor `s = sigma(p^(2e))` with verified factorization and return the
    smallest odd prime factor `q` with `q % 8 in (5, 7)`, or `None`.

    Always completely factors and verifies `s` so factorization failures
    never go unnoticed.
    """
    factors = factor_fn(s, max_steps=max_steps, prefix=prefix)
    for q in sorted(factors):
        if q != 2 and (q % 8 == 5 or q % 8 == 7):
            return q
    return None


def make_sigma_and_bad_mod8_cache(
    *,
    max_factor_steps: int = DEFAULT_MAX_FACTOR_STEPS,
    factor_fn: Callable[..., dict[int, int]] = factor_integer_verified,
) -> Callable[[int, int, str], tuple[int, int | None]]:
    """Return a memoized `(p, e, branch_prefix) -> (sigma(p^(2e)), bad_mod8_q)` lookup."""
    cache: dict[tuple[int, int], tuple[int, int | None]] = {}

    def get_sigma_and_bad_mod8(
        p: int, e: int, branch_prefix: str
    ) -> tuple[int, int | None]:
        key = (p, e)
        cached = cache.get(key)
        if cached is not None:
            return cached
        s_pe = sigma_prime_power(p, 2 * e)
        q_bad = find_bad_mod8_prime_factor_verified(
            s_pe,
            max_steps=max_factor_steps,
            prefix=branch_prefix,
            factor_fn=factor_fn,
        )
        res = (s_pe, q_bad)
        cache[key] = res
        return res

    return get_sigma_and_bad_mod8
