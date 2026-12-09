export interface PrimeFactor {
  prime: bigint;
  exp: number;
  mod8: number;
  validMod8: boolean;
}

export interface Rational {
  num: bigint;
  den: bigint;
}

export interface BipartitionCongruenceResult {
  nL: bigint;
  sigmaNL: bigint;
  twoNL: bigint;
  gcdTwoNLSigma: bigint;
  inverseModSigma: bigint | null;
  targetResidue: bigint | null;
}

export interface PocklingtonCheckResult {
  n: bigint;
  nMinus1: bigint;
  f: bigint;
  fSquaredExceedsNMinus1: boolean;
  base: bigint;
  fermatPasses: boolean;
  factorChecks: Array<{
    q: bigint;
    exponent: bigint;
    gcdValue: bigint;
    passes: boolean;
  }>;
  certified: boolean;
}

export const TWO_POW_64 = 1n << 64n;

export function gcdBigInt(a: bigint, b: bigint): bigint {
  let x = a < 0n ? -a : a;
  let y = b < 0n ? -b : b;
  while (y !== 0n) {
    const t = x % y;
    x = y;
    y = t;
  }
  return x;
}

export function modPow(base: bigint, exp: bigint, mod: bigint): bigint {
  if (mod <= 0n) throw new Error('Modulus must be positive');
  if (mod === 1n) return 0n;
  let result = 1n;
  let b = ((base % mod) + mod) % mod;
  let e = exp;
  while (e > 0n) {
    if ((e & 1n) === 1n) {
      result = (result * b) % mod;
    }
    e >>= 1n;
    b = (b * b) % mod;
  }
  return result;
}

export function modInverse(a: bigint, mod: bigint): bigint | null {
  if (mod <= 1n) return null;
  let oldR = ((a % mod) + mod) % mod;
  let r = mod;
  let oldS = 1n;
  let s = 0n;

  while (r !== 0n) {
    const q = oldR / r;
    const nextR = oldR - q * r;
    oldR = r;
    r = nextR;

    const nextS = oldS - q * s;
    oldS = s;
    s = nextS;
  }

  if (oldR !== 1n) return null;
  return ((oldS % mod) + mod) % mod;
}

/**
 * Exact sigma(p^exp) = 1 + p + p^2 + ... + p^exp using Horner's rule.
 * Caps exponent to prevent main-thread stalls on interactive inputs.
 */
export function computeSigmaPrimePower(p: bigint, exp: number): bigint {
  if (p < 2n || exp < 0 || exp > 12) {
    throw new Error(`Input out of safe interactive bounds: p=${p}, exp=${exp}`);
  }
  let sum = 1n;
  for (let i = 0; i < exp; i++) {
    sum = sum * p + 1n;
  }
  return sum;
}

/**
 * Deterministic Miller-Rabin for n < 2^64 using the standard 12-prime base set.
 */
export function isProbablePrimeBigInt(n: bigint): boolean {
  if (n < 2n) return false;
  const smallPrimes = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n];
  for (const sp of smallPrimes) {
    if (n === sp) return true;
    if (n % sp === 0n) return false;
  }

  let d = n - 1n;
  let s = 0;
  while ((d & 1n) === 0n) {
    d >>= 1n;
    s++;
  }

  for (const a of smallPrimes) {
    if (a >= n) continue;
    let x = modPow(a, d, n);
    if (x === 1n || x === n - 1n) continue;
    let composite = true;
    for (let r = 1; r < s; r++) {
      x = (x * x) % n;
      if (x === n - 1n) {
        composite = false;
        break;
      }
    }
    if (composite) return false;
  }
  return true;
}

function pollardRho(n: bigint): bigint {
  if ((n & 1n) === 0n) return 2n;
  if (n % 3n === 0n) return 3n;

  for (let c = 1n; c <= 16n; c++) {
    let x = 2n;
    let y = 2n;
    let d = 1n;
    let steps = 0;
    const f = (v: bigint) => (v * v + c) % n;

    while (d === 1n && steps < 50000) {
      x = f(x);
      y = f(f(y));
      const diff = x > y ? x - y : y - x;
      d = gcdBigInt(diff, n);
      steps++;
    }
    if (d > 1n && d < n) return d;
  }
  return n;
}

function splitComposite(n: bigint, out: bigint[]): void {
  if (n <= 1n) return;
  if (isProbablePrimeBigInt(n)) {
    out.push(n);
    return;
  }
  const d = pollardRho(n);
  if (d === n) {
    out.push(n);
    return;
  }
  splitComposite(d, out);
  splitComposite(n / d, out);
}

/**
 * Exact factorization for interactive BigInt inputs (up to ~10^16).
 */
export function factorizeExact(n: bigint): PrimeFactor[] {
  if (n <= 1n) return [];
  const counts = new Map<bigint, number>();
  let rem = n;

  const record = (p: bigint) => {
    counts.set(p, (counts.get(p) ?? 0) + 1);
  };

  while ((rem & 1n) === 0n) {
    record(2n);
    rem >>= 1n;
  }

  let d = 3n;
  while (d * d <= rem && d <= 10000n) {
    while (rem % d === 0n) {
      record(d);
      rem /= d;
    }
    d += 2n;
  }

  if (rem > 1n) {
    const rest: bigint[] = [];
    splitComposite(rem, rest);
    for (const p of rest) {
      record(p);
    }
  }

  return Array.from(counts.entries())
    .sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))
    .map(([prime, exp]) => {
      const mod8 = Number(prime % 8n);
      return {
        prime,
        exp,
        mod8,
        validMod8: prime === 2n || mod8 === 1 || mod8 === 3,
      };
    });
}

export function makeRational(num: bigint, den: bigint): Rational {
  if (den === 0n) throw new Error('Zero denominator in Rational');
  const sign = den < 0n ? -1n : 1n;
  const g = gcdBigInt(num, den);
  return {
    num: (sign * num) / g,
    den: (sign * den) / g,
  };
}

export function multiplyRational(a: Rational, b: Rational): Rational {
  return makeRational(a.num * b.num, a.den * b.den);
}

/**
 * Exact comparison: returns -1 if a < b, 0 if a === b, 1 if a > b.
 */
export function compareRational(a: Rational, b: Rational): -1 | 0 | 1 {
  const lhs = a.num * b.den;
  const rhs = b.num * a.den;
  if (lhs < rhs) return -1;
  if (lhs > rhs) return 1;
  return 0;
}

/**
 * Formats an exact non-negative Rational to `digits` decimal places via exact BigInt half-up rounding (no floats).
 */
export function formatRationalDecimal(r: Rational, digits = 6): string {
  const scale = 10n ** BigInt(digits);
  const scaled = (r.num * scale * 2n + r.den) / (2n * r.den);
  const intPart = scaled / scale;
  const fracPart = (scaled % scale).toString().padStart(digits, '0');
  return `${intPart}.${fracPart}`;
}

export function computeBipartitionCongruence(nL: bigint, sigmaNL: bigint): BipartitionCongruenceResult {
  const twoNL = 2n * nL;
  const gcdTwoNLSigma = gcdBigInt(twoNL, sigmaNL);
  const inverseModSigma = modInverse(twoNL, sigmaNL);
  const targetResidue = inverseModSigma === null ? null : (sigmaNL - (inverseModSigma % sigmaNL)) % sigmaNL;

  return {
    nL,
    sigmaNL,
    twoNL,
    gcdTwoNLSigma,
    inverseModSigma,
    targetResidue,
  };
}

/**
 * Verifies a Pocklington primality certificate for candidate n using exact BigInt arithmetic:
 * - F divides n - 1 and F^2 > n - 1
 * - a^(n - 1) === 1 (mod n)
 * - gcd(a^((n - 1) / q) - 1, n) === 1 for each prime factor q of F
 */
export function verifyPocklingtonCertificate(
  n: bigint,
  f: bigint,
  primeFactorsOfF: bigint[],
  base: bigint,
): PocklingtonCheckResult {
  const nMinus1 = n - 1n;
  const fDivides = nMinus1 % f === 0n;
  const fSquaredExceedsNMinus1 = fDivides && f * f > nMinus1;
  const fermatPasses = modPow(base, nMinus1, n) === 1n;

  const factorChecks = primeFactorsOfF.map((q) => {
    const exponent = nMinus1 / q;
    const powVal = modPow(base, exponent, n);
    const diff = powVal === 0n ? n - 1n : powVal - 1n;
    const gcdValue = gcdBigInt(diff, n);
    return {
      q,
      exponent,
      gcdValue,
      passes: f % q === 0n && gcdValue === 1n,
    };
  });

  const certified =
    fSquaredExceedsNMinus1 && fermatPasses && factorChecks.length > 0 && factorChecks.every((fc) => fc.passes);

  return {
    n,
    nMinus1,
    f,
    fSquaredExceedsNMinus1,
    base,
    fermatPasses,
    factorChecks,
    certified,
  };
}
