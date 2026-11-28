"""
Experiment P2-6: Singularity-Breaking Confluent Loewner Determinants for Euler-Mascheroni gamma.

Key theoretical breakthrough from P2-5:
  Off-diagonal Loewner matrices of R(z)*psi(z+1) or psi(z+1)^2 at integer nodes satisfy
  shift-invariance: replacing gamma -> t simply adds an analytic function (t-gamma)*R(z)
  with the SAME analyticity domain, so |det M(t)| ~ e^{-D N^2} for ALL t (delta = -1, zero cancellation).

To break shift-invariance so that t != gamma DESTROYS analyticity (just like Litsey's L_psi for zeta(2)),
we test:
  Mechanism A (Confluent Gamma-family Loewner, ZERO zeta(2), ZERO ln p):
    - A1: F(z) = 1 / Gamma(z+1)  on C = {0..N-1} (pure confluent) and C u X', C u Y' (Litsey mixed)
    - A2: F(z) = Gamma(z+1)      on C = {0..N-1} (ZERO factorial denominators!)
    - A3: F(z) = Gamma(z+1) / Gamma(2z+1) (entire, decays like 1/n!, gamma survives with +1)
    - A4: F(z) = 1 / Gamma(z+1)^2
    - A5: F(z) = Gamma(M - z) / Gamma(z+1) on C = {0..N-1} (M = N or 2N, self-reciprocal, +2*gamma!)
    - A6: F(z) = 1 / (Gamma(z+1) * Gamma(z+2))
    - A7: F(z) = 1 / Gamma(2z+1) (half-integer-like scaling, +2*gamma)
    - A8: F(z) = 1 / Gamma(z+1) with shifted C = {s..s+N-1} (s = N//2, N)
    - A9: F(z) = 1 / Gamma(z+1) Litsey common-block C=[0..r-1], X'={r,r+2,..}, Y'={r+1,r+3,..}
    - A10: F(z) = Gamma(z+1) Litsey common-block C=[0..r-1], X'={r,r+2,..}, Y'={r+1,r+3,..}

  Mechanism D (Finite + Infinity Singularity-Breaking for F(z) = psi(z^2+1) - 2*psi(z+1)):
    - F(n) = gamma + H_{n^2} - 2 H_n (ZERO ln p, ZERO zeta(2), ZERO n!)
    - F(z) ~ -1/z + 2/(3 z^2) + ... at z = infinity (ZERO ln z, ZERO gamma, pure rational Bernoulli!)
    - Test mixed matrix with M finite nodes n=1..M and K moments/derivatives at z=infinity!

Metrics reported for exact primitive polynomial P_N(t) in Z[t]:
  deg, log|det|/N^2, log(1/c)/N^2, rho = log|P(gamma)|/N^2, log|P|, log(ht), delta = -log|P|/log(ht)
  (delta > 0 means GENUINE Diophantine cancellation |P(gamma)| << ||P||_inf; rho < 0 means IRRATIONALITY!)
"""
import sys, time, math
sys.stdout.reconfigure(encoding="utf-8")

from fractions import Fraction
from math import gcd, lcm, factorial, log
import mpmath as mp
from flint import fmpq, fmpq_mat

mp.mp.dps = 80
GAMMA = mp.euler


def harmonic_table(nmax):
    H = [Fraction(0)] * (nmax + 1)
    for k in range(1, nmax + 1):
        H[k] = H[k - 1] + Fraction(1, k)
    return H


def poly_from_det_evals(eval_fn, max_deg):
    """
    Evaluate det(M(t)) at t = 0, 1, ..., max_deg using flint fmpq_mat,
    and interpolate exact rational polynomial c_0 + c_1 t + ... + c_d t^d
    via Newton divided differences over Q.
    """
    pts = list(range(max_deg + 1))
    vals = [eval_fn(t) for t in pts]
    # Newton divided differences in Fraction
    dd = [Fraction(int(v.p), int(v.q)) for v in vals]
    n = len(pts)
    newton = [dd[0]]
    for k in range(1, n):
        for i in range(n - 1, k - 1, -1):
            dd[i] = (dd[i] - dd[i - 1]) / (pts[i] - pts[i - k])
        newton.append(dd[k])
    # Convert Newton basis to monomial basis
    coeffs = [Fraction(0)] * n
    basis = [Fraction(1)]  # prod_{j=0}^{k-1} (t - pts[j])
    for k in range(n):
        ck = newton[k]
        if ck != 0:
            for j, bj in enumerate(basis):
                coeffs[j] += ck * bj
        if k + 1 < n:
            p = pts[k]
            new_b = [Fraction(0)] * (len(basis) + 1)
            for j, bj in enumerate(basis):
                new_b[j] -= bj * p
                new_b[j + 1] += bj
            basis = new_b
    # Trim trailing zeros
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs


def analyze_poly(coeffs, N):
    """Return exact metrics for P(t) = sum c_k t^k in Q[t]."""
    deg = len(coeffs) - 1
    if deg == 0 and coeffs[0] == 0:
        return None
    L = 1
    for c in coeffs:
        if c != 0:
            L = lcm(L, c.denominator)
    int_c = [int(c * L) for c in coeffs]
    g = 0
    for c in int_c:
        g = gcd(g, abs(c))
    prim = [c // g for c in int_c]
    # content of rational poly is g / L, so 1/content = L / g
    log_inv_c = math.log(L) - math.log(g)
    # Evaluate P_prim(gamma) and det(gamma) in high precision
    val_prim = mp.mpf(0)
    gpow = mp.mpf(1)
    for c in prim:
        val_prim += mp.mpf(c) * gpow
        gpow *= GAMMA
    abs_prim = abs(val_prim)
    if abs_prim == 0:
        log_P = -1e9
    else:
        log_P = float(mp.log(abs_prim))
    log_det = log_P - log_inv_c
    ht = max(abs(c) for c in prim)
    log_ht = math.log(ht) if ht > 0 else 0.0
    delta = -log_P / log_ht if log_ht > 0 else 0.0
    rho = log_P / (N * N)
    return {
        "deg": deg,
        "log_det_N2": log_det / (N * N),
        "log_invc_N2": log_inv_c / (N * N),
        "rho": rho,
        "log_P": log_P,
        "log_ht": log_ht,
        "delta": delta,
        "prim": prim,
    }


def build_confluent_loewner(rows, cols, F_val_fn, F_deriv_fn):
    """
    Build confluent Loewner matrix L_F[x, y]:
      if x != y: (F(x) - F(y)) / (x - y)    [pure rational, independent of t!]
      if x == y: F'(x; t) = a(x) + b(x)*t   [linear in t!]
    Returns eval_fn(t) -> flint fmpq det, and max_deg = |rows cap cols|.
    """
    N = len(rows)
    assert len(cols) == N
    # Precompute pure rational entries and linear diagonal entries
    A = [[None] * N for _ in range(N)]
    B = [[Fraction(0)] * N for _ in range(N)]
    diag_count = 0
    F_cache = {}
    for x in set(rows) | set(cols):
        F_cache[x] = F_val_fn(x)
    for i, x in enumerate(rows):
        for j, y in enumerate(cols):
            if x != y:
                A[i][j] = (F_cache[x] - F_cache[y]) / (x - y)
            else:
                a0, b0 = F_deriv_fn(x)
                A[i][j] = a0
                B[i][j] = b0
                if b0 != 0:
                    diag_count += 1

    # Convert to fmpq arrays
    Af = [[fmpq(A[i][j].numerator, A[i][j].denominator) for j in range(N)] for i in range(N)]
    Bf = [[fmpq(B[i][j].numerator, B[i][j].denominator) for j in range(N)] for i in range(N)]

    def eval_fn(t):
        tf = fmpq(t)
        M = fmpq_mat([[Af[i][j] + Bf[i][j] * tf for j in range(N)] for i in range(N)])
        return M.det()

    return eval_fn, diag_count


def run_family(name, Ns, spec_fn):
    print(f"\n--- {name} ---")
    print("  N deg |  log|det|/N^2  log(1/c)/N^2 |  rho = P/N^2     log|P|    log(ht)     delta   t(s)")
    print("-" * 96)
    for N in Ns:
        t0 = time.time()
        rows, cols, F_val_fn, F_deriv_fn = spec_fn(N)
        eval_fn, max_deg = build_confluent_loewner(rows, cols, F_val_fn, F_deriv_fn)
        coeffs = poly_from_det_evals(eval_fn, max_deg)
        res = analyze_poly(coeffs, N)
        dt = time.time() - t0
        if res is None:
            print(f"{N:3d}  ZERO DETERMINANT ({dt:.2f}s)")
        else:
            print(
                f"{N:3d} {res['deg']:3d} | {res['log_det_N2']:+13.4f} {res['log_invc_N2']:+13.4f} | "
                f"{res['rho']:+12.4f} {res['log_P']:+10.3f} {res['log_ht']:+10.3f} {res['delta']:+9.4f}  {dt:5.2f}"
            )


def main():
    print("=" * 98)
    print("EXPERIMENT P2-6: SINGULARITY-BREAKING CONFLUENT LOEWNER DETERMINANTS FOR EULER-MASCHERONI gamma")
    print("=" * 98)

    H = harmonic_table(200)

    # A1: F(z) = 1 / Gamma(z+1), pure confluent C = [0..N-1]
    # F(n) = 1/n!, F'(n) = (gamma - H_n) / n!
    run_family(
        "A1: F(z) = 1/Gamma(z+1), pure confluent C=[0..N-1]",
        [4, 6, 8, 10, 12],
        lambda N: (
            list(range(N)),
            list(range(N)),
            lambda n: Fraction(1, factorial(n)),
            lambda n: (-H[n] / factorial(n), Fraction(1, factorial(n))),
        ),
    )

    # A2: F(z) = Gamma(z+1), pure confluent C = [0..N-1]
    # F(n) = n!, F'(n) = n! * (H_n - gamma)
    run_family(
        "A2: F(z) = Gamma(z+1), pure confluent C=[0..N-1] [ZERO n! in denom!]",
        [4, 6, 8, 10, 12],
        lambda N: (
            list(range(N)),
            list(range(N)),
            lambda n: Fraction(factorial(n)),
            lambda n: (H[n] * factorial(n), Fraction(-factorial(n))),
        ),
    )

    # A3: F(z) = Gamma(z+1) / Gamma(2z+1) [ENTIRE!], pure confluent C = [0..N-1]
    # F(n) = n! / (2n)!, F'(n)/F(n) = psi(n+1) - 2*psi(2n+1) = H_n - 2 H_{2n} + gamma
    run_family(
        "A3: F(z) = Gamma(z+1)/Gamma(2z+1) [ENTIRE], pure confluent C=[0..N-1]",
        [4, 6, 8, 10, 12],
        lambda N: (
            list(range(N)),
            list(range(N)),
            lambda n: Fraction(factorial(n), factorial(2 * n)),
            lambda n: (
                Fraction(factorial(n), factorial(2 * n)) * (H[n] - 2 * H[2 * n]),
                Fraction(factorial(n), factorial(2 * n)),
            ),
        ),
    )

    # A4: F(z) = 1 / Gamma(z+1)^2, pure confluent C = [0..N-1]
    # F'(n)/F(n) = 2*(gamma - H_n)
    run_family(
        "A4: F(z) = 1/Gamma(z+1)^2, pure confluent C=[0..N-1]",
        [4, 6, 8, 10],
        lambda N: (
            list(range(N)),
            list(range(N)),
            lambda n: Fraction(1, factorial(n) ** 2),
            lambda n: (-2 * H[n] / (factorial(n) ** 2), Fraction(2, factorial(n) ** 2)),
        ),
    )

    # A5: F(z) = Gamma(N - z) / Gamma(z+1) on C = [0..N-1] [SELF-RECIPROCAL, +2*gamma!]
    # F(n) = (N-1-n)! / n!, F'(n)/F(n) = -psi(N-n) - psi(n+1) = 2*gamma - H_{N-1-n} - H_n
    run_family(
        "A5: F(z) = Gamma(N-z)/Gamma(z+1) on C=[0..N-1] [Self-reciprocal, +2*gamma]",
        [4, 6, 8, 10, 12],
        lambda N: (
            list(range(N)),
            list(range(N)),
            lambda n: Fraction(factorial(N - 1 - n), factorial(n)),
            lambda n: (
                Fraction(factorial(N - 1 - n), factorial(n)) * (-H[N - 1 - n] - H[n]),
                Fraction(2 * factorial(N - 1 - n), factorial(n)),
            ),
        ),
    )

    # A5b: F(z) = Gamma(2N - z) / Gamma(z+1) on C = [0..N-1] (poles pushed to 2N!)
    run_family(
        "A5b: F(z) = Gamma(2N-z)/Gamma(z+1) on C=[0..N-1] [Poles at >=2N]",
        [4, 6, 8, 10, 12],
        lambda N: (
            list(range(N)),
            list(range(N)),
            lambda n: Fraction(factorial(2 * N - 1 - n), factorial(n)),
            lambda n: (
                Fraction(factorial(2 * N - 1 - n), factorial(n)) * (-H[2 * N - 1 - n] - H[n]),
                Fraction(2 * factorial(2 * N - 1 - n), factorial(n)),
            ),
        ),
    )

    # A8: F(z) = 1/Gamma(z+1), shifted C = [N..2N-1]
    run_family(
        "A8: F(z) = 1/Gamma(z+1), shifted C=[N..2N-1]",
        [4, 6, 8, 10],
        lambda N: (
            list(range(N, 2 * N)),
            list(range(N, 2 * N)),
            lambda n: Fraction(1, factorial(n)),
            lambda n: (-H[n] / factorial(n), Fraction(1, factorial(n))),
        ),
    )

    # A9: F(z) = 1/Gamma(z+1), Litsey mixed common-block r = N//2
    # C = [0..r-1], X' = [r, r+2, ...], Y' = [r+1, r+3, ...]
    def make_litsey_1overG(N, frac):
        r = max(1, int(round(N * frac)))
        m = N - r
        C = list(range(r))
        Xp = [r + 2 * k for k in range(m)]
        Yp = [r + 2 * k + 1 for k in range(m)]
        return (
            C + Xp,
            C + Yp,
            lambda n: Fraction(1, factorial(n)),
            lambda n: (-H[n] / factorial(n), Fraction(1, factorial(n))),
        )

    run_family(
        "A9a: F(z) = 1/Gamma(z+1), Litsey common-block r = N/2",
        [4, 6, 8, 10, 12],
        lambda N: make_litsey_1overG(N, 0.5),
    )

    run_family(
        "A9b: F(z) = 1/Gamma(z+1), Litsey common-block r = N/4",
        [4, 8, 12],
        lambda N: make_litsey_1overG(N, 0.25),
    )

    # A10: F(z) = Gamma(z+1), Litsey mixed common-block r = N/2
    def make_litsey_G(N, frac):
        r = max(1, int(round(N * frac)))
        m = N - r
        C = list(range(r))
        Xp = [r + 2 * k for k in range(m)]
        Yp = [r + 2 * k + 1 for k in range(m)]
        return (
            C + Xp,
            C + Yp,
            lambda n: Fraction(factorial(n)),
            lambda n: (H[n] * factorial(n), Fraction(-factorial(n))),
        )

    run_family(
        "A10: F(z) = Gamma(z+1), Litsey common-block r = N/2",
        [4, 6, 8, 10, 12],
        lambda N: make_litsey_G(N, 0.5),
    )

    # A11: F(z) = 1/Gamma(z+1) with r = 1 (SINGLE diagonal gamma entry! LINEAR P(gamma)!)
    run_family(
        "A11: F(z) = 1/Gamma(z+1), Litsey common-block r = 1 [LINEAR IN gamma!]",
        [4, 6, 8, 10, 12],
        lambda N: (
            [0] + [1 + 2 * k for k in range(N - 1)],
            [0] + [2 + 2 * k for k in range(N - 1)],
            lambda n: Fraction(1, factorial(n)),
            lambda n: (-H[n] / factorial(n), Fraction(1, factorial(n))),
        ),
    )

    # A12: F(z) = Gamma(z+1) with r = 1 [LINEAR IN gamma, ZERO n! denom!]
    run_family(
        "A12: F(z) = Gamma(z+1), Litsey common-block r = 1 [LINEAR IN gamma!]",
        [4, 6, 8, 10, 12],
        lambda N: (
            [0] + [1 + 2 * k for k in range(N - 1)],
            [0] + [2 + 2 * k for k in range(N - 1)],
            lambda n: Fraction(factorial(n)),
            lambda n: (H[n] * factorial(n), Fraction(-factorial(n))),
        ),
    )

    # =========================================================================
    # MECHANISM D: F(z) = psi(z^2 + 1) - 2*psi(z + 1)
    #   F(n) = gamma + H_{n^2} - 2 H_n  (finite nodes)
    #   F(z) = sum_{k>=1} c_k / z^k     (pure rational Bernoulli moments at z=inf!)
    # Check asymptotic series:
    #   psi(z+1) = ln z + 1/(2z) - sum_{m>=1} B_{2m} / (2m * z^{2m})
    #   So psi(z^2+1) - 2*psi(z+1)
    #     = (1/(2 z^2) - 1/z) + sum_{m>=1} (2 B_{2m} / (2m)) z^{-2m} - sum_{m>=1} (B_{2m} / (2m)) z^{-4m}
    # Test: Hankel/Cauchy mixed matrix!
    # Wait: for G(w) = F(1/w) = sum_{k>=1} c_k w^k:
    #   Row i (i=0..K-1): Taylor coefficients of G(w) at w=0 (derivatives at infinity!)
    #   Col j (j=0..K-1): w_j = 1/n_j (finite integers!)
    #   Actually, the confluent Loewner matrix of G(w) with ONE point at w=0 (multiplicity M)
    #   and finite points w = 1/n_j:
    #   Entry (i, j) for row = (w=0, order i) and col = (w=0, order j): c_{i+j+1} (Hankel of c_k!)
    #   Entry (i, j) for row = (w=0, order i) and col = w_j = 1/n:
    #     [G(w) - sum_{r=0}^i c_r w^r] / w^{i+1} at w = 1/n
    #     = n^{i+1} * (gamma + H_{n^2} - 2 H_n - sum_{r=1}^i c_r / n^r)
    #   Let's test BOTH:
    #     D1: 1 finite point n=1 (so w=1, H_1 - 2 H_1 = -1, F(1) = gamma - 1, ZERO H_{n^2} blowup!!)
    #         paired with K-1 orders at w=0! That's a (K x K) matrix linear in gamma!
    #     D2: M finite points n=1..M paired with K-M orders at w=0!
    # =========================================================================
    print("\n" + "=" * 98)
    print("MECHANISM D: FINITE + INFINITY MIXED LOEWNER OF F(z) = psi(z^2+1) - 2*psi(z+1)")
    print("=" * 98)

    # Compute exact Bernoulli numbers B_m via Akiyama-Tanigawa
    def bernoulli_table(mmax):
        B = [Fraction(0)] * (mmax + 1)
        A = [Fraction(0)] * (mmax + 1)
        for m in range(mmax + 1):
            A[m] = Fraction(1, m + 1)
            for j in range(m, 0, -1):
                A[j - 1] = j * (A[j - 1] - A[j])
            B[m] = A[0]
        return B

    B = bernoulli_table(60)
    # c_k = coeff of z^{-k} in psi(z^2+1) - 2*psi(z+1)
    # psi(z+1) = ln z + 1/(2z) - sum_{m>=1} B_{2m}/(2m) z^{-2m}
    # Check at z = 10 numerically!
    C_inf = [Fraction(0)] * 60
    C_inf[1] = Fraction(-1)
    C_inf[2] = Fraction(1, 2)
    for m in range(1, 28):
        # from -2 * (-B_{2m}/(2m) z^{-2m}) = + B_{2m}/m z^{-2m}
        if 2 * m < 60:
            C_inf[2 * m] += B[2 * m] / m
        # from + (-B_{2m}/(2m) z^{-4m})
        if 4 * m < 60:
            C_inf[4 * m] -= B[2 * m] / (2 * m)

    # Sanity check C_inf numerically at z = 10
    z_test = mp.mpf(10)
    exact_F = mp.digamma(z_test**2 + 1) - 2 * mp.digamma(z_test + 1)
    asymp_F = sum(mp.mpf(C_inf[k].numerator) / mp.mpf(C_inf[k].denominator) * (z_test ** (-k)) for k in range(1, 16))
    print(f"Sanity check F(10) = {float(exact_F):.14e}, asymp(15 terms) = {float(asymp_F):.14e}, diff = {float(abs(exact_F - asymp_F)):.3e}")

    # Test D1: Confluent Loewner of G(w) = F(1/w) at rows = {0 (mult N-1), w=1}, cols = {0 (mult N-1), w=1/2}?
    # Wait: rows = (0^0, 0^1, ..., 0^{N-2}, w=1), cols = (0^0, 0^1, ..., 0^{N-2}, w=1/2)
    # Notice: for (0^i, 0^j): [G]_{i,j} = C_inf[i+j+1]!
    # For (0^i, w): (G(w) - sum_{r=0}^i C_inf[r] w^r) / w^{i+1}
    # For (w1, w2) with w1 != w2: (G(w1) - G(w2)) / (w1 - w2) -> gamma cancels!
    # Wait: what is the degree in gamma of det for 1 finite row (w1) and 1 finite col (w2)?
    #   In row N-1 (w1): cols 0..N-2 have linear gamma, col N-1 has NO gamma!
    #   In col N-1 (w2): rows 0..N-2 have linear gamma, row N-1 has NO gamma!
    #   So degree in gamma is <= 2 (in fact = 2)!
    # Even simpler: D1a has rows = [0^0..0^{N-2}, w=1], cols = [0^0..0^{N-1}] (ONE finite node n=1 -> LINEAR IN gamma!!)
    #   Wait: row (N-1) has entry j = (G(w1) - sum_{r=0}^j C_inf[r] w1^r) / w1^{j+1} = w1^{-(j+1)} * (t + F_rat(n1) - sum C_inf[r] w1^r)
    #   That is LITERALLY the Pade approximant to the asymptotic series of G(w) evaluated at w = 1/n1!!
    print("\n--- D1a: [0^{N-1} u {w=1/n}] x [0^N] for F(z) = psi(z^2+1) - 2*psi(z+1) (Pade at w=1/n, LINEAR in gamma!) ---")
    for n_node in [1, 2, 3]:
        print(f"\n  Finite node z = {n_node} (w = 1/{n_node}, F_rat = H_{n_node**2} - 2*H_{n_node}):")
        print("  N deg |  log|det|/N^2  log(1/c)/N^2 |  rho = P/N^2     log|P|    log(ht)     delta   t(s)")
        print("  " + "-" * 94)
        w = Fraction(1, n_node)
        Frat = H[n_node * n_node] - 2 * H[n_node]
        for N in [4, 6, 8, 10, 12]:
            t0 = time.time()
            # Build A + B*t
            Af = [[fmpq(0)] * N for _ in range(N)]
            Bf = [[fmpq(0)] * N for _ in range(N)]
            for i in range(N - 1):
                for j in range(N):
                    c = C_inf[i + j + 1]
                    Af[i][j] = fmpq(c.numerator, c.denominator)
            # Last row: w = 1/n_node
            for j in range(N):
                # (G(w) - sum_{r=1}^j C_inf[r] w^r) / w^{j+1}
                s = sum((C_inf[r] * (w ** r) for r in range(1, j + 1)), Fraction(0))
                a_val = (Frat - s) / (w ** (j + 1))
                b_val = Fraction(1) / (w ** (j + 1))
                Af[N - 1][j] = fmpq(a_val.numerator, a_val.denominator)
                Bf[N - 1][j] = fmpq(b_val.numerator, b_val.denominator)

            def eval_fn(t):
                tf = fmpq(t)
                M = fmpq_mat([[Af[i][j] + Bf[i][j] * tf for j in range(N)] for i in range(N)])
                return M.det()

            coeffs = poly_from_det_evals(eval_fn, 1)
            res = analyze_poly(coeffs, N)
            dt = time.time() - t0
            if res is None:
                print(f"  {N:3d} ZERO")
            else:
                print(
                    f"  {N:3d} {res['deg']:3d} | {res['log_det_N2']:+13.4f} {res['log_invc_N2']:+13.4f} | "
                    f"{res['rho']:+12.4f} {res['log_P']:+10.3f} {res['log_ht']:+10.3f} {res['delta']:+9.4f}  {dt:5.2f}"
                )
                if N <= 8 and res["deg"] == 1 and res["prim"][1] != 0:
                    approx = -res["prim"][0] / res["prim"][1]
                    print(f"        approx -c0/c1 = {approx:.12f}, |gamma - approx| = {float(abs(GAMMA - approx)):.4e}")


if __name__ == "__main__":
    main()
