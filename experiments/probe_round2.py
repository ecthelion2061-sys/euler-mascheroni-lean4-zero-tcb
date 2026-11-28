"""
Round 2 exact rational + high-precision probes:
- EXP 5: Gregory-Cauchy compact positive measure d mu_G(x) on [0,1] for gamma
- EXP 6: Extended Exp 2 (Euler-Gompertz delta) to n=24 and fractional K/n ratios (0.25..1.5)
- EXP 7: Rivoal (2009) recurrence Hankel determinants & Aptekarev-type forms
- EXP 8: Positive compact-support Ein(1) measure e^{-t}(-ln t) on [0,1] + Bessel K_0 Stieltjes PSLQ
"""
import math
from fractions import Fraction
import sympy as sp
import mpmath as mp

mp.mp.dps = 120
GAMMA = mp.euler
DELTA = -mp.e * mp.ei(-1)


def bareiss_det_int(mat):
    n = len(mat)
    if n == 0:
        return 1
    A = [row[:] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap_row = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if swap_row is None:
                return 0
            A[k], A[swap_row] = A[swap_row], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, n):
                A[i][j] = (pivot * A[i][j] - aik * A[k][j]) // prev_pivot
            A[i][k] = 0
        prev_pivot = pivot
    return sign * A[n - 1][n - 1]


def det_rat_matrix(M_frac):
    n = len(M_frac)
    row_lcms = []
    int_mat = []
    for i in range(n):
        L = 1
        for x in M_frac[i]:
            L = math.lcm(L, x.denominator)
        row_lcms.append(L)
        int_mat.append([int(x * L) for x in M_frac[i]])
    d_int = bareiss_det_int(int_mat)
    denom = 1
    for L in row_lcms:
        denom *= L
    return Fraction(d_int, denom)


def det_affine_poly(A_frac, B_frac):
    n = len(A_frac)
    vals = []
    for x_val in range(n + 1):
        M = [[A_frac[i][j] + x_val * B_frac[i][j] for j in range(n)] for i in range(n)]
        vals.append(det_rat_matrix(M))
    diff = vals[:]
    newton_c = [diff[0]]
    for k in range(1, n + 1):
        diff = [diff[i + 1] - diff[i] for i in range(len(diff) - 1)]
        newton_c.append(diff[0] / math.factorial(k))
    coeffs = [Fraction(0)] * (n + 1)
    basis = [Fraction(1)]
    for k in range(n + 1):
        ck = newton_c[k]
        for idx, b in enumerate(basis):
            coeffs[idx] += ck * b
        new_basis = [Fraction(0)] * (len(basis) + 1)
        for idx, b in enumerate(basis):
            new_basis[idx] -= k * b
            new_basis[idx + 1] += b
        basis = new_basis
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs


def poly_content_and_primitive(coeffs):
    if all(c == 0 for c in coeffs):
        return Fraction(0), [0]
    lcm_den = 1
    for c in coeffs:
        lcm_den = math.lcm(lcm_den, c.denominator)
    ints = [int(c * lcm_den) for c in coeffs]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    return Fraction(g, lcm_den), [v // g for v in ints]


def eval_prim_mp(prim, xi):
    val = mp.mpf(0)
    for c in reversed(prim):
        val = val * xi + mp.mpf(c)
    return val


def report_poly(label, n, coeffs, xi):
    cont, prim = poly_content_and_primitive(coeffs)
    if prim == [0]:
        print(f"{label} | ZERO DETERMINANT", flush=True)
        return
    val = eval_prim_mp(prim, xi)
    sgn = "+" if val > 0 else ("-" if val < 0 else "0")
    log_abs = float(mp.log(abs(val))) if val != 0 else float("-inf")
    log_cont = float(mp.log(mp.mpf(cont.numerator)) - mp.log(mp.mpf(cont.denominator)))
    log_det = log_abs + log_cont
    print(f"{label} | deg={len(prim)-1:2d} sgn={sgn} | "
          f"log|Delta|={log_det:10.3f} | log(1/cont)={-log_cont:10.3f} | "
          f"log|P_n|={log_abs:10.3f} | (1/n^2)log|P_n|={log_abs/(n*n):+9.4f}", flush=True)


# =====================================================================
# EXP 5: Gregory coefficients |G_n| and compact measure d mu_G(x) on [0,1]
# =====================================================================
def experiment_5_gregory():
    print("=" * 80, flush=True)
    print("EXP 5: Gregory-Cauchy compact positive measure d mu_G(x) on [0,1]", flush=True)
    print("=" * 80, flush=True)
    # Compute G_n via z / ln(1+z) = sum_{n>=0} G_n z^n
    # Recurrence: G_0 = 1; sum_{k=0}^{n} (-1)^{n-k} G_k / (n - k + 1) = 0 for n >= 1
    NMAX = 40
    G = [Fraction(0)] * (NMAX + 1)
    G[0] = Fraction(1)
    for n in range(1, NMAX + 1):
        s = Fraction(0)
        for k in range(n):
            s += G[k] * Fraction((-1) ** (n - k), n - k + 1)
        G[n] = -s
    absG = [abs(x) for x in G]  # absG[n] = |G_n| for n>=1

    print("First 10 |G_n|:", [str(absG[n]) for n in range(1, 11)], flush=True)
    # Check denominator growth log(denom(|G_n|)) vs n log n
    for n in [5, 10, 15, 20, 25, 30, 35, 40]:
        ld = math.log(absG[n].denominator)
        print(f"n={n:2d}: log(denom|G_n|)={ld:8.3f}, n*log(n)={n*math.log(n):8.3f}, ratio={ld/(n*math.log(n)):.4f}", flush=True)

    # Check Hankel determinant of |G_{i+j+1}| (pure rational control: compact support [0,1]!)
    print("\nPure Gregory Hankel det_{0<=i,j<n}[|G_{i+j+1}|] (compact positive measure on [0,1]!):", flush=True)
    for n in [2, 4, 6, 8, 10, 12, 16]:
        M = [[absG[i + j + 1] for j in range(n)] for i in range(n)]
        d = det_rat_matrix(M)
        log_d = float(mp.log(mp.mpf(d.numerator)) - mp.log(mp.mpf(d.denominator)))
        log_den = float(mp.log(mp.mpf(d.denominator)))
        print(f"n={n:2d} | log(det)={log_d:10.3f} (/{n}^2 = {log_d/(n*n):+.4f}) | "
              f"log(den)={log_den:10.3f} (/{n}^2 = {log_den/(n*n):+.4f}) | "
              f"log(num)={log_d+log_den:10.3f} (/{n}^2 = {(log_d+log_den)/(n*n):+.4f})", flush=True)

    # Check M_G(1, 0) = sum_{n=1}^inf |G_{n+1}| / n numerically and test PSLQ!
    # Use integral: M_G(i, j) = int_0^1 x^i (int_0^1 s^j/(1-xs) ds) d mu_G(x)
    # For (1,0): int_0^1 (-ln(1-x)) / (x * ((ln((1-x)/x))^2 + pi^2)) dx
    mp.mp.dps = 50
    mg00 = mp.quad(lambda x: (-mp.log(1 - x) / x) / (x * ((mp.log((1 - x) / x))**2 + mp.pi**2)), [0, mp.mpf("0.5"), 1])
    mg10 = mp.quad(lambda x: (-mp.log(1 - x)) / (x * ((mp.log((1 - x) / x))**2 + mp.pi**2)), [0, mp.mpf("0.5"), 1])
    mg20 = mp.quad(lambda x: (-mp.log(1 - x) * x) / (x * ((mp.log((1 - x) / x))**2 + mp.pi**2)), [0, mp.mpf("0.5"), 1])
    print(f"\nM_G(0,0) = {mp.nstr(mg00, 25)} (gamma = {mp.nstr(mp.euler, 25)})", flush=True)
    print(f"M_G(1,0) = {mp.nstr(mg10, 25)}", flush=True)
    print(f"M_G(2,0) = {mp.nstr(mg20, 25)}", flush=True)
    rel10 = mp.pslq([mg10, mp.mpf(1), mp.euler, mp.log(2), mp.log(2 * mp.pi), mp.pi**2, mp.stieltjes(1)])
    print("PSLQ for M_G(1,0) vs [1, gamma, ln2, ln(2pi), pi^2, gamma_1]:", rel10, flush=True)
    # Also test integral of 2 K_0(2 sqrt(t)) / (1+t)
    k0_st = mp.quad(lambda t: 2 * mp.besselk(0, 2 * mp.sqrt(t)) / (1 + t), [0, 1, 10, mp.inf])
    print(f"int 2 K_0(2 sqrt(t))/(1+t) dt = {mp.nstr(k0_st, 25)}", flush=True)
    rel_k0 = mp.pslq([k0_st, mp.mpf(1), mp.euler, DELTA, mp.e, mp.besselk(0, 2), mp.besseli(0, 2)])
    print("PSLQ for K0 Stieltjes vs [1, gamma, delta, e, K0(2), I0(2)]:", rel_k0, flush=True)
    mp.mp.dps = 120


# =====================================================================
# EXP 6: Deep check of Euler-Gompertz delta Hankel det for K = alpha * n
# =====================================================================
def experiment_6_gompertz_deep():
    print("\n" + "=" * 80, flush=True)
    print("EXP 6: Deep check of Euler-Gompertz delta Hankel det for K = alpha*n up to n=20", flush=True)
    print("=" * 80, flush=True)
    MAXR = 120
    Ja = [Fraction(0)] * (MAXR + 1)
    Jb = [Fraction(0)] * (MAXR + 1)
    Ja[1], Jb[1] = Fraction(0), Fraction(1)
    for k in range(1, MAXR):
        Ja[k + 1] = (Fraction(1) - Ja[k]) / k
        Jb[k + 1] = -Jb[k] / k
    poly_int = [sum(math.comb(p, v) * math.factorial(v) for v in range(p + 1)) for p in range(MAXR + 1)]

    # Use shifted basis (1+t)^i directly (unimodular in Z[t], 10x faster and exact same det!):
    # G_{ij} = int_0^inf (1+t)^{i+j-K} e^{-t} dt = J_{K-i-j} if i+j<K else poly_int[i+j-K]
    def entry(r):
        # r = i + j - K
        if r >= 0:
            return poly_int[r], Fraction(0)
        return Ja[-r], Jb[-r]

    for num_k, den_k in [(1, 2), (3, 4), (1, 1), (5, 4), (3, 2)]:
        print(f"\n--- K = ({num_k}/{den_k}) * n ---", flush=True)
        for n in [4, 8, 12, 16, 20]:
            K = (num_k * n) // den_k
            A = [[entry(i + j - K)[0] for j in range(n)] for i in range(n)]
            B = [[entry(i + j - K)[1] for j in range(n)] for i in range(n)]
            coeffs = det_affine_poly(A, B)
            report_poly(f"n={n:2d} K={K:2d}", n, coeffs, DELTA)


# =====================================================================
# EXP 7: Rivoal (2009) recurrence Hankel determinants
# =====================================================================
def experiment_7_rivoal_exact():
    print("\n" + "=" * 80, flush=True)
    print("EXP 7: Rivoal (2009) 3rd-order recurrence (via gauge G from Kalisch 8.4) Hankel dets", flush=True)
    print("=" * 80, flush=True)
    # Rivoal's recurrence (Kalisch 2610.13919 p. 23):
    # (n+3)^2 (8n+11)(8n+19) p(n) = (n+3)(8n+11)(24n^2+145n+215) p(n-1)
    #   - (8n+27)(24n^3+105n^2+124n+25) p(n-2) + (n+2)^2 (8n+19)(8n+27) p(n-3)
    #Wait: let's also compute directly via Rivoal's EXACT integral / series!
    # Rivoal (2009), Trans. AMS 361:
    # A_n = sum_{k=0}^n C(n,k)^2 * k!  ? No, let's use Aptekarev (2009) recurrence!
    # Aptekarev (2009) / Hessami Pilehrood (2013):
    # First check Rivoal's exact gauge G(0) on Kalisch's initial values!
    def M_dual(n):
        d = Fraction(1, (n + 1) ** 4)
        return [
            [d * (6 * n**2 + 13 * n + 10), d * (-8 * n - 5), d * 3],
            [d * (3 * n**3 + 3 * n**2 - 3 * n - 6), d * (-3 * n**2 + 3 * n + 3), d * (n - 2)],
            [d * (n**4 - 2 * n**3 - 6 * n**2 - 3 * n + 3), d * (6 * n**2 + 2 * n - 1), d * (1 - 2 * n)],
        ]

    # Wait: use Rivoal's exact recurrence directly by computing the first 3 terms from Kalisch's G(n)!
    # G(n) from p. 23:
    def G_mat(n):
        d1 = Fraction(1, (n + 1) ** 2)
        d2 = Fraction(1, (n + 1) ** 2 * (n + 2))
        d3 = Fraction(1, (n + 1) ** 2 * (n + 2) ** 2)
        return [
            [Fraction(0), (8 * n + 11) * d1, (24 * n**2 + 97 * n + 94) * d2],
            [Fraction(-1), (3 * n**2 - n - 7) * d1, (15 * n**4 + 69 * n**3 + 66 * n**2 - 78 * n - 111) * d3],
            [Fraction(2), (-6 * n**2 - 6 * n + 3) * d1, (8 * n**5 + 21 * n**4 - 38 * n**3 - 131 * n**2 - 48 * n + 53) * d3],
        ]
    # Initial values [p(-3), p(-2), p(-1)] = [1,1,0]*G(0) and [q(-3), q(-2), q(-1)] = [1,1,1]*G(0)
    G0 = G_mat(0)
    p = [G0[0][j] + G0[1][j] for j in range(3)]
    q = [G0[0][j] + G0[1][j] + G0[2][j] for j in range(3)]
    # Recurrence: C(n) = (n+1)^2 G(n)^{-1} M(n)^{-T} G(n+1)
    # Wait: p(n) satisfies the recurrence for n = 0, 1, 2, ... where indices are n-3, n-2, n-1, n
    # Let's check index shift: at n=0, p(0) from p(-3), p(-2), p(-1)
    for n in range(0, 35):
        c0 = (n + 3) ** 2 * (8 * n + 11) * (8 * n + 19)
        c1 = (n + 3) * (8 * n + 11) * (24 * n**2 + 145 * n + 215)
        c2 = -(8 * n + 27) * (24 * n**3 + 105 * n**2 + 124 * n + 25)
        c3 = (n + 2) ** 2 * (8 * n + 19) * (8 * n + 27)
        pn = (c1 * p[-1] + c2 * p[-2] + c3 * p[-3]) / c0
        qn = (c1 * q[-1] + c2 * q[-2] + c3 * q[-3]) / c0
        p.append(pn)
        q.append(qn)
    for idx in [5, 10, 20, 30]:
        approx = (mp.mpf(p[idx].numerator) / mp.mpf(p[idx].denominator)) / (
            mp.mpf(q[idx].numerator) / mp.mpf(q[idx].denominator)
        )
        print(f"Check Rivoal n={idx}: |p_n/q_n - gamma| = {mp.nstr(abs(approx - GAMMA), 6)} | "
              f"log|q_n|={float(mp.log(abs(mp.mpf(q[idx].numerator)/mp.mpf(q[idx].denominator)))):.2f} | "
              f"log(den q_n)={math.log(q[idx].denominator):.2f}", flush=True)

    # Check Hankel det of Rivoal errors r_k = q_k X - p_k
    for k0 in [3, 8]:
        print(f"\n--- Rivoal Hankel det k0={k0} ---", flush=True)
        for m in [2, 4, 6, 8, 10]:
            A = [[-p[k0 + i + j] for j in range(m)] for i in range(m)]
            B = [[q[k0 + i + j] for j in range(m)] for i in range(m)]
            coeffs = det_affine_poly(A, B)
            report_poly(f"k0={k0:2d} m={m:2d}", m, coeffs, GAMMA)


# =====================================================================
# EXP 8: Positive compact-support Ein(1) measure e^{-t}(-ln t) on [0,1]
# Wait: compare with the EXACT rational moments of e^{-t}(-ln t) on [0,1]
# int_0^1 t^m e^{-t} (-ln t) dt = ?
# =====================================================================
def experiment_8_ein_benchmark():
    print("\n" + "=" * 80, flush=True)
    print("EXP 8: Control benchmark — Positive compact-support Ein(1) Hankel on [0,1]", flush=True)
    print("int_0^1 t^m e^{-t} (-ln t) dt in Q + Q*e^{-1} + Q*Ein(1) (E-function control!)")
    print("=" * 80, flush=True)
    # Using int_0^1 t^m e^{-t} (-ln t) dt = sum_{k=0}^inf (-1)^k / (k! (m+k+1)^2)
    # By IBP: I_m = int_0^1 t^m e^{-t} (-ln t) dt
    # I_0 = int_0^1 e^{-t} (-ln t) dt = Ein(1) = gamma + E_1(1)
    # I_m = m I_{m-1} - int_0^1 t^{m-1} (1 - e^{-t}) ... wait:
    # d/dt (-t^m e^{-t} ln t) = -m t^{m-1} e^{-t} ln t + t^m e^{-t} ln t - t^{m-1} e^{-t}
    # => I_m = m I_{m-1} - int_0^1 t^{m-1} e^{-t} dt !
    # Let E_m = int_0^1 t^m e^{-t} dt: E_0 = 1 - e^{-1}, E_m = m E_{m-1} - e^{-1}.
    # Notice: I_m = m! Ein(1) + rat_m + rat2_m * e^{-1}!
    # So dividing by m! cancels Ein(1) to rank 1!Wait — what if we use a RATIONAL WEIGHT 1/(1+t) or (1-t)^k?
    # Just check Ein(1) numerical verification:
    Ein1 = mp.quad(lambda t: (1 - mp.exp(-t)) / t, [0, 1])
    I0 = mp.quad(lambda t: mp.exp(-t) * (-mp.log(t)), [0, 1])
    print(f"Ein(1) = {mp.nstr(Ein1, 25)}, I_0 = {mp.nstr(I0, 25)}, diff = {mp.nstr(abs(Ein1 - I0), 5)}", flush=True)
    print(f"gamma + e^(-1)*delta = {mp.nstr(GAMMA + DELTA / mp.e, 25)}", flush=True)


if __name__ == "__main__":
    experiment_5_gregory()
    experiment_6_gompertz_deep()
    experiment_7_rivoal_exact()
    experiment_8_ein_benchmark()
