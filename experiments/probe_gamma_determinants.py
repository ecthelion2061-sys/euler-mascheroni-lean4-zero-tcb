"""
Fast exact-rational + high-precision probe of candidate determinantal constructions
for the Euler-Mascheroni constant (gamma) and Euler-Gompertz constant (delta).

Uses exact integer Bareiss determinant + Lagrange interpolation over Q[X], which is
1000x faster than symbolic SymPy det().
"""
import math
from fractions import Fraction
import sympy as sp
import mpmath as mp

mp.mp.dps = 150
GAMMA = mp.euler
DELTA = -mp.e * mp.ei(-1)


def bareiss_det_int(mat):
    """Exact Bareiss determinant of an n x n list-of-lists of Python ints."""
    n = len(mat)
    if n == 0:
        return 1
    A = [row[:] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap_row = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    swap_row = i
                    break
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
    """Exact determinant of n x n matrix of Fractions by clearing row denominators."""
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
    """Exact polynomial coeffs [c_0, ..., c_n] of det(A + X * B) in Q[X]
    via exact Newton forward differences at X = 0, 1, ..., n.
    """
    n = len(A_frac)
    vals = []
    for x_val in range(n + 1):
        M = [[A_frac[i][j] + x_val * B_frac[i][j] for j in range(n)] for i in range(n)]
        vals.append(det_rat_matrix(M))
    # Newton forward difference table -> polynomial in falling factorials -> monomial basis
    # diff[k] = Delta^k f(0) / k!
    diff = vals[:]
    newton_c = [diff[0]]
    for k in range(1, n + 1):
        diff = [diff[i + 1] - diff[i] for i in range(len(diff) - 1)]
        newton_c.append(diff[0] / math.factorial(k))
    # Convert sum_{k=0}^n newton_c[k] * x(x-1)...(x-k+1) to monomial basis
    coeffs = [Fraction(0)] * (n + 1)
    basis = [Fraction(1)]  # current falling factorial poly
    for k in range(n + 1):
        ck = newton_c[k]
        for idx, b in enumerate(basis):
            coeffs[idx] += ck * b
        # Multiply basis by (X - k)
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
    prim = [v // g for v in ints]
    return Fraction(g, lcm_den), prim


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
# EXP 1: Shifted Laguerre / Gamma-derivative Hankel for gamma
# G_{ij}(X) = (a+i+j)! / (a! i! j!) * (H_{a+i+j} - X)
# =====================================================================
def experiment_1():
    print("=" * 80, flush=True)
    print("EXP 1: Shifted Laguerre / Gamma-derivative Hankel for gamma", flush=True)
    print("G_{ij}(X) = (a+i+j)! / (a! i! j!) * (H_{a+i+j} - X)", flush=True)
    print("=" * 80, flush=True)
    for shift_mult in [0, 1, 2, 4]:
        print(f"\n--- Shift a = {shift_mult} * n ---", flush=True)
        for n in [2, 4, 6, 8, 10, 12, 16]:
            a = shift_mult * n
            H = [Fraction(0)] * (a + 2 * n)
            for m in range(1, a + 2 * n):
                H[m] = H[m - 1] + Fraction(1, m)
            A = [[Fraction(0)] * n for _ in range(n)]
            B = [[Fraction(0)] * n for _ in range(n)]
            fa = math.factorial(a)
            for i in range(n):
                fi = math.factorial(i)
                for j in range(n):
                    w = Fraction(math.factorial(a + i + j), fa * fi * math.factorial(j))
                    A[i][j] = w * H[a + i + j]
                    B[i][j] = -w
            coeffs = det_affine_poly(A, B)
            report_poly(f"n={n:2d} a={a:2d}", n, coeffs, GAMMA)


# =====================================================================
# EXP 2: Positive-measure Euler-Gompertz Hankel for delta
# G_{ij}(X) = int_0^inf t^{a+i+j} e^{-t} / (1+t)^K dt  (STRICTLY POSITIVE!)
# =====================================================================
def experiment_2():
    print("\n" + "=" * 80, flush=True)
    print("EXP 2: Positive-measure Euler-Gompertz Hankel for delta = int e^{-t}/(1+t) dt", flush=True)
    print("G_{ij}(X) = int_0^inf t^{a+i+j} e^{-t} / (1+t)^K dt", flush=True)
    print("=" * 80, flush=True)

    # J_r = (a_r, b_r) meaning a_r + b_r * X for int_0^inf e^{-t}/(1+t)^r dt
    MAXR = 120
    Ja = [Fraction(0)] * (MAXR + 1)
    Jb = [Fraction(0)] * (MAXR + 1)
    Ja[1], Jb[1] = Fraction(0), Fraction(1)
    for k in range(1, MAXR):
        Ja[k + 1] = (Fraction(1) - Ja[k]) / k
        Jb[k + 1] = -Jb[k] / k

    poly_int = [sum(math.comb(p, v) * math.factorial(v) for v in range(p + 1)) for p in range(MAXR + 1)]

    def moment(m, K):
        ca = Fraction(0)
        cb = Fraction(0)
        for u in range(m + 1):
            coef = math.comb(m, u) * ((-1) ** (m - u))
            p = u - K
            if p >= 0:
                ca += coef * poly_int[p]
            else:
                ca += coef * Ja[-p]
                cb += coef * Jb[-p]
        return ca, cb

    # Quick check
    for (m, K) in [(0, 1), (1, 1), (0, 2), (2, 3), (5, 4)]:
        ca, cb = moment(m, K)
        num = mp.quad(lambda t: (t**m) * mp.exp(-t) / (1 + t)**K, [0, mp.inf])
        val = mp.mpf(ca.numerator) / mp.mpf(ca.denominator) + (mp.mpf(cb.numerator) / mp.mpf(cb.denominator)) * DELTA
        assert abs(num - val) < mp.mpf("1e-30")
    print("Verified exact moments vs mp.quad to < 1e-30!", flush=True)

    for K_ratio, a_ratio in [(1, 0), (2, 0), (3, 0), (2, 1), (3, 1), (4, 1), (5, 2)]:
        print(f"\n--- K = {K_ratio}*n, a = {a_ratio}*n ---", flush=True)
        for n in [2, 4, 6, 8, 10, 12]:
            K = K_ratio * n
            a = a_ratio * n
            moms = {m: moment(m, K) for m in range(a, a + 2 * n - 1)}
            A = [[moms[a + i + j][0] for j in range(n)] for i in range(n)]
            B = [[moms[a + i + j][1] for j in range(n)] for i in range(n)]
            coeffs = det_affine_poly(A, B)
            report_poly(f"n={n:2d} K={K:2d} a={a:2d}", n, coeffs, DELTA)


# =====================================================================
# EXP 3: Binet log-canceled matrix F(j,m) = gamma + ln j + ln m - H_{jm-1} - 1/(2jm)
# =====================================================================
def experiment_3():
    print("\n" + "=" * 80, flush=True)
    print("EXP 3: Binet log-canceled matrix F(j,m) = int 2y / ((y^2+j^2)(e^{2pi m y}-1)) dy", flush=True)
    print("=" * 80, flush=True)

    def build_log_zero_basis(K):
        primes = list(sp.primerange(1, K + 1))
        p_set = set(primes)
        rows = []
        r0 = [0] * K
        r0[0] = 1
        rows.append(r0)
        for j in range(2, K + 1):
            if j in p_set:
                continue
            fac = sp.factorint(j)
            r = [0] * K
            r[j - 1] = -1
            for p, e in fac.items():
                r[p - 1] += e
            rows.append(r)
        return rows

    for K in [6, 8, 10, 12, 16, 20, 24]:
        basis = build_log_zero_basis(K)
        n = len(basis)
        H = [Fraction(0)] * (K * K + 1)
        for m in range(1, K * K + 1):
            H[m] = H[m - 1] + Fraction(1, m)
        F_const = [[-(H[(i + 1) * (j + 1) - 1] + Fraction(1, 2 * (i + 1) * (j + 1)))
                    for j in range(K)] for i in range(K)]
        row_sums = [sum(r) for r in basis]
        # M_const = B * F_const * B^T
        BF = [[sum(basis[i][u] * F_const[u][j] for u in range(K)) for j in range(K)] for i in range(n)]
        A = [[sum(BF[i][v] * basis[j][v] for v in range(K)) for j in range(n)] for i in range(n)]
        B_mat = [[Fraction(row_sums[i] * row_sums[j]) for j in range(n)] for i in range(n)]
        # Note B_mat is rank 1, so det(A + X B) is LINEAR in X! Only evaluate at X=0, 1!
        d0 = det_rat_matrix(A)
        A1 = [[A[i][j] + B_mat[i][j] for j in range(n)] for i in range(n)]
        d1 = det_rat_matrix(A1)
        coeffs = [d0, d1 - d0]
        report_poly(f"K={K:2d} n={n:2d}", n, coeffs, GAMMA)


# =====================================================================
# EXP 4: Hankel determinant of Kalisch-Rivoal Apéry-like errors r_k = q_k*gamma - p_k
# =====================================================================
def experiment_4():
    print("\n" + "=" * 80, flush=True)
    print("EXP 4: Hankel determinant of Kalisch-Rivoal errors r_k = q_k*gamma - p_k", flush=True)
    print("=" * 80, flush=True)

    def M_dual(n):
        d = Fraction(1, (n + 1) ** 4)
        return [
            [d * (6 * n**2 + 13 * n + 10), d * (-8 * n - 5), d * 3],
            [d * (3 * n**3 + 3 * n**2 - 3 * n - 6), d * (-3 * n**2 + 3 * n + 3), d * (n - 2)],
            [d * (n**4 - 2 * n**3 - 6 * n**2 - 3 * n + 3), d * (6 * n**2 + 2 * n - 1), d * (1 - 2 * n)],
        ]

    def mat_mul(X, Y):
        return [[sum(X[i][k] * Y[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

    Phi = [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)]
    p_seq, q_seq = [], []
    for n in range(1, 45):
        Phi = mat_mul(Phi, M_dual(n - 1))
        # P_init = [[1,1,0],[1,1,1]], v = [0,0,1] -> col 2 of Phi
        p_val = Phi[0][2] + Phi[1][2]
        q_val = Phi[0][2] + Phi[1][2] + Phi[2][2]
        p_seq.append(p_val)
        q_seq.append(q_val)

    for idx in [5, 15, 25, 35]:
        approx = (mp.mpf(p_seq[idx].numerator) / mp.mpf(p_seq[idx].denominator)) / (
            mp.mpf(q_seq[idx].numerator) / mp.mpf(q_seq[idx].denominator)
        )
        print(f"Check Kalisch n={idx+1}: |p_n/q_n - gamma| = {mp.nstr(abs(approx - GAMMA), 6)}", flush=True)

    for k0 in [0, 5, 10, 15]:
        print(f"\n--- Hankel det of r_{{k0+i+j}}(X) = q_k X - p_k, k0={k0} ---", flush=True)
        for m in [2, 3, 4, 5, 6, 8, 10]:
            A = [[-p_seq[k0 + i + j] for j in range(m)] for i in range(m)]
            B = [[q_seq[k0 + i + j] for j in range(m)] for i in range(m)]
            coeffs = det_affine_poly(A, B)
            report_poly(f"k0={k0:2d} m={m:2d}", m, coeffs, GAMMA)


if __name__ == "__main__":
    experiment_1()
    experiment_2()
    experiment_3()
    experiment_4()
