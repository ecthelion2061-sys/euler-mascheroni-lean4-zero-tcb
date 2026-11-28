import math
import sys
import time
from fractions import Fraction
import mpmath as mp
import flint

sys.stdout.reconfigure(encoding="utf-8")
mp.mp.dps = 220

GAMMA_MP = mp.euler
DELTA_MP = mp.exp(1) * (-mp.ei(-1))  # Euler-Gompertz delta = int_0^inf e^{-t}/(1+t) dt


def frac_matrix_det_poly(mat_a, mat_b):
    """
    Given n x n matrices of Fractions mat_a, mat_b representing M(X) = A + B * X,
    compute exact det(A + B * X) as a flint.fmpq_poly (and its primitive integer poly).
    Uses row LCM clearing -> flint.fmpz_mat determinant evaluated at X = 0..n -> Newton interpolation,
    or directly flint.fmpz_poly interpolation over Q!
    """
    n = len(mat_a)
    # Clear row denominators
    row_lcms = []
    int_a = [[0] * n for _ in range(n)]
    int_b = [[0] * n for _ in range(n)]
    for i in range(n):
        L = 1
        for j in range(n):
            L = math.lcm(L, mat_a[i][j].denominator)
            L = math.lcm(L, mat_b[i][j].denominator)
        row_lcms.append(L)
        for j in range(n):
            int_a[i][j] = mat_a[i][j].numerator * (L // mat_a[i][j].denominator)
            int_b[i][j] = mat_b[i][j].numerator * (L // mat_b[i][j].denominator)

    # Determine actual max degree = number of rows with any nonzero b
    deg_bound = sum(1 for i in range(n) if any(int_b[i][j] != 0 for j in range(n)))
    # Evaluate det(int_a + k * int_b) for k = 0, 1, ..., deg_bound using flint.fmpz_mat
    vals = []
    for k in range(deg_bound + 1):
        M = flint.fmpz_mat([[int_a[i][j] + k * int_b[i][j] for j in range(n)] for i in range(n)])
        vals.append(int(M.det()))

    # Exact Newton forward difference -> monomial coefficients in Q[X]
    # f(x) = sum_{d=0}^D (Delta^d vals[0] / d!) * x(x-1)...(x-d+1)
    diffs = list(vals)
    newton = [diffs[0]]
    for d in range(1, deg_bound + 1):
        diffs = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
        newton.append(diffs[0])

    # Build poly = sum newton[d]/d! * falling_fact(x, d) using exact Fractions
    # To stay pure integer: multiply by deg_bound! first
    Dfac = math.factorial(deg_bound)
    coeffs_int = [0] * (deg_bound + 1)
    ff = [1]  # falling factorial poly in X
    for d in range(deg_bound + 1):
        scale = newton[d] * (Dfac // math.factorial(d))
        for p_idx, c in enumerate(ff):
            coeffs_int[p_idx] += scale * c
        # multiply ff by (X - d)
        new_ff = [0] * (len(ff) + 1)
        for p_idx, c in enumerate(ff):
            new_ff[p_idx] -= d * c
            new_ff[p_idx + 1] += c
        ff = new_ff

    # Trim leading zeros
    while len(coeffs_int) > 1 and coeffs_int[-1] == 0:
        coeffs_int.pop()

    # Exact rational poly is coeffs_int / (Dfac * prod(row_lcms))
    prod_lcm = 1
    for L in row_lcms:
        prod_lcm *= L
    denom_total = Dfac * prod_lcm

    # Primitive integer poly P(X) = coeffs_int / gcd(coeffs_int)
    g = 0
    for c in coeffs_int:
        g = math.gcd(g, abs(c))
    if g == 0:
        return None  # identically zero determinant!
    prim = [c // g for c in coeffs_int]
    # True content of det(A + B*X) is g / denom_total
    # log(1 / content) = log(denom_total) - log(g)
    log_inv_cont = float(mp.log(denom_total) - mp.log(g))

    # Evaluate prim(GAMMA_MP) using Horner
    val_prim = mp.mpf(0)
    for c in reversed(prim):
        val_prim = val_prim * GAMMA_MP + mp.mpf(c)

    # Also log |det(A + B*gamma)| = log |val_prim| - log_inv_cont
    if val_prim == 0:
        log_prim = float("-inf")
        log_det = float("-inf")
    else:
        log_prim = float(mp.log(abs(val_prim)))
        log_det = log_prim - log_inv_cont

    return {
        "deg": len(prim) - 1,
        "log_det": log_det,
        "log_inv_cont": log_inv_cont,
        "log_prim": log_prim,
    }


def harmonic_list(N):
    H = [Fraction(0)] * (N + 1)
    for k in range(1, N + 1):
        H[k] = H[k - 1] + Fraction(1, k)
    return H


# ============================================================================
# EXP 10: True 2D (n, m) Fischler-Lai-Sprang-Zudilin Hypergeometric Hankel Lift
# ============================================================================
def run_exp10():
    print("\n================ EXP 10A: Aptekarev (1010.1420 Prop 1) Fixed-n Hankel L_n(t^{i+j}) ================")
    print("L_n(P) = sum_{k=0}^n C(n,k)^2 (n+k)! [ P'(k) + (H_{n+k} - 2 H_k + 2 H_{n-k} - X) P(k) ]")
    H = harmonic_list(60)
    for n in [4, 6, 8, 10, 12]:
        ck = [math.comb(n, k) ** 2 * math.factorial(n + k) for k in range(n + 1)]
        vk_a = [H[n + k] - 2 * H[k] + 2 * H[n - k] for k in range(n + 1)]
        for m in [2, n // 2, n, n + 1]:
            if m < 2 or m > 2 * n + 2:
                continue
            A = [[Fraction(0)] * m for _ in range(m)]
            B = [[Fraction(0)] * m for _ in range(m)]
            for i in range(m):
                for j in range(m):
                    s = i + j
                    sa = Fraction(0)
                    sb = Fraction(0)
                    for k in range(n + 1):
                        pk = k ** s
                        dpk = s * (k ** (s - 1)) if s >= 1 else 0
                        sa += ck[k] * (dpk + vk_a[k] * pk)
                        sb += ck[k] * (-pk)
                    A[i][j] = sa
                    B[i][j] = sb
            res = frac_matrix_det_poly(A, B)
            if res is None:
                print(f"  n={n:2d}, m={m:2d}: DET == 0")
            else:
                print(
                    f"  n={n:2d}, m={m:2d}, deg={res['deg']:2d} | "
                    f"log|det|/m^2={res['log_det']/(m*m):+8.4f} | "
                    f"log(1/cont)/m^2={res['log_inv_cont']/(m*m):+8.4f} | "
                    f"rho=log|P(g)|/m^2={res['log_prim']/(m*m):+8.4f}"
                )

    print("\n================ EXP 10B: Hessami Pilehrood 2nd-order (1010.1420 Sec 3) Fixed-n Hankel ================")
    print("L_n(P) = sum_{k=0}^n C(n,k)^2 k! [ P'(k) + (2 H_{n-k} - H_k - X) P(k) ]")
    for n in [4, 6, 8, 10, 12]:
        ck = [math.comb(n, k) ** 2 * math.factorial(k) for k in range(n + 1)]
        vk_a = [2 * H[n - k] - H[k] for k in range(n + 1)]
        for m in [2, n // 2, n, n + 1]:
            if m < 2:
                continue
            A = [[Fraction(0)] * m for _ in range(m)]
            B = [[Fraction(0)] * m for _ in range(m)]
            for i in range(m):
                for j in range(m):
                    s = i + j
                    sa = Fraction(0)
                    sb = Fraction(0)
                    for k in range(n + 1):
                        pk = k ** s
                        dpk = s * (k ** (s - 1)) if s >= 1 else 0
                        sa += ck[k] * (dpk + vk_a[k] * pk)
                        sb += ck[k] * (-pk)
                    A[i][j] = sa
                    B[i][j] = sb
            res = frac_matrix_det_poly(A, B)
            if res is None:
                print(f"  n={n:2d}, m={m:2d}: DET == 0")
            else:
                print(
                    f"  n={n:2d}, m={m:2d}, deg={res['deg']:2d} | "
                    f"log|det|/m^2={res['log_det']/(m*m):+8.4f} | "
                    f"log(1/cont)/m^2={res['log_inv_cont']/(m*m):+8.4f} | "
                    f"rho=log|P(g)|/m^2={res['log_prim']/(m*m):+8.4f}"
                )


# ============================================================================
# EXP 11: Loewner Matrices L_F[R, Q] for Gamma-quotient functions with gamma on diagonal!
# ============================================================================
def build_loewner(R, Q, f_val, fp_a, fp_b):
    """
    F(t) = f_val(t) in Q
    F'(t) = fp_a(t) + fp_b(t) * X
    L_F[t, t'] = (F(t') - F(t))/(t' - t) if t != t', else F'(t)
    """
    n = len(R)
    assert len(Q) == n
    A = [[Fraction(0)] * n for _ in range(n)]
    B = [[Fraction(0)] * n for _ in range(n)]
    for i, t in enumerate(R):
        for j, tp in enumerate(Q):
            if t == tp:
                A[i][j] = fp_a(t)
                B[i][j] = fp_b(t)
            else:
                A[i][j] = (f_val(tp) - f_val(t)) / (tp - t)
                B[i][j] = Fraction(0)
    return A, B


def run_exp11():
    H = harmonic_list(120)
    fac = [math.factorial(k) for k in range(120)]

    families = [
        (
            "11A: F(z) = 1/Gamma(z+1)",
            lambda t: Fraction(1, fac[t]),
            lambda t: Fraction(-H[t], fac[t]),
            lambda t: Fraction(1, fac[t]),
        ),
        (
            "11B: F(z) = Gamma(z+1)",
            lambda t: Fraction(fac[t], 1),
            lambda t: fac[t] * H[t],
            lambda t: Fraction(-fac[t], 1),
        ),
        (
            "11C: F(z) = 1/Gamma(z+1)^2",
            lambda t: Fraction(1, fac[t] ** 2),
            lambda t: Fraction(-2 * H[t], fac[t] ** 2),
            lambda t: Fraction(2, fac[t] ** 2),
        ),
        (
            "11D: F(z) = Gamma(z+1)/Gamma(2z+1)",
            lambda t: Fraction(fac[t], fac[2 * t]),
            lambda t: Fraction(fac[t], fac[2 * t]) * (H[t] - 2 * H[2 * t]),
            lambda t: Fraction(fac[t], fac[2 * t]),
        ),
        (
            "11E: F(z) = Gamma(z+1)^2/Gamma(3z+1)",
            lambda t: Fraction(fac[t] ** 2, fac[3 * t]),
            lambda t: Fraction(fac[t] ** 2, fac[3 * t]) * (2 * H[t] - 3 * H[3 * t]),
            lambda t: Fraction(fac[t] ** 2, fac[3 * t]),
        ),
    ]

    for name, fv, fpa, fpb in families:
        print(f"\n================ EXP {name} ================")
        for alpha_label, alpha in [("sq (c=0)", 0.0), ("alt c=0.5", 0.25), ("alt c=1.0", 0.5), ("alt c=2.0", 1.0)]:
            for r in [6, 10, 14, 18]:
                m = int(round(alpha * r))
                N = r + m
                if r + 2 * m >= 38 and "3z" in name:
                    continue
                if r + 2 * m >= 58 and "2z" in name:
                    continue
                C = list(range(r))
                Xp = [r + 2 * i for i in range(m)]
                Yp = [r + 2 * i + 1 for i in range(m)]
                R = C + Xp
                Q = C + Yp
                A, B = build_loewner(R, Q, fv, fpa, fpb)
                res = frac_matrix_det_poly(A, B)
                if res is None:
                    print(f"  {alpha_label:10s} r={r:2d} m={m:2d} N={N:2d}: DET == 0")
                else:
                    print(
                        f"  {alpha_label:10s} r={r:2d} m={m:2d} N={N:2d} deg={res['deg']:2d} | "
                        f"log|det|/N^2={res['log_det']/(N*N):+8.4f} | "
                        f"log(1/cont)/N^2={res['log_inv_cont']/(N*N):+8.4f} | "
                        f"rho=log|P(g)|/N^2={res['log_prim']/(N*N):+8.4f}"
                    )


# ============================================================================
# EXP 12: Positive-Definite Aptekarev Double Integral & 2-Param Brown Gram Matrix!
# ============================================================================
def compute_aptekarev_double_integral_exact(a, b, c, d, e, H):
    """
    Compute I(a,b,c,d,e) = int_0^inf int_0^inf x^a y^b (x-1)^c e^{-x} / ((1+y)^d (1+xy)^e) dx dy
    Wait: integrate y first!
    For fixed x > 0, J(x) = int_0^inf y^b / ((1+y)^d (1+xy)^e) dy
    Requires b >= 0, d+e >= b+2.
    Using partial fractions in y (exact rational function of x):
      y^b / ((1+y)^d (1+xy)^e) = sum_{r=1}^d A_r(x)/(1+y)^r + sum_{s=1}^e B_s(x)/(1+xy)^s
    where A_r(x), B_s(x) are rational functions of x with poles ONLY at x=1 (and x=0).
    Integrating y from 0 to inf:
      int_0^inf (A_1/(1+y) + B_1/(1+xy)) dy: note A_1(x) + B_1(x)/x = 0 (since integrand is O(y^{-2})),
      so int_0^inf A_1(x)*(1/(1+y) - x/(1+xy)) dy = A_1(x) * ln(x) !!
      And for r >= 2: int_0^inf 1/(1+y)^r dy = 1/(r-1),
      for s >= 2: int_0^inf 1/(1+xy)^s dy = 1/(x*(s-1))!
    When c is large enough so (x-1)^c * A_r(x) and (x-1)^c * B_s(x) are polynomials in x (with x^a cancelling any 1/x^k),
    integrating against x^a e^{-x} dx gives EXACT (rat_part, gamma_coeff) in Q + Q*gamma!
    """
    # Use sympy for exact partial fraction in y? No, direct exact Taylor/Laurent formula in u = x - 1 is instant!
    # Wait: substitute y = t/(1-t) or expand directly via exact binomials:
    # Let's use exact series / partial fractions via direct linear algebra over Q(x) or formula:
    # Actually: substitute u = 1+y (so y = u-1, 1+xy = 1 + x(u-1) = (1-x) + x*u)!
    # Let z = 1 - x (so x = 1 - z, 1+xy = z + x*u).
    # We want partial fraction of (u-1)^b / (u^d (z + x*u)^e):
    # Pole at u = 0: expand (u-1)^b * (z + x*u)^{-e} = sum_{j=0}^{d-1} c_j u^j + O(u^d)
    #   Then A_{d-j}(x) = c_j (for j=0..d-1), so A_1(x) = c_{d-1}.
    # Pole at u = -z/x (i.e. w = 1+xy = z + x*u = 0, so u = (w - z)/x):
    #   u - 1 = (w - z - x)/x = (w - 1)/x.
    #   So (u-1)^b / u^d = x^{d-b} * (w - 1)^b / (w - z)^d.
    #   Expand in w around w=0: x^{d-b} * (w-1)^b * (-z)^{-d} * (1 - w/z)^{-d} = sum_{k=0}^{e-1} d_k w^k + O(w^e)
    #   Then B_{e-k}(x) = d_k (for k=0..e-1), so B_1(x) = d_{e-1}.
    # CHECK: int_0^inf 1/(1+y)^r dy = 1/(r-1) for r>=2; int_0^inf 1/(1+xy)^s dy = 1/(x*(s-1)) for s>=2.
    # And A_1(x) * ln(x) for r=1, s=1!
    # Notice ALL terms are explicit sums of x^p * (x-1)^q!!
    # Let's represent polynomials in x as dicts {power: Fraction}!
    # Note z = 1 - x = -(x-1), so (x-1)^c / z^m = (-1)^m (x-1)^{c-m}!
    # We need c >= max(e + d - 1) so c - m >= 0 for all terms!
    assert d + e >= b + 2
    # Wait: max power of 1/z in A_r: (z + x*u)^{-e} = z^{-e} (1 + (x/z) u)^{-e}
    # coeff of u^j is z^{-e-j} x^j (-1)^j C(e+j-1, j).
    # Multiplied by (u-1)^b = sum_{p=0}^b C(b, p) (-1)^{b-p} u^p:
    # c_j = sum_{p=0}^{min(b, j)} C(b, p) (-1)^{b-p} * (-1)^{j-p} C(e+j-p-1, j-p) x^{j-p} z^{-e-(j-p)}
    # Notice power of 1/z is at most e + d - 1!
    # Similarly in B_s: (-z)^{-d} (1 - w/z)^{-d} = (-1)^d z^{-d} sum_q C(d+q-1, q) z^{-q} w^q
    # Multiplied by x^{d-b} (w-1)^b: max power of 1/z is d + e - 1!
    # And B_s / x for s>=2 has x^{d-b-1}, so need a + d - b - 1 >= 0!
    assert c >= d + e - 1, f"Need c >= d+e-1, got c={c}, d+e-1={d+e-1}"
    assert a + d - b - 1 >= 0, f"Need a+d-b-1 >= 0"

    # Helper: add coeff * x^px * (x-1)^pz into poly dict {deg_x: Fraction}
    def add_term(poly, coeff, px, pz):
        if coeff == 0:
            return
        assert px >= 0 and pz >= 0
        for k in range(pz + 1):
            # (x-1)^pz = sum C(pz, k) (-1)^{pz-k} x^k
            c_k = coeff * math.comb(pz, k) * ((-1) ** (pz - k))
            deg = px + k
            poly[deg] = poly.get(deg, Fraction(0)) + c_k

    # 1. Compute poly_ln(x) = x^a * (x-1)^c * A_1(x)  (where A_1 = c_{d-1})
    poly_ln = {}
    j = d - 1
    for p in range(min(b, j) + 1):
        m = j - p
        # c_j term: C(b, p) (-1)^{b-p} (-1)^m C(e+m-1, m) x^m z^{-(e+m)}
        # z = -(x-1) => z^{-(e+m)} = (-1)^{e+m} (x-1)^{-(e+m)}
        sign = (-1) ** (b - p + m + e + m)
        coeff = Fraction(sign * math.comb(b, p) * math.comb(e + m - 1, m))
        add_term(poly_ln, coeff, a + m, c - e - m)

    # 2. Compute poly_rat(x) = x^a * (x-1)^c * (sum_{r=2}^d A_r(x)/(r-1) + sum_{s=2}^e B_s(x)/(x*(s-1)))
    poly_rat = {}
    for r in range(2, d + 1):
        j = d - r
        for p in range(min(b, j) + 1):
            m = j - p
            sign = (-1) ** (b - p + m + e + m)
            coeff = Fraction(sign * math.comb(b, p) * math.comb(e + m - 1, m), r - 1)
            add_term(poly_rat, coeff, a + m, c - e - m)

    for s in range(2, e + 1):
        k = e - s
        for p in range(min(b, k) + 1):
            q = k - p
            # d_k term: x^{d-b} * C(b, p) (-1)^{b-p} * (-1)^d z^{-d} * C(d+q-1, q) z^{-q}
            # Divided by x*(s-1) => x^{d-b-1}
            # z^{-(d+q)} = (-1)^{d+q} (x-1)^{-(d+q)}
            sign = (-1) ** (b - p + d + d + q)
            coeff = Fraction(sign * math.comb(b, p) * math.comb(d + q - 1, q), s - 1)
            add_term(poly_rat, coeff, a + d - b - 1, c - d - q)

    # Integrate against e^{-x} dx:
    # int_0^inf x^k e^{-x} dx = k!
    # int_0^inf x^k ln(x) e^{-x} dx = k! (H_k - gamma)
    rat_part = Fraction(0)
    gam_coeff = Fraction(0)
    for k, coeff in poly_rat.items():
        if coeff != 0:
            rat_part += coeff * math.factorial(k)
    for k, coeff in poly_ln.items():
        if coeff != 0:
            kf = math.factorial(k)
            rat_part += coeff * kf * H[k]
            gam_coeff -= coeff * kf

    return rat_part, gam_coeff


def run_exp12():
    print("\n================ EXP 12A: Positive-Definite Aptekarev Double Integral Hankel ================")
    print("I_k = int_0^inf int_0^inf [x y (x-1)^2 / ((1+y)(1+xy))]^k * (x-1)^2 e^{-x} / ((1+y)(1+xy)) dx dy")
    H = harmonic_list(100)
    # First verify against Hessami Pilehrood E_n = I(n, n, 2n+1, n+1, n+1) = p_n - q_n * gamma!
    for n_chk in range(4):
        rp, gc = compute_aptekarev_double_integral_exact(n_chk, n_chk, 2 * n_chk + 1, n_chk + 1, n_chk + 1, H)
        print(f"  Verify E_{n_chk}: rat={rp}, gam_coeff={gc} (expect p={ [0,2,31,648][n_chk] if n_chk<3 else '?' }, -q={ [-1,-3,-50][n_chk] if n_chk<3 else '?' })")

    # Now compute positive-definite sequence I_k = I(k, k, 2k+2, k+1, k+1)
    max_m = 12
    Ik = []
    for k in range(2 * max_m):
        rp, gc = compute_aptekarev_double_integral_exact(k, k, 2 * k + 2, k + 1, k + 1, H)
        Ik.append((rp, gc))
        if k < 5:
            val = float(mp.mpf(rp.numerator) / rp.denominator + mp.mpf(gc.numerator) / gc.denominator * GAMMA_MP)
            print(f"  I_{k} = {rp} + ({gc})*gamma  ~ {val:.6e}")

    for m in [2, 3, 4, 5, 6, 8, 10, 12]:
        A = [[Ik[i + j][0] for j in range(m)] for i in range(m)]
        B = [[Ik[i + j][1] for j in range(m)] for i in range(m)]
        res = frac_matrix_det_poly(A, B)
        print(
            f"  m={m:2d}, deg={res['deg']:2d} | "
            f"log|det|/m^2={res['log_det']/(m*m):+8.4f} | "
            f"log(1/cont)/m^2={res['log_inv_cont']/(m*m):+8.4f} | "
            f"rho=log|P(g)|/m^2={res['log_prim']/(m*m):+8.4f}"
        )

    print("\n================ EXP 12B: Francis Brown 2-Param Mellin Gram Matrix for gamma ================")
    print("Basis f1 = y(x-1)/(1+xy), f2 = x(x-1)/(1+y); weight w = (x-1)^2 e^{-x}/((1+y)(1+xy))")
    # f1^a f2^b w = x^b y^a (x-1)^{a+b+2} e^{-x} / ((1+y)^{b+1} (1+xy)^{a+1})
    # Check constraints: d=b+1, e=a+1, d+e-1 = a+b+1 <= c = a+b+2! OK!
    # Check a_x + d - b_y - 1 = b + (b+1) - a - 1 = 2b - a! Wait: need 2b >= a, so use symmetric basis
    # OR better: f1 = x(x-1)/(1+y), f2 = x*y*(x-1)^2/((1+y)(1+xy))!
    # Check f1^a f2^b w = x^{a+b} y^b (x-1)^{a+2b+2} / ((1+y)^{a+b+1} (1+xy)^{b+1}):
    #   d+e-1 = a+2b+1 <= c = a+2b+2 (ALWAYS!)
    #   a_x + d - b_y - 1 = (a+b) + (a+b+1) - b - 1 = 2a + b >= 0 (ALWAYS!)
    #   d + e = a + 2b + 2 >= b + 2 (ALWAYS!)
    print("Using ALWAYS-VALID positive pair: f1 = x(x-1)^2/((1+y)(1+xy)), f2 = y(x-1)^2/((1+y)(1+xy))? Wait check:")
    print("Using f1 = x(x-1)/(1+y), f2 = xy(x-1)^2/((1+y)(1+xy)) with w = (x-1)^2 e^{-x}/((1+y)(1+xy))")
    cache = {}
    def get_I(a, b):
        if (a, b) not in cache:
            cache[(a, b)] = compute_aptekarev_double_integral_exact(
                a + b, b, a + 2 * b + 2, a + b + 1, b + 1, H
            )
        return cache[(a, b)]

    for deg_n in [2, 3, 4]:
        # Rectangular basis {(i, j) : 0 <= i, j < deg_n}
        basis = [(i, j) for i in range(deg_n) for j in range(deg_n)]
        N = len(basis)
        A = [[Fraction(0)] * N for _ in range(N)]
        B = [[Fraction(0)] * N for _ in range(N)]
        for r_idx, (a1, b1) in enumerate(basis):
            for c_idx, (a2, b2) in enumerate(basis):
                rp, gc = get_I(a1 + a2, b1 + b2)
                A[r_idx][c_idx] = rp
                B[r_idx][c_idx] = gc
        res = frac_matrix_det_poly(A, B)
        print(
            f"  2-param rec n={deg_n} (N={N:2d}), deg={res['deg']:2d} | "
            f"log|det|/N^2={res['log_det']/(N*N):+8.4f} | "
            f"log(1/cont)/N^2={res['log_inv_cont']/(N*N):+8.4f} | "
            f"rho=log|P(g)|/N^2={res['log_prim']/(N*N):+8.4f}"
        )


# ============================================================================
# EXP 13: Aptekarev Simultaneous (gamma, delta) Recurrence (0902.1768 Thm 1)
#         Wait: l_n = u_n*delta - v_n*gamma + w_n ~ n^{5/4} / (4^n * e^{sqrt(2n)}) with u_n,v_n,w_n in Z!
#         Check Hankel det of l_n (bivariate poly in gamma, delta) & check if we can inspect its behavior!
# ============================================================================
def run_exp13():
    print("\n================ EXP 13: Aptekarev (0902.1768 Thm 1) Simultaneous (gamma, delta) Forms ================")
    u = [-2, 7, 558]
    v = [-1, -22, -1518]
    w = [0, -17, -1209]
    for n in range(2, 30):
        # (16n+1)(16n-15) u_{n+1} = (16n-15)(256n^3+528n^2+352n+73) u_n
        #   - (16n+17)(128n^3+40n^2-82n-45) u_{n-1} + n^2(16n+17)(16n+1) u_{n-2}
        lhs = (16 * n + 1) * (16 * n - 15)
        c0 = (16 * n - 15) * (256 * n**3 + 528 * n**2 + 352 * n + 73)
        c1 = -(16 * n + 17) * (128 * n**3 + 40 * n**2 - 82 * n - 45)
        c2 = n**2 * (16 * n + 17) * (16 * n + 1)
        for seq in (u, v, w):
            num = c0 * seq[n] + c1 * seq[n - 1] + c2 * seq[n - 2]
            assert num % lhs == 0, f"Not integer at n={n}!"
            seq.append(num // lhs)

    for n in [0, 1, 2, 5, 10, 15, 20]:
        ln_val = mp.mpf(u[n]) * DELTA_MP - mp.mpf(v[n]) * GAMMA_MP + mp.mpf(w[n])
        print(f"  n={n:2d}: |l_n| = {float(abs(ln_val)):.4e}, log|l_n|={float(mp.log(abs(ln_val))):+8.3f}, log|u_n|={float(mp.log(abs(u[n]))):+8.3f}")

    # Check Hankel determinant of l_n = u_n*delta - v_n*gamma + w_n (already pure integers, content >= 1!)
    # Wait: if we fix delta = DELTA_MP (or evaluate at (gamma, delta)), how tiny is det_{0<=i,j<m}[l_{i+j}]?
    # Note: l_n satisfies a 3rd-order recurrence, so is Hankel det nonzero? YES, coefficients depend on n!
    for m in [2, 3, 4, 5, 6, 8, 10, 12]:
        # Evaluate numerical det(l_{i+j}) at high precision
        M = mp.matrix([[mp.mpf(u[i + j]) * DELTA_MP - mp.mpf(v[i + j]) * GAMMA_MP + mp.mpf(w[i + j]) for j in range(m)] for i in range(m)])
        det_val = abs(mp.det(M))
        print(f"  Hankel det(l_{{i+j}}) m={m:2d}: |det| = {mp.nstr(det_val, 6)}, log|det|/m^2 = {float(mp.log(det_val))/(m*m):+8.4f}")


if __name__ == "__main__":
    t0 = time.time()
    run_exp10()
    run_exp11()
    run_exp12()
    run_exp13()
    print(f"\nTotal elapsed: {time.time() - t0:.2f}s")
