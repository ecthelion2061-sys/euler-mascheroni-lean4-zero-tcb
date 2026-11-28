import math
import sys
import time
from fractions import Fraction
import mpmath as mp
import flint

sys.stdout.reconfigure(encoding="utf-8")
mp.mp.dps = 220
GAMMA_MP = mp.euler
DELTA_MP = mp.exp(1) * (-mp.ei(-1))


def harmonic_list(N):
    H = [Fraction(0)] * (N + 1)
    for k in range(1, N + 1):
        H[k] = H[k - 1] + Fraction(1, k)
    return H


def frac_matrix_det_poly(mat_a, mat_b, xi=GAMMA_MP):
    n = len(mat_a)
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

    deg_bound = sum(1 for i in range(n) if any(int_b[i][j] != 0 for j in range(n)))
    vals = []
    for k in range(deg_bound + 1):
        M = flint.fmpz_mat([[int_a[i][j] + k * int_b[i][j] for j in range(n)] for i in range(n)])
        vals.append(int(M.det()))

    diffs = list(vals)
    newton = [diffs[0]]
    for d in range(1, deg_bound + 1):
        diffs = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
        newton.append(diffs[0])

    Dfac = math.factorial(deg_bound)
    coeffs_int = [0] * (deg_bound + 1)
    ff = [1]
    for d in range(deg_bound + 1):
        scale = newton[d] * (Dfac // math.factorial(d))
        for p_idx, c in enumerate(ff):
            coeffs_int[p_idx] += scale * c
        new_ff = [0] * (len(ff) + 1)
        for p_idx, c in enumerate(ff):
            new_ff[p_idx] -= d * c
            new_ff[p_idx + 1] += c
        ff = new_ff

    while len(coeffs_int) > 1 and coeffs_int[-1] == 0:
        coeffs_int.pop()

    prod_lcm = 1
    for L in row_lcms:
        prod_lcm *= L
    denom_total = Dfac * prod_lcm

    g = 0
    for c in coeffs_int:
        g = math.gcd(g, abs(c))
    if g == 0:
        return None
    prim = [c // g for c in coeffs_int]
    log_inv_cont = float(mp.log(denom_total) - mp.log(g))

    val_prim = mp.mpf(0)
    for c in reversed(prim):
        val_prim = val_prim * xi + mp.mpf(c)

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
        "prim": prim,
    }


def compute_aptekarev_exact_verified(a, b, c, d, e, H):
    """
    EXACT formula for
      I(a,b,c,d,e) = int_0^inf int_0^inf x^a y^b (x-1)^c e^{-x} / ((1+y)^d (1+xy)^e) dx dy
    Derivation (checked carefully!):
      Substitute u = 1+y (y = u-1, u in [1, inf)), z = 1 - x = -(x-1), so 1+xy = z + x*u.
      Partial fraction of R(u) = (u-1)^b / (u^d (z + x*u)^e):
        R(u) = sum_{r=1}^d A_r / u^r + sum_{s=1}^e B_s / (z + x*u)^s
      Since u in [1, inf):
        int_1^inf (A_1/u + B_1/(z+x*u)) du = [A_1 ln(u) + (B_1/x) ln(z+x*u)]_1^inf.
        Since R(u) = O(u^{-2}), A_1 + B_1/x = 0, so B_1 = -x A_1.
        Thus int_1^inf = [A_1 ln(u/(z+x*u))]_1^inf = A_1 (ln(1/x) - ln(1/(z+x))) = -A_1 ln(x) !! (since z+x = 1!)
        For r >= 2: int_1^inf du / u^r = 1/(r-1).
        For s >= 2: int_1^inf du / (z+x*u)^s = [-1/(x(s-1)(z+x*u)^{s-1})]_1^inf = 1/(x(s-1))  (since z+x*1 = 1!!).
      WAIT A SECOND! Look at the pole w = z + x*u = 0:
        u = (w - z)/x, so u - 1 = (w - 1)/x.
        Wait: the coefficient B_{e-k} of 1/w^{e-k} in R(u) = x^{d-b} (w-1)^b / ((w-z)^d w^e)
        is [w^k] ( x^{d-b} (w-1)^b (w-z)^{-d} ) !!
        Check: (w-1)^b = sum_{p=0}^b C(b,p) (-1)^{b-p} w^p.
               (w-z)^{-d} = (-z)^{-d} (1 - w/z)^{-d} = (-1)^d z^{-d} sum_{q>=0} C(d+q-1, q) z^{-q} w^q.
        WAIT: in previous code we had (-1)^{b-p + d + d + q} which is (-1)^{b-p+q}.
        Check for a=1,b=1,c=3,d=2,e=2:
          Wait: int_1^inf du / (z + xu)^s has u=1 => z + x = 1, so integral is 1/(x*(s-1))!
          Let's check A_r too!
          A_{d-j} = [u^j] ( (u-1)^b (z + xu)^{-e} )
                  = sum_{p=0}^{min(b,j)} C(b,p) (-1)^{b-p} * z^{-e} C(e+m-1, m) (-x/z)^m  (where m = j - p)
                  = sum_p C(b,p) (-1)^{b-p+m} C(e+m-1, m) x^m z^{-(e+m)}
          Substitute z = -(x-1) => z^{-(e+m)} = (-1)^{e+m} (x-1)^{-(e+m)}!
          Total sign for A_{d-j}: (-1)^{b-p+m+e+m} = (-1)^{b-p+e}!
          AND for A_1 ln(x), remember the integral is -A_1 ln(x)!! (MINUS SIGN!)
          Now check B_{e-k}:
          B_{e-k} = [w^k] ( x^{d-b} (w-1)^b (-z)^{-d} (1 - w/z)^{-d} )
                  = sum_{p=0}^{min(b,k)} x^{d-b} C(b,p) (-1)^{b-p} (-1)^d C(d+q-1, q) z^{-(d+q)}  (where q = k - p)
          Substitute z = -(x-1) => z^{-(d+q)} = (-1)^{d+q} (x-1)^{-(d+q)}!
          Total sign for B_{e-k}: (-1)^{b-p+d+d+q} = (-1)^{b-p+q}!
    """
    assert d + e >= b + 2
    assert c >= d + e - 1
    assert a + d - b - 1 >= 0

    def add_term(poly, coeff, px, pz):
        if coeff == 0:
            return
        for k in range(pz + 1):
            c_k = coeff * math.comb(pz, k) * ((-1) ** (pz - k))
            deg = px + k
            poly[deg] = poly.get(deg, Fraction(0)) + c_k

    # 1. -A_1(x) * ln(x)
    poly_ln = {}
    j = d - 1
    for p in range(min(b, j) + 1):
        m = j - p
        sign = -((-1) ** (b - p + e))  # MINUS from int_1^inf = -A_1 ln(x)!
        coeff = Fraction(sign * math.comb(b, p) * math.comb(e + m - 1, m))
        add_term(poly_ln, coeff, a + m, c - e - m)

    # 2. Rational parts: sum_{r=2}^d A_r/(r-1) + sum_{s=2}^e B_s/(x*(s-1))
    poly_rat = {}
    for r in range(2, d + 1):
        j = d - r
        for p in range(min(b, j) + 1):
            m = j - p
            sign = (-1) ** (b - p + e)
            coeff = Fraction(sign * math.comb(b, p) * math.comb(e + m - 1, m), r - 1)
            add_term(poly_rat, coeff, a + m, c - e - m)

    for s in range(2, e + 1):
        k = e - s
        for p in range(min(b, k) + 1):
            q = k - p
            sign = (-1) ** (b - p + q)
            coeff = Fraction(sign * math.comb(b, p) * math.comb(d + q - 1, q), s - 1)
            add_term(poly_rat, coeff, a + d - b - 1, c - d - q)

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


def run_exp12_fixed():
    print("\n================ EXP 12 (FIXED & VERIFIED): Aptekarev Double Integral & Brown Gram Matrix ================")
    H = harmonic_list(120)
    # 1. Verify against Hessami Pilehrood E_n = p_n - q_n * gamma AND numerical quadrature!
    expected_p = [0, 2, 31, 1209]
    expected_q = [1, 3, 50, 2022]
    for n in range(4):
        rp, gc = compute_aptekarev_exact_verified(n, n, 2 * n + 1, n + 1, n + 1, H)
        val_exact = mp.mpf(rp.numerator) / rp.denominator + mp.mpf(gc.numerator) / gc.denominator * GAMMA_MP
        print(f"  Verify E_{n}: exact = {rp} + ({gc})*gamma  (expect {expected_p[n]} - {expected_q[n]}*gamma) | val={float(val_exact):+.6e}")
        assert rp == expected_p[n] and gc == -expected_q[n], f"Mismatch at n={n}!"

    # Also verify positive-definite I_0, I_1 numerically with mpmath!
    for k in range(3):
        rp, gc = compute_aptekarev_exact_verified(k, k, 2 * k + 2, k + 1, k + 1, H)
        val_exact = float(mp.mpf(rp.numerator) / rp.denominator + mp.mpf(gc.numerator) / gc.denominator * GAMMA_MP)
        # Numerical check via x-integral of (x-1)^{2k+2} x^k e^{-x} int_0^inf y^k / ((1+y)^{k+1}(1+xy)^{k+1}) dy
        with mp.workdps(30):
            f_num = lambda x, y: (x**k) * (y**k) * ((x - 1) ** (2 * k + 2)) * mp.exp(-x) / (((1 + y) ** (k + 1)) * ((1 + x * y) ** (k + 1)))
            val_num = float(mp.quad(lambda x: mp.quad(lambda y: f_num(x, y), [0, 1, mp.inf]), [0, 1, mp.inf]))
        print(f"  Verify pos-def I_{k}: exact={rp} + ({gc})*gamma = {val_exact:.10e} | quad={val_num:.10e} | rel_err={abs(val_exact-val_num)/abs(val_num):.2e}")

    print("\n--- 12A: 1D Positive-Definite Aptekarev Hankel det(I_{i+j}) ---")
    max_m = 14
    Ik = [compute_aptekarev_exact_verified(k, k, 2 * k + 2, k + 1, k + 1, H) for k in range(2 * max_m)]
    for m in [2, 3, 4, 5, 6, 8, 10, 12, 14]:
        A = [[Ik[i + j][0] for j in range(m)] for i in range(m)]
        B = [[Ik[i + j][1] for j in range(m)] for i in range(m)]
        res = frac_matrix_det_poly(A, B)
        print(
            f"  m={m:2d}, deg={res['deg']:2d} | "
            f"log|det|/m^2={res['log_det']/(m*m):+8.4f} | "
            f"log(1/cont)/m^2={res['log_inv_cont']/(m*m):+8.4f} | "
            f"rho=log|P(g)|/m^2={res['log_prim']/(m*m):+8.4f}"
        )

    print("\n--- 12B: Shifted Positive-Definite Aptekarev Hankel with weight (f_1)^K ---")
    for K in [4, 8, 12]:
        for m in [4, 6, 8, 10]:
            if 2 * m + K > 2 * max_m:
                continue
            A = [[Ik[K + i + j][0] for j in range(m)] for i in range(m)]
            B = [[Ik[K + i + j][1] for j in range(m)] for i in range(m)]
            res = frac_matrix_det_poly(A, B)
            print(
                f"  K={K:2d} m={m:2d} | "
                f"log|det|/m^2={res['log_det']/(m*m):+8.4f} | "
                f"log(1/cont)/m^2={res['log_inv_cont']/(m*m):+8.4f} | "
                f"rho={res['log_prim']/(m*m):+8.4f}"
            )

    print("\n--- 12C: Francis Brown 2-Param Mellin Gram Matrix for gamma ---")
    # Test multiple 2-param bases on (0, inf)^2!
    # Pair 1: f1 = x(x-1)/(1+y), f2 = xy(x-1)^2/((1+y)(1+xy)), w = (x-1)^2 e^{-x}/((1+y)(1+xy))
    # Pair 2 (BOUNDED in y AND small near x=1!):
    #   f1 = (x-1)^2 / ((1+y)(1+xy))  -- check! Wait: b=0, d=a+1, e=a+1, c=2a+2, a_x=0 => a_x+d-b-1 = a >= 0! ALWAYS VALID!
    #   f2 = x*y*(x-1)^2 / ((1+y)(1+xy)) -- ALWAYS VALID!
    #   Wait: f1(x,y) is EVEN BOUNDED IN x AND y? As x->inf, f1 ~ x^2/(xy*(1+y)) = x/(y(1+y)) -> still grows like x!
    #   WAIT: what about f1 = (x-1)^2 / ((1+x)^? ) -- no, (1+x) pole introduces delta!
    #   Let's test Pair 2: f1 = (x-1)^2 / ((1+y)(1+xy)), f2 = x*y*(x-1)^2 / ((1+y)(1+xy))!
    #   Wait: notice f2 / f1 = x*y! So f1^a f2^b = x^b y^b (x-1)^{2a+2b} / ((1+y)^{a+b} (1+xy)^{a+b})!
    #   Check constraints with w = (x-1)^2 e^{-x}/((1+y)(1+xy)):
    #     ax = b, by = b, c = 2(a+b)+2, d = a+b+1, e = a+b+1:
    #     d+e-1 = 2a+2b+1 <= c (OK!), ax+d-by-1 = a >= 0 (OK!), d+e = 2a+2b+2 >= b+2 (OK!)!
    #   AND BOTH f1 >= 0 AND f2 >= 0 ON ALL OF (0, inf)^2!
    for pair_name, make_params in [
        ("Pair1: f1=x(x-1)/(1+y), f2=xy(x-1)^2/((1+y)(1+xy))", lambda a, b: (a + b, b, a + 2 * b + 2, a + b + 1, b + 1)),
        ("Pair2: f1=(x-1)^2/((1+y)(1+xy)), f2=xy(x-1)^2/((1+y)(1+xy))", lambda a, b: (b, b, 2 * a + 2 * b + 2, a + b + 1, a + b + 1)),
        ("Pair3: f1=(x-1)/(1+y), f2=(x-1)/(1+xy) [signed!]", lambda a, b: (0, 0, a + b + 2, a + 1, b + 1)),
    ]:
        print(f"  [{pair_name}]")
        cache = {}
        def get_I(a, b):
            if (a, b) not in cache:
                cache[(a, b)] = compute_aptekarev_exact_verified(*make_params(a, b), H)
            return cache[(a, b)]
        for deg_n in [2, 3, 4]:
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
            if res is None:
                print(f"    rec n={deg_n} (N={N:2d}): DET == 0")
            else:
                print(
                    f"    rec n={deg_n} (N={N:2d}), deg={res['deg']:2d} | "
                    f"log|det|/N^2={res['log_det']/(N*N):+8.4f} | "
                    f"log(1/cont)/N^2={res['log_inv_cont']/(N*N):+8.4f} | "
                    f"rho={res['log_prim']/(N*N):+8.4f}"
                )


# ============================================================================
# EXP 14: Gregory-Reciprocal Bordered / Perturbed Hankel Matrix!
#   Wait: |G_k| has det_{0<=i,j<n}[|G_{i+j+1}|] = 1/int ~ 4^{-n^2} (ZERO n! denominator!).
#   What happens if we replace row 0 (or border with 1 row/col) with gamma = sum_{k>=1} |G_k|/k,
#   OR use the EXACT shifted Gregory sequence T_k = gamma - sum_{j=1}^k |G_j|/j ONLY in row 0 / col 0,
#   keeping pure |G_{i+j+1}| in the (n-1)x(n-1) bulk?!
#   Wait: let's check BOTH:
#     (14A) Bordered Hankel: bulk is |G_{i+j+1}| (i,j >= 1), border is T_j = gamma - sum_{r=1}^j |G_r|/r!
#           (Degree 1 in gamma, size n -> tests if linear combination of T_j cancels n! via Gregory J-fraction!)
#     (14B) Mixed two-kernel: r_k = sum_{m>=1} |G_{m+k}|/m (Wait: does sum_{m>=1} |G_{m+k}|/m lie in Q*gamma + Q?!)
#           CHECK! Let's check with PSLQ / algebra!
#           Recall |G_n| = int_0^1 x^{n-1} dmu_G(x).
#           So sum_{m=1}^inf |G_{m+k}|/m = int_0^1 x^k * (-ln(1-x)) dmu_G(x)!!
#           Wait: sum_{m=1}^inf |G_m|/m = gamma, and by integration/recurrence:
#           For k=0: sum_{m>=1} |G_m|/m = gamma.
#           For k=1: sum_{m>=1} |G_{m+1}|/m = int_0^1 x (-ln(1-x)) dmu_G(x) = (ln(2pi) - 1 - gamma)/2 (Exp 5 PSLQ! Introduces ln(2pi)!).
#           Aha! Whereas int_0^1 (1 - x^k)/(1-x) * (...) is finite!
#           Wait: what about T_k = sum_{m=k+1}^inf |G_m|/m = gamma - sum_{m=1}^k |G_m|/m ?
#           That's EXACTLY int_0^1 x^k dnu(x) from Exp 9!
#     (14C) Test 14A (1-row/1-col bordered Gregory matrix — degree 1 in gamma) AND
#           k-row bordered (degree k in gamma) for k = 1, 2, 3!
# ============================================================================
def run_exp14():
    print("\n================ EXP 14: Gregory-Bulk + gamma-Border Mixed Matrix (OpenAI-style rank-k!) ================")
    # Compute exact Gregory coefficients |G_n| = (-1)^{n-1} G_n via z / ln(1+z) = sum_{n>=0} G_n z^n
    # Recurrence: sum_{k=0}^n (-1)^k G_{n-k} / (k+1) = 0 for n >= 1, G_0 = 1.
    Nmax = 60
    G = [Fraction(0)] * (Nmax + 1)
    G[0] = Fraction(1)
    for n in range(1, Nmax + 1):
        s = Fraction(0)
        for k in range(1, n + 1):
            s += Fraction((-1) ** k, k + 1) * G[n - k]
        G[n] = -s
    absG = [abs(G[n]) for n in range(Nmax + 1)]
    # Verify: absG[1]=1/2, absG[2]=1/12, absG[3]=1/24, absG[4]=19/720
    assert absG[1] == Fraction(1, 2) and absG[2] == Fraction(1, 12) and absG[4] == Fraction(19, 720)

    # T_k = gamma - sum_{j=1}^k absG[j]/j  (tail of Gregory series for gamma)
    part_sum = [Fraction(0)] * (Nmax + 1)
    for k in range(1, Nmax + 1):
        part_sum[k] = part_sum[k - 1] + absG[k] / k

    # Test 14A: n x n symmetric matrix where:
    #   For i=0, j=0: T_0 = gamma
    #   For i=0, j>=1: T_j = gamma - part_sum[j]  (or absG[j]?)
    #   For i>=1, j>=1: absG[i+j-1]  (pure Gregory Hankel!)
    # Wait: if row 0 is [T_0, T_1, ..., T_{n-1}], col 0 is [T_0, T_1, ..., T_{n-1}]^T,
    # then det has degree 2 in gamma! (wait: T_0 - v^T H^{-1} v where v = [T_1, ..., T_{n-1}]^T!)
    # Even simpler (degree 1 in gamma): row 0 = [T_0, T_1, ..., T_{n-1}], rows i>=1 = [absG[i+j]]!
    # Wait: by Cramer's rule, det of that gives the Padé-like linear combination sum c_j T_j orthogonal to absG!
    print("--- 14A: 1-row gamma-tail T_j over (n-1)x(n) pure Gregory Hankel |G_{i+j}| (deg 1 in gamma!) ---")
    for n in [4, 6, 8, 10, 12, 14, 16]:
        A = [[Fraction(0)] * n for _ in range(n)]
        B = [[Fraction(0)] * n for _ in range(n)]
        for j in range(n):
            A[0][j] = -part_sum[j]
            B[0][j] = Fraction(1)
        for i in range(1, n):
            for j in range(n):
                A[i][j] = absG[i + j]
                B[i][j] = Fraction(0)
        res = frac_matrix_det_poly(A, B)
        print(
            f"  n={n:2d}, deg={res['deg']:2d} | "
            f"log|det|/n={res['log_det']/n:+8.4f} | "
            f"log(1/cont)/n={res['log_inv_cont']/n:+8.4f} | "
            f"log|P(g)|/n={res['log_prim']/n:+8.4f} (total log|P|={res['log_prim']:+8.2f})"
        )

    print("--- 14B: Symmetric 1-border [T_0, T_j; T_i, |G_{i+j-1}|] (deg 2 in gamma) ---")
    for n in [4, 6, 8, 10, 12, 14, 16]:
        A = [[Fraction(0)] * n for _ in range(n)]
        B = [[Fraction(0)] * n for _ in range(n)]
        A[0][0] = Fraction(0)
        B[0][0] = Fraction(1)
        for j in range(1, n):
            A[0][j] = -part_sum[j]
            B[0][j] = Fraction(1)
            A[j][0] = -part_sum[j]
            B[j][0] = Fraction(1)
        for i in range(1, n):
            for j in range(1, n):
                A[i][j] = absG[i + j - 1]
                B[i][j] = Fraction(0)
        res = frac_matrix_det_poly(A, B)
        print(
            f"  n={n:2d}, deg={res['deg']:2d} | "
            f"log|det|/n^2={res['log_det']/(n*n):+8.4f} | "
            f"log(1/cont)/n^2={res['log_inv_cont']/(n*n):+8.4f} | "
            f"rho=log|P(g)|/n^2={res['log_prim']/(n*n):+8.4f}"
        )

    print("--- 14C: Mixed Two-Kernel Block (k rows of T_{i+j}, (n-k) rows of |G_{i+j+1}|) ---")
    for n in [8, 12, 16]:
        for k in [1, 2, n // 4, n // 2]:
            A = [[Fraction(0)] * n for _ in range(n)]
            B = [[Fraction(0)] * n for _ in range(n)]
            for i in range(k):
                for j in range(n):
                    A[i][j] = -part_sum[i + j]
                    B[i][j] = Fraction(1)
            for i in range(k, n):
                row_idx = i - k
                for j in range(n):
                    A[i][j] = absG[row_idx + j + 1]
                    B[i][j] = Fraction(0)
            res = frac_matrix_det_poly(A, B)
            if res is None:
                print(f"  n={n:2d}, k={k:2d}: DET == 0")
            else:
                print(
                    f"  n={n:2d}, k={k:2d}, deg={res['deg']:2d} | "
                    f"log|det|/n^2={res['log_det']/(n*n):+8.4f} | "
                    f"log(1/cont)/n^2={res['log_inv_cont']/(n*n):+8.4f} | "
                    f"rho={res['log_prim']/(n*n):+8.4f}"
                )


if __name__ == "__main__":
    t0 = time.time()
    run_exp12_fixed()
    run_exp14()
    print(f"\nTotal elapsed: {time.time() - t0:.2f}s")
