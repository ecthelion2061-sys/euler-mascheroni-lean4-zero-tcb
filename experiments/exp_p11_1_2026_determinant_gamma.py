"""
Phase 11.1 (FLINT-accelerated) — Testing 2026 GitHub/Lean Large-Determinant Paradigms on Euler-Mascheroni gamma.

Uses flint.fmpq_mat + exact rational Newton interpolation to compute det(A + x*B) in Q[x]
at scales up to n = 30+ in milliseconds!
"""
import math
import sys
from fractions import Fraction
import flint
import mpmath as mp

mp.mp.dps = 200


def harmonic_fmpq(n):
    s = flint.fmpq(0)
    for k in range(1, n + 1):
        s += flint.fmpq(1, k)
    return s


H_CACHE = [harmonic_fmpq(n) for n in range(400)]


def det_affine_poly(A_list, B_list, max_deg):
    """
    Compute exact polynomial P(x) = det(A + x*B) in Q[x], where A, B are n x n lists of flint.fmpq,
    and deg(P) <= max_deg, by evaluating det(A + k*B) at k = 0, 1, ..., max_deg with FLINT C-speed fmpq_mat!
    Returns list of flint.fmpq coefficients [c_0, c_1, ..., c_d] (c_k = [x^k] P(x)).
    """
    n = len(A_list)
    # Evaluate y_k = det(A + k*B) for k = 0..max_deg
    ys = []
    for k in range(max_deg + 1):
        M = flint.fmpq_mat(n, n, [A_list[i][j] + k * B_list[i][j] for i in range(n) for j in range(n)])
        ys.append(M.det())
    # Newton forward differences on k = 0, 1, ..., max_deg
    # P(x) = sum_{m=0}^{d} (Delta^m y_0 / m!) * x(x-1)...(x-m+1)
    diffs = list(ys)
    newton_coeffs = [diffs[0]]
    for m in range(1, max_deg + 1):
        diffs = [diffs[j + 1] - diffs[j] for j in range(len(diffs) - 1)]
        newton_coeffs.append(diffs[0] / flint.fmpz(math.factorial(m)))
    # Convert Newton basis to monomial basis [c_0, ..., c_d]
    poly = [flint.fmpq(0)] * (max_deg + 1)
    basis = [flint.fmpq(1)]  # represents x(x-1)...(x-m+1)
    for m in range(max_deg + 1):
        cm = newton_coeffs[m]
        for j, bj in enumerate(basis):
            poly[j] += cm * bj
        # multiply basis by (x - m)
        new_basis = [flint.fmpq(0)] * (len(basis) + 1)
        for j, bj in enumerate(basis):
            new_basis[j] -= m * bj
            new_basis[j + 1] += bj
        basis = new_basis
    # trim trailing zeros
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def poly_den_and_content(poly):
    """Return (den, content_gcd) such that (den / content_gcd) * P(x) is primitive in Z[x]."""
    den = 1
    for c in poly:
        den = math.lcm(den, int(c.q))
    g = 0
    for c in poly:
        num_scaled = int(c.p) * (den // int(c.q))
        g = math.gcd(g, abs(num_scaled))
    return den, g


def eval_poly_mp(poly, x_mp):
    val = mp.mpf(0)
    for c in reversed(poly):
        val = val * x_mp + mp.mpf(int(c.p)) / mp.mpf(int(c.q))
    return val


def report(name, poly, scale):
    deg = len(poly) - 1
    den, g = poly_den_and_content(poly)
    if g == 0:
        print(f"  {name:34s} | ZERO POLYNOMIAL!", flush=True)
        return None
    log_den = math.log(den)
    log_norm = math.log(den) - math.log(g)
    val = eval_poly_mp(poly, mp.euler)
    if val == 0:
        print(f"  {name:34s} | P(gamma) == 0!", flush=True)
        return None
    log_abs = float(mp.log(abs(val)))
    D = -log_abs / (scale * scale)
    Lam_raw = log_den / (scale * scale)
    Lam_prim = log_norm / (scale * scale)
    gap = D - Lam_prim
    log_prim_val = log_norm + log_abs
    # Also compute exact prime factorization info of den/g? Wait: just print D, Lam_raw, Lam_prim, gap!
    print(f"  {name:34s} | n={scale:2d} deg={deg:2d} | D={D:8.4f} Lam_raw={Lam_raw:8.4f} Lam_prim={Lam_prim:8.4f} | D-Lam={gap:+8.4f} | log|P_prim(g)|={log_prim_val:+9.3f}", flush=True)
    return D, Lam_prim, gap, log_prim_val


def verify_laguerre_log_identity():
    print("=== [0] EXACT VERIFICATION OF LAGUERRE-LOGARITHM TOEPLITZ-HARMONIC IDENTITY ===", flush=True)
    # L_n(t) = sum_{k=0}^n (-1)^k C(n,k) t^k / k!
    def lag_coeffs(n):
        return [flint.fmpq((-1)**k * math.comb(n, k), math.factorial(k)) for k in range(n + 1)]

    for i in range(10):
        Li = lag_coeffs(i)
        for j in range(10):
            Lj = lag_coeffs(j)
            cg = flint.fmpq(0)
            cc = flint.fmpq(0)
            for a, ca in enumerate(Li):
                for b, cb in enumerate(Lj):
                    k = a + b
                    fac = flint.fmpz(math.factorial(k))
                    cg += ca * cb * fac
                    cc -= ca * cb * fac * H_CACHE[k]
            exp_g = flint.fmpq(1) if i == j else flint.fmpq(0)
            exp_c = -H_CACHE[i] if i == j else flint.fmpq(1, abs(i - j))
            assert cg == exp_g and cc == exp_c
    print("  VERIFIED EXACTLY for all 0 <= i, j < 10:", flush=True)
    print("    int_0^inf L_i(t) L_j(t) e^{-t} (-ln t) dt = (gamma - H_i) [i=j] + (1/|i-j|) [i!=j]", flush=True)
    print(flush=True)


def build_K_AB(R, Q):
    n = len(R)
    A = [[flint.fmpq(0)] * n for _ in range(n)]
    B = [[flint.fmpq(0)] * n for _ in range(n)]
    common = 0
    for a, r in enumerate(R):
        for b, q in enumerate(Q):
            if r == q:
                A[a][b] = -H_CACHE[r]
                B[a][b] = flint.fmpq(1)
                common += 1
            else:
                A[a][b] = flint.fmpq(1, abs(r - q))
                B[a][b] = flint.fmpq(0)
    return A, B, common


def test_family_A1():
    print("=== [A1] LAGUERRE-LOGARITHM MATRIX K[i,j](x) = (x - H_i)[i=j] + 1/|i-j|[i!=j] ===", flush=True)
    print("  -- (a) Square C = [0, n) --", flush=True)
    for n in [4, 8, 12, 16, 20, 24]:
        R = list(range(n))
        A, B, deg = build_K_AB(R, R)
        P = det_affine_poly(A, B, deg)
        report(f"Square [0,{n})", P, n)

    print("  -- (b) Litsey alternating border: C=[0,r), X'=r+2k, Y'=r+2k+1 --", flush=True)
    for r, m in [(8, 4), (12, 6), (16, 8), (8, 8), (4, 12), (2, 16), (1, 20)]:
        C = list(range(r))
        Xp = [r + 2 * k for k in range(m)]
        Yp = [r + 2 * k + 1 for k in range(m)]
        A, B, deg = build_K_AB(C + Xp, C + Yp)
        P = det_affine_poly(A, B, deg)
        report(f"AltBorder r={r},m={m}", P, r + m)

    print("  -- (c) Separated Cauchy border: C=[0,r), X'=[r,r+m), Y'=[r+m,r+2m) --", flush=True)
    for r, m in [(4, 8), (4, 12), (2, 12), (2, 16), (1, 16), (1, 24), (0, 16)]:
        C = list(range(r))
        Xp = list(range(r, r + m))
        Yp = list(range(r + m, r + 2 * m))
        A, B, deg = build_K_AB(C + Xp, C + Yp)
        P = det_affine_poly(A, B, deg)
        report(f"SepCauchy r={r},m={m}", P, r + m)

    print("  -- (d) Gapped Cauchy border: C=[0,r), X'=[r,r+m), Y'=[r+m+g,r+2m+g) --", flush=True)
    for r, m, g in [(1, 12, 6), (1, 16, 8), (1, 20, 10), (2, 16, 8), (4, 16, 8), (1, 20, 20)]:
        C = list(range(r))
        Xp = list(range(r, r + m))
        Yp = list(range(r + m + g, r + 2 * m + g))
        A, B, deg = build_K_AB(C + Xp, C + Yp)
        P = det_affine_poly(A, B, deg)
        report(f"GapCauchy r={r},m={m},g={g}", P, r + m)

    print("  -- (e) Stride-2 Cauchy border: R={0} u {2,4,...,2m}, Q={0} u {2m+1,2m+3,...,4m-1} --", flush=True)
    for m in [8, 12, 16, 20]:
        R = [0] + [2 * k for k in range(1, m + 1)]
        Q = [0] + [2 * m + 2 * k - 1 for k in range(1, m + 1)]
        A, B, deg = build_K_AB(R, Q)
        P = det_affine_poly(A, B, deg)
        report(f"Stride2 r=1,m={m}", P, m + 1)
    print(flush=True)


def test_family_B_digamma_loewner():
    print("=== [B] DISJOINT-NODE DIGAMMA LOEWNER Lw_{z*psi(z+1)}[R, Q] (degree 1 in gamma!) ===", flush=True)
    print("  Entry: -x + (b*H_b - a*H_a)/(b - a)", flush=True)

    def build_Lw_AB(R, Q):
        n = len(R)
        A = [[(Q[j] * H_CACHE[Q[j]] - R[i] * H_CACHE[R[i]]) / (Q[j] - R[i]) for j in range(n)] for i in range(n)]
        B = [[flint.fmpq(-1) for j in range(n)] for i in range(n)]
        return A, B, 1

    print("  -- (a) Interleaved: R={0,2,...,2n-2}, Q={1,3,...,2n-1} --", flush=True)
    for n in [4, 8, 12, 16, 20, 24]:
        R = [2 * k for k in range(n)]
        Q = [2 * k + 1 for k in range(n)]
        A, B, deg = build_Lw_AB(R, Q)
        P = det_affine_poly(A, B, deg)
        report(f"Lw-Interleaved n={n}", P, n)

    print("  -- (b) Separated: R=[0,n), Q=[n,2n) --", flush=True)
    for n in [4, 8, 12, 16, 20, 24]:
        R = list(range(n))
        Q = list(range(n, 2 * n))
        A, B, deg = build_Lw_AB(R, Q)
        P = det_affine_poly(A, B, deg)
        report(f"Lw-Separated n={n}", P, n)

    print("  -- (c) Gapped Separated: R=[0,n), Q=[2n,3n) --", flush=True)
    for n in [4, 8, 12, 16, 20]:
        R = list(range(n))
        Q = list(range(2 * n, 3 * n))
        A, B, deg = build_Lw_AB(R, Q)
        P = det_affine_poly(A, B, deg)
        report(f"Lw-Gapped2n n={n}", P, n)

    print("  -- (d) Shifted Separated: R=[n,2n), Q=[2n,3n) --", flush=True)
    for n in [4, 8, 12, 16, 20]:
        R = list(range(n, 2 * n))
        Q = list(range(2 * n, 3 * n))
        A, B, deg = build_Lw_AB(R, Q)
        P = det_affine_poly(A, B, deg)
        report(f"Lw-Shifted [n,2n)x[2n,3n)", P, n)
    print(flush=True)


def test_family_C_hankel_and_filtered():
    print("=== [C] HANKEL & FILTERED LAGUERRE-LOG DETERMINANTS ===", flush=True)
    print("  -- (a) Weighted Hankel M[i,j] = C(a+i+j, j) * (x - H_{a+i+j}) --", flush=True)
    for a_ratio, lbl in [(0, "a=0"), (1, "a=n"), (2, "a=2n")]:
        for n in [4, 8, 12, 16]:
            a = a_ratio * n
            A = [[-flint.fmpq(math.comb(a + i + j, j)) * H_CACHE[a + i + j] for j in range(n)] for i in range(n)]
            B = [[flint.fmpq(math.comb(a + i + j, j)) for j in range(n)] for i in range(n)]
            P = det_affine_poly(A, B, n)
            report(f"Hankel {lbl} n={n}", P, n)

    print("  -- (b) BINOMIAL-FILTERED K[i,j] (OpenAI-style column filter (1-T)^q on K!) --", flush=True)
    # Apply (1-T)^q to columns of K: rows = [0, r) u [r, r+m), raw cols = [r+m, r+2m+q) with q-th diff!
    # Wait: if common block C=[0,r) is unfiltered and border cols have (1-T)^q:
    for r, m, q in [(1, 12, 4), (1, 12, 8), (1, 12, 12), (1, 16, 16), (2, 12, 12), (4, 12, 12)]:
        n = r + m
        R = list(range(r + m))
        # First r cols are exact indices 0..r-1; next m cols are q-th differences starting at r+m+k
        A = [[flint.fmpq(0)] * n for _ in range(n)]
        B = [[flint.fmpq(0)] * n for _ in range(n)]
        for i in range(n):
            ri = R[i]
            for j in range(r):
                if ri == j:
                    A[i][j] = -H_CACHE[ri]
                    B[i][j] = flint.fmpq(1)
                else:
                    A[i][j] = flint.fmpq(1, abs(ri - j))
            for k in range(m):
                j = r + k
                s = flint.fmpq(0)
                for v in range(q + 1):
                    col_idx = r + m + k + v
                    coeff = (-1)**v * math.comb(q, v)
                    s += coeff * flint.fmpq(1, abs(ri - col_idx))
                A[i][j] = s
        P = det_affine_poly(A, B, r)
        report(f"FiltK r={r},m={m},q={q}", P, n)

    print("  -- (c) DOUBLE-FILTERED K[i,j]: BOTH rows & cols filtered by (1-T)^q, PLUS row/col 0! --", flush=True)
    # Row 0 = 0, Col 0 = 0; Row 1..m = (1-T)^q_r starting at 1+k; Col 1..m = (1-T)^q_c starting at 1+m+q_r+k
    for m, qr, qc in [(8, 4, 4), (10, 5, 5), (12, 6, 6), (12, 12, 12), (16, 8, 8)]:
        n = 1 + m
        A = [[flint.fmpq(0)] * n for _ in range(n)]
        B = [[flint.fmpq(0)] * n for _ in range(n)]
        A[0][0] = -H_CACHE[0]
        B[0][0] = flint.fmpq(1)
        col_start = 1 + m + qr
        for i in range(m):
            s = flint.fmpq(0)
            for u in range(qr + 1):
                r_idx = 1 + i + u
                s += (-1)**u * math.comb(qr, u) * flint.fmpq(1, r_idx)
            A[1 + i][0] = s
        for j in range(m):
            s = flint.fmpq(0)
            for v in range(qc + 1):
                c_idx = col_start + j + v
                s += (-1)**v * math.comb(qc, v) * flint.fmpq(1, c_idx)
            A[0][1 + j] = s
        for i in range(m):
            for j in range(m):
                s = flint.fmpq(0)
                for u in range(qr + 1):
                    cu = (-1)**u * math.comb(qr, u)
                    r_idx = 1 + i + u
                    for v in range(qc + 1):
                        cv = (-1)**v * math.comb(qc, v)
                        c_idx = col_start + j + v
                        s += cu * cv * flint.fmpq(1, abs(r_idx - c_idx))
                A[1 + i][1 + j] = s
        P = det_affine_poly(A, B, 1)
        report(f"DblFiltK m={m},qr={qr},qc={qc}", P, n)
    print(flush=True)


def test_family_D_mixed_signed_and_stieltjes():
    print("=== [D] NON-TRIVIAL VARIATIONS: SHIFTED LAGUERRE L_i(c*t) & STIELTJES K(x) HANKEL ===", flush=True)
    # WAIT A SECOND!
    # What if we scale t -> 2*t in one family?!
    # int_0^inf L_i(t) L_j(2t) e^{-t} (-ln t) dt -> no, still in span of polynomials!
    # Wait: what about int_0^inf e^{-t} (-ln t) dt WITH A RATIONAL WEIGHT 1/(t+a)? No, that gives E_1(a) = delta!
    # WAIT: What about the POSITIVE weight K(x) = 1/(1-x) + 1/ln(x) on (0,1)?
    # Wait: for K(x), single moments int_0^1 x^m K(x) dx = gamma - H_m + ln(m+1) have ln(m+1)!
    # Can we build a HANKEL-LIKE determinant on our MLC (Multiplicative Log-Cancellation) basis?!
    # Let's check! In our MLC basis, f_a(x) = x^{p_a - 1} - ...? Wait:
    # For TWO polynomials P(x), Q(x), int_0^1 P(x) Q(x) K(x) dx has log-sum = sum_{a,b} p_a q_b ln(a+b+1).
    # That is NOT zero unless P(x)Q(x) is MLC!
    # WAIT: What about (x^m - 1) vs ... No, if P(x) is ANY polynomial with P(1)=0, int P(x) K(x) dx has NO gamma!
    # Wait: What about Sondow's double integral I(i, j) = int_0^1 int_0^1 x^i y^j (1-x)/((1-xy)(-ln(xy))) dx dy?
    # Let's check its exact PSLQ formula for i, j in 0..3 quickly!
    mp.mp.dps = 45
    def sondow_moment(i, j):
        def integrand(u):
            a = i + u + 1
            b = j + u + 1
            if i == j:
                return mp.psi(1, a) - 1 / a
            elif j == i + 1:
                return 1 / a - mp.psi(1, a + 1)
            else:
                return (mp.psi(0, b) - mp.psi(0, a)) / (b - a) - (mp.psi(0, b) - mp.psi(0, a + 1)) / (b - a - 1)
        return mp.quad(integrand, [0, 1, 10, 100, mp.inf])

    basis = [mp.mpf(1), mp.euler, mp.log(2), mp.log(3), mp.log(5), mp.pi**2 / 6]
    print("  Sondow double integral moments (PSLQ against [val, 1, gamma, ln2, ln3, ln5, zeta(2)]):", flush=True)
    for i in range(3):
        for j in range(3):
            val = sondow_moment(i, j)
            pslq = mp.pslq([val] + basis)
            print(f"    Sondow({i},{j}) = {mp.nstr(val, 15):18s} | pslq = {pslq}", flush=True)


if __name__ == "__main__":
    verify_laguerre_log_identity()
    test_family_A1()
    test_family_B_digamma_loewner()
    test_family_C_hankel_and_filtered()
    test_family_D_mixed_signed_and_stieltjes()
