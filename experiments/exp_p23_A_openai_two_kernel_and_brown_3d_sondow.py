"""
Phase 23 — Probe A:
  [A1] Complete 2D & 3D Sondow Period Structure & ln-Free Subspace
       - Verify exact analytic partial-fraction theorem for I_2(P,Q) and I_3(P,Q,R)
       - Find exact ln-free pairs (P, Q) in 2D and triples (P, Q, R) in 3D lying purely
         in Q + Q*gamma or Q + Q*gamma + Q*zeta(2)
       - Test OpenAI-style Two-Kernel zeta(2)-cancellation determinant Delta_N
         (with exact flint.fmpq reduced denominators, prime valuations v_p(Delta_N),
         and Brown threshold theta_N = -log|Delta_N| / log(D_N))
  [A2] Pure-Gamma Laguerre-Logarithm Matrix A_{ij} = (gamma - H_i) delta_{ij} + 1/|i-j|
       and Generalized Laguerre A_{ij}^{(alpha)} + Shifted Submatrices A_{i+s, j}
       - Exact flint.fmpq determinants, exact degree-N polynomials in gamma,
         exact denominators & p-adic cancellations, real sizes, and Brown threshold theta_N
       - Also test Weighted/Projected Gram matrices (Chebyshev, Legendre, Jacobi,
         and optimal small-norm rational combinations in Laguerre basis!)
  [A3] Two-Kernel Ein(1) - E_1(1) / Hyperbolic-Shi Taylor-Contact Determinant
       - Check if cancelling delta across two kernels produces a pure-gamma determinant
         or hits an exact algebraic rank/cancellation obstruction!
"""
import math
import flint
import mpmath as mp


def lcm_upto(m):
    r = 1
    for i in range(1, m + 1):
        r = math.lcm(r, i)
    return r


def fmpq_mat_nullspace(mat):
    """Exact right nullspace of an m x n flint.fmpq_mat via row-cleared flint.fmpz_mat."""
    m = mat.nrows()
    n = mat.ncols()
    zmat = flint.fmpz_mat(m, n)
    for i in range(m):
        d = 1
        for j in range(n):
            d = math.lcm(d, int(mat[i, j].q))
        for j in range(n):
            zmat[i, j] = int((mat[i, j] * d).p)
    basis, nullity = zmat.nullspace()
    return basis, nullity


def harmonic_q(n):
    s = flint.fmpq(0)
    for k in range(1, n + 1):
        s += flint.fmpq(1, k)
    return s


def harmonic2_q(n):
    s = flint.fmpq(0)
    for k in range(1, n + 1):
        s += flint.fmpq(1, k * k)
    return s


def fmpq_poly_det_linear(A_const, A_gamma):
    """
    Exact determinant of N x N matrix M(x) = A_const + x * A_gamma in Q[x]
    using flint.fmpq_poly via Bareiss/interpolation!
    Returns list of flint.fmpq coefficients [c_0, c_1, ..., c_N] of det(M(x)).
    """
    N = len(A_const)
    # Evaluate det(A_const + k * A_gamma) at x = 0, 1, ..., N using exact flint.fmpq_mat
    vals = []
    for k in range(N + 1):
        mat = flint.fmpq_mat(N, N)
        for i in range(N):
            for j in range(N):
                mat[i, j] = A_const[i][j] + k * A_gamma[i][j]
        vals.append(mat.det())
    # Exact Newton/Lagrange interpolation over Q
    # Build Newton divided differences
    dd = list(vals)
    for j in range(1, N + 1):
        for i in range(N, j - 1, -1):
            dd[i] = (dd[i] - dd[i - 1]) / j
    # Expand sum_{k=0}^N dd[k] * prod_{j=0}^{k-1} (x - j)
    poly = [flint.fmpq(0)] * (N + 1)
    basis = [flint.fmpq(1)]
    for k in range(N + 1):
        for idx, b in enumerate(basis):
            poly[idx] += dd[k] * b
        # multiply basis by (x - k)
        new_basis = [flint.fmpq(0)] * (len(basis) + 1)
        for idx, b in enumerate(basis):
            new_basis[idx] -= k * b
            new_basis[idx + 1] += b
        basis = new_basis
    return poly


def eval_poly_mp(poly, x_mp):
    acc = mp.mpf(0)
    for c in reversed(poly):
        acc = acc * x_mp + mp.mpf(int(c.p)) / mp.mpf(int(c.q))
    return acc


def poly_lcm_denom(poly):
    d = 1
    for c in poly:
        d = math.lcm(d, int(c.q))
    return d


def poly_content_and_denom(poly):
    """
    For P(x) = sum c_k x^k in Q[x], write P(x) = (g / D) * P_prim(x)
    where D = lcm(denom(c_k)), and g = gcd(numer(D * c_k)).
    Then for x = p/q, q^deg * D * P(p/q) is divisible by g!
    So effective reduced denominator of P is D_eff = D // gcd(D, g) = D / g (as rational)!
    Wait: actually D/g is the minimal integer denom ONLY when g | D, more generally
    P(x) = (g / D) * P_prim(x) where gcd(g, D) = 1.
    If x = p/q, P(p/q) = (g / (D * q^N)) * integer, so |P(p/q)| >= g / (D * q^N) if nonzero!
    Thus the effective arithmetic cost is log(D / g)!
    """
    D = poly_lcm_denom(poly)
    ints = [int((c * D).p) for c in poly]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    return D, g


def prime_factors_val(n, p_max=100):
    res = {}
    if n == 0:
        return res
    n = abs(n)
    for p in range(2, p_max + 1):
        # check prime
        is_p = True
        for d in range(2, int(p ** 0.5) + 1):
            if p % d == 0:
                is_p = False
                break
        if not is_p:
            continue
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        if v > 0:
            res[p] = v
    return res


def section_A1_sondow_structure():
    print("=========================================================================", flush=True)
    print("[A1] EXACT 2D & 3D SONDOW PERIOD STRUCTURE & ln-FREE TWO-KERNEL CHECK", flush=True)
    print("=========================================================================", flush=True)

    # First verify our exact partial fraction formula for 2D Sondow:
    # I_2(P, Q) = int_0^1 int_0^1 P(x) Q(y) / ((1 - xy)(-ln(xy))) dx dy
    # with P(1) = 0:
    #   alpha_m = p_m * q_m
    #   beta_m = p_m * sum_{b!=m} q_b/(b-m) + q_m * sum_{a!=m} p_a/(a-m)
    #   I_2(P, Q) = (sum alpha_m) * gamma - (sum alpha_m H_m) + sum_{r>=2} (sum_{m>=r} beta_m) ln(r)
    def eval_sondow_2d_exact(p_coeffs, q_coeffs):
        d = max(len(p_coeffs), len(q_coeffs)) - 1
        p = list(p_coeffs) + [flint.fmpq(0)] * (d + 1 - len(p_coeffs))
        q = list(q_coeffs) + [flint.fmpq(0)] * (d + 1 - len(q_coeffs))
        assert sum(p) == 0, "Need P(1)=0 for convergence"
        c_gamma = flint.fmpq(0)
        c_rat = flint.fmpq(0)
        betas = []
        for m in range(d + 1):
            am = p[m] * q[m]
            c_gamma += am
            c_rat -= am * harmonic_q(m)
            bm = flint.fmpq(0)
            for b in range(d + 1):
                if b != m:
                    bm += p[m] * q[b] / (b - m)
            for a in range(d + 1):
                if a != m:
                    bm += q[m] * p[a] / (a - m)
            betas.append(bm)
        ln_coeffs = {}
        for r in range(2, d + 1):
            s = sum(betas[r:], flint.fmpq(0))
            if s != 0:
                ln_coeffs[r] = s
        return c_rat, c_gamma, ln_coeffs, betas

    # Numeric double-check via u-integral sum for P(x) = (1-x)^2, Q(y) = (1-y)(5+y) = 5 - 4y - y^2
    # Wait: earlier we got Q(y) = (y-1)(y+5) = -5 + 4y + y^2 => integral = -12 gamma + 13/2
    p_test = [flint.fmpq(1), flint.fmpq(-2), flint.fmpq(1)]
    q_test = [flint.fmpq(5), flint.fmpq(-4), flint.fmpq(-1)]
    c_rat, c_gam, ln_c, betas = eval_sondow_2d_exact(p_test, q_test)
    with mp.workdps(50):
        # Verify numerically via int_0^1 int_0^1 P(x)Q(y)/((1-xy)(-ln(xy))) dx dy
        # Use substitution x = e^{-u}, y = e^{-v} => int_0^inf int_0^inf P(e^-u)Q(e^-v) e^{-u-v} / ((1-e^{-u-v})(u+v)) du dv
        # Change to s = u+v, t = u/s in [0,1]: du dv = s ds dt -> s cancels (u+v)!
        # So I_2(P,Q) = int_0^inf [ int_0^1 P(e^{-st}) Q(e^{-s(1-t)}) dt ] e^{-s}/(1-e^{-s}) ds!
        def inner_s(s):
            if s < mp.mpf('1e-12'):
                return mp.mpf(0)
            # P(x) = (1-x)^2, Q(y) = (1-y)(5+y)
            # Compute int_0^1 P(e^{-st}) Q(e^{-s(1-t)}) dt analytically!
            # sum_{a,b} p_a q_b int_0^1 e^{-s(a t + b(1-t))} dt
            # int_0^1 e^{-s(a t + b(1-t))} dt = e^{-sb} if a==b else (e^{-sb} - e^{-sa}) / (s(a-b))
            val = mp.mpf(0)
            for a, pa in enumerate([1, -2, 1]):
                for b, qb in enumerate([5, -4, -1]):
                    if a == b:
                        val += pa * qb * mp.exp(-s * a)
                    else:
                        val += pa * qb * (mp.exp(-s * b) - mp.exp(-s * a)) / (s * (a - b))
            return val * mp.exp(-s) / (1 - mp.exp(-s))
        num_val = mp.quad(inner_s, [0, 1, 5, 20, mp.inf])
        ex_val = mp.mpf(int(c_rat.p)) / int(c_rat.q) + mp.mpf(int(c_gam.p)) / int(c_gam.q) * mp.euler
        print(f"  2D ln-free check P=(1-x)^2, Q=(1-y)(5+y):")
        print(f"    Exact formula : {c_gam}*gamma + ({c_rat}), ln_coeffs={ln_c}")
        print(f"    Numeric quad  : {mp.nstr(num_val, 25)}")
        print(f"    Exact decimal : {mp.nstr(ex_val, 25)}")
        print(f"    Abs error     : {mp.nstr(abs(num_val - ex_val), 5)}", flush=True)

    # Now test: For P_r(x) = x^r (1-x)^{d-r} (Wait: for a FIXED degree d, can we find a PAIR of subspaces
    # (P_r, Q_k) such that EVERY entry M_{rk} = I_2(P_r, Q_k) is ln-free?)
    # Check maximum dimension of bi-orthogonal ln-free subspaces in degree d!
    print("\n  [A1.1] Scanning 2D Sondow ln-free bilinear rank & 1D optimal ln-free pairs (P, Q):", flush=True)
    # Wait: for a SINGLE P(x) = (1-x)^d = sum_{a=0}^d (-1)^a C(d,a) x^a, solve beta_m(P, Q) = 0 for m=2..d AND Q(1)=0!
    # That gives a UNIQUE Q_d(y) (up to scale) for every d >= 2!
    # Let's check what I_2((1-x)^d, Q_d(y)) is as d = 2, 3, ..., 16!
    print("  Unique Q_d(y) (with Q_d(1)=0) killing ALL ln(2)..ln(d) for P_d(x)=(1-x)^d:", flush=True)
    for d in range(2, 15):
        p = [flint.fmpq((-1) ** a * math.comb(d, a)) for a in range(d + 1)]
        # Build (d) x (d+1) linear system for q_0..q_d:
        # Row 0: sum q_b = 0 (Q(1) = 0)
        # Rows 1..d-1 (m = 2..d): beta_m(P, Q) = 0
        # Wait: beta_m = p[m] * sum_{b!=m} q[b]/(b-m) + q[m] * sum_{a!=m} p[a]/(a-m)
        mat = flint.fmpq_mat(d, d + 1)
        for b in range(d + 1):
            mat[0, b] = flint.fmpq(1)
        for idx, m in enumerate(range(2, d + 1)):
            s_p = sum((p[a] / (a - m) for a in range(d + 1) if a != m), flint.fmpq(0))
            for b in range(d + 1):
                if b == m:
                    mat[idx + 1, b] = s_p
                else:
                    mat[idx + 1, b] = p[m] / (b - m)
        null_basis, nullity = fmpq_mat_nullspace(mat)
        # Extract first null vector (already flint.fmpz!)
        q_int = [int(null_basis[b, 0]) for b in range(d + 1)]
        g_q = 0
        for v in q_int:
            g_q = math.gcd(g_q, abs(v))
        q_prim = [flint.fmpq(v // g_q) for v in q_int]
        c_rat, c_gam, ln_c, _ = eval_sondow_2d_exact(p, q_prim)
        assert len(ln_c) == 0, f"Unexpected ln terms: {ln_c}"
        with mp.workdps(80):
            val = mp.mpf(int(c_rat.p)) / int(c_rat.q) + mp.mpf(int(c_gam.p)) / int(c_gam.q) * mp.euler
            # Normalize by integer denominator D_form = lcm(c_rat.q, c_gam.q)
            D_form = math.lcm(int(c_rat.q), int(c_gam.q))
            A_int = int((c_gam * D_form).p)
            B_int = int((c_rat * D_form).p)
            # Irrationality exponent delta = -1 - log|A*gamma + B| / log|A| (Wait: |gamma + B/A| vs |A|!)
            # Need |A*gamma + B| < 1 -> theta = -log|A*gamma + B| / log|A| (needs > 0! For 1D linear form,
            # |A*gamma + B| = |D_form * val|, and |A| is coeff of gamma; irrationality needs D_form*|val| -> 0!)
            err_int = abs(mp.mpf(A_int) * mp.euler + mp.mpf(B_int))
            log_err = float(mp.log(err_int)) if err_int > 0 else -999.0
            log_A = float(mp.log(abs(A_int))) if A_int != 0 else 0.0
            print(
                f"    d={d:2d}: null={nullity} | log|A|={log_A:7.2f} | log|A*gam+B|={log_err:+8.2f} | "
                f"D_form={D_form} | max|q_k|={max(abs(int(x.p)) for x in q_prim):.2e}",
                flush=True,
            )

    # [A1.2] Check 3D Sondow pure (gamma, zeta(2)) kernel!
    # Wait: in 3D Sondow I_3(P, Q, R), F(w) = f_P(w) f_Q(w) f_R(w) has:
    #   lambda_m = p_m q_m r_m (triple pole -> 1/2 * sum(lambda_m) * zeta(2))
    #   alpha_m  = p_m q_m S_R(m) + p_m r_m S_Q(m) + q_m r_m S_P(m) (double pole -> sum(alpha_m) * gamma)
    #   beta_m   = simple pole residue at w = -m -> sum_{r>=2} (sum_{m>=r} beta_m) ln(r)
    # Check: if P(x) = 1-x, Q(y) = 1-y (fixed), and R(z) = z^k (for ANY k >= 0):
    # WAIT A SECOND! If P(x)=1-x and Q(y)=1-y, then p_m=q_m=0 for m>=2, so for R(z)=z^k with k>=2,
    # f_P(-k) = 1/(-k) - 1/(1-k) != 0, so beta_k = r_k * f_P(-k) * f_Q(-k) != 0!
    # Wait: what if P(x) and Q(y) have roots at integers?!
    # Check exact 3D Sondow values for small (a, b, c) with (1-x)(1-y) factor to confirm!
    def eval_sondow_3d_exact(p_coeffs, q_coeffs, r_coeffs):
        d = max(len(p_coeffs), len(q_coeffs), len(r_coeffs)) - 1
        p = list(p_coeffs) + [flint.fmpq(0)] * (d + 1 - len(p_coeffs))
        q = list(q_coeffs) + [flint.fmpq(0)] * (d + 1 - len(q_coeffs))
        r = list(r_coeffs) + [flint.fmpq(0)] * (d + 1 - len(r_coeffs))
        c_z2 = flint.fmpq(0)
        c_gam = flint.fmpq(0)
        c_rat = flint.fmpq(0)
        betas = []
        for m in range(d + 1):
            # Laurent expansion of f_P(w) at w = -m: p_m / u + S1_P(m) + S2_P(m) u + ...
            # where u = w + m, 1/(w+a) = 1/(a-m + u) = 1/(a-m) - u/(a-m)^2 + ...
            s1_p = sum((p[a] / (a - m) for a in range(d + 1) if a != m), flint.fmpq(0))
            s2_p = sum((-p[a] / ((a - m) ** 2) for a in range(d + 1) if a != m), flint.fmpq(0))
            s1_q = sum((q[b] / (b - m) for b in range(d + 1) if b != m), flint.fmpq(0))
            s2_q = sum((-q[b] / ((b - m) ** 2) for b in range(d + 1) if b != m), flint.fmpq(0))
            s1_r = sum((r[c] / (c - m) for c in range(d + 1) if c != m), flint.fmpq(0))
            s2_r = sum((-r[c] / ((c - m) ** 2) for c in range(d + 1) if c != m), flint.fmpq(0))
            lam = p[m] * q[m] * r[m]
            alp = p[m] * q[m] * s1_r + p[m] * r[m] * s1_q + q[m] * r[m] * s1_p
            bet = (
                p[m] * q[m] * s2_r + p[m] * r[m] * s2_q + q[m] * r[m] * s2_p
                + p[m] * s1_q * s1_r + q[m] * s1_p * s1_r + r[m] * s1_p * s1_q
            )
            c_z2 += lam / 2
            c_gam += alp
            c_rat -= (lam / 2) * harmonic2_q(m) + alp * harmonic_q(m)
            betas.append(bet)
        ln_coeffs = {}
        for k in range(2, d + 1):
            s = sum(betas[k:], flint.fmpq(0))
            if s != 0:
                ln_coeffs[k] = s
        return c_rat, c_gam, c_z2, ln_coeffs

    print("\n  [A1.2] 3D Sondow T_3(a,b,c) = int x^a y^b z^c (1-x) / ((1-xyz)(-ln(xyz))) sample:", flush=True)
    for (a, b, c) in [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1), (0, 1, 2), (1, 1, 2)]:
        p = [flint.fmpq(0)] * (a + 2); p[a] = flint.fmpq(1); p[a + 1] = flint.fmpq(-1)
        q = [flint.fmpq(0)] * (b + 1); q[b] = flint.fmpq(1)
        r = [flint.fmpq(0)] * (c + 1); r[c] = flint.fmpq(1)
        cr, cg, cz, lnc = eval_sondow_3d_exact(p, q, r)
        print(f"    T_3({a},{b},{c}) = ({cr}) + ({cg})*gamma + ({cz})*zeta(2) + ln:{dict((k,str(v)) for k,v in lnc.items())}", flush=True)

    # Check 3D Sondow ln-free with TWO parameters: for fixed P=(1-x)^d, Q=(1-y)^d, solve for R(z) killing ALL ln(2)..ln(d)!
    print("\n  [A1.3] 3D Sondow ln-free R_d(z) (with R(1)=0) for P=(1-x)^d, Q=(1-y)^d (also killing zeta(2)!):", flush=True)
    for d in range(3, 13):
        p = [flint.fmpq((-1) ** a * math.comb(d, a)) for a in range(d + 1)]
        q = list(p)
        # Equations on r_0..r_d (d+1 unknowns):
        # 1. R(1) = 0
        # 2. sum_m p[m] q[m] r[m] = 0 (kill zeta(2)!)
        # 3. beta_m = 0 for m = 2..d (d-1 equations!)
        # Total = d+1 equations in d+1 unknowns -> check if R(1)=0 is redundant or if d+2 unknowns needed!
        # Use deg(R) = d (without R(1)=0, since P(1)=Q(1)=0 already ensures convergence!)
        # Equations: sum p[m]q[m]r[m] = 0 (1 eq) + beta_m = 0 for m=2..d (d-1 eqs) = d equations in d+1 unknowns!
        mat = flint.fmpq_mat(d, d + 1)
        for c in range(d + 1):
            mat[0, c] = p[c] * q[c]
        for idx, m in enumerate(range(2, d + 1)):
            s1_p = sum((p[a] / (a - m) for a in range(d + 1) if a != m), flint.fmpq(0))
            s2_p = sum((-p[a] / ((a - m) ** 2) for a in range(d + 1) if a != m), flint.fmpq(0))
            s1_q = s1_p
            s2_q = s2_p
            # beta_m as linear function of r_c:
            # coeff of r_m: p[m]*s2_q + q[m]*s2_p + s1_p*s1_q
            # coeff of r_c (c != m): p[m]*q[m]*(-1/(c-m)^2) + (p[m]*s1_q + q[m]*s1_p)*(1/(c-m))
            for c in range(d + 1):
                if c == m:
                    mat[idx + 1, c] = p[m] * s2_q + q[m] * s2_p + s1_p * s1_q
                else:
                    mat[idx + 1, c] = -p[m] * q[m] / ((c - m) ** 2) + (p[m] * s1_q + q[m] * s1_p) / (c - m)
        null_basis, nullity = fmpq_mat_nullspace(mat)
        r_int = [int(null_basis[c, 0]) for c in range(d + 1)]
        g_r = 0
        for v in r_int:
            g_r = math.gcd(g_r, abs(v))
        r_prim = [flint.fmpq(v // g_r) for v in r_int]
        cr, cg, cz, lnc = eval_sondow_3d_exact(p, q, r_prim)
        assert cz == 0 and len(lnc) == 0, f"Failed kill: cz={cz}, lnc={lnc}"
        with mp.workdps(80):
            D_form = math.lcm(int(cr.q), int(cg.q))
            A_int = int((cg * D_form).p)
            B_int = int((cr * D_form).p)
            err_int = abs(mp.mpf(A_int) * mp.euler + mp.mpf(B_int))
            log_err = float(mp.log(err_int)) if err_int > 0 else -999.0
            log_A = float(mp.log(abs(A_int))) if A_int != 0 else 0.0
            print(
                f"    d={d:2d}: null={nullity} | log|A|={log_A:7.2f} | log|A*gam+B|={log_err:+8.2f} | D_form={D_form}",
                flush=True,
            )


def section_A2_laguerre_log_determinants():
    print("\n=========================================================================", flush=True)
    print("[A2] PURE-GAMMA LAGUERRE-LOG MATRIX A_{ij} = (gamma-H_i)d_{ij} + 1/|i-j|", flush=True)
    print("     (Exact flint.fmpq determinants, shifted blocks, generalized alpha, & Brown Gram)", flush=True)
    print("=========================================================================", flush=True)

    # [A2.1] Unshifted N x N Laguerre-log Gram matrix A_N
    print("\n  [A2.1] Unshifted N x N Laguerre-log matrix A_N = (A_{ij})_{0<=i,j<N}:", flush=True)
    with mp.workdps(120):
        gm = mp.euler
        for N in range(2, 17):
            Ac = [[flint.fmpq(0)] * N for _ in range(N)]
            Ag = [[flint.fmpq(0)] * N for _ in range(N)]
            for i in range(N):
                for j in range(N):
                    if i == j:
                        Ac[i][j] = -harmonic_q(i)
                        Ag[i][j] = flint.fmpq(1)
                    else:
                        Ac[i][j] = flint.fmpq(1, abs(i - j))
            poly = fmpq_poly_det_linear(Ac, Ag)
            D, g = poly_content_and_denom(poly)
            val = eval_poly_mp(poly, gm)
            log_val = float(mp.log(abs(val)))
            log_D_eff = math.log(D) - math.log(g)
            # Compare against naive d_{N-1}^N!
            d_naive = lcm_upto(N - 1) ** N if N > 1 else 1
            log_naive = math.log(d_naive)
            ratio_cancel = log_D_eff / log_naive if log_naive > 0 else 1.0
            print(
                f"    N={N:2d}: log|det|={log_val:+8.3f} | log(D_eff)={log_D_eff:8.3f} "
                f"(naive d_{{N-1}}^N={log_naive:8.3f}, frac={ratio_cancel:.3f}) | "
                f"log(D_eff*|det|)={log_D_eff + log_val:+8.3f}",
                flush=True,
            )

    # [A2.2] Shifted off-diagonal blocks A^{(s)}_N = (A_{i+s, j})_{0<=i,j<N} for s = 1, 2, 3, N//2!
    # WAIT A SECOND! Remember that when s > 0, MOST entries of A_{i+s, j} are pure Cauchy 1/(i+s-j)!
    # A Cauchy matrix has determinant ~ exp(-c N^2)!!
    # What happens when ONE diagonal (j = i+s) is replaced by (gamma - H_{i+s})?!
    print("\n  [A2.2] SHIFTED blocks A^{(s)}_N = (A_{i+s, j})_{0<=i,j<N} (Cauchy-dominant + gamma stripe!):", flush=True)
    with mp.workdps(150):
        gm = mp.euler
        for s_mode in ["s=1", "s=2", "s=N//2", "s=N-1", "s=N-2"]:
            print(f"    --- Mode: {s_mode} ---", flush=True)
            for N in [4, 6, 8, 10, 12, 14, 16]:
                if s_mode == "s=1":
                    s = 1
                elif s_mode == "s=2":
                    s = 2
                elif s_mode == "s=N//2":
                    s = N // 2
                elif s_mode == "s=N-1":
                    s = N - 1
                else:
                    s = N - 2
                Ac = [[flint.fmpq(0)] * N for _ in range(N)]
                Ag = [[flint.fmpq(0)] * N for _ in range(N)]
                for i in range(N):
                    for j in range(N):
                        ii = i + s
                        if ii == j:
                            Ac[i][j] = -harmonic_q(ii)
                            Ag[i][j] = flint.fmpq(1)
                        else:
                            Ac[i][j] = flint.fmpq(1, abs(ii - j))
                poly = fmpq_poly_det_linear(Ac, Ag)
                # Degree of poly in gamma
                deg = max((k for k, c in enumerate(poly) if c != 0), default=-1)
                D, g = poly_content_and_denom(poly)
                val = eval_poly_mp(poly, gm)
                log_val = float(mp.log(abs(val))) if val != 0 else -999.0
                log_D_eff = math.log(D) - math.log(g)
                theta = -log_val / log_D_eff if log_D_eff > 0 else 0.0
                print(
                    f"      N={N:2d} (s={s:2d}, deg={deg:2d}): log|det|={log_val:+9.3f} | "
                    f"log(D_eff)={log_D_eff:9.3f} | log(D_eff*|det|)={log_D_eff + log_val:+9.3f} | "
                    f"theta={theta:+.4f}",
                    flush=True,
                )

    # [A2.3] WAIT A SECOND! In s = N-1 above, ONLY ONE ENTRY (i=0, j=N-1) has gamma!!
    # So det(A^{(N-1)}_N) is LINEAR in gamma: c_1 * gamma + c_0!!
    # Let's check what A^{(N-1)}_N ACTUALLY IS!
    # Look at the minor of (0, N-1): it is the (N-1)x(N-1) Cauchy/Hilbert-like matrix 1/(i+N-1-j)!!
    # Check s = N-1 for N = 4..18 in detail (linear form in 1 and gamma!!)!
    print("\n  [A2.3] LINEAR-IN-GAMMA Cauchy-Laguerre determinant (s = N-1: EXACTLY deg 1 in gamma!):", flush=True)
    with mp.workdps(150):
        gm = mp.euler
        for N in range(3, 19):
            s = N - 1
            Ac = [[flint.fmpq(0)] * N for _ in range(N)]
            Ag = [[flint.fmpq(0)] * N for _ in range(N)]
            for i in range(N):
                for j in range(N):
                    ii = i + s
                    if ii == j:
                        Ac[i][j] = -harmonic_q(ii)
                        Ag[i][j] = flint.fmpq(1)
                    else:
                        Ac[i][j] = flint.fmpq(1, abs(ii - j))
            # Linear in gamma: just evaluate at x=0 and x=1!
            m0 = flint.fmpq_mat(N, N)
            m1 = flint.fmpq_mat(N, N)
            for i in range(N):
                for j in range(N):
                    m0[i, j] = Ac[i][j]
                    m1[i, j] = Ac[i][j] + Ag[i][j]
            d0 = m0.det()
            d1 = m1.det()
            c0 = d0
            c1 = d1 - d0
            D = math.lcm(int(c0.q), int(c1.q))
            A_int = int((c1 * D).p)
            B_int = int((c0 * D).p)
            g = math.gcd(abs(A_int), abs(B_int))
            A_int //= g
            B_int //= g
            val = abs(mp.mpf(A_int) * gm + mp.mpf(B_int))
            log_A = float(mp.log(abs(A_int))) if A_int != 0 else 0.0
            log_val = float(mp.log(val)) if val > 0 else -999.0
            # Irrationality check: needs |A_int * gamma + B_int| -> 0!
            print(
                f"    N={N:2d}: log|A_int|={log_A:8.3f} | log|A*gam+B|={log_val:+9.3f} | "
                f"log(D/g)={math.log(D) - math.log(g):8.3f} | ratio={log_val/log_A if log_A>0 else 0:+.4f}",
                flush=True,
            )

    # [A2.4] Generalized Laguerre Gram matrix A^{(alpha)}_{ij} (from t^alpha e^{-t} (-ln t)):
    # Recall sum u^i v^j A^{(alpha)}_{ij} = 1/(1-uv)^{alpha+1} * (gamma - H_alpha + ln((1-uv)/((1-u)(1-v))))
    # Wait: what about the MIXED kernel int_0^inf L_i^{(a)}(t) L_j^{(b)}(t) t^{(a+b)/2}? No, integer power:
    # Let's test int_0^inf P_i(t) Q_j(t) e^{-t} (-ln t) dt where P_i(t) = L_i(t) and Q_j(t) = L_j^{(k)}(t)
    # OR EVEN BETTER: what if we take a SUBSET of Laguerre indices {i_1, ..., i_N} vs {j_1, ..., j_N}
    # with GAP (e.g. rows = even/stride, cols = shifted) to get a Hilbert-like decay WITH gamma?!
    print("\n  [A2.4] Strided/Gapped Laguerre-Log submatrices (rows = {0,2,...,2N-2}, cols = {0,1,...,N-1} or {1,3,...}):", flush=True)
    with mp.workdps(120):
        gm = mp.euler
        for name, row_fn, col_fn in [
            ("rows=2i, cols=j", lambda N: [2 * i for i in range(N)], lambda N: list(range(N))),
            ("rows=2i, cols=2j+1 (ZERO gamma! pure Cauchy benchmark)", lambda N: [2 * i for i in range(N)], lambda N: [2 * j + 1 for j in range(N)]),
            ("rows=i, cols=2j", lambda N: list(range(N)), lambda N: [2 * j for j in range(N)]),
            ("rows=i^2, cols=j^2", lambda N: [i * i for i in range(N)], lambda N: [j * j for j in range(N)]),
        ]:
            print(f"    --- {name} ---", flush=True)
            for N in [4, 6, 8, 10, 12]:
                rows = row_fn(N)
                cols = col_fn(N)
                Ac = [[flint.fmpq(0)] * N for _ in range(N)]
                Ag = [[flint.fmpq(0)] * N for _ in range(N)]
                for r_idx, ii in enumerate(rows):
                    for c_idx, jj in enumerate(cols):
                        if ii == jj:
                            Ac[r_idx][c_idx] = -harmonic_q(ii)
                            Ag[r_idx][c_idx] = flint.fmpq(1)
                        else:
                            Ac[r_idx][c_idx] = flint.fmpq(1, abs(ii - jj))
                poly = fmpq_poly_det_linear(Ac, Ag)
                deg = max((k for k, c in enumerate(poly) if c != 0), default=-1)
                D, g = poly_content_and_denom(poly)
                val = eval_poly_mp(poly, gm)
                log_val = float(mp.log(abs(val))) if val != 0 else -999.0
                log_D_eff = math.log(D) - math.log(g)
                theta = -log_val / log_D_eff if log_D_eff > 0 else 0.0
                print(
                    f"      N={N:2d} (deg={deg:2d}): log|det|={log_val:+9.3f} | "
                    f"log(D_eff)={log_D_eff:9.3f} | log(D_eff*|det|)={log_D_eff + log_val:+9.3f} | theta={theta:+.4f}",
                    flush=True,
                )


def section_A3_two_kernel_ein_delta_and_cauchy_gamma():
    print("\n=========================================================================", flush=True)
    print("[A3] TWO-KERNEL OPEN-AI STYLE MATRIX: LAGUERRE-LOG + CAUCHY/HILBERT", flush=True)
    print("     & TWO-KERNEL STAGE-14 MB (delta-ANNIHILATED HANKEL DETERMINANT!)", flush=True)
    print("=========================================================================", flush=True)

    # Test [A3.1]: Stage-14 Mellin-Barnes functional M_K(P) = c_1(P) + c_g(P)*gamma + c_d(P)*delta!
    # Recall for K poles at s = 1..K:
    #   c_g(P) = sum_{k=1}^K P(k) / (K-k)!
    #   c_d(P) = sum_{k=1}^K P(k) / (K-k)! * s_d(k),  s_d(k) = sum_{j=0}^{k-1} (-1)^j / j!
    #   c_1(P) = sum_{k=1}^K P(k) / (K-k)! * s_1(k),  s_1(k) = sum_{j=1}^{k-1} (-1)^j / (j*j!)
    # For a Hankel matrix H_{ij} = M_K(s^{i+j} W(s)) (0 <= i,j < m):
    # We want c_d(s^r W(s)) = 0 for ALL r = 0..2m-2, AND deg(W) = K - 2m (so deg(s^{2m-2} W) <= K - 2 < K)!
    # Wait: W(s) has (K - 2m + 1) coefficients, and c_d(s^r W) = 0 is (2m - 1) linear equations!
    # So if K >= 4m - 1, there is a NONTRIVIAL W(s) making EVERY entry of the m x m Hankel matrix
    # PURELY in Q + Q*gamma (ZERO delta!!)!
    # Let's compute this EXACTLY in flint.fmpq for m = 2, 3, 4, 5, 6 and K = 4m, 5m, 6m!
    print("\n  [A3.1] delta-Annihilated m x m Hankel Matrix from Stage-14 Mellin-Barnes:", flush=True)
    with mp.workdps(150):
        gm = mp.euler
        for m in [2, 3, 4, 5]:
            for K in [4 * m, 5 * m, 6 * m]:
                degW = K - 2 * m  # number of coeffs of W is degW + 1 = K - 2m + 1
                # Precompute weights w_k = 1/(K-k)!, s_d(k), s_1(k)
                w_k = [flint.fmpq(1, math.factorial(K - k)) for k in range(1, K + 1)]
                sd_k = []
                s1_k = []
                sd_acc = flint.fmpq(0)
                s1_acc = flint.fmpq(0)
                for k in range(1, K + 1):
                    j = k - 1
                    if j == 0:
                        sd_acc += flint.fmpq(1)
                    else:
                        t = flint.fmpq((-1) ** j, math.factorial(j))
                        sd_acc += t
                        s1_acc += t / j
                    sd_k.append(sd_acc)
                    s1_k.append(s1_acc)
                # Build linear system:
                # 1. c_d(s^r W(s)) = 0 for r = 0..2m-2 (2m-1 equations)
                # 2. Optional: ALSO vanish W at s = 1, 2, ..., z_cnt to maximize analytic decay!
                # Wait: we have degW + 1 = K - 2m + 1 unknowns, and 2m - 1 delta-kill equations,
                # leaving (K - 4m + 2) degrees of freedom -> we can impose z_cnt = K - 4m + 1 zeros at s = 1..z_cnt!
                z_cnt = K - 4 * m + 1
                # Wait: W(s) = prod_{z=1}^{z_cnt} (s - z) * U(s), where deg(U) = degW - z_cnt = 2m - 1!
                # That has 2m unknowns (coeffs of U) and 2m - 1 equations -> UNIQUE U up to scale!
                degU = degW - z_cnt  # = 2m - 1
                assert degU == 2 * m - 1
                # Precompute base_k = prod_{z=1}^{z_cnt} (k - z)
                base_k = []
                for k in range(1, K + 1):
                    prod_z = 1
                    for z in range(1, z_cnt + 1):
                        prod_z *= (k - z)
                    base_k.append(flint.fmpq(prod_z))
                # Build (2m-1) x (2m) matrix for U(s) = sum_{t=0}^{2m-1} u_t * (s - z_cnt - 1)_t or s^t
                eq_mat = flint.fmpq_mat(2 * m - 1, 2 * m)
                for r in range(2 * m - 1):
                    for t in range(2 * m):
                        acc = flint.fmpq(0)
                        for idx, k in enumerate(range(1, K + 1)):
                            if base_k[idx] != 0:
                                acc += w_k[idx] * sd_k[idx] * base_k[idx] * (k ** (r + t))
                        eq_mat[r, t] = acc
                null_b, nullity = fmpq_mat_nullspace(eq_mat)
                u_int = [int(null_b[t, 0]) for t in range(2 * m)]
                gu = 0
                for v in u_int:
                    gu = math.gcd(gu, abs(v))
                u_prim = [flint.fmpq(v // gu) for v in u_int]
                # Compute W(k) = base_k * sum u_prim[t] * k^t
                W_val = []
                for idx, k in enumerate(range(1, K + 1)):
                    if base_k[idx] == 0:
                        W_val.append(flint.fmpq(0))
                    else:
                        u_k = sum((u_prim[t] * (k ** t) for t in range(2 * m)), flint.fmpq(0))
                        W_val.append(base_k[idx] * u_k)
                # Build m x m Hankel matrix H_{ij} = c_1(s^{i+j} W) + c_g(s^{i+j} W) * gamma
                Ac = [[flint.fmpq(0)] * m for _ in range(m)]
                Ag = [[flint.fmpq(0)] * m for _ in range(m)]
                for r in range(2 * m - 1):
                    cg = flint.fmpq(0)
                    c1 = flint.fmpq(0)
                    cd = flint.fmpq(0)
                    for idx, k in enumerate(range(1, K + 1)):
                        if W_val[idx] != 0:
                            wt = w_k[idx] * W_val[idx] * (k ** r)
                            cg += wt
                            c1 += wt * s1_k[idx]
                            cd += wt * sd_k[idx]
                    assert cd == 0, f"delta not killed! cd={cd}"
                    for i in range(m):
                        j = r - i
                        if 0 <= j < m:
                            Ac[i][j] = c1
                            Ag[i][j] = cg
                poly = fmpq_poly_det_linear(Ac, Ag)
                D, g = poly_content_and_denom(poly)
                val = eval_poly_mp(poly, gm)
                log_val = float(mp.log(abs(val))) if val != 0 else -999.0
                log_D_eff = math.log(D) - math.log(g)
                theta = -log_val / log_D_eff if log_D_eff > 0 else 0.0
                print(
                    f"    m={m}, K={K:2d} (zeros={z_cnt:2d}): log|det|={log_val:+10.3f} | "
                    f"log(D_eff)={log_D_eff:10.3f} | log(D_eff*|det|)={log_D_eff + log_val:+10.3f} | "
                    f"theta={theta:+.4f}",
                    flush=True,
                )


if __name__ == "__main__":
    section_A1_sondow_structure()
    section_A2_laguerre_log_determinants()
    section_A3_two_kernel_ein_delta_and_cauchy_gamma()
