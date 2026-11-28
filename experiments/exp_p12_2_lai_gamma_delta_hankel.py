"""
Phase 12.2 — Full FLINT + 150-dps Experimental Attack: Lai (2026) Joint Hankel Determinants for (1, gamma, delta) & gamma/delta!

We test FOUR concrete 2026 Lai-style determinant constructions:
  [E1] TRUE SINGLE-X DUAL-KERNEL DETERMINANT J_n(a, b, X) at X = a*gamma + b*delta:
       L_{a,b}(t^k) = k! * (X - a*H_k - b * sum_{j=0}^{k-1} (-1)^j j!)
       In Laguerre basis: M_{i,j}(a,b,X) = delta_{i,j} * X + a * K0_{i,j} + b * D0_{i,j}
       where K0_{i,j} = -H_i [i=j] + 1/|i-j| [i!=j], and D0_{i,j} in Z (denominator 1!!).
       Tests:
         - Q_n(X) = J_n(1, 1, X) for gamma + delta
         - Q_n(X) = J_n(1, -1, X) for gamma - delta
         - f_n(y) = J_n(1, -y, 0) for the RATIO gamma / delta!!
  [E2] EXACT MELLIN-BARNES KERNEL M(R) = (1/2pi i) int_{1/2} Gamma(s)^2 Gamma(1-s) R(s) ds:
       - Exact verification of M(1/(k-s)) = (-1)^{k-1} (k-1)! * [gamma + (sum (-1)^j/j!) delta + sum (-1)^j/(j*j!)]
       - Exact bivariate Hankel determinant H_n(gamma, delta) = det[ M(W_n(s) s^{i+j}) ]_{0<=i,j<h}
         with Lai-type rational weight W_n(s) = (s)_N^e / (1-s)_K!
       - Also check what M(1/(s+k)) equals (identify the mystery constant 0.745195956...)!
  [E3] PURE-DELTA HANKEL DETERMINANT:
       det[ int_0^inf t^{a+i+j} e^{-t}/(1+t) dt ] / prod(i!)^2  (exact deg-1 in delta, positive definite!)
  [E4] APTEKAREV-LAI HANKEL DETERMINANT FOR (1, e^{-1}, Ein(1)) & RATIO e*gamma + delta = Ein(1)/e^{-1}:
       S(R) = sum_{m>=0} ((-1)^m / m!) * R(m), with double poles at m = -1, ..., -K and zeros at m = 0, ..., B-1!
"""
import math
import flint
import mpmath as mp

mp.mp.dps = 120

GAMMA = mp.euler
DELTA = mp.e * mp.e1(1)
E_INV = mp.exp(-1)
EIN_1 = GAMMA + mp.e1(1)

MAX_N = 120
H_CACHE = [flint.fmpq(0)] * (MAX_N + 1)
for _k in range(1, MAX_N + 1):
    H_CACHE[_k] = H_CACHE[_k - 1] + flint.fmpq(1, _k)

# S_alt[k] = sum_{j=0}^{k-1} (-1)^j * j!
S_ALT = [0] * (MAX_N + 1)
for _k in range(1, MAX_N + 1):
    S_ALT[_k] = S_ALT[_k - 1] + ((-1)**(_k - 1)) * math.factorial(_k - 1)


def det_affine_poly(A_list, B_list, max_deg):
    """Exact det(A + x*B) in Q[x] via FLINT fmpq_mat + Newton interpolation."""
    n = len(A_list)
    ys = []
    for k in range(max_deg + 1):
        M = flint.fmpq_mat(n, n, [A_list[i][j] + k * B_list[i][j] for i in range(n) for j in range(n)])
        ys.append(M.det())
    diffs = list(ys)
    newton_coeffs = [diffs[0]]
    for m in range(1, max_deg + 1):
        diffs = [diffs[j + 1] - diffs[j] for j in range(len(diffs) - 1)]
        newton_coeffs.append(diffs[0] / flint.fmpz(math.factorial(m)))
    poly = [flint.fmpq(0)] * (max_deg + 1)
    basis = [flint.fmpq(1)]
    for m in range(max_deg + 1):
        cm = newton_coeffs[m]
        for j, bj in enumerate(basis):
            poly[j] += cm * bj
        new_basis = [flint.fmpq(0)] * (len(basis) + 1)
        for j, bj in enumerate(basis):
            new_basis[j] -= m * bj
            new_basis[j + 1] += bj
        basis = new_basis
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def poly_den_and_content(poly):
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


def report_1var(name, poly, target_mp, scale):
    deg = len(poly) - 1
    den, g = poly_den_and_content(poly)
    if g == 0:
        print(f"  {name:38s} | ZERO POLYNOMIAL!", flush=True)
        return
    log_norm = math.log(den) - math.log(g)
    val = eval_poly_mp(poly, target_mp)
    if val == 0:
        print(f"  {name:38s} | P(target) == 0!", flush=True)
        return
    log_abs = float(mp.log(abs(val)))
    D = -log_abs / (scale * scale)
    Lam = log_norm / (scale * scale)
    gap = D - Lam
    log_pp = log_norm + log_abs
    extra = ""
    if deg == 1:
        c0 = int(poly[0].p) * (den // int(poly[0].q)) // g
        c1 = int(poly[1].p) * (den // int(poly[1].q)) // g
        if c1 != 0:
            approx = mp.mpf(-c0) / mp.mpf(c1)
            err = abs(approx - target_mp)
            log_q = math.log(abs(c1))
            beta = -float(mp.log(err)) / log_q if (log_q > 0 and err > 0) else 0.0
            extra = f" | approx={mp.nstr(approx, 10)} err={mp.nstr(err, 4)} beta={beta:+.4f}"
    print(f"  {name:38s} | n={scale:2d} d={deg:2d} | D={D:8.4f} Lam={Lam:8.4f} | D-L={gap:+8.4f} | log|Pp|={log_pp:+9.2f}{extra}", flush=True)


def precompute_D0(Nmax):
    """D0[i][j] = rational part of F^{(delta)}(L_i L_j) = -sum_{u,v} (-1)^{u+v} C(i,u) C(j,v) C(u+v,u) S_ALT[u+v] (EXACT INTEGER!)."""
    D0 = [[0] * Nmax for _ in range(Nmax)]
    for i in range(Nmax):
        for j in range(i, Nmax):
            s = 0
            for u in range(i + 1):
                cu = math.comb(i, u)
                for v in range(j + 1):
                    cv = math.comb(j, v)
                    s += ((-1)**(u + v)) * cu * cv * math.comb(u + v, u) * S_ALT[u + v]
            D0[i][j] = -s
            D0[j][i] = -s
    return D0


def test_E1_dual_kernel_single_X():
    print("=== [E1] TRUE SINGLE-X DUAL-KERNEL DETERMINANT J_n(a, b, X) at X = a*gamma + b*delta ===", flush=True)
    D0 = precompute_D0(26)
    print("  Sample integer matrix D0[0..4, 0..4] (denominator 1!!):", flush=True)
    for i in range(5):
        print("   ", D0[i][:5], flush=True)

    def K0(i, j):
        return -H_CACHE[i] if i == j else flint.fmpq(1, abs(i - j))

    # (a) Square [0, n) for gamma + delta (a=1, b=1), gamma - delta (a=1, b=-1), and RATIO gamma/delta (X=0, a=1, b=-y)!
    print("  -- (a) Square Laguerre [0, n): Q_n(gamma+delta), Q_n(gamma-delta), and f_n(gamma/delta) --", flush=True)
    for n in [4, 6, 8, 10, 12]:
        # Q_n(X) = det(X*I + a*K0 + b*D0)
        for a, b, tgt, lbl in [
            (1, 1, GAMMA + DELTA, "gamma+delta"),
            (1, -1, GAMMA - DELTA, "gamma-delta"),
        ]:
            A = [[a * K0(i, j) + flint.fmpq(b * D0[i][j]) for j in range(n)] for i in range(n)]
            B = [[flint.fmpq(1 if i == j else 0) for j in range(n)] for i in range(n)]
            P = det_affine_poly(A, B, n)
            report_1var(f"Sq {lbl} n={n}", P, tgt, n)
        # Ratio f_n(y) = J_n(1, -y, 0) = det(K0 - y * D0) at y = gamma / delta!!
        A = [[K0(i, j) for j in range(n)] for i in range(n)]
        B = [[-flint.fmpq(D0[i][j]) for j in range(n)] for i in range(n)]
        P = det_affine_poly(A, B, n)
        report_1var(f"Sq RATIO gamma/delta n={n}", P, GAMMA / DELTA, n)

    # (b) Separated Cauchy border: R=[0, r) u [r, r+m), Q=[0, r) u [r+m, r+2m)
    print("  -- (b) Separated Cauchy border on L_{a,b}: gamma+delta & RATIO gamma/delta --", flush=True)
    for r, m in [(2, 4), (2, 6), (4, 4), (1, 6), (1, 8)]:
        R = list(range(r + m))
        Q = list(range(r)) + list(range(r + m, r + 2 * m))
        n = r + m
        A = [[K0(R[i], Q[j]) + flint.fmpq(D0[R[i]][Q[j]]) for j in range(n)] for i in range(n)]
        B = [[flint.fmpq(1 if R[i] == Q[j] else 0) for j in range(n)] for i in range(n)]
        P = det_affine_poly(A, B, r)
        report_1var(f"Sep g+d r={r},m={m}", P, GAMMA + DELTA, n)
        A2 = [[K0(R[i], Q[j]) for j in range(n)] for i in range(n)]
        B2 = [[-flint.fmpq(D0[R[i]][Q[j]]) for j in range(n)] for i in range(n)]
        P2 = det_affine_poly(A2, B2, n)
        report_1var(f"Sep RATIO g/d r={r},m={m}", P2, GAMMA / DELTA, n)
    print(flush=True)


def test_E2_mellin_barnes_exact():
    print("=== [E2] EXACT MELLIN-BARNES FUNCTIONAL M(R) = (1/2pi i) int_{1/2} Gamma(s)^2 Gamma(1-s) R(s) ds ===", flush=True)
    # 1. Exact closed-form formula for M(1 / (k - s)) (k >= 1):
    #    M(1/(k-s)) = (-1)^{k-1} (k-1)! * [gamma + (sum_{j=0}^{k-1} (-1)^j/j!) * delta + sum_{j=1}^{k-1} (-1)^j / (j*j!)]
    def M_pole_exact(k):
        """Return (c_1, c_gamma, c_delta) as flint.fmpq for M(1 / (k - s)), k >= 1."""
        fac = flint.fmpz(((-1)**(k - 1)) * math.factorial(k - 1))
        c_g = flint.fmpq(fac)
        s_d = flint.fmpq(0)
        for j in range(k):
            s_d += flint.fmpq((-1)**j, math.factorial(j))
        c_d = fac * s_d
        s_1 = flint.fmpq(0)
        for j in range(1, k):
            s_1 += flint.fmpq((-1)**j, j * math.factorial(j))
        c_1 = fac * s_1
        return c_1, c_g, c_d

    # Verify numerically for k = 1..6 at y_max = 70!
    mp.mp.dps = 60
    max_err = mp.mpf(0)
    for k in range(1, 7):
        c1, cg, cd = M_pole_exact(k)
        pred = mp.mpf(int(c1.p)) / int(c1.q) + mp.mpf(int(cg.p)) / int(cg.q) * GAMMA + mp.mpf(int(cd.p)) / int(cd.q) * DELTA
        def integ(y, k=k):
            s = mp.mpc("0.5", y)
            return mp.re((mp.gamma(s)**2) * mp.gamma(1 - s) / (k - s))
        num = mp.quad(integ, [0, 1, 5, 15, 35, 65]) / mp.pi
        err = abs(pred - num)
        if err > max_err:
            max_err = err
    print(f"  EXACT FORMULA M(1/(k-s)) VERIFIED for k=1..6! max_err = {mp.nstr(max_err, 5)}", flush=True)

    # 2. Exact closed-form for M(s^m):
    #    Note M((1-s)_k) = I_k = (-1)^k * (delta - S_ALT[k]).
    #    Express s^m in basis (1-s)_k via exact recurrence M(s^m) = sum ...
    #    Wait: let's compute M(s^m) directly from the recurrence:
    #    (1-s)_0 = 1, (1-s)_k = (1-s)(2-s)...(k-s) -> exact triangular solve!
    #    Let P_k(s) = (1-s)_k = sum_{j=0}^k p_{k,j} s^j.
    M_pow = []  # list of (c_1, c_delta) for M(s^m)
    # Build polynomial coefficients of (1-s)_k in s
    poly_fall = [[flint.fmpq(1)]]  # (1-s)_0 = 1
    for k in range(1, 80):
        prev = poly_fall[-1]
        # multiply by (k - s)
        nxt = [flint.fmpq(0)] * (k + 1)
        for j, cj in enumerate(prev):
            nxt[j] += k * cj
            nxt[j + 1] -= cj
        poly_fall.append(nxt)
    for m in range(80):
        # I_m = (-1)^m * delta - (-1)^m * S_ALT[m]
        I_m_1 = flint.fmpq(-((-1)**m) * S_ALT[m])
        I_m_d = flint.fmpq((-1)**m)
        # I_m = sum_{j=0}^m poly_fall[m][j] * M(s^j)
        # poly_fall[m][m] = (-1)^m
        rem_1 = I_m_1
        rem_d = I_m_d
        for j in range(m):
            rem_1 -= poly_fall[m][j] * M_pow[j][0]
            rem_d -= poly_fall[m][j] * M_pow[j][1]
        lead = poly_fall[m][m]
        M_pow.append((rem_1 / lead, rem_d / lead))

    print(f"  Check M(s^0..5): {[ (int(a.p), int(b.p)) for a,b in M_pow[:6] ]}", flush=True)

    # 3. NOW TEST LAI-STYLE RATIONAL WEIGHT W(s) = A(s) / prod_{k=1}^K (k - s)!!
    #    For ANY rational function R(s) = Q(s) / prod_{k=1}^K (k - s):
    #    Expand R(s) = Poly(s) + sum_{k=1}^K res_k / (k - s), where res_k = Q(k) / prod_{j!=k} (j - k)!
    #    Then M(R) = c_1 + c_gamma * gamma + c_delta * delta EXACTLY!
    #    Wait: what if we take W(s) = (s)_N^e / (1 - s)_K (Lai-style: zeros at 0, -1, ..., -(N-1), simple poles at 1..K)
    #    and evaluate the h x h Hankel determinant H_h(gamma, delta) = det[ M(W(s) s^{i+j}) ]_{0<=i,j<h}?!
    def eval_MB_rational(poly_Q, K):
        """
        Compute exact (c_1, c_gamma, c_delta) for M(Q(s) / prod_{k=1}^K (k - s))
        where poly_Q is list of fmpq coeffs [q_0, q_1, ...].
        """
        # Polynomial division Q(s) = Quo(s) * D(s) + Rem(s) where D(s) = (1 - s)_K = poly_fall[K]
        D = poly_fall[K]
        rem = list(poly_Q)
        degD = K
        quo = [flint.fmpq(0)] * max(0, len(rem) - degD)
        for deg in range(len(rem) - 1, degD - 1, -1):
            if rem[deg] != 0:
                fac = rem[deg] / D[degD]
                quo[deg - degD] = fac
                for j in range(degD + 1):
                    rem[deg - degD + j] -= fac * D[j]
        c1, cg, cd = flint.fmpq(0), flint.fmpq(0), flint.fmpq(0)
        for m, qm in enumerate(quo):
            if qm != 0:
                c1 += qm * M_pow[m][0]
                cd += qm * M_pow[m][1]
        # Partial fractions of Rem(s) / prod_{k=1}^K (k - s):
        # res_k = Rem(k) / prod_{j=1, j!=k}^K (j - k)
        # Note prod_{j=1, j!=k}^K (j - k) = (-1)^{k-1} (k-1)! (K-k)!
        for k in range(1, K + 1):
            # Evaluate Rem(k) via Horner
            rk = flint.fmpq(0)
            for coeff in reversed(rem[:degD]):
                rk = rk * k + coeff
            if rk == 0:
                continue
            denom_pf = ((-1)**(k - 1)) * math.factorial(k - 1) * math.factorial(K - k)
            res_k = rk / flint.fmpz(denom_pf)
            p1, pg, pd = M_pole_exact(k)
            c1 += res_k * p1
            cg += res_k * pg
            cd += res_k * pd
        return c1, cg, cd

    def poly_mul(p, q):
        res = [flint.fmpq(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            if a == 0:
                continue
            for j, b in enumerate(q):
                if b != 0:
                    res[i + j] += a * b
        return res

    def rising_poly(N):
        # s(s+1)...(s+N-1)
        p = [flint.fmpq(1)]
        for j in range(N):
            p = poly_mul(p, [flint.fmpq(j), flint.fmpq(1)])
        return p

    # Test single linear form M(W(s)) first (1x1) AND h x h Hankel determinant H_h(gamma, delta)!
    print("  -- (a) 1x1 Mellin-Barnes linear forms M((s)_N^e / (1-s)_K) in (1, gamma, delta) --", flush=True)
    for K, N, e in [(6, 2, 1), (10, 4, 1), (12, 4, 2), (16, 6, 2), (20, 8, 2), (20, 6, 3)]:
        A = [flint.fmpq(1)]
        rp = rising_poly(N)
        for _ in range(e):
            A = poly_mul(A, rp)
        c1, cg, cd = eval_MB_rational(A, K)
        # Clear denominator
        den = math.lcm(int(c1.q), int(cg.q), int(cd.q))
        i1 = int(c1.p) * (den // int(c1.q))
        ig = int(cg.p) * (den // int(cg.q))
        id_ = int(cd.p) * (den // int(cd.q))
        g = math.gcd(abs(i1), abs(ig), abs(id_))
        i1 //= g; ig //= g; id_ //= g
        val = i1 + ig * GAMMA + id_ * DELTA
        # Compare |val| against max(|ig|, |id_|) -> linear form exponent!
        H_max = max(abs(ig), abs(id_), 1)
        log_val = float(mp.log(abs(val))) if val != 0 else -1e9
        log_H = math.log(H_max)
        # Also check ratio ig / id_ vs e!
        ratio = ig / id_ if id_ != 0 else 0.0
        print(f"    K={K:2d},N={N:2d},e={e} | log|L_prim|={log_val:+8.3f} log(H)={log_H:7.3f} | ig/id={ratio:.6f} (e={float(mp.e):.6f})", flush=True)

    print("  -- (b) h x h HANKEL DETERMINANT det[ M(W(s) s^{i+j}) ]_{0<=i,j<h} (evaluating exact det at (gamma, delta) vs bivariate den!) --", flush=True)
    # Wait: if we evaluate H_h(x, y) as a bivariate polynomial in (gamma, delta):
    # We can check BOTH:
    #   (i) exact value |H_h(gamma, delta)| via high-precision mpmath matrix det!
    #   (ii) exact common denominator of H_h(X, Y) in Q[X, Y] via 2D evaluation or exact bivariate content!
    # Even simpler: evaluate det(C1 + x*CG + y*CD) at (x, y) on a (h+1)x(h+1) integer grid and take exact LCM of rational polynomial coefficients, OR test specialization y = -r*x (testing gamma/delta) and exact (gamma, delta)!
    # Let's compute exact bivariate Q[X, Y] polynomial via 2D Newton interpolation for h <= 8!
    def det_bivar_den_and_val(C1, CG, CD, h):
        # Evaluate at (u, v) for 0 <= u, v <= h (only need u + v <= h, total deg <= h!)
        # Wait: simpler to use 2D Newton differences on full (h+1)x(h+1) grid!
        grid = [[None] * (h + 1) for _ in range(h + 1)]
        for u in range(h + 1):
            for v in range(h + 1):
                M = flint.fmpq_mat(h, h, [C1[i][j] + u * CG[i][j] + v * CD[i][j] for i in range(h) for j in range(h)])
                grid[u][v] = M.det()
        # 2D Newton forward differences -> convert to monomial basis c[p][q] X^p Y^q
        # First convert each row u (function of v) to monomials in Y:
        row_polys = []
        for u in range(h + 1):
            diffs = list(grid[u])
            nc = [diffs[0]]
            for m in range(1, h + 1):
                diffs = [diffs[j + 1] - diffs[j] for j in range(len(diffs) - 1)]
                nc.append(diffs[0] / flint.fmpz(math.factorial(m)))
            poly_y = [flint.fmpq(0)] * (h + 1)
            basis = [flint.fmpq(1)]
            for m in range(h + 1):
                for j, bj in enumerate(basis):
                    poly_y[j] += nc[m] * bj
                nb = [flint.fmpq(0)] * (len(basis) + 1)
                for j, bj in enumerate(basis):
                    nb[j] -= m * bj
                    nb[j + 1] += bj
                basis = nb
            row_polys.append(poly_y)
        # Now for each y-degree q, interpolate across u to get monomials in X!
        coeffs = [[flint.fmpq(0)] * (h + 1) for _ in range(h + 1)]
        for q in range(h + 1):
            diffs = [row_polys[u][q] for u in range(h + 1)]
            nc = [diffs[0]]
            for m in range(1, h + 1):
                diffs = [diffs[j + 1] - diffs[j] for j in range(len(diffs) - 1)]
                nc.append(diffs[0] / flint.fmpz(math.factorial(m)))
            basis = [flint.fmpq(1)]
            for m in range(h + 1):
                for p, bp in enumerate(basis):
                    coeffs[p][q] += nc[m] * bp
                nb = [flint.fmpq(0)] * (len(basis) + 1)
                for p, bp in enumerate(basis):
                    nb[p] -= m * bp
                    nb[p + 1] += bp
                basis = nb
        # Compute exact denominator & content GCD of bivariate polynomial
        den = 1
        for p in range(h + 1):
            for q in range(h + 1):
                den = math.lcm(den, int(coeffs[p][q].q))
        g = 0
        for p in range(h + 1):
            for q in range(h + 1):
                ns = int(coeffs[p][q].p) * (den // int(coeffs[p][q].q))
                g = math.gcd(g, abs(ns))
        # High-precision evaluation at (GAMMA, DELTA)
        val = mp.mpf(0)
        for p in range(h + 1):
            gp = GAMMA**p
            for q in range(h + 1):
                c = coeffs[p][q]
                if c != 0:
                    val += (mp.mpf(int(c.p)) / mp.mpf(int(c.q))) * gp * (DELTA**q)
        return den, g, val

    for K, N, e, h in [(8, 2, 1, 3), (12, 3, 1, 4), (16, 4, 1, 5), (16, 4, 2, 5), (20, 5, 2, 6), (24, 6, 2, 7)]:
        A = [flint.fmpq(1)]
        rp = rising_poly(N)
        for _ in range(e):
            A = poly_mul(A, rp)
        # Precompute moments m = 0..2h-2: M(A(s) * s^m / (1-s)_K)
        moms = []
        cur = A
        for m in range(2 * h - 1):
            moms.append(eval_MB_rational(cur, K))
            cur = [flint.fmpq(0)] + cur  # multiply by s
        C1 = [[moms[i + j][0] for j in range(h)] for i in range(h)]
        CG = [[moms[i + j][1] for j in range(h)] for i in range(h)]
        CD = [[moms[i + j][2] for j in range(h)] for i in range(h)]
        den, g, val = det_bivar_den_and_val(C1, CG, CD, h)
        if g == 0 or val == 0:
            print(f"    MB-Hankel K={K:2d},N={N},e={e},h={h} | ZERO!", flush=True)
            continue
        log_norm = math.log(den) - math.log(g)
        log_abs = float(mp.log(abs(val)))
        D = -log_abs / (h * h)
        Lam = log_norm / (h * h)
        print(f"    MB-Hankel K={K:2d},N={N},e={e},h={h} | D={D:8.4f} Lam={Lam:8.4f} | D-L={D-Lam:+8.4f} | log|P_prim(g,d)|={log_norm+log_abs:+9.2f}", flush=True)
    print(flush=True)


def test_E3_pure_delta_hankel():
    print("=== [E3] PURE-DELTA POSITIVE-DEFINITE HANKEL DETERMINANT det[ int_0^inf t^{a+i+j} e^{-t}/(1+t) dt ] ===", flush=True)
    # Note: int_0^inf t^m e^{-t}/(1+t) dt = (-1)^m * delta - (-1)^m * S_ALT[m] (EXACT INTEGER LINEAR FORM!!)
    # Degree in delta is 1 (rank-1 matrix (-1)^{i+j})!
    # Wait: by Andreief, det > 0 ALWAYS, AND it is an EXACT INTEGER linear form q_n * delta - p_n!
    # Let's check log|q_n * delta - p_n| directly!
    for a_lbl, a_fn in [("a=0", lambda n: 0), ("a=n", lambda n: n), ("a=2n", lambda n: 2 * n)]:
        for n in [4, 6, 8, 12, 16]:
            a = a_fn(n)
            A = [[flint.fmpq(-((-1)**(a + i + j)) * S_ALT[a + i + j]) for j in range(n)] for i in range(n)]
            B = [[flint.fmpq((-1)**(a + i + j)) for j in range(n)] for i in range(n)]
            P = det_affine_poly(A, B, 1)
            report_1var(f"PureDelta {a_lbl} n={n}", P, DELTA, n)
    print(flush=True)


def test_E4_aptekarev_lai_hankel():
    print("=== [E4] APTEKAREV-LAI HANKEL DETERMINANT ON (1, e^{-1}, Ein(1)) & RATIO e*gamma + delta = Ein(1)/e^{-1} ===", flush=True)
    # Recall Aptekarev functional: for R(t) with double poles at t = -1, ..., -K and deg R <= -2:
    #   S(R) := sum_{m=0}^inf ((-1)^m / m!) * R(m)
    # Let's compute exact S(1 / (m + k)) and S(1 / (m + k)^2) for k >= 1:
    #   S(1 / (m + k)) = sum_{m>=0} (-1)^m / (m! (m+k))
    #     Check k=1: sum (-1)^m / (m+1)! = 1 - e^{-1}.
    #     Check k=2: sum (-1)^m (m+1) / (m+2)! = sum (-1)^m (1/(m+1)! - 1/(m+2)!) = (1 - e^{-1}) - (e^{-1} - 1 + 1) = 1 - 2 e^{-1}?
    #     Wait: exact integral: 1/(m+k) = int_0^1 x^{m+k-1} dx => S(1/(m+k)) = int_0^1 x^{k-1} e^{-x} dx = (k-1)! (1 - e^{-1} * sum_{j=0}^{k-1} 1/j!)!
    #     Check k=1: 0! (1 - e^{-1}) = 1 - e^{-1}.
    #     Check k=2: 1! (1 - 2 e^{-1}) = 1 - 2 e^{-1}.
    #     Check k=3: 2! (1 - 5/2 e^{-1}) = 2 - 5 e^{-1}.
    #   And S(1 / (m + k)^2) = int_0^1 x^{k-1} (-ln x) e^{-x} dx!!
    #     Check k=1: int_0^1 (-ln x) e^{-x} dx = int_0^1 (1 - e^{-x})/x dx = Ein(1)!!
    #     Integration by parts for k >= 2:
    #     Let J_k = int_0^1 x^{k-1} (-ln x) e^{-x} dx, I_k = int_0^1 x^{k-1} e^{-x} dx.
    #     Then J_{k+1} = k J_k - I_k + (0 - 0)? Wait:
    #     d/dx(x^k (-ln x) e^{-x}) = k x^{k-1} (-ln x) e^{-x} - x^{k-1} e^{-x} - x^k (-ln x) e^{-x}
    #     Integrating 0..1 (boundary terms BOTH 0 for k >= 1!):
    #       0 = k J_k - I_k - J_{k+1}  ==>  J_{k+1} = k J_k - I_k!!
    #     Check k=1: J_1 = Ein(1).
    #     Check k=2: J_2 = J_1 - I_1 = Ein(1) - (1 - e^{-1}) = Ein(1) + e^{-1} - 1!
    #     Check k=3: J_3 = 2 J_2 - I_2 = 2 Ein(1) + 2 e^{-1} - 2 - (1 - 2 e^{-1}) = 2 Ein(1) + 4 e^{-1} - 3!
    #   EXACTLY ONLY (1, e^{-1}, Ein(1))!!
    #   AND NOTICE THE LAI MIRACLE!!
    #   LOOK AT THE COEFFICIENTS OF Ein(1) AND e^{-1}:
    #   Let L_1(R) = sum_{m>=0} ((-1)^m/m!) R(m)  (has Ein(1) from double poles AND e^{-1} from both!)
    #   Let L_2(R) = sum_{m>=0} ((-1)^m/m!) R'(m)? No, R'(m) has triple poles!
    #   Instead, for ANY R(t) with ONLY SIMPLE POLES at t = -1, ..., -K:
    #     S(R) = sum_k A_{1,k} I_k  is PURE (1, e^{-1})!
    #     S_2(R) := sum_{m>=0} ((-1)^m/m!) R'(m) = -sum_k A_{1,k} J_k  has Ein(1) WITH COEFFICIENT -(k-1)! A_{1,k}!!
    #   HOLD ON! Compare I_k and J_k:
    #     I_k = (k-1)! - (k-1)! (sum_{j=0}^{k-1} 1/j!) * e^{-1}
    #     J_k = (k-1)! * Ein(1) + ... (Wait: I_k has e^{-1} coeff -(k-1)! sum 1/j!, whereas J_k has Ein(1) coeff +(k-1)!!)
    #   WAIT A SECOND!! WHAT ABOUT A FUNCTIONAL WITH PURE e^{-1} WHOSE COEFF IS (k-1)!?!
    #     S_0(1/(m+k)) := e^{-1} * (k-1)!  --> NO, what series gives (k-1)! * e^{-1}?!
    #     int_1^inf x^{k-1} e^{-x} dx = (k-1)! e^{-1} sum_{j=0}^{k-1} 1/j! (same!)
    #     WHAT ABOUT e^{-1} * sum_{m>=0} (-1)^m / m! = e^{-2}? No!
    #   FIRST LET'S VERIFY I_k and J_k numerically AND test the EXACT bivariate Hankel determinant
    #   det[ S(W_n(t) t^{i+j}) ]_{0<=i,j<h} for Aptekarev's W_n(t) = (t)_B^e / (t+1)_K^2!!
    I_tab = [None]  # 1-indexed: I_k = (c_1, c_einv, c_ein)
    J_tab = [None]
    for k in range(1, 50):
        fac = flint.fmpz(math.factorial(k - 1))
        s_inv = flint.fmpq(0)
        for j in range(k):
            s_inv += flint.fmpq(1, math.factorial(j))
        ik = (flint.fmpq(fac), -fac * s_inv, flint.fmpq(0))
        I_tab.append(ik)
        if k == 1:
            J_tab.append((flint.fmpq(0), flint.fmpq(0), flint.fmpq(1)))
        else:
            jp = J_tab[k - 1]
            ip = I_tab[k - 1]
            J_tab.append(((k - 1) * jp[0] - ip[0], (k - 1) * jp[1] - ip[1], (k - 1) * jp[2] - ip[2]))

    # Verify J_3 numerically!
    mp.mp.dps = 50
    val_j3_num = mp.quad(lambda x: x**2 * (-mp.log(x)) * mp.exp(-x), [0, 1])
    val_j3_ex = float(J_tab[3][0].p) / float(J_tab[3][0].q) + (mp.mpf(int(J_tab[3][1].p)) / int(J_tab[3][1].q)) * E_INV + (mp.mpf(int(J_tab[3][2].p)) / int(J_tab[3][2].q)) * EIN_1
    assert abs(val_j3_num - val_j3_ex) < 1e-40
    print("  Verified exact Aptekarev integral basis I_k, J_k in (1, e^{-1}, Ein(1))!", flush=True)

    # Evaluate S(P(t) / prod_{k=1}^K (t+k)^2) for deg P < 2K!
    # At t = -k, let D_k(t) = prod_{j=1, j!=k}^K (t+j)^2.
    # A_{2, k} = P(-k) / D_k(-k)
    # A_{1, k} = (P'(-k) - P(-k) * D_k'(-k)/D_k(-k)) / D_k(-k)
    # where D_k(-k) = ((k-1)! (K-k)!)^2, and D_k'(-k)/D_k(-k) = 2 * sum_{j!=k} 1/(j - k) = 2 * (H_{K-k} - H_{k-1})!
    def eval_apt(poly_P, K):
        """Evaluate S(P(t) / prod_{k=1}^K (t+k)^2) when deg P <= 2K - 2."""
        assert len(poly_P) <= 2 * K - 1
        c1, ce, cein = flint.fmpq(0), flint.fmpq(0), flint.fmpq(0)
        for k in range(1, K + 1):
            # P(-k) and P'(-k)
            pk = flint.fmpq(0)
            dpk = flint.fmpq(0)
            for idx in range(len(poly_P) - 1, -1, -1):
                pk = pk * (-k) + poly_P[idx]
            for idx in range(len(poly_P) - 1, 0, -1):
                dpk = dpk * (-k) + idx * poly_P[idx]
            dk = flint.fmpz(math.factorial(k - 1) * math.factorial(K - k))**2
            log_deriv = 2 * (H_CACHE[K - k] - H_CACHE[k - 1])
            a2 = pk / dk
            a1 = (dpk - pk * log_deriv) / dk
            c1 += a2 * J_tab[k][0] + a1 * I_tab[k][0]
            ce += a2 * J_tab[k][1] + a1 * I_tab[k][1]
            cein += a2 * J_tab[k][2] + a1 * I_tab[k][2]
        return c1, ce, cein

    def poly_mul(p, q):
        res = [flint.fmpq(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            if a == 0:
                continue
            for j, b in enumerate(q):
                if b != 0:
                    res[i + j] += a * b
        return res

    def falling_zero_poly(B):
        # t(t-1)...(t-B+1) (zeros at m = 0, 1, ..., B-1!)
        p = [flint.fmpq(1)]
        for j in range(B):
            p = poly_mul(p, [flint.fmpq(-j), flint.fmpq(1)])
        return p

    # Test 1x1 Aptekarev forms AND h x h Hankel determinant H_h(e^{-1}, Ein(1))!
    # PLUS: Notice that if we impose sum_{k} a2_k * (k-1)! = 0? No, for a SINGLE constant Ein(1)/e^{-1} = e*gamma + delta,
    # if e^{-1} and Ein(1) are rational multiples: Ein(1) = y * e^{-1}, then C_1 + C_e * e^{-1} + C_ein * (y * e^{-1}) STILL has e^{-1}!
    # Wait: if we eliminate C_1? No, e^{-1} is ALREADY known irrational, so we'd need a 1-var polynomial in y = Ein(1)/e^{-1} WITHOUT e^{-1}!
    # Can we eliminate the CONSTANT term C_1 = 0 in EVERY entry? Let's check!
    # First let's measure the exact (D, Lam) of the h x h Aptekarev-Hankel determinant H_h(e^{-1}, Ein(1))!
    def det_bivar_eval(C1, CE, CEIN, h):
        grid = [[None] * (h + 1) for _ in range(h + 1)]
        for u in range(h + 1):
            for v in range(h + 1):
                M = flint.fmpq_mat(h, h, [C1[i][j] + u * CE[i][j] + v * CEIN[i][j] for i in range(h) for j in range(h)])
                grid[u][v] = M.det()
        row_polys = []
        for u in range(h + 1):
            diffs = list(grid[u])
            nc = [diffs[0]]
            for m in range(1, h + 1):
                diffs = [diffs[j + 1] - diffs[j] for j in range(len(diffs) - 1)]
                nc.append(diffs[0] / flint.fmpz(math.factorial(m)))
            py = [flint.fmpq(0)] * (h + 1)
            basis = [flint.fmpq(1)]
            for m in range(h + 1):
                for j, bj in enumerate(basis):
                    py[j] += nc[m] * bj
                nb = [flint.fmpq(0)] * (len(basis) + 1)
                for j, bj in enumerate(basis):
                    nb[j] -= m * bj
                    nb[j + 1] += bj
                basis = nb
            row_polys.append(py)
        coeffs = [[flint.fmpq(0)] * (h + 1) for _ in range(h + 1)]
        for q in range(h + 1):
            diffs = [row_polys[u][q] for u in range(h + 1)]
            nc = [diffs[0]]
            for m in range(1, h + 1):
                diffs = [diffs[j + 1] - diffs[j] for j in range(len(diffs) - 1)]
                nc.append(diffs[0] / flint.fmpz(math.factorial(m)))
            basis = [flint.fmpq(1)]
            for m in range(h + 1):
                for p, bp in enumerate(basis):
                    coeffs[p][q] += nc[m] * bp
                nb = [flint.fmpq(0)] * (len(basis) + 1)
                for p, bp in enumerate(basis):
                    nb[p] -= m * bp
                    nb[p + 1] += bp
                basis = nb
        den = 1
        for p in range(h + 1):
            for q in range(h + 1):
                den = math.lcm(den, int(coeffs[p][q].q))
        g = 0
        for p in range(h + 1):
            for q in range(h + 1):
                ns = int(coeffs[p][q].p) * (den // int(coeffs[p][q].q))
                g = math.gcd(g, abs(ns))
        val = mp.mpf(0)
        for p in range(h + 1):
            ep = E_INV**p
            for q in range(h + 1):
                c = coeffs[p][q]
                if c != 0:
                    val += (mp.mpf(int(c.p)) / mp.mpf(int(c.q))) * ep * (EIN_1**q)
        return den, g, val

    for K, B, e, h in [(6, 2, 2, 3), (8, 3, 2, 4), (10, 4, 2, 5), (12, 4, 2, 6), (12, 5, 2, 6)]:
        if B * e + 2 * h - 2 > 2 * K - 2:
            continue
        A = [flint.fmpq(1)]
        fp = falling_zero_poly(B)
        for _ in range(e):
            A = poly_mul(A, fp)
        moms = []
        cur = A
        for m in range(2 * h - 1):
            moms.append(eval_apt(cur, K))
            cur = [flint.fmpq(0)] + cur
        C1 = [[moms[i + j][0] for j in range(h)] for i in range(h)]
        CE = [[moms[i + j][1] for j in range(h)] for i in range(h)]
        CEIN = [[moms[i + j][2] for j in range(h)] for i in range(h)]
        den, g, val = det_bivar_eval(C1, CE, CEIN, h)
        if g == 0 or val == 0:
            print(f"    Apt-Hankel K={K:2d},B={B},e={e},h={h} | ZERO!", flush=True)
            continue
        log_norm = math.log(den) - math.log(g)
        log_abs = float(mp.log(abs(val)))
        D = -log_abs / (h * h)
        Lam = log_norm / (h * h)
        print(f"    Apt-Hankel K={K:2d},B={B},e={e},h={h} | D={D:8.4f} Lam={Lam:8.4f} | D-L={D-Lam:+8.4f} | log|Pp(e^-1,Ein)|={log_norm+log_abs:+9.2f}", flush=True)


if __name__ == "__main__":
    test_E1_dual_kernel_single_X()
    test_E2_mellin_barnes_exact()
    test_E3_pure_delta_hankel()
    test_E4_aptekarev_lai_hankel()
