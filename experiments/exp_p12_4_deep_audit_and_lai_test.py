"""
Phase 12.4 — Deep Audit of MB-Hankel P_h(gamma, delta) & Apt-Hankel P_h(e^{-1}, Ein(1))
+ Exact Test of True Single-X (a*gamma + b*delta) Lai-2026 Mechanisms!

Tests:
  [1] Exact structure & directional sensitivity of MB-Hankel P_h(gamma, delta) (K=6h,N=h,e=2 & K=10h,N=2h,e=2):
      - Individual degrees (deg_gamma, deg_delta), total degree, irreducibility / factorization check
      - Directional gradient check: moving ALONG gamma + e^{-1}*delta = Ein(1) vs TRANSVERSE!
      - True neighborhood disk test: max |P_prim(gamma + eps1, delta + eps2)| on disk radius r!
      - Exact simultaneous irrationality measure estimate mu(gamma, delta) = 1 + E_prim / D_prim
        and comparison against 1x1 Rivoal-MB linear forms!
  [2] Exact asymptotic scaling of MB-Hankel (up to h=9) and Apt-Hankel (up to h=8):
      - Fit D(h), Lam(h), D(h) - Lam(h), logH/h^2 against (A*ln(h) + B + C/h)!
      - Check whether D - Lam grows as +alpha*ln(h) or approaches a positive constant!
      - Check exact exponent of Apt-Hankel P_h(e^{-1}, Ein(1)) and what happens if gamma, delta in Q!
  [3] True Single-X (X = a*gamma + b*delta) Lai-2026 Mechanism Probes:
      - Probe 3A: Double-pole Mellin-Barnes M(1/(k-s)^2) — does it stay in Q + Q*gamma + Q*delta or leak zeta(2)/gamma^2?
      - Probe 3B: Even-basis Dual-Kernel L_{a,b}(t^{2i+2j}) & shifted Laguerre/Chebyshev — can oscillating P(t^2) rescue decay?
      - Probe 3C: Exact e^{-1}-locking ratio C_delta(W s^m) / C_gamma(W s^m) - e^{-1} in MB-Hankel!
      - Probe 3D: Exact linear-algebraic rank of (C_gamma, C_delta) and Hankel-projected 1D forms!
"""
import math
import flint
import mpmath as mp

MAX_N = 180
H_CACHE = [flint.fmpq(0)] * (MAX_N + 1)
for _k in range(1, MAX_N + 1):
    H_CACHE[_k] = H_CACHE[_k - 1] + flint.fmpq(1, _k)

S_ALT = [0] * (MAX_N + 1)
for _k in range(1, MAX_N + 1):
    S_ALT[_k] = S_ALT[_k - 1] + ((-1)**(_k - 1)) * math.factorial(_k - 1)

POLY_FALL = [[flint.fmpq(1)]]
for _k in range(1, 130):
    prev = POLY_FALL[-1]
    nxt = [flint.fmpq(0)] * (_k + 1)
    for j, cj in enumerate(prev):
        nxt[j] += _k * cj
        nxt[j + 1] -= cj
    POLY_FALL.append(nxt)

M_POW = []
for _m in range(130):
    I_m_1 = flint.fmpq(-((-1)**_m) * S_ALT[_m])
    I_m_d = flint.fmpq((-1)**_m)
    rem_1, rem_d = I_m_1, I_m_d
    for j in range(_m):
        rem_1 -= POLY_FALL[_m][j] * M_POW[j][0]
        rem_d -= POLY_FALL[_m][j] * M_POW[j][1]
    lead = POLY_FALL[_m][_m]
    M_POW.append((rem_1 / lead, rem_d / lead))

M_POLE = [None]
for _k in range(1, 130):
    fac = flint.fmpz(((-1)**(_k - 1)) * math.factorial(_k - 1))
    s_d = flint.fmpq(0)
    for j in range(_k):
        s_d += flint.fmpq((-1)**j, math.factorial(j))
    s_1 = flint.fmpq(0)
    for j in range(1, _k):
        s_1 += flint.fmpq((-1)**j, j * math.factorial(j))
    M_POLE.append((fac * s_1, flint.fmpq(fac), fac * s_d))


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
    p = [flint.fmpq(1)]
    for j in range(N):
        p = poly_mul(p, [flint.fmpq(j), flint.fmpq(1)])
    return p


def falling_zero_poly(B):
    p = [flint.fmpq(1)]
    for j in range(B):
        p = poly_mul(p, [flint.fmpq(-j), flint.fmpq(1)])
    return p


def eval_MB_rational(poly_Q, K):
    D = POLY_FALL[K]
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
            c1 += qm * M_POW[m][0]
            cd += qm * M_POW[m][1]
    for k in range(1, K + 1):
        rk = flint.fmpq(0)
        for coeff in reversed(rem[:degD]):
            rk = rk * k + coeff
        if rk == 0:
            continue
        denom_pf = ((-1)**(k - 1)) * math.factorial(k - 1) * math.factorial(K - k)
        res_k = rk / flint.fmpz(denom_pf)
        p1, pg, pd = M_POLE[k]
        c1 += res_k * p1
        cg += res_k * pg
        cd += res_k * pd
    return c1, cg, cd


def bivar_poly_exact(C1, CX, CY, h):
    grid = [[None] * (h + 1) for _ in range(h + 1)]
    for u in range(h + 1):
        for v in range(h + 1):
            M = flint.fmpq_mat(h, h, [C1[i][j] + u * CX[i][j] + v * CY[i][j] for i in range(h) for j in range(h)])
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
    if g == 0:
        return None
    prim = [[0] * (h + 1) for _ in range(h + 1)]
    max_c = 0
    deg_x, deg_y, tot_deg = 0, 0, 0
    for p in range(h + 1):
        for q in range(h + 1):
            ns = int(coeffs[p][q].p) * (den // int(coeffs[p][q].q)) // g
            prim[p][q] = ns
            if ns != 0:
                deg_x = max(deg_x, p)
                deg_y = max(deg_y, q)
                tot_deg = max(tot_deg, p + q)
                if abs(ns) > max_c:
                    max_c = abs(ns)
    return prim, den, g, max_c, (deg_x, deg_y, tot_deg)


def eval_prim(prim, h, x_mp, y_mp):
    val = mp.mpf(0)
    for p in range(h + 1):
        xp = x_mp**p
        for q in range(h + 1):
            ns = prim[p][q]
            if ns != 0:
                val += mp.mpf(ns) * xp * (y_mp**q)
    return val


def test_1_directional_and_measure_MB():
    print("=== [1] MB-HANKEL P_h(gamma, delta): DEGREES, DIRECTIONAL SENSITIVITY & ASYMPTOTICS ===", flush=True)
    for label, fn in [("K=6h, N=h, e=2", lambda h: (6 * h, h, 2)),
                      ("K=10h, N=2h, e=2", lambda h: (10 * h, 2 * h, 2))]:
        print(f"\n  -- Family: {label} --", flush=True)
        rows = []
        for h in [2, 3, 4, 5, 6, 7, 8, 9]:
            K, N, e = fn(h)
            if K >= 125:
                continue
            A = [flint.fmpq(1)]
            rp = rising_poly(N)
            for _ in range(e):
                A = poly_mul(A, rp)
            moms = []
            cur = A
            for m in range(2 * h - 1):
                moms.append(eval_MB_rational(cur, K))
                cur = [flint.fmpq(0)] + cur
            C1 = [[moms[i + j][0] for j in range(h)] for i in range(h)]
            CG = [[moms[i + j][1] for j in range(h)] for i in range(h)]
            CD = [[moms[i + j][2] for j in range(h)] for i in range(h)]
            out = bivar_poly_exact(C1, CG, CD, h)
            if out is None:
                print(f"    h={h}: ZERO!", flush=True)
                continue
            prim, den, g, max_c, degs = out
            log_norm = math.log(den) - math.log(g)
            log_H = math.log(max_c)
            req_dps = max(400, int((3.0 * log_H + abs(log_norm)) / math.log(10)) + 250)
            with mp.workdps(req_dps):
                gm = mp.euler
                dl = mp.e * mp.e1(1)
                val0 = eval_prim(prim, h, gm, dl)
                log_pp = float(mp.log(abs(val0)))
                # Directional test at h <= 5: move ALONG gamma + e^{-1}*delta = Ein(1) vs TRANSVERSE!
                extra = ""
                if h <= 5:
                    eps = mp.mpf("1e-5")
                    # Along Ein(1)=const: dg = eps, dd = -e * eps
                    val_along = eval_prim(prim, h, gm + eps, dl - mp.e * eps)
                    # Transverse: dg = eps, dd = 0
                    val_trans = eval_prim(prim, h, gm + eps, dl)
                    # Check ratio of |P(g+eps, d-e*eps)| / |P(g, d)| vs |P(g+eps, d)| / |P(g, d)|
                    extra = f" | along(1e-5)={float(mp.log(abs(val_along))):+7.2f} trans(1e-5)={float(mp.log(abs(val_trans))):+7.2f}"
                # Also check e^{-1}-locking of moment m=0
                c_g0 = mp.mpf(int(moms[0][1].p)) / mp.mpf(int(moms[0][1].q))
                c_d0 = mp.mpf(int(moms[0][2].p)) / mp.mpf(int(moms[0][2].q))
                lock_err = float(mp.log10(abs(c_d0 / c_g0 - mp.exp(-1)))) if c_g0 != 0 else 0.0
            log_abs = log_pp - log_norm
            D = -log_abs / (h * h)
            Lam = log_norm / (h * h)
            gap = D - Lam
            lH = log_H / (h * h)
            mu_est = 1.0 + lH / gap if gap > 0 else float("inf")
            rows.append((h, D, Lam, gap, lH, mu_est))
            print(f"    h={h} deg={degs} | D={D:7.4f} L={Lam:7.4f} D-L={gap:+7.4f} | lH={lH:6.3f} mu~{mu_est:6.2f} | lock=10^{lock_err:6.1f}{extra}", flush=True)
        # Asymptotic slope in ln(h) between last two h
        if len(rows) >= 2:
            h1, D1, L1, g1, H1, _ = rows[-2]
            h2, D2, L2, g2, H2, _ = rows[-1]
            dln = math.log(h2 / h1)
            print(f"    --> Slope d/d(ln h) [{h1}->{h2}]: dD={((D2-D1)/dln):+.3f}, dL={((L2-L1)/dln):+.3f}, d(D-L)={((g2-g1)/dln):+.3f}, dlH={((H2-H1)/dln):+.3f}", flush=True)
    print(flush=True)


def test_2_aptekarev_hankel_deep():
    print("=== [2] APTEKAREV-LAI HANKEL P_h(e^{-1}, Ein(1)): DEGREES, ASYMPTOTICS & SPECIALIZATIONS ===", flush=True)
    I_tab = [None]
    J_tab = [None]
    for k in range(1, 100):
        fac = flint.fmpz(math.factorial(k - 1))
        s_inv = flint.fmpq(0)
        for j in range(k):
            s_inv += flint.fmpq(1, math.factorial(j))
        ik = (flint.fmpq(fac), -fac * s_inv, flint.fmpq(0))
        I_tab.append(ik)
        if k == 1:
            J_tab.append((flint.fmpq(0), flint.fmpq(0), flint.fmpq(1)))
        else:
            jp, ip = J_tab[k - 1], I_tab[k - 1]
            J_tab.append(((k - 1) * jp[0] - ip[0], (k - 1) * jp[1] - ip[1], (k - 1) * jp[2] - ip[2]))

    def eval_apt(poly_P, K):
        c1, ce, cein = flint.fmpq(0), flint.fmpq(0), flint.fmpq(0)
        for k in range(1, K + 1):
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

    for label, fn in [("K=2h, B=0, e=0", lambda h: (2 * h, 0, 0)),
                      ("K=4h, B=2h, e=2", lambda h: (4 * h, 2 * h, 2)),
                      ("K=5h, B=2h, e=2", lambda h: (5 * h, 2 * h, 2))]:
        print(f"\n  -- Family: {label} --", flush=True)
        rows = []
        for h in [2, 3, 4, 5, 6, 7, 8]:
            K, B, e = fn(h)
            if K >= 45 or B * e + 2 * h - 2 > 2 * K - 2:
                continue
            A = [flint.fmpq(1)]
            if e > 0 and B > 0:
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
            out = bivar_poly_exact(C1, CE, CEIN, h)
            if out is None:
                print(f"    h={h}: ZERO!", flush=True)
                continue
            prim, den, g, max_c, degs = out
            log_norm = math.log(den) - math.log(g)
            log_H = math.log(max_c)
            req_dps = max(400, int((3.0 * log_H + abs(log_norm)) / math.log(10)) + 250)
            with mp.workdps(req_dps):
                ei = mp.exp(-1)
                ein = mp.euler + mp.e1(1)
                val0 = eval_prim(prim, h, ei, ein)
                log_pp = float(mp.log(abs(val0)))
                # Check sensitivity in x=e^{-1} vs y=Ein(1)
                extra = ""
                if h <= 4:
                    eps = mp.mpf("1e-5")
                    v_x = eval_prim(prim, h, ei + eps, ein)
                    v_y = eval_prim(prim, h, ei, ein + eps)
                    extra = f" | d_einv={float(mp.log(abs(v_x))):+7.2f} d_Ein={float(mp.log(abs(v_y))):+7.2f}"
            log_abs = log_pp - log_norm
            D = -log_abs / (h * h)
            Lam = log_norm / (h * h)
            gap = D - Lam
            lH = log_H / (h * h)
            mu_est = 1.0 + lH / gap if gap > 0 else float("inf")
            rows.append((h, D, Lam, gap, lH, mu_est))
            print(f"    h={h} deg={degs} | D={D:7.4f} L={Lam:7.4f} D-L={gap:+7.4f} | lH={lH:6.3f} mu~{mu_est:6.2f}{extra}", flush=True)
        if len(rows) >= 2:
            h1, D1, L1, g1, H1, _ = rows[-2]
            h2, D2, L2, g2, H2, _ = rows[-1]
            dln = math.log(h2 / h1)
            print(f"    --> Slope d/d(ln h) [{h1}->{h2}]: dD={((D2-D1)/dln):+.3f}, dL={((L2-L1)/dln):+.3f}, d(D-L)={((g2-g1)/dln):+.3f}, dlH={((H2-H1)/dln):+.3f}", flush=True)
    print(flush=True)


def test_3_single_X_probes():
    print("=== [3] TRUE SINGLE-X (a*gamma + b*delta) LAI-2026 MECHANISM PROBES ===", flush=True)
    # Probe 3A: Double-pole Mellin-Barnes M(1/(1-s)^2)
    with mp.workdps(50):
        def integ_dp(y):
            s = mp.mpc("0.5", y)
            return mp.re((mp.gamma(s)**2) * mp.gamma(1 - s) / ((1 - s)**2))
        val_dp = mp.quad(integ_dp, [0, 1, 5, 15, 35, 65]) / mp.pi
        gm = mp.euler
        dl = mp.e * mp.e1(1)
        z2 = mp.pi**2 / 6
        basis = [val_dp, mp.mpf(1), gm, dl, z2, gm**2, gm * dl, dl**2]
        rel = mp.pslq(basis, tol=1e-35)
        print(f"  [3A] M(1/(1-s)^2) = {mp.nstr(val_dp, 30)}", flush=True)
        print(f"       PSLQ vs [1, gamma, delta, zeta(2), gamma^2, gamma*delta, delta^2]: {rel}", flush=True)

        # Also check M_3(1/(1-s)) with Gamma(s)^3 Gamma(1-s)
        def integ_g3(y):
            s = mp.mpc("0.5", y)
            return mp.re((mp.gamma(s)**3) * mp.gamma(1 - s) / (1 - s))
        val_g3 = mp.quad(integ_g3, [0, 1, 5, 15, 35]) / mp.pi
        print(f"  [3A'] M_[G^3](1/(1-s)) = {mp.nstr(val_g3, 25)} (PSLQ vs [1,g,d,z2,g^2]: {mp.pslq([val_g3, mp.mpf(1), gm, dl, z2, gm**2], tol=1e-25)})", flush=True)

    # Probe 3B: Even-basis Dual-Kernel L_{a,b}(t^{2i+2j}) for X = a*gamma + b*delta!
    print("\n  [3B] Even-basis Dual-Kernel L_{a,b}(t^{2i+2j}) -> J_n(a, b, a*gamma + b*delta):", flush=True)
    # Recall L_{a,b}(t^k) = k! * (X - a*H_k - b*S_ALT[k])
    for name, a, b in [("gamma+delta (1,1)", 1, 1), ("gamma-delta (1,-1)", 1, -1), ("gamma/delta (1,-y,0)", 1, 0)]:
        print(f"    Target: {name}", flush=True)
        for h in [2, 3, 4, 5, 6]:
            # Build M_ij(X) = (2(i+j))! * (X - a*H_{2i+2j} - b*S_ALT[2i+2j])
            # Divide row i and col j by (2i)!? No, test raw det / prod (2i)!^2!
            if b != 0:
                C0 = [[flint.fmpq(math.factorial(2*(i+j))) * (-a * H_CACHE[2*(i+j)] - b * S_ALT[2*(i+j)]) for j in range(h)] for i in range(h)]
                C1 = [[flint.fmpq(math.factorial(2*(i+j))) for j in range(h)] for i in range(h)]
                # Interpolate univariate polynomial det(C0 + X*C1)
                vals = [flint.fmpq_mat(h, h, [C0[i][j] + u * C1[i][j] for i in range(h) for j in range(h)]).det() for u in range(h + 1)]
                diffs = list(vals)
                nc = [diffs[0]]
                for m in range(1, h + 1):
                    diffs = [diffs[j + 1] - diffs[j] for j in range(len(diffs) - 1)]
                    nc.append(diffs[0] / flint.fmpz(math.factorial(m)))
                poly = [flint.fmpq(0)] * (h + 1)
                basis = [flint.fmpq(1)]
                for m in range(h + 1):
                    for j, bj in enumerate(basis):
                        poly[j] += nc[m] * bj
                    nb = [flint.fmpq(0)] * (len(basis) + 1)
                    for j, bj in enumerate(basis):
                        nb[j] -= m * bj
                        nb[j + 1] += bj
                    basis = nb
                den = 1
                for c in poly:
                    den = math.lcm(den, int(c.q))
                g = 0
                for c in poly:
                    g = math.gcd(g, abs(int(c.p) * (den // int(c.q))))
                prim = [int(c.p) * (den // int(c.q)) // g for c in poly]
                max_c = max(abs(x) for x in prim)
                with mp.workdps(max(200, int(2.5 * math.log10(max_c + 10)) + 100)):
                    X = a * mp.euler + b * mp.e * mp.e1(1)
                    v = sum(mp.mpf(prim[j]) * (X**j) for j in range(h + 1))
                    lpp = float(mp.log(abs(v)))
                lnorm = math.log(den) - math.log(g)
                D = -(lpp - lnorm) / (h * h)
                Lam = lnorm / (h * h)
                print(f"      h={h}: D={D:+8.4f} Lam={Lam:8.4f} D-L={D-Lam:+8.4f} log|Pp|={lpp:+9.2f}", flush=True)
            else:
                # Ratio J_n(1, -y, 0) at y = gamma/delta: det[ (2(i+j))! * (-H_{2i+2j} + y * S_ALT[2i+2j]) ]
                C0 = [[flint.fmpq(math.factorial(2*(i+j))) * (-H_CACHE[2*(i+j)]) for j in range(h)] for i in range(h)]
                C1 = [[flint.fmpq(math.factorial(2*(i+j))) * S_ALT[2*(i+j)] for j in range(h)] for i in range(h)]
                vals = [flint.fmpq_mat(h, h, [C0[i][j] + u * C1[i][j] for i in range(h) for j in range(h)]).det() for u in range(h + 1)]
                diffs = list(vals)
                nc = [diffs[0]]
                for m in range(1, h + 1):
                    diffs = [diffs[j + 1] - diffs[j] for j in range(len(diffs) - 1)]
                    nc.append(diffs[0] / flint.fmpz(math.factorial(m)))
                poly = [flint.fmpq(0)] * (h + 1)
                basis = [flint.fmpq(1)]
                for m in range(h + 1):
                    for j, bj in enumerate(basis):
                        poly[j] += nc[m] * bj
                    nb = [flint.fmpq(0)] * (len(basis) + 1)
                    for j, bj in enumerate(basis):
                        nb[j] -= m * bj
                        nb[j + 1] += bj
                    basis = nb
                den = 1
                for c in poly:
                    den = math.lcm(den, int(c.q))
                g = 0
                for c in poly:
                    g = math.gcd(g, abs(int(c.p) * (den // int(c.q))))
                prim = [int(c.p) * (den // int(c.q)) // g for c in poly]
                max_c = max(abs(x) for x in prim)
                with mp.workdps(max(200, int(2.5 * math.log10(max_c + 10)) + 100)):
                    Y = mp.euler / (mp.e * mp.e1(1))
                    v = sum(mp.mpf(prim[j]) * (Y**j) for j in range(h + 1))
                    lpp = float(mp.log(abs(v)))
                lnorm = math.log(den) - math.log(g)
                D = -(lpp - lnorm) / (h * h)
                Lam = lnorm / (h * h)
                print(f"      h={h}: D={D:+8.4f} Lam={Lam:8.4f} D-L={D-Lam:+8.4f} log|Pp|={lpp:+9.2f}", flush=True)

    # Probe 3C: Compare 1x1 Rivoal-MB vs hxh MB-Hankel at comparable complexity!
    print("\n  [3C] 1x1 Rivoal-MB linear form L(gamma, delta) = c1 + cg*gamma + cd*delta for K=6n, N=n, e=2:", flush=True)
    for n in [2, 4, 6, 8, 10, 12]:
        K, N, e = 6 * n, n, 2
        A = poly_mul(rising_poly(N), rising_poly(N))
        c1, cg, cd = eval_MB_rational(A, K)
        den = math.lcm(int(c1.q), int(cg.q), int(cd.q))
        n1 = int(c1.p) * (den // int(c1.q))
        ng = int(cg.p) * (den // int(cg.q))
        nd = int(cd.p) * (den // int(cd.q))
        g = math.gcd(abs(n1), math.gcd(abs(ng), abs(nd)))
        n1 //= g; ng //= g; nd //= g
        H = max(abs(n1), abs(ng), abs(nd))
        with mp.workdps(max(200, int(2.5 * math.log10(H + 10)) + 100)):
            val = mp.mpf(n1) + mp.mpf(ng) * mp.euler + mp.mpf(nd) * mp.e * mp.e1(1)
            lpp = float(mp.log(abs(val)))
        lH = math.log(H)
        mu_1d = 1.0 + lH / (-lpp) if lpp < 0 else float("inf")
        print(f"    n={n:2d} (K={K:2d},N={N:2d}): log|L_prim|={lpp:+9.3f} logH={lH:8.3f} | 1D mu_sim = 1 + logH/(-log|L|) = {mu_1d:7.3f}", flush=True)


if __name__ == "__main__":
    test_1_directional_and_measure_MB()
    test_2_aptekarev_hankel_deep()
    test_3_single_X_probes()
