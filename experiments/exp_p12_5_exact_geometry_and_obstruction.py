"""
Phase 12.5 — Decisive Geometric Locus Test & Polynomial+Pole Lock-Breaking Test!

Tests:
  [1] DECISIVE GEOMETRIC LOCUS TEST on MB-Hankel P_h(gamma, delta) (K=6h,N=h,e=2 and K=10h,N=2h,e=2):
      Evaluate log|P_prim(x, y)| at FOUR points:
        (a) True point (gamma, delta)
        (b) (Ein(1), 0)  [on locking line x + e^{-1}*y = Ein(1), with y = 0!]
        (c) (x*, x*)     [on locking line x + e^{-1}*y = Ein(1), with x/y = 1!]
        (d) (gamma + 0.1, delta) [off locking line!]
      Also compare |M(P)| vs |e^{-1} int_0^1 e^x P(x) dx| directly!
  [2] POLYNOMIAL + POLE MIXING (deg(num) >= K) in MB-Hankel:
      Does allowing quotient polynomials (pure delta) break e^{-1}-locking while preserving D - Lam > 0?
  [3] APTEKAREV-LAI HANKEL P_h(e^{-1}, Ein(1)) GEOMETRIC LOCUS & TRUE SINGLE-X TEST:
      Can Aptekarev's functional produce a single-X Lai determinant J_h(a, b, a*e^{-1} + b*Ein(1))?
      Check exact values on lines, and check if P_h(x, y) is localized at the point (e^{-1}, Ein(1))!
  [4] EXACT SMALL WITNESSES FOR LEAN 4 FORMALIZATION:
      Print exact primitive polynomials for MB-Hankel (h=2,3) and Apt-Hankel (h=2,3) + exact nonvanishing!
"""
import math
import flint
import mpmath as mp

MAX_N = 160
H_CACHE = [flint.fmpq(0)] * (MAX_N + 1)
for _k in range(1, MAX_N + 1):
    H_CACHE[_k] = H_CACHE[_k - 1] + flint.fmpq(1, _k)

S_ALT = [0] * (MAX_N + 1)
for _k in range(1, MAX_N + 1):
    S_ALT[_k] = S_ALT[_k - 1] + ((-1)**(_k - 1)) * math.factorial(_k - 1)

POLY_FALL = [[flint.fmpq(1)]]
for _k in range(1, 120):
    prev = POLY_FALL[-1]
    nxt = [flint.fmpq(0)] * (_k + 1)
    for j, cj in enumerate(prev):
        nxt[j] += _k * cj
        nxt[j + 1] -= cj
    POLY_FALL.append(nxt)

M_POW = []
for _m in range(120):
    I_m_1 = flint.fmpq(-((-1)**_m) * S_ALT[_m])
    I_m_d = flint.fmpq((-1)**_m)
    rem_1, rem_d = I_m_1, I_m_d
    for j in range(_m):
        rem_1 -= POLY_FALL[_m][j] * M_POW[j][0]
        rem_d -= POLY_FALL[_m][j] * M_POW[j][1]
    lead = POLY_FALL[_m][_m]
    M_POW.append((rem_1 / lead, rem_d / lead))

M_POLE = [None]
for _k in range(1, 120):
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
    for p in range(h + 1):
        for q in range(h + 1):
            ns = int(coeffs[p][q].p) * (den // int(coeffs[p][q].q)) // g
            prim[p][q] = ns
            if abs(ns) > max_c:
                max_c = abs(ns)
    return prim, den, g, max_c


def eval_prim(prim, h, x_mp, y_mp):
    val = mp.mpf(0)
    for p in range(h + 1):
        xp = x_mp**p
        for q in range(h + 1):
            ns = prim[p][q]
            if ns != 0:
                val += mp.mpf(ns) * xp * (y_mp**q)
    return val


def test_1_decisive_locus_MB():
    print("=== [1] DECISIVE GEOMETRIC LOCUS TEST: MB-HANKEL P_h(x, y) ON vs OFF x + e^{-1}*y = Ein(1) ===", flush=True)
    for label, fn in [("K=6h, N=h, e=2", lambda h: (6 * h, h, 2)),
                      ("K=10h, N=2h, e=2", lambda h: (10 * h, 2 * h, 2))]:
        print(f"\n  -- Family: {label} --", flush=True)
        for h in [2, 3, 4, 5, 6]:
            K, N, e = fn(h)
            A = poly_mul(rising_poly(N), rising_poly(N))
            moms = []
            cur = A
            for m in range(2 * h - 1):
                moms.append(eval_MB_rational(cur, K))
                cur = [flint.fmpq(0)] + cur
            C1 = [[moms[i + j][0] for j in range(h)] for i in range(h)]
            CG = [[moms[i + j][1] for j in range(h)] for i in range(h)]
            CD = [[moms[i + j][2] for j in range(h)] for i in range(h)]
            prim, den, g, max_c = bivar_poly_exact(C1, CG, CD, h)
            log_H = math.log(max_c)
            req_dps = max(400, int((3.0 * log_H + 200) / math.log(10)) + 200)
            with mp.workdps(req_dps):
                gm = mp.euler
                dl = mp.e * mp.e1(1)
                ein = gm + mp.e1(1)
                ei = mp.exp(-1)
                # Four test points:
                # (a) true (gamma, delta)
                va = eval_prim(prim, h, gm, dl)
                # (b) (Ein(1), 0) -- on locking line, delta = 0!
                vb = eval_prim(prim, h, ein, mp.mpf(0))
                # (c) (x*, x*) on locking line with x/y = 1!
                xs = ein / (1 + ei)
                vc = eval_prim(prim, h, xs, xs)
                # (d) (0, e*Ein(1)) -- on locking line, gamma = 0!
                vd = eval_prim(prim, h, mp.mpf(0), mp.e * ein)
                # (e) off locking line (gamma + 0.1, delta)
                ve = eval_prim(prim, h, gm + mp.mpf("0.1"), dl)
                # Also compare entry-level |M(P)| vs |C_delta - e^{-1} C_gamma| for m=0!
                c1_0 = mp.mpf(int(moms[0][0].p)) / mp.mpf(int(moms[0][0].q))
                cg_0 = mp.mpf(int(moms[0][1].p)) / mp.mpf(int(moms[0][1].q))
                cd_0 = mp.mpf(int(moms[0][2].p)) / mp.mpf(int(moms[0][2].q))
                M0 = abs(c1_0 + cg_0 * gm + cd_0 * dl)
                B0 = abs(cd_0 - ei * cg_0)
                print(
                    f"    h={h} | (g,d)={float(mp.log(abs(va))):+8.2f} | (Ein,0)={float(mp.log(abs(vb))):+8.2f} "
                    f"| (x*,x*)={float(mp.log(abs(vc))):+8.2f} | (0,eEin)={float(mp.log(abs(vd))):+8.2f} "
                    f"| off={float(mp.log(abs(ve))):+8.2f} | log(|B0|/|M0|)={float(mp.log(B0/M0)):+6.2f}",
                    flush=True,
                )
    print(flush=True)


def test_2_poly_pole_mixing():
    print("=== [2] POLYNOMIAL + POLE MIXING (deg(num) >= K) IN MB-HANKEL ===", flush=True)
    # Test W(s) = (s)_N^e / (1 - s)_K where N*e >= K (so quo(s) is nonzero -> pure delta!)
    configs = [
        ("K=2h, N=2h, e=1 (deg=0)", lambda h: (2 * h, 2 * h, 1)),
        ("K=2h, N=3h, e=1 (deg=+h)", lambda h: (2 * h, 3 * h, 1)),
        ("K=3h, N=2h, e=2 (deg=+h)", lambda h: (3 * h, 2 * h, 2)),
        ("K=4h, N=2h, e=2 (deg=0)", lambda h: (4 * h, 2 * h, 2)),
        ("K=4h, N=3h, e=2 (deg=+2h)", lambda h: (4 * h, 3 * h, 2)),
        ("K=5h, N=3h, e=2 (deg=+h)", lambda h: (5 * h, 3 * h, 2)),
    ]
    for label, fn in configs:
        print(f"  -- {label} --", flush=True)
        for h in [2, 3, 4, 5]:
            K, N, e = fn(h)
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
            prim, den, g, max_c = out
            log_norm = math.log(den) - math.log(g)
            log_H = math.log(max_c)
            req_dps = max(350, int((3.0 * log_H + abs(log_norm)) / math.log(10)) + 200)
            with mp.workdps(req_dps):
                gm = mp.euler
                dl = mp.e * mp.e1(1)
                ein = gm + mp.e1(1)
                va = eval_prim(prim, h, gm, dl)
                vb = eval_prim(prim, h, ein, mp.mpf(0))
                lpp = float(mp.log(abs(va)))
                lpb = float(mp.log(abs(vb)))
            D = -(lpp - log_norm) / (h * h)
            Lam = log_norm / (h * h)
            print(f"    h={h} (K={K:2d},N={N:2d},e={e}) | D={D:+8.4f} L={Lam:8.4f} D-L={D-Lam:+8.4f} | (g,d)={lpp:+8.2f} (Ein,0)={lpb:+8.2f}", flush=True)
    print(flush=True)


def test_3_aptekarev_locus_and_single_X():
    print("=== [3] APTEKAREV-LAI HANKEL P_h(e^{-1}, Ein(1)): LOCUS TEST ===", flush=True)
    I_tab = [None]
    J_tab = [None]
    for k in range(1, 60):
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

    # Test K=4h, B=2h, e=2 for h=2,3,4
    for h in [2, 3, 4]:
        K, B, e = 4 * h, 2 * h, 2
        fp = falling_zero_poly(B)
        A = poly_mul(fp, fp)
        moms = []
        cur = A
        for m in range(2 * h - 1):
            moms.append(eval_apt(cur, K))
            cur = [flint.fmpq(0)] + cur
        C1 = [[moms[i + j][0] for j in range(h)] for i in range(h)]
        CE = [[moms[i + j][1] for j in range(h)] for i in range(h)]
        CEIN = [[moms[i + j][2] for j in range(h)] for i in range(h)]
        prim, den, g, max_c = bivar_poly_exact(C1, CE, CEIN, h)
        # Check ratio CE/CEIN across entries!
        with mp.workdps(300):
            ei = mp.exp(-1)
            ein = mp.euler + mp.e1(1)
            # Evaluate at true (e^{-1}, Ein(1)), and along tangent directions!
            v0 = eval_prim(prim, h, ei, ein)
            # Check gradient at (e^{-1}, Ein(1))
            eps = mp.mpf("1e-30")
            gx = (eval_prim(prim, h, ei + eps, ein) - v0) / eps
            gy = (eval_prim(prim, h, ei, ein + eps) - v0) / eps
            slope = -gx / gy  # tangent dy/dx
            # Move ALONG tangent by 1e-2!
            step = mp.mpf("1e-2")
            vtang = eval_prim(prim, h, ei + step, ein + slope * step)
            # Check CE[0][0]/CEIN[0][0] vs slope
            r0 = (mp.mpf(int(CE[0][0].p)) / mp.mpf(int(CE[0][0].q))) / (mp.mpf(int(CEIN[0][0].p)) / mp.mpf(int(CEIN[0][0].q)))
            r1 = (mp.mpf(int(CE[0][1].p)) / mp.mpf(int(CE[0][1].q))) / (mp.mpf(int(CEIN[0][1].p)) / mp.mpf(int(CEIN[0][1].q)))
            print(
                f"  Apt h={h} (K={K},B={B}): log|P(ei,Ein)|={float(mp.log(abs(v0))):+8.2f} "
                f"| tangent_slope={mp.nstr(slope, 10)} | log|P(tang 1e-2)|={float(mp.log(abs(vtang))):+8.2f} "
                f"| r0={mp.nstr(r0, 8)} r1={mp.nstr(r1, 8)}",
                flush=True,
            )
    print(flush=True)


def test_4_small_lean_witnesses():
    print("=== [4] EXACT SMALL WITNESSES FOR LEAN 4 FORMALIZATION ===", flush=True)
    # MB-Hankel h=2, K=6, N=1, e=2 (Wait: K=6h=12, N=h=2, e=2 -> small!)
    # Also test tiny K=6, N=1, e=2, h=2!
    for K, N, e, h in [(6, 1, 2, 2), (8, 2, 2, 2), (12, 2, 2, 2)]:
        A = poly_mul(rising_poly(N), rising_poly(N))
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
            continue
        prim, den, g, max_c = out
        with mp.workdps(100):
            v = eval_prim(prim, h, mp.euler, mp.e * mp.e1(1))
        print(f"  MB (K={K}, N={N}, e={e}, h={h}): val = {mp.nstr(v, 15)}, log|val| = {float(mp.log(abs(v))):+.4f}", flush=True)
        for p in range(h + 1):
            for q in range(h + 1):
                if prim[p][q] != 0:
                    print(f"    c[{p},{q}] = {prim[p][q]}", flush=True)


if __name__ == "__main__":
    test_1_decisive_locus_MB()
    test_2_poly_pole_mixing()
    test_3_aptekarev_locus_and_single_X()
    test_4_small_lean_witnesses()
