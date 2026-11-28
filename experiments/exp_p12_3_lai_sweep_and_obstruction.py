"""
Phase 12.3 — High-Speed FLINT Asymptotic Sweep of Lai-Style Hankel Determinants for (1, gamma, delta) & (1, e^{-1}, Ein(1))!

Goals:
  [1] Identify the mystery constant M(1/s) = 0.745195956386096683...
  [2] Systematic sweep of MB-Hankel (Gamma(s)^2 Gamma(1-s) on (1, gamma, delta)) across
      pole ratios K/h = 3, 4, 5, 6, 8, zero counts N/h, exponents e = 0, 1, 2, 3, and sizes h = 2..9!
      Track whether ANY family maintains D - Lam > 0 asymptotically as h grows!
  [3] Systematic sweep of Apt-Hankel (sum (-1)^m/m! R(m) on (1, e^{-1}, Ein(1))) across
      Lai-type ratios K/h = 2, 3, 4, 5, B/h, e = 1, 2, 3, and sizes h = 2..8!
      Also check TRUE 1-VARIABLE specialization:
        - Can we construct a linear functional L_{a,b} on R_n(t) where ONLY X = a*gamma + b*delta appears?
        - Check the EXACT rank of [C_gamma(W_n s^k), C_delta(W_n s^k)]!
"""
import math
import flint
import mpmath as mp

mp.mp.dps = 120

GAMMA = mp.euler
DELTA = mp.e * mp.e1(1)
E_INV = mp.exp(-1)
EIN_1 = GAMMA + mp.e1(1)

MAX_N = 160
H_CACHE = [flint.fmpq(0)] * (MAX_N + 1)
for _k in range(1, MAX_N + 1):
    H_CACHE[_k] = H_CACHE[_k - 1] + flint.fmpq(1, _k)

S_ALT = [0] * (MAX_N + 1)
for _k in range(1, MAX_N + 1):
    S_ALT[_k] = S_ALT[_k - 1] + ((-1)**(_k - 1)) * math.factorial(_k - 1)


def test_1_identify_mystery_M_1_over_s():
    print("=== [1] IDENTIFYING M(1/s) = (1/2pi i) int_{1/2} Gamma(s)^2 Gamma(1-s) / s ds ===", flush=True)
    # Note: int_0^inf t^{s-1} f(t) dt = Gamma(s) Gamma(1-s) / s => f(t) = ln(1 + 1/t) (on Re s in (0,1))!
    # Wait: by Mellin Parseval, (1/2pi i) int_{1/2} Gamma(s) * [Gamma(s) Gamma(1-s) / s] ds
    # = int_0^inf e^{-t} * (Mellin^{-1} of Gamma(s)Gamma(1-s)/s at 1/t) dt!
    # Mellin^{-1} of Gamma(s)Gamma(1-s)/s at u is int_u^inf dt/(t(1+t)) = ln(1 + 1/u)!
    # At u = 1/t, that is ln(1 + t)!! Wait: int_0^inf e^{-t} ln(1+t) dt = delta = 0.596347, NOT 0.745195!
    # WAIT: Parseval is int_0^inf f(t) g(t) dt = (1/2pi i) int F(s) G(1-s) ds!
    # Here F(s) = Gamma(s) (Mellin of e^{-t}), so G(1-s) = Gamma(s)Gamma(1-s)/s => G(w) = Gamma(w)Gamma(1-w)/(1-w)!
    # Wait: what is Mellin^{-1} of Gamma(w)Gamma(1-w)/(1-w) at t?!
    # Check: d/dt [t * g(t)] has Mellin (1-w) G(w) = Gamma(w)Gamma(1-w) = Mellin of 1/(1+t)!
    # So t * g(t) = int_0^t du/(1+u) = ln(1+t), hence g(t) = ln(1+t)/t!!
    # CHECK int_0^inf e^{-t} * ln(1+t)/t dt!!
    with mp.workdps(50):
        val_num = mp.quad(lambda t: mp.exp(-t) * mp.log(1 + t) / t, [0, 1, 10, 50, mp.inf])
        def integ(y):
            s = mp.mpc("0.5", y)
            return mp.re((mp.gamma(s)**2) * mp.gamma(1 - s) / s)
        val_mb = mp.quad(integ, [0, 1, 5, 15, 35, 65]) / mp.pi
        print(f"  int_0^inf e^-t ln(1+t)/t dt = {mp.nstr(val_num, 30)}", flush=True)
        print(f"  M(1/s)                      = {mp.nstr(val_mb, 30)}", flush=True)
        print(f"  |diff|                      = {mp.nstr(abs(val_num - val_mb), 5)}", flush=True)
        basis = [mp.mpf(1), mp.euler, mp.e * mp.e1(1), mp.pi**2 / 6, mp.euler**2, (mp.e * mp.e1(1))**2, mp.euler * mp.e * mp.e1(1), mp.log(2), mp.log(2)**2]
        print(f"  PSLQ against weight-2 basis = {mp.pslq([val_num] + basis, tol=1e-35)}", flush=True)
    print(flush=True)


# Precompute exact Mellin-Barnes tables
POLY_FALL = [[flint.fmpq(1)]]
for _k in range(1, 100):
    prev = POLY_FALL[-1]
    nxt = [flint.fmpq(0)] * (_k + 1)
    for j, cj in enumerate(prev):
        nxt[j] += _k * cj
        nxt[j + 1] -= cj
    POLY_FALL.append(nxt)

M_POW = []
for _m in range(100):
    I_m_1 = flint.fmpq(-((-1)**_m) * S_ALT[_m])
    I_m_d = flint.fmpq((-1)**_m)
    rem_1, rem_d = I_m_1, I_m_d
    for j in range(_m):
        rem_1 -= POLY_FALL[_m][j] * M_POW[j][0]
        rem_d -= POLY_FALL[_m][j] * M_POW[j][1]
    lead = POLY_FALL[_m][_m]
    M_POW.append((rem_1 / lead, rem_d / lead))

M_POLE = [None]
for _k in range(1, 100):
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


def bivar_det_stats(C1, CX, CY, h, kind):
    """Exact bivariate polynomial P(X, Y) = det(C1 + X*CX + Y*CY) stats with dynamic ultra-high precision."""
    # Evaluate on (h+1)x(h+1) grid using FLINT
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
    max_c = 0
    prim = [[0] * (h + 1) for _ in range(h + 1)]
    for p in range(h + 1):
        for q in range(h + 1):
            ns = int(coeffs[p][q].p) * (den // int(coeffs[p][q].q))
            g = math.gcd(g, abs(ns))
    if g == 0:
        return None
    for p in range(h + 1):
        for q in range(h + 1):
            ns = int(coeffs[p][q].p) * (den // int(coeffs[p][q].q)) // g
            prim[p][q] = ns
            if abs(ns) > max_c:
                max_c = abs(ns)
    log_norm = math.log(den) - math.log(g)
    log_H = math.log(max_c) if max_c > 0 else 0.0
    # Dynamic precision: well above log_H + expected decay!
    req_dps = max(300, int((2.5 * log_H + abs(log_norm)) / math.log(10)) + 200)
    with mp.workdps(req_dps):
        if kind == "gd":
            x_mp = mp.euler
            y_mp = mp.e * mp.e1(1)
        else:
            x_mp = mp.exp(-1)
            y_mp = mp.euler + mp.e1(1)
        val_prim = mp.mpf(0)
        for p in range(h + 1):
            xp = x_mp**p
            for q in range(h + 1):
                ns = prim[p][q]
                if ns != 0:
                    val_prim += mp.mpf(ns) * xp * (y_mp**q)
        if val_prim == 0:
            return None
        log_pp = float(mp.log(abs(val_prim)))
        # Sanity check: ensure at least 50 digits of remaining accuracy beyond max_c!
        if log_H - log_pp > (req_dps - 50) * math.log(10):
            with mp.workdps(req_dps * 2):
                if kind == "gd":
                    x_mp = mp.euler
                    y_mp = mp.e * mp.e1(1)
                else:
                    x_mp = mp.exp(-1)
                    y_mp = mp.euler + mp.e1(1)
                val_prim = mp.mpf(0)
                for p in range(h + 1):
                    xp = x_mp**p
                    for q in range(h + 1):
                        ns = prim[p][q]
                        if ns != 0:
                            val_prim += mp.mpf(ns) * xp * (y_mp**q)
                log_pp = float(mp.log(abs(val_prim)))
    log_abs = log_pp - log_norm
    D = -log_abs / (h * h)
    Lam = log_norm / (h * h)
    return D, Lam, D - Lam, log_pp, log_H / (h * h)


def test_2_MB_hankel_sweep():
    print("=== [2] SYSTEMATIC ASYMPTOTIC SWEEP OF MELLIN-BARNES HANKEL ON (1, gamma, delta) ===", flush=True)
    print("  Testing W(s) = (s)_N^e / (1 - s)_K,  H_h(gamma, delta) = det[ M(W(s) s^{i+j}) ]_{0<=i,j<h}", flush=True)
    # Test multiple families (K_mult, N_mult, e) as h increases!
    families = [
        ("K=4h, N=0, e=0",      lambda h: (4 * h, 0, 0)),
        ("K=6h, N=0, e=0",      lambda h: (6 * h, 0, 0)),
        ("K=8h, N=0, e=0",      lambda h: (8 * h, 0, 0)),
        ("K=5h, N=h, e=1",      lambda h: (5 * h, h, 1)),
        ("K=6h, N=h, e=1",      lambda h: (6 * h, h, 1)),
        ("K=6h, N=2h, e=1",     lambda h: (6 * h, 2 * h, 1)),
        ("K=8h, N=2h, e=1",     lambda h: (8 * h, 2 * h, 1)),
        ("K=8h, N=h, e=2",      lambda h: (8 * h, h, 2)),
        ("K=10h, N=2h, e=2",    lambda h: (10 * h, 2 * h, 2)),
        ("K=6h, N=h, e=2",      lambda h: (6 * h, h, 2)),
    ]
    for label, fn in families:
        print(f"  -- Family: {label} --", flush=True)
        for h in [2, 3, 4, 5, 6, 7]:
            K, N, e = fn(h)
            if K >= 95 or N * e + 2 * h - 2 >= 95:
                continue
            A = [flint.fmpq(1)]
            if e > 0 and N > 0:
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
            res = bivar_det_stats(C1, CG, CD, h, "gd")
            if res is None:
                print(f"    h={h} (K={K:2d},N={N:2d},e={e}) | ZERO!", flush=True)
            else:
                D, Lam, gap, lpp, lH = res
                print(f"    h={h} (K={K:2d},N={N:2d},e={e}) | D={D:8.4f} Lam={Lam:8.4f} | D-L={gap:+8.4f} | log|Pp|={lpp:+9.2f} | logH/h^2={lH:6.3f}", flush=True)
    print(flush=True)


def test_3_aptekarev_hankel_sweep():
    print("=== [3] SYSTEMATIC ASYMPTOTIC SWEEP OF APTEKAREV-LAI HANKEL ON (1, e^{-1}, Ein(1)) ===", flush=True)
    I_tab = [None]
    J_tab = [None]
    for k in range(1, 90):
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
        assert len(poly_P) <= 2 * K - 1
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

    families = [
        ("K=2h, B=0, e=0",   lambda h: (2 * h, 0, 0)),
        ("K=3h, B=0, e=0",   lambda h: (3 * h, 0, 0)),
        ("K=4h, B=0, e=0",   lambda h: (4 * h, 0, 0)),
        ("K=3h, B=h, e=2",   lambda h: (3 * h, h, 2)),
        ("K=4h, B=h, e=2",   lambda h: (4 * h, h, 2)),
        ("K=4h, B=2h, e=2",  lambda h: (4 * h, 2 * h, 2)),
        ("K=5h, B=2h, e=2",  lambda h: (5 * h, 2 * h, 2)),
        ("K=6h, B=2h, e=3",  lambda h: (6 * h, 2 * h, 3)),
    ]
    for label, fn in families:
        print(f"  -- Family: {label} --", flush=True)
        for h in [2, 3, 4, 5, 6]:
            K, B, e = fn(h)
            if B * e + 2 * h - 2 > 2 * K - 2 or K >= 85:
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
            res = bivar_det_stats(C1, CE, CEIN, h, "apt")
            if res is None:
                print(f"    h={h} (K={K:2d},B={B:2d},e={e}) | ZERO!", flush=True)
            else:
                D, Lam, gap, lpp, lH = res
                print(f"    h={h} (K={K:2d},B={B:2d},e={e}) | D={D:8.4f} Lam={Lam:8.4f} | D-L={gap:+8.4f} | log|Pp|={lpp:+9.2f} | logH/h^2={lH:6.3f}", flush=True)
    print(flush=True)


if __name__ == "__main__":
    test_1_identify_mystery_M_1_over_s()
    test_2_MB_hankel_sweep()
    test_3_aptekarev_hankel_sweep()
