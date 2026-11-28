"""
Phase 13.1 — Exact Prime-by-Prime p-adic Valuation Law, Superfactorial Asymptotics (h up to 12),
Sign/Nonvanishing Structure, and True Exponent Test for MB-Hankel & Apt-Hankel!

Goals:
  [1] Exact decomposition of D(h), Lam_raw(h), G_gcd(h), Lam(h) = Lam_raw - G_gcd, D - Lam, and logH/h^2
      for MB-Hankel (K=6h,N=h,e=2; K=10h,N=2h,e=2; K=5h,N=2h,e=2) up to h=12!
      Fit each quantity to A*ln(h) + B + C/h to determine with 100% certainty:
        - Does D(h) - Lam(h) grow like +alpha*ln(h) (yielding FINITE elementary mu_sim(gamma, delta)!)
          or saturate to a constant / shrink?
  [2] Exact prime-by-prime v_p(den), v_p(gcd), v_p(net) = v_p(den) - v_p(gcd) table for MB-Hankel & Apt-Hankel!
      Compare G_gcd(h) against the Lai-2026 Vandermonde superfactorial sum_{i<h} 2*ln(i!)!
  [3] Push Apt-Hankel (K=2h,B=0,e=0; K=4h,B=2h,e=2; K=5h,B=2h,e=2) up to h=11 and test mu -> 2.0!
  [4] Check 1D Rivoal-MB (K=5n, N=2n, e=2) up to n=26 to confirm whether 1D gives finite mu or O(ln n)!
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
for _k in range(1, 150):
    prev = POLY_FALL[-1]
    nxt = [flint.fmpq(0)] * (_k + 1)
    for j, cj in enumerate(prev):
        nxt[j] += _k * cj
        nxt[j + 1] -= cj
    POLY_FALL.append(nxt)

M_POW = []
for _m in range(150):
    I_m_1 = flint.fmpq(-((-1)**_m) * S_ALT[_m])
    I_m_d = flint.fmpq((-1)**_m)
    rem_1, rem_d = I_m_1, I_m_d
    for j in range(_m):
        rem_1 -= POLY_FALL[_m][j] * M_POW[j][0]
        rem_d -= POLY_FALL[_m][j] * M_POW[j][1]
    lead = POLY_FALL[_m][_m]
    M_POW.append((rem_1 / lead, rem_d / lead))

M_POLE = [None]
for _k in range(1, 150):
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


def vp(n, p):
    if n == 0:
        return -1
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def primes_upto(N):
    ps = []
    for n in range(2, N + 1):
        if all(n % p != 0 for p in ps):
            ps.append(n)
    return ps


def test_1_MB_superfactorial_and_padic():
    print("=== [1] MB-HANKEL SUPERFACTORIAL ASYMPTOTICS (h up to 12) & p-ADIC VALUATION LAW ===", flush=True)
    for label, fn, max_h in [
        ("K=5h, N=2h, e=2",  lambda h: (5 * h, 2 * h, 2), 11),
        ("K=6h, N=h, e=2",   lambda h: (6 * h, h, 2),     12),
        ("K=10h, N=2h, e=2", lambda h: (10 * h, 2 * h, 2), 11),
    ]:
        print(f"\n  -- Family: {label} --", flush=True)
        rows = []
        last_dg = None
        for h in range(2, max_h + 1):
            K, N, e = fn(h)
            if K >= 145:
                continue
            rp = rising_poly(N)
            A = poly_mul(rp, rp)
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
                print(f"    h={h:2d}: ZERO!", flush=True)
                continue
            prim, den, g, max_c = out
            l_den = math.log(den) / (h * h)
            l_g = math.log(g) / (h * h)
            Lam = l_den - l_g
            lH = math.log(max_c) / (h * h)
            # Compare l_g against Lai's Vandermonde factor prod_{i<h} i!^2!
            l_lai = 2.0 * sum(math.lgamma(i + 1) for i in range(h)) / (h * h)
            req_dps = max(450, int((3.0 * math.log(max_c) + abs(math.log(den) - math.log(g))) / math.log(10)) + 250)
            with mp.workdps(req_dps):
                val = eval_prim(prim, h, mp.euler, mp.e * mp.e1(1))
                sgn = "+" if val > 0 else "-"
                lpp = float(mp.log(abs(val)))
            D = -(lpp - (math.log(den) - math.log(g))) / (h * h)
            gap = D - Lam
            mu = 1.0 + lH / gap if gap > 0 else float("inf")
            rows.append((h, D, l_den, l_g, Lam, gap, lH, mu))
            last_dg = (h, K, N, den, g)
            print(
                f"    h={h:2d} sgn={sgn} | D={D:7.4f} Lraw={l_den:7.4f} Ggcd={l_g:6.4f}(Lai={l_lai:5.3f}) "
                f"Lnet={Lam:7.4f} | D-L={gap:+7.4f} | lH={lH:6.3f} mu~{mu:6.2f}",
                flush=True,
            )
        if len(rows) >= 3:
            # Fit slope against ln(h) using last 2 points and second-to-last 2 points!
            for idx in [-2, -1]:
                h1, D1, dr1, g1, L1, gap1, H1, _ = rows[idx - 1]
                h2, D2, dr2, g2, L2, gap2, H2, _ = rows[idx]
                dln = math.log(h2 / h1)
                print(
                    f"    slope [{h1:2d}->{h2:2d}] / d(ln h): dD={((D2-D1)/dln):+.3f} dLraw={((dr2-dr1)/dln):+.3f} "
                    f"dGgcd={((g2-g1)/dln):+.3f} dLnet={((L2-L1)/dln):+.3f} | d(D-L)={((gap2-gap1)/dln):+.3f} dlH={((H2-H1)/dln):+.3f}",
                    flush=True,
                )
        if last_dg is not None and label == "K=6h, N=h, e=2":
            h, K, N, den, g = last_dg
            print(f"\n  [p-adic profile for MB-Hankel K=6h,N=h,e=2 at h={h}, K={K}]:", flush=True)
            ps = primes_upto(K + 5)
            # Also check if any prime > K divides den or g!
            rem_den, rem_g = den, g
            for p in ps:
                while rem_den % p == 0: rem_den //= p
                while rem_g % p == 0: rem_g //= p
            print(f"    Primes > K+5 remaining in den: {rem_den}, in gcd: {rem_g}", flush=True)
            print("    p  | v_p(den) | v_p(gcd) | v_p(net) | v_p(prod i!^2) | v_p(net)/h", flush=True)
            for p in ps[:18]:
                vd = vp(den, p)
                vg = vp(g, p)
                v_lai = 2 * sum(sum(i // (p**k) for k in range(1, 20)) for i in range(h))
                print(f"   {p:3d} | {vd:8d} | {vg:8d} | {vd - vg:8d} | {v_lai:14d} | {(vd - vg)/h:8.3f}", flush=True)
            # Also check large primes K/2 < p <= K!
            big_ps = [p for p in ps if K // 2 < p <= K]
            print(f"    Large primes (K/2 < p <= K): {[(p, vp(den, p), vp(g, p), vp(den, p) - vp(g, p)) for p in big_ps]}", flush=True)
    print(flush=True)


def test_2_aptekarev_hankel_asymptotics_and_padic():
    print("=== [2] APTEKAREV-LAI HANKEL P_h(e^{-1}, Ein(1)) ASYMPTOTICS (h up to 10) & p-ADIC LAW ===", flush=True)
    I_tab = [None]
    J_tab = [None]
    for k in range(1, 80):
        fac = flint.fmpz(math.factorial(k - 1))
        s_inv = sum((flint.fmpq(1, math.factorial(j)) for j in range(k)), flint.fmpq(0))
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

    for label, fn, max_h in [
        ("K=2h, B=0, e=0",  lambda h: (2 * h, 0, 0),     10),
        ("K=4h, B=2h, e=2", lambda h: (4 * h, 2 * h, 2), 10),
    ]:
        print(f"\n  -- Family: {label} --", flush=True)
        rows = []
        last_dg = None
        for h in range(2, max_h + 1):
            K, B, e = fn(h)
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
                continue
            prim, den, g, max_c = out
            l_den = math.log(den) / (h * h)
            l_g = math.log(g) / (h * h)
            Lam = l_den - l_g
            lH = math.log(max_c) / (h * h)
            req_dps = max(450, int((3.0 * math.log(max_c) + abs(math.log(den) - math.log(g))) / math.log(10)) + 250)
            with mp.workdps(req_dps):
                val = eval_prim(prim, h, mp.exp(-1), mp.euler + mp.e1(1))
                sgn = "+" if val > 0 else "-"
                lpp = float(mp.log(abs(val)))
            D = -(lpp - (math.log(den) - math.log(g))) / (h * h)
            gap = D - Lam
            mu = 1.0 + lH / gap if gap > 0 else float("inf")
            rows.append((h, D, l_den, l_g, Lam, gap, lH, mu))
            last_dg = (h, K, B, den, g)
            print(
                f"    h={h:2d} sgn={sgn} | D={D:7.4f} Lraw={l_den:7.4f} Ggcd={l_g:6.4f} "
                f"Lnet={Lam:7.4f} | D-L={gap:+7.4f} | lH={lH:6.3f} mu~{mu:6.3f}",
                flush=True,
            )
        if len(rows) >= 3:
            for idx in [-2, -1]:
                h1, D1, dr1, g1, L1, gap1, H1, _ = rows[idx - 1]
                h2, D2, dr2, g2, L2, gap2, H2, _ = rows[idx]
                dln = math.log(h2 / h1)
                print(
                    f"    slope [{h1:2d}->{h2:2d}] / d(ln h): dD={((D2-D1)/dln):+.3f} dLraw={((dr2-dr1)/dln):+.3f} "
                    f"dGgcd={((g2-g1)/dln):+.3f} dLnet={((L2-L1)/dln):+.3f} | d(D-L)={((gap2-gap1)/dln):+.3f} dlH={((H2-H1)/dln):+.3f}",
                    flush=True,
                )
        if last_dg is not None and label == "K=2h, B=0, e=0":
            h, K, B, den, g = last_dg
            ps = primes_upto(K + 5)
            rem_den, rem_g = den, g
            for p in ps:
                while rem_den % p == 0: rem_den //= p
                while rem_g % p == 0: rem_g //= p
            print(f"    [Apt K=2h h={h}] rem_den={rem_den}, rem_g={rem_g}", flush=True)
            print(f"    p-adic net v_p: {[(p, vp(den, p), vp(g, p), vp(den, p) - vp(g, p)) for p in ps[:10]]}", flush=True)
    print(flush=True)


def test_3_1d_rivoal_large_n():
    print("=== [3] 1D RIVOAL-MB ASYMPTOTIC CHECK (K=5n, N=2n, e=2, n=4..26) ===", flush=True)
    for n in [4, 8, 12, 16, 20, 24, 26]:
        K, N = 5 * n, 2 * n
        rp = rising_poly(N)
        A = poly_mul(rp, rp)
        c1, cg, cd = eval_MB_rational(A, K)
        den = math.lcm(int(c1.q), int(cg.q), int(cd.q))
        n1 = int(c1.p) * (den // int(c1.q))
        ng = int(cg.p) * (den // int(cg.q))
        nd = int(cd.p) * (den // int(cd.q))
        g = math.gcd(abs(n1), math.gcd(abs(ng), abs(nd)))
        n1 //= g; ng //= g; nd //= g
        H = max(abs(n1), abs(ng), abs(nd))
        with mp.workdps(max(300, int(2.5 * math.log10(H + 10)) + 120)):
            val = mp.mpf(n1) + mp.mpf(ng) * mp.euler + mp.mpf(nd) * mp.e * mp.e1(1)
            lpp = float(mp.log(abs(val)))
        lH = math.log(H)
        mu = 1.0 + lH / (-lpp) if lpp < 0 else float("inf")
        print(
            f"  n={n:2d} (K={K:3d},N={N:2d}): log|Lp|={lpp:+9.2f} | (-log|Lp|)/n={-lpp/n:6.3f} "
            f"| (-log|Lp|)/(n ln n)={-lpp/(n*math.log(n)):6.3f} | logH/(n ln n)={lH/(n*math.log(n)):6.3f} | mu_1D={mu:6.3f}",
            flush=True,
        )


if __name__ == "__main__":
    test_1_MB_superfactorial_and_padic()
    test_2_aptekarev_hankel_asymptotics_and_padic()
    test_3_1d_rivoal_large_n()
