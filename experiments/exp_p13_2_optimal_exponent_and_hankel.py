"""
Phase 13.2 — Testing the Exact Critical Ratio K = 2N + 1 (e=2) in 1D Mellin-Barnes AND h x h MB-Hankel!
AND Checking Exact Saddle-Point / p-adic Cancellation for Simultaneous Exponent mu(gamma, delta) -> 3!

Tests:
  [1] 1D Mellin-Barnes M((s)_n^2 / (1 - s)_{2n+1}) for n = 2..30:
      Check den, gcd, log|L_prim|/(n ln n), logH/(n ln n), and mu_1D = 1 + logH / (-log|L_prim|)!
      Also test K = 2n + r for r = 1, 2, 3, 4 and e = 2, 3!
  [2] h x h MB-Hankel at critical ratios K = 2N + 2h (and K = 2N + 3h, etc.):
      Test if Hankel beats 1D OR hits mu -> 3 (or even better!) on (gamma, delta)!
  [3] Check EXACT integrality of (2n+1)!? Wait: check exact prime factorization of den in K=2n+1, N=n, e=2!
      Is d_{2n} * C(2n, n) * ... enough to clear ALL denominators?!
  [4] Also test NON-LOCKED (Direction 2) quick probe:
      - Can a p-adic / Mahler / Ramanujan / Stokes-shifted Mellin-Barnes kernel (e.g. Gamma(s)^2 Gamma(1-s) * cos/sin or 2^s)
        produce ANY linear form in (1, gamma, delta) with C_delta / C_gamma != e^{-1}?
"""
import math
import flint
import mpmath as mp

MAX_K = 140
S_ALT = [0] * (MAX_K + 1)
for _k in range(1, MAX_K + 1):
    S_ALT[_k] = S_ALT[_k - 1] + ((-1)**(_k - 1)) * math.factorial(_k - 1)

POLY_FALL = [[flint.fmpq(1)]]
for _k in range(1, MAX_K):
    prev = POLY_FALL[-1]
    nxt = [flint.fmpq(0)] * (_k + 1)
    for j, cj in enumerate(prev):
        nxt[j] += _k * cj
        nxt[j + 1] -= cj
    POLY_FALL.append(nxt)

M_POW = []
for _m in range(MAX_K):
    I_m_1 = flint.fmpq(-((-1)**_m) * S_ALT[_m])
    I_m_d = flint.fmpq((-1)**_m)
    rem_1, rem_d = I_m_1, I_m_d
    for j in range(_m):
        rem_1 -= POLY_FALL[_m][j] * M_POW[j][0]
        rem_d -= POLY_FALL[_m][j] * M_POW[j][1]
    lead = POLY_FALL[_m][_m]
    M_POW.append((rem_1 / lead, rem_d / lead))

M_POLE = [None]
for _k in range(1, MAX_K):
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


def lcm_upto(m):
    res = 1
    for i in range(1, m + 1):
        res = math.lcm(res, i)
    return res


def test_1_critical_1D_MB():
    print("=== [1] CRITICAL 1D MELLIN-BARNES M((s)_n^2 / (1 - s)_{2n+r}): TESTING mu(gamma, delta) -> 3!! ===", flush=True)
    for r in [1, 2]:
        print(f"\n  -- Family: K = 2n + {r}, N = n, e = 2 --", flush=True)
        for n in [2, 4, 6, 8, 10, 14, 18, 22, 26, 30, 36]:
            K = 2 * n + r
            if K >= MAX_K:
                continue
            rp = rising_poly(n)
            A = poly_mul(rp, rp)
            c1, cg, cd = eval_MB_rational(A, K)
            den = math.lcm(int(c1.q), int(cg.q), int(cd.q))
            n1 = int(c1.p) * (den // int(c1.q))
            ng = int(cg.p) * (den // int(cg.q))
            nd = int(cd.p) * (den // int(cd.q))
            g = math.gcd(abs(n1), math.gcd(abs(ng), abs(nd)))
            n1 //= g; ng //= g; nd //= g
            H = max(abs(n1), abs(ng), abs(nd))
            dK = lcm_upto(K)
            # Check exact ratio den / dK!
            div_by_dK = (dK % den == 0)
            with mp.workdps(max(300, int(2.5 * math.log10(H + 10)) + 120)):
                val = mp.mpf(n1) + mp.mpf(ng) * mp.euler + mp.mpf(nd) * mp.e * mp.e1(1)
                lpp = float(mp.log(abs(val)))
            lH = math.log(H)
            lden = math.log(den)
            mu = 1.0 + lH / (-lpp) if lpp < 0 else float("inf")
            print(
                f"    n={n:2d} (K={K:2d}) | den|dK? {str(div_by_dK):5s} log(den)/n={lden/n:6.3f} "
                f"| (-log|Lp|)/(n ln n)={-lpp/(n*math.log(n)):6.3f} | logH/(n ln n)={lH/(n*math.log(n)):6.3f} "
                f"| log|Lp|={lpp:+9.2f} | mu_1D = {mu:6.3f}",
                flush=True,
            )
    # Also test shifting (s)_n -> (s+1)_n or (s)_{n+1} to see if den | d_{K-1} ALWAYS!
    print("\n  -- Family: K = 2n + 1, W(s) = (s)_n^2 / (1-s)_{2n+1}: checking EXACT den vs d_{2n} --", flush=True)
    for n in [1, 2, 3, 4, 5, 6, 7, 8]:
        K = 2 * n + 1
        rp = rising_poly(n)
        A = poly_mul(rp, rp)
        c1, cg, cd = eval_MB_rational(A, K)
        d2n = lcm_upto(2 * n)
        print(f"    n={n}: c1.q={int(c1.q)}, cg.q={int(cg.q)}, cd.q={int(cd.q)} | d_{{2n}}={d2n} | den|d_{{2n}}? {d2n % math.lcm(int(c1.q), int(cg.q), int(cd.q)) == 0}", flush=True)
    print(flush=True)


def test_2_critical_3_zeros_and_shifted():
    print("=== [2] TESTING GENERAL K = a*n + 1, N = b*n, e = 2, 3, 4 FOR EVEN BETTER mu_1D! ===", flush=True)
    # Note: for e=2, K=2n+1, N=n: Archimedean = -n ln n, Height = 2n ln n -> mu = 3!
    # What about e=2, K=2n+1 with DIFFERENT zeros, e.g., W(s) = (s)_n (s)_m / (1-s)_{n+m+1}?
    # What about e=3, W(s) = (s)_n^3 / (1-s)_{3n+1}?
    for label, fn in [
        ("e=1, K=n+1, N=n",   lambda n: (n + 1, n, 1)),
        ("e=2, K=2n+1, N=n",  lambda n: (2 * n + 1, n, 2)),
        ("e=3, K=3n+1, N=n",  lambda n: (3 * n + 1, n, 3)),
        ("e=4, K=4n+1, N=n",  lambda n: (4 * n + 1, n, 4)),
    ]:
        print(f"  -- {label} --", flush=True)
        for n in [4, 8, 12, 16, 20]:
            K, N, e = fn(n)
            if K >= MAX_K:
                continue
            rp = rising_poly(N)
            A = [flint.fmpq(1)]
            for _ in range(e):
                A = poly_mul(A, rp)
            c1, cg, cd = eval_MB_rational(A, K)
            den = math.lcm(int(c1.q), int(cg.q), int(cd.q))
            n1 = int(c1.p) * (den // int(c1.q))
            ng = int(cg.p) * (den // int(cg.q))
            nd = int(cd.p) * (den // int(cd.q))
            g = math.gcd(abs(n1), math.gcd(abs(ng), abs(nd)))
            n1 //= g; ng //= g; nd //= g
            H = max(abs(n1), abs(ng), abs(nd))
            dK = lcm_upto(K - 1)
            with mp.workdps(max(300, int(2.5 * math.log10(H + 10)) + 120)):
                val = mp.mpf(n1) + mp.mpf(ng) * mp.euler + mp.mpf(nd) * mp.e * mp.e1(1)
                lpp = float(mp.log(abs(val)))
            lH = math.log(H)
            mu = 1.0 + lH / (-lpp) if lpp < 0 else float("inf")
            print(
                f"    n={n:2d} (K={K:2d}) | den|d_{{K-1}}? {str(dK % den == 0):5s} log(den)/n={math.log(den)/n:6.2f} "
                f"| (-log|Lp|)/(n ln n)={-lpp/(n*math.log(n)):+6.3f} | logH/(n ln n)={lH/(n*math.log(n)):6.3f} | mu={mu:7.3f}",
                flush=True,
            )
    print(flush=True)


def test_3_critical_MB_hankel():
    print("=== [3] CRITICAL-RATIO MB-HANKEL (K = 2N + 2h + 1) ON (gamma, delta) ===", flush=True)
    # Test W(s) = (s)_N^2 / (1-s)_K where K = 2N + 2h - 1 (so max deg(W s^{2h-2}) = -1!)
    def bivar_stats(C1, CG, CD, h):
        grid = [[None] * (h + 1) for _ in range(h + 1)]
        for u in range(h + 1):
            for v in range(h + 1):
                M = flint.fmpq_mat(h, h, [C1[i][j] + u * CG[i][j] + v * CD[i][j] for i in range(h) for j in range(h)])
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
                g = math.gcd(g, abs(int(coeffs[p][q].p) * (den // int(coeffs[p][q].q))))
        if g == 0:
            return None
        prim = [[int(coeffs[p][q].p) * (den // int(coeffs[p][q].q)) // g for q in range(h + 1)] for p in range(h + 1)]
        max_c = max(abs(prim[p][q]) for p in range(h + 1) for q in range(h + 1))
        log_norm = math.log(den) - math.log(g)
        log_H = math.log(max_c)
        req_dps = max(400, int((3.0 * log_H + abs(log_norm)) / math.log(10)) + 200)
        with mp.workdps(req_dps):
            gm, dl = mp.euler, mp.e * mp.e1(1)
            val = sum(mp.mpf(prim[p][q]) * (gm**p) * (dl**q) for p in range(h + 1) for q in range(h + 1) if prim[p][q] != 0)
            lpp = float(mp.log(abs(val)))
        D = -(lpp - log_norm) / (h * h)
        Lam = log_norm / (h * h)
        return D, Lam, D - Lam, log_H / (h * h), 1.0 + (log_H / (h * h)) / (D - Lam) if D > Lam else float("inf")

    for label, fn in [
        ("K=4h+1, N=h, e=2",     lambda h: (4 * h + 1, h, 2)),
        ("K=6h+1, N=2h, e=2",    lambda h: (6 * h + 1, 2 * h, 2)),
        ("K=8h+1, N=3h, e=2",    lambda h: (8 * h + 1, 3 * h, 2)),
        ("K=10h+1, N=4h, e=2",   lambda h: (10 * h + 1, 4 * h, 2)),
    ]:
        print(f"  -- {label} --", flush=True)
        for h in [2, 3, 4, 5, 6, 7, 8]:
            K, N, e = fn(h)
            if K >= MAX_K:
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
            res = bivar_stats(C1, CG, CD, h)
            if res is None:
                continue
            D, Lam, gap, lH, mu = res
            print(f"    h={h} (K={K:2d},N={N:2d}) | D={D:7.4f} L={Lam:7.4f} D-L={gap:+7.4f} | lH={lH:6.3f} | mu~{mu:6.3f}", flush=True)


if __name__ == "__main__":
    test_1_critical_1D_MB()
    test_2_critical_3_zeros_and_shifted()
    test_3_critical_MB_hankel()
