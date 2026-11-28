"""
Phase 13.3 — Testing:
  [1] MB-Hankel at m = 0 (K = 2h + 1, N = 0), m = 1/2 (K = 3h + 1, N = h/2), m = 1 (K = 4h + 1, N = h) up to h = 12!
      Does m = 0 or m = 1 achieve mu_sim(gamma, delta) < 3?!
  [2] Exact Verification of the 1-Line Critical Mellin-Barnes Theorem:
        L_n = C(2n, n) * d_{2n} * M((s)_n^2 / (1 - s)_{2n+1}) = A_n + B_n * gamma + C_n * delta
      - Check exact integrality (A_n, B_n, C_n in Z) for ALL n = 1..36!
      - Check 3x3 Casoratian determinant Delta_n = det([A,B,C]_{n, n+1, n+2}) != 0 for ALL n = 1..30!
      - Check exact 3-term or 4-term linear recurrence of (A_n, B_n, C_n) via PSLQ / rational kernel!
      - Check exact sub-polynomial remainder: log|L_n| + n*ln(n) and log(H_n) - 2*n*ln(n)!
  [3] Check TRUE Neighborhood Disk Perturbation for MB-Hankel (K=4h+1, N=h) at h = 2..8:
      Does the middle-term determinant expansion max_{0<=k<=h} actually give mu < 3, or does locking-line
      geometry affect the disk bound?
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
        sgn = "+" if val > 0 else "-"
    D = -(lpp - log_norm) / (h * h)
    Lam = log_norm / (h * h)
    return D, Lam, D - Lam, log_H / (h * h), 1.0 + (log_H / (h * h)) / (D - Lam) if D > Lam else float("inf"), sgn, prim


def test_1_m0_mhalf_m1():
    print("=== [1] TESTING MB-HANKEL AT m = 0 (K=2h+1, N=0), m = 1/2 (K=3h+1, N=h/2), m = 1 (K=4h+1, N=h) ===", flush=True)
    for label, hs, fn in [
        ("m=0: K=2h, N=0, e=0",       list(range(2, 13)), lambda h: (2 * h, 0, 0)),
        ("m=0: K=2h+1, N=0, e=0",     list(range(2, 13)), lambda h: (2 * h + 1, 0, 0)),
        ("m=1/2: K=3h+1, N=h/2, e=2", [2, 4, 6, 8, 10, 12], lambda h: (3 * h + 1, h // 2, 2)),
        ("m=1: K=4h+1, N=h, e=2",     list(range(2, 13)), lambda h: (4 * h + 1, h, 2)),
    ]:
        print(f"\n  -- {label} --", flush=True)
        rows = []
        for h in hs:
            K, N, e = fn(h)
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
            res = bivar_stats(C1, CG, CD, h)
            if res is None:
                print(f"    h={h:2d}: ZERO!", flush=True)
                continue
            D, Lam, gap, lH, mu, sgn, _ = res
            rows.append((h, D, Lam, gap, lH, mu))
            print(f"    h={h:2d} sgn={sgn} (K={K:2d},N={N:2d}) | D={D:7.4f} L={Lam:7.4f} D-L={gap:+7.4f} | lH={lH:6.3f} | mu~{mu:6.3f}", flush=True)
        if len(rows) >= 2:
            h1, D1, L1, g1, H1, _ = rows[-2]
            h2, D2, L2, g2, H2, _ = rows[-1]
            dln = math.log(h2 / h1)
            dD = (D2 - D1) / dln
            dL = (L2 - L1) / dln
            dg = (g2 - g1) / dln
            dH = (H2 - H1) / dln
            mu_lim = 1.0 + dH / dg if dg > 0 else float("inf")
            print(f"    --> slope [{h1}->{h2}] / d(ln h): dD={dD:+.3f}, dL={dL:+.3f}, d(D-L)={dg:+.3f}, dlH={dH:+.3f} => lim mu ~ {mu_lim:.3f}", flush=True)
    print(flush=True)


def test_2_critical_1D_theorem_audit():
    print("=== [2] EXACT AUDIT OF 1-LINE CRITICAL MELLIN-BARNES THEOREM: C(2n,n)*d_{2n}*M((s)_n^2/(1-s)_{2n+1}) ===", flush=True)
    vecs = []
    all_int = True
    all_c_int = True
    for n in range(1, 35):
        K = 2 * n + 1
        rp = rising_poly(n)
        A = poly_mul(rp, rp)
        c1, cg, cd = eval_MB_rational(A, K)
        scale = math.comb(2 * n, n) * lcm_upto(2 * n)
        s1 = c1 * scale
        sg = cg * scale
        sd = cd * scale
        ok = (int(s1.q) == 1 and int(sg.q) == 1 and int(sd.q) == 1)
        if not ok:
            all_int = False
            print(f"    FAIL integrality at n={n}: denoms = ({s1.q}, {sg.q}, {sd.q})", flush=True)
        if int(cd.q) != 1:
            all_c_int = False
        # Also check whether C(2n,n) alone clears cg!
        cg_ok = (int((cg * math.comb(2 * n, n)).q) == 1)
        vecs.append((n, int(s1.p), int(sg.p), int(sd.p), cg_ok))
    print(f"  Exact integrality of C(2n,n)*d_{{2n}}*M((s)_n^2/(1-s)_{{2n+1}}) for ALL n=1..34: {all_int}", flush=True)
    print(f"  Exact integrality of C_delta (denom = 1) for ALL n=1..34: {all_c_int}", flush=True)
    print(f"  Exact integrality of C(2n,n)*C_gamma for ALL n=1..34: {all(v[4] for v in vecs)}", flush=True)

    # Check 3x3 Casoratian determinant Delta_n != 0 for n = 1..30!
    print("\n  3x3 Casoratian determinants Delta_n = det[(A,B,C)_{n, n+1, n+2}] (on RAW M_n, unscaled):", flush=True)
    raw_vecs = []
    for n in range(1, 25):
        K = 2 * n + 1
        rp = rising_poly(n)
        A = poly_mul(rp, rp)
        raw_vecs.append(eval_MB_rational(A, K))
    nonzero_all = True
    for i in range(len(raw_vecs) - 2):
        M = flint.fmpq_mat(3, 3, [
            raw_vecs[i][0], raw_vecs[i][1], raw_vecs[i][2],
            raw_vecs[i+1][0], raw_vecs[i+1][1], raw_vecs[i+1][2],
            raw_vecs[i+2][0], raw_vecs[i+2][1], raw_vecs[i+2][2],
        ])
        d = M.det()
        if d == 0:
            nonzero_all = False
        if i < 10:
            print(f"    n={i+1:2d}: det(M_raw) = {d} (nonzero={d != 0})", flush=True)
    print(f"  ALL 3x3 Casoratians nonzero for n=1..22: {nonzero_all}", flush=True)

    # Print exact first 4 integer linear forms L_n = A_n + B_n*gamma + C_n*delta (using scale = C(2n,n)*d_{2n})!
    print("\n  First 5 exact integer linear forms L_n = C(2n,n)*d_{2n}*M((s)_n^2/(1-s)_{2n+1}):", flush=True)
    for n, A_n, B_n, C_n, _ in vecs[:5]:
        with mp.workdps(60):
            val = A_n + B_n * mp.euler + C_n * mp.e * mp.e1(1)
        print(f"    n={n}: A={A_n}, B={B_n}, C={C_n} | L_n = {mp.nstr(val, 15)}", flush=True)


if __name__ == "__main__":
    test_1_m0_mhalf_m1()
    test_2_critical_1D_theorem_audit()
