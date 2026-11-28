"""
Phase 13.5 — Exact k=0..h Taylor Derivative Profile (True Lai-Litsey Exponent mu_true!)
+ Exact Smooth Asymptotic Fit of MB-Hankel (m=1/2, m=1) & Apt-Hankel
+ Minimal Order-3 Recurrence Hunt for Critical 1D Mellin-Barnes M((s)_n^2 / (1-s)_{2n+1})!
"""
import math
import flint
import mpmath as mp

MAX_K = 140
H_CACHE = [flint.fmpq(0)] * (MAX_K + 1)
for _k in range(1, MAX_K + 1):
    H_CACHE[_k] = H_CACHE[_k - 1] + flint.fmpq(1, _k)

POLY_FALL = [[flint.fmpq(1)]]
for _k in range(1, MAX_K):
    prev = POLY_FALL[-1]
    nxt = [flint.fmpq(0)] * (_k + 1)
    for j, cj in enumerate(prev):
        nxt[j] += _k * cj
        nxt[j + 1] -= cj
    POLY_FALL.append(nxt)

M_POLE = [None]
for _k in range(1, MAX_K):
    fac = flint.fmpz(((-1)**(_k - 1)) * math.factorial(_k - 1))
    s_d = sum((flint.fmpq((-1)**j, math.factorial(j)) for j in range(_k)), flint.fmpq(0))
    s_1 = sum((flint.fmpq((-1)**j, j * math.factorial(j)) for j in range(1, _k)), flint.fmpq(0))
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


def eval_MB_proper(poly_Q, K):
    """For deg(poly_Q) < K: exact (c1, cg, cd)."""
    c1, cg, cd = flint.fmpq(0), flint.fmpq(0), flint.fmpq(0)
    for k in range(1, K + 1):
        rk = flint.fmpq(0)
        for coeff in reversed(poly_Q):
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
            g = math.gcd(g, abs(int(coeffs[p][q].p) * (den // int(coeffs[p][q].q))))
    prim = [[int(coeffs[p][q].p) * (den // int(coeffs[p][q].q)) // g for q in range(h + 1)] for p in range(h + 1)]
    max_c = max(abs(prim[p][q]) for p in range(h + 1) for q in range(h + 1))
    return prim, den, g, max_c


def taylor_profile(prim, h, kind):
    """Compute M_k = sum_{a+b=k} |(1/(a!b!)) d_x^a d_y^b P_prim(x0, y0)| for k=0..h and TRUE mu_true!"""
    max_c = max(abs(prim[p][q]) for p in range(h + 1) for q in range(h + 1))
    req_dps = max(450, int(3.0 * math.log10(max_c + 10)) + 250)
    with mp.workdps(req_dps):
        if kind == "gd":
            x0, y0 = mp.euler, mp.e * mp.e1(1)
        else:
            x0, y0 = mp.exp(-1), mp.euler + mp.e1(1)
        xp = [x0**p for p in range(h + 1)]
        yp = [y0**q for q in range(h + 1)]
        Mk = []
        for k in range(h + 1):
            tot = mp.mpf(0)
            for a in range(k + 1):
                b = k - a
                # (1/(a! b!)) d_x^a d_y^b P(x0, y0) = sum_{p>=a, q>=b} prim[p][q] * C(p,a)*C(q,b) * x0^{p-a} * y0^{q-b}
                s = mp.mpf(0)
                for p in range(a, h + 1):
                    ca = math.comb(p, a)
                    for q in range(b, h + 1 - p):
                        c = prim[p][q]
                        if c != 0:
                            s += mp.mpf(c * ca * math.comb(q, b)) * xp[p - a] * yp[q - b]
                tot += abs(s)
            Mk.append(float(mp.log(tot)) if tot > 0 else -1e9)
    L0 = -Mk[0]  # -log|P_prim(x0, y0)|
    mus = [h / k + (h * Mk[k]) / (k * L0) for k in range(1, h + 1)]
    return Mk, mus, max(mus), mus[-1]


def test_1_true_derivative_profiles():
    print("=== [1] EXACT k=0..h TAYLOR DERIVATIVE PROFILE & TRUE EXPONENT mu_true ===", flush=True)
    # 1A: MB-Hankel m=1/2 (K=3h+1, N=h/2, e=2) and m=1 (K=4h+1, N=h, e=2)
    for label, hs, fn in [
        ("MB m=1/2: K=3h+1, N=h/2, e=2", [4, 6, 8, 10, 12], lambda h: (3 * h + 1, h // 2, 2)),
        ("MB m=1:   K=4h+1, N=h,   e=2", [4, 6, 8, 10, 12], lambda h: (4 * h + 1, h, 2)),
    ]:
        print(f"\n  -- {label} --", flush=True)
        pts = []
        for h in hs:
            K, N, e = fn(h)
            rp = rising_poly(N)
            A = poly_mul(rp, rp)
            moms = [eval_MB_proper([flint.fmpq(0)] * m + A, K) for m in range(2 * h - 1)]
            C1 = [[moms[i + j][0] for j in range(h)] for i in range(h)]
            CG = [[moms[i + j][1] for j in range(h)] for i in range(h)]
            CD = [[moms[i + j][2] for j in range(h)] for i in range(h)]
            prim, den, g, max_c = bivar_poly_exact(C1, CG, CD, h)
            Mk, mus, mu_true, mu_k_h = taylor_profile(prim, h, "gd")
            worst_k = 1 + mus.index(mu_true)
            D_minus_L = -Mk[0] / (h * h)
            lH = math.log(max_c) / (h * h)
            pts.append((h, D_minus_L, lH, mu_true, mu_k_h))
            print(
                f"    h={h:2d}: D-L={D_minus_L:6.3f} lH={lH:6.3f} | mu(k=h)={mu_k_h:6.3f} | TRUE mu_max={mu_true:6.3f} (at k={worst_k}/{h})",
                flush=True,
            )
            if h == 8:
                print(f"       k=0..8 log(M_k)/h^2: {[round(v / (h*h), 3) for v in Mk]}", flush=True)
                print(f"       k=1..8 mu_k:         {[round(v, 3) for v in mus]}", flush=True)
        # Smooth linear regression of D-L and lH vs ln(h) over ALL pts!
        xs = [math.log(p[0]) for p in pts]
        mx = sum(xs) / len(xs)
        def slope(ys):
            my = sum(ys) / len(ys)
            return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx)**2 for x in xs)
        s_gap = slope([p[1] for p in pts])
        s_lH = slope([p[2] for p in pts])
        print(f"    --> Smooth OLS fit vs ln(h) over h={hs}: d(D-L)/d(ln h) = {s_gap:+.4f}, d(lH)/d(ln h) = {s_lH:+.4f} => asymp 1 + s_lH/s_gap = {1 + s_lH/s_gap:.4f}", flush=True)

    # 1B: Apt-Hankel K=2h, B=0, e=0 and K=4h, B=2h, e=2
    I_tab = [None]
    J_tab = [None]
    for k in range(1, 60):
        fac = flint.fmpz(math.factorial(k - 1))
        s_inv = sum((flint.fmpq(1, math.factorial(j)) for j in range(k)), flint.fmpq(0))
        I_tab.append((flint.fmpq(fac), -fac * s_inv, flint.fmpq(0)))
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
            for idx in range(len(poly_P) - 1, -1, -1): pk = pk * (-k) + poly_P[idx]
            for idx in range(len(poly_P) - 1, 0, -1): dpk = dpk * (-k) + idx * poly_P[idx]
            dk = flint.fmpz(math.factorial(k - 1) * math.factorial(K - k))**2
            log_deriv = 2 * (H_CACHE[K - k] - H_CACHE[k - 1])
            a2 = pk / dk
            a1 = (dpk - pk * log_deriv) / dk
            c1 += a2 * J_tab[k][0] + a1 * I_tab[k][0]
            ce += a2 * J_tab[k][1] + a1 * I_tab[k][1]
            cein += a2 * J_tab[k][2] + a1 * I_tab[k][2]
        return c1, ce, cein

    for label, hs, fn in [
        ("Apt K=2h, B=0, e=0",  [4, 6, 8], lambda h: (2 * h, 0, 0)),
        ("Apt K=4h, B=2h, e=2", [4, 6, 8], lambda h: (4 * h, 2 * h, 2)),
    ]:
        print(f"\n  -- {label} --", flush=True)
        for h in hs:
            K, B, e = fn(h)
            A = [flint.fmpq(1)]
            if e > 0 and B > 0:
                fp = falling_zero_poly(B)
                for _ in range(e): A = poly_mul(A, fp)
            moms = [eval_apt([flint.fmpq(0)] * m + A, K) for m in range(2 * h - 1)]
            C1 = [[moms[i + j][0] for j in range(h)] for i in range(h)]
            CE = [[moms[i + j][1] for j in range(h)] for i in range(h)]
            CEIN = [[moms[i + j][2] for j in range(h)] for i in range(h)]
            prim, den, g, max_c = bivar_poly_exact(C1, CE, CEIN, h)
            Mk, mus, mu_true, mu_k_h = taylor_profile(prim, h, "apt")
            worst_k = 1 + mus.index(mu_true)
            print(f"    h={h:2d}: D-L={-Mk[0]/(h*h):6.3f} | mu(k=h)={mu_k_h:6.3f} | TRUE mu_max={mu_true:6.3f} (at k={worst_k}/{h})", flush=True)
            if h == 8:
                print(f"       k=1..8 mu_k: {[round(v, 3) for v in mus]}", flush=True)
    print(flush=True)


def test_2_minimal_order3_recurrence():
    print("=== [2] HUNTING MINIMAL ORDER-3 RECURRENCE FOR CRITICAL 1D M((s)_n^2 / (1-s)_{2n+1}) ===", flush=True)
    data = []
    for n in range(0, 30):
        K = 2 * n + 1
        c1, cg, cd = flint.fmpq(0), flint.fmpq(0), flint.fmpq(0)
        for k in range(1, K + 1):
            kn = math.factorial(n) * math.comb(k + n - 1, n)
            coeff = flint.fmpq(kn * kn, math.factorial(K - k))
            s_d = sum((flint.fmpq((-1)**j, math.factorial(j)) for j in range(k)), flint.fmpq(0))
            s_1 = sum((flint.fmpq((-1)**j, j * math.factorial(j)) for j in range(1, k)), flint.fmpq(0))
            c1 += coeff * s_1
            cg += coeff
            cd += coeff * s_d
        data.append((c1, cg, cd))
    for deg in range(1, 14):
        order = 3
        ncols = (order + 1) * (deg + 1)
        nrows = 3 * (len(data) - order - 1)
        if nrows <= ncols + 3:
            continue
        rows_flat = []
        for n in range(1, len(data) - order):
            for comp in range(3):
                row = []
                for j in range(order + 1):
                    val = data[n + j][comp]
                    npow = 1
                    for p in range(deg + 1):
                        row.append(val * npow)
                        npow *= n
                rows_flat.extend(row)
        M = flint.fmpq_mat(nrows, ncols, rows_flat)
        R, rank = M.rref()
        if rank < ncols:
            print(f"  *** FOUND ORDER-3 RECURRENCE AT deg={deg}, nullity={ncols - rank}! ***", flush=True)
            pivots = []
            for r_i in range(rank):
                for c_i in range(ncols):
                    if R[r_i, c_i] != 0:
                        pivots.append(c_i); break
            fc = [c for c in range(ncols) if c not in pivots][0]
            vec = [flint.fmpq(0)] * ncols
            vec[fc] = flint.fmpq(1)
            for r_i, pc in enumerate(pivots): vec[pc] = -R[r_i, fc]
            den = 1
            for v in vec: den = math.lcm(den, int(v.q))
            ivec = [int(v.p) * (den // int(v.q)) for v in vec]
            g = 0
            for x in ivec: g = math.gcd(g, abs(x))
            ivec = [x // g for x in ivec]
            for j in range(order + 1):
                print(f"    P_{j}(n) = {ivec[j*(deg+1):(j+1)*(deg+1)]}", flush=True)
            break
    else:
        print("  No order-3 recurrence up to deg=13 (so minimal order is 4 — expected for 3F2/Meijer-G!).", flush=True)


if __name__ == "__main__":
    test_1_true_derivative_profiles()
    test_2_minimal_order3_recurrence()
