"""
Phase 1 — Experiment T1-1f:
Deep Scaling Audit of the Strictly Positive Log-Killed Sondow Cone (2D Pure, 2D Borwein, 3D Pure)
==================================================================================================
1-Line Exact Rational Integral Bound (trivial in Lean 4!):
  On (0,1)^2: K_S(x,y) = (1-x)/((1-xy)(-ln(xy))) <= (1-x)/((1-x)(1-y)) = 1/(1-y).
  Therefore for ANY P(x,y) = sum u_{r,s} Q_r(x) Q_s(y) >= 0 (u_{r,s} >= 0):
      0 < d_d * I(P) <= d_d * sum u_{r,s} * (int_0^1 Q_r(x) dx) * (int_0^1 Q_s(y)/(1-y) dy) !

Tests:
  PART 1: 2D Pure Bernstein [d/4, 3d/4]^2 (UNWEIGHTED fast LLL!) for d = 12, 16, 20, 24, 28, 32, 36, 40.
          Tracks log||b1*||, log||b_mid*||, log||bR*||, log||u||_1, log(d_d*I(P)), log(d_d*beta_bnd)!
  PART 2: 2D Properly-Boxed Borwein Positive Basis Q_r(x) = x^r(1-x)^{d'-r}(2x-1)^{2k}
          with tight box [0.32 d', 0.68 d']^2 (so beta_bnd ~ e^{-1.45 d} << e^{-1.00 d}!) + UNWEIGHTED LLL!
  PART 3: 3D Pure Sondow Positive Bernstein Cone on [0,1]^3 (kills zeta(2) + all pi(d) prime logs!),
          testing M ~ c d^3 vs K = pi(d) + 1!
"""

import math
import sys
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
import mpmath as mp
import flint

sys.stdout.reconfigure(encoding="utf-8")
mp.mp.dps = 120
GAMMA_MP = mp.euler


def primes_up_to(N):
    sieve = [True] * (N + 1)
    sieve[0] = sieve[1] = False
    for p in range(2, int(N**0.5) + 1):
        if sieve[p]:
            for k in range(p * p, N + 1, p):
                sieve[k] = False
    return [p for p, ok in enumerate(sieve) if ok]


def v_p_fact(n, p):
    s = 0
    while n >= p:
        n //= p
        s += n
    return s


def v_p_int(n, p):
    s = 0
    while n % p == 0:
        n //= p
        s += 1
    return s


def lcm_upto(N):
    ans = 1
    for k in range(2, N + 1):
        ans = math.lcm(ans, k)
    return ans


def poly_mul(p1, p2):
    res = [0] * (len(p1) + len(p2) - 1)
    for i, a in enumerate(p1):
        if a:
            for j, b in enumerate(p2):
                if b:
                    res[i + j] += a * b
    return res


def sondow_J_exact(a, b, primes, H):
    logs = {}
    if a == b:
        for p in primes:
            if p > a + 1:
                break
            vp = v_p_int(a + 1, p)
            if vp:
                logs[p] = Fraction(vp, 1)
        return -H[a], Fraction(1), logs
    elif b == a + 1:
        for p in primes:
            if p > a + 1:
                break
            vp = v_p_int(a + 1, p)
            if vp:
                logs[p] = Fraction(-vp, 1)
        return H[a + 1], Fraction(-1), logs
    else:
        s = a - b
        mmax = max(a + 1, b)
        for p in primes:
            if p > mmax:
                break
            va1 = v_p_fact(a + 1, p)
            va = v_p_fact(a, p)
            vb = v_p_fact(b, p)
            c = Fraction(va1 - vb, s + 1) - Fraction(va - vb, s)
            if c != 0:
                logs[p] = c
        return Fraction(0), Fraction(0), logs


def exact_1d_integrals(dp, r, k2):
    """
    Exact rational integrals:
      I0 = int_0^1 x^r (1-x)^{dp-r} (2x-1)^{k2} dx
      I1 = int_0^1 x^r (1-x)^{dp-r-1} (2x-1)^{k2} dx   (requires r < dp)
    Computed exactly via binomial expansion of (2x-1)^{k2} = sum_j (-1)^{k2-j} C(k2,j) (2x)^j?
    Even better (no cancellation!): write 2x-1 = x - (1-x), so
      (2x-1)^{k2} = sum_{j=0}^{k2} (-1)^{k2-j} C(k2, j) x^j (1-x)^{k2-j}
    Wait: use exact Fraction arithmetic with beta(a+1, b+1) = a! b! / (a+b+1)!
    """
    # Exact polynomial coefficients of (2x-1)^{k2} in x and (1-x):
    I0 = Fraction(0)
    I1 = Fraction(0)
    for j in range(k2 + 1):
        c = ((-1) ** (k2 - j)) * math.comb(k2, j)
        a0 = r + j
        b0 = (dp - r) + (k2 - j)
        I0 += Fraction(c * math.factorial(a0) * math.factorial(b0), math.factorial(a0 + b0 + 1))
        b1 = b0 - 1
        assert b1 >= 0
        I1 += Fraction(c * math.factorial(a0) * math.factorial(b1), math.factorial(a0 + b1 + 1))
    assert I0 > 0 and I1 > 0
    return I0, I1


def gram_schmidt_mp(B_int):
    R = len(B_int)
    M = len(B_int[0])
    B_star = []
    sq_norms = []
    for i in range(R):
        v = [mp.mpf(x) for x in B_int[i]]
        for j in range(i):
            dot_vj = sum(v[k] * B_star[j][k] for k in range(M))
            mu = dot_vj / sq_norms[j]
            for k in range(M):
                v[k] -= mu * B_star[j][k]
        for j in range(i):
            dot_vj = sum(v[k] * B_star[j][k] for k in range(M))
            mu = dot_vj / sq_norms[j]
            for k in range(M):
                v[k] -= mu * B_star[j][k]
        B_star.append(v)
        sq_norms.append(sum(x * x for x in v))
    return B_star, sq_norms


def babai_nearest_plane(target_mp, B_int, B_star, sq_norms):
    R = len(B_int)
    M = len(B_int[0])
    w = list(target_mp)
    coeffs = [0] * R
    for i in range(R - 1, -1, -1):
        dot_wb = sum(w[k] * B_star[i][k] for k in range(M))
        c = int(mp.nint(dot_wb / sq_norms[i]))
        coeffs[i] = c
        if c:
            bi = B_int[i]
            for k in range(M):
                w[k] -= c * bi[k]
    u = [0] * M
    for i, c in enumerate(coeffs):
        if c:
            bi = B_int[i]
            for k in range(M):
                u[k] += c * bi[k]
    return u


def solve_positive_2d_config(dp, k2, lo, hi, symmetric=True):
    t0 = time.time()
    d = dp + k2
    ps = primes_up_to(d + 1)
    K = len(ps)
    D_d = lcm_upto(d)
    H = [Fraction(0)] * (d + 3)
    for m in range(1, d + 3):
        H[m] = H[m - 1] + Fraction(1, m)
    n = d + 1
    p_idx = {p: i for i, p in enumerate(ps)}

    w_poly = [1]
    for _ in range(k2):
        w_poly = poly_mul(w_poly, [-1, 2])

    Q1d = {}
    I0_1d = {}
    I1_1d = {}
    for r in range(lo, hi + 1):
        b_poly = [0] * (dp + 1)
        for i in range(dp - r + 1):
            b_poly[r + i] = ((-1) ** i) * math.comb(dp - r, i)
        Q1d[r] = poly_mul(b_poly, w_poly)
        I0_1d[r], I1_1d[r] = exact_1d_integrals(dp, r, k2)

    J_r = [[Fraction(0)] * n for _ in range(n)]
    J_g = [[0] * n for _ in range(n)]
    J_l = [[{} for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            rc, gc, ld = sondow_J_exact(a, b, ps, H)
            J_r[a][b] = rc
            J_g[a][b] = int(gc.numerator)
            J_l[a][b] = ld

    pairs = [(r, s) for r in range(lo, hi + 1) for s in range(r if symmetric else lo, hi + 1)]
    M = len(pairs)

    L_frac = [[Fraction(0)] * M for _ in range(K)]
    q0_vec = [0] * M
    P0_vec = [0] * M
    beta_bnd_vec = []

    for col, (r, s) in enumerate(pairs):
        qr = Q1d[r]
        qs = Q1d[s]
        rc = Fraction(0)
        gc = 0
        ld = {}
        for a in range(r, n):
            ca = qr[a]
            if ca == 0:
                continue
            for b in range(s, n):
                cb = qs[b]
                if cb == 0:
                    continue
                w = ca * cb
                if (not symmetric) or (r == s):
                    rc += w * J_r[a][b]
                    gc += w * J_g[a][b]
                    for p, v in J_l[a][b].items():
                        ld[p] = ld.get(p, Fraction(0)) + w * v
                else:
                    rc += w * (J_r[a][b] + J_r[b][a])
                    gc += w * (J_g[a][b] + J_g[b][a])
                    for p, v in J_l[a][b].items():
                        ld[p] = ld.get(p, Fraction(0)) + w * v
                    for p, v in J_l[b][a].items():
                        ld[p] = ld.get(p, Fraction(0)) + w * v
        q0_vec[col] = gc
        v_p0 = rc * D_d
        assert v_p0.denominator == 1
        P0_vec[col] = int(v_p0.numerator)
        for p, v in ld.items():
            if v != 0:
                L_frac[p_idx[p]][col] = v
        # Exact 1-line rational upper bound I(Q_r(x) Q_s(y)) <= I0_1d[r] * I1_1d[s]
        if (not symmetric) or (r == s):
            bb = I0_1d[r] * I1_1d[s]
        else:
            bb = I0_1d[r] * I1_1d[s] + I0_1d[s] * I1_1d[r]
        beta_bnd_vec.append(mp.mpf(bb.numerator) / bb.denominator)

    A_rows = []
    for r in range(K):
        row_lcm = 1
        for x in L_frac[r]:
            row_lcm = math.lcm(row_lcm, x.denominator)
        irow = [int(x * row_lcm) for x in L_frac[r]]
        g = 0
        for x in irow:
            g = math.gcd(g, abs(x))
        if g > 1:
            irow = [x // g for x in irow]
        A_rows.append(irow)

    A_mat = flint.fmpz_mat(A_rows)
    rk = A_mat.rank()
    R = M - rk

    # UNWEIGHTED Euclidean LLL on saturated Z-basis of ker_Z(A) — SUPER FAST!
    _, U_hnf = A_mat.transpose().hnf(transform=True)
    Z_mat = flint.fmpz_mat([[int(U_hnf[r, j]) for j in range(M)] for r in range(rk, M)])
    Z_red, _ = Z_mat.lll(transform=True)
    B_int = [[int(Z_red[r, j]) for j in range(M)] for r in range(R)]
    B_star, sq_norms = gram_schmidt_mp(B_int)
    gs_logs = [0.5 * float(mp.log(s)) for s in sq_norms]

    # Column-scaled LP (scaled by beta_bnd_vec for rock-solid float64 conditioning AND optimal Beta weight!):
    # y_j = u_j * (beta_j / min_beta) >= 0, sum y_j = 1, maximize min_j y_j
    min_bb = min(beta_bnd_vec)
    scales = [float(b / min_bb) for b in beta_bnd_vec]
    A_eq = np.zeros((K + 1, M + 1), dtype=np.float64)
    b_eq = np.zeros(K + 1, dtype=np.float64)
    for r in range(K):
        row_f = np.array([float(L_frac[r][j]) / scales[j] for j in range(M)], dtype=np.float64)
        mx = np.max(np.abs(row_f))
        if mx > 0:
            A_eq[r, :M] = row_f / mx
    A_eq[K, :M] = 1.0
    b_eq[K] = 1.0
    A_ub = np.zeros((M, M + 1), dtype=np.float64)
    for j in range(M):
        A_ub[j, j] = -1.0
        A_ub[j, M] = 1.0
    b_ub = np.zeros(M, dtype=np.float64)
    c_obj = np.zeros(M + 1, dtype=np.float64)
    c_obj[M] = -1.0
    bounds = [(0.0, 1.0)] * M + [(0.0, 1.0)]
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")

    max_bb_d = float(mp.log(max(beta_bnd_vec))) / d
    if not res.success or res.x[M] <= 1e-12:
        return (d, dp, k2, M, R, max_bb_d, gs_logs[0], gs_logs[R // 2], gs_logs[-1], None, time.time() - t0)

    u_mp = [mp.mpf(float(res.x[j])) / (beta_bnd_vec[j] / min_bb) for j in range(M)]
    u_proj = [mp.mpf(0)] * M
    for i in range(R):
        coeff = sum(u_mp[k] * B_star[i][k] for k in range(M)) / sq_norms[i]
        for k in range(M):
            u_proj[k] += coeff * B_star[i][k]

    # Also test exact closed-form projection of all-ones vector 1 onto ker_R(A)!
    ones_proj = [mp.mpf(0)] * M
    for i in range(R):
        coeff = sum(B_star[i][k] for k in range(M)) / sq_norms[i]
        for k in range(M):
            ones_proj[k] += coeff * B_star[i][k]
    ones_pos = (min(ones_proj) > 0)

    if min(u_proj) <= 0:
        if ones_pos:
            u_proj = ones_proj
        else:
            return (d, dp, k2, M, R, max_bb_d, gs_logs[0], gs_logs[R // 2], gs_logs[-1], None, time.time() - t0)

    T_hi = mp.mpf(1)
    best_u = None
    for _ in range(300):
        cand = babai_nearest_plane([T_hi * x for x in u_proj], B_int, B_star, sq_norms)
        if all(x >= 0 for x in cand) and sum(cand) > 0:
            best_u = cand
            break
        T_hi *= 2

    if best_u is None:
        return (d, dp, k2, M, R, max_bb_d, gs_logs[0], gs_logs[R // 2], gs_logs[-1], None, time.time() - t0)

    T_lo = T_hi / 2
    for _ in range(25):
        T_mid = (T_lo + T_hi) / 2
        cand = babai_nearest_plane([T_mid * x for x in u_proj], B_int, B_star, sq_norms)
        if all(x >= 0 for x in cand) and sum(cand) > 0:
            best_u = cand
            T_hi = T_mid
        else:
            T_lo = T_mid

    for r in range(K):
        assert sum(A_rows[r][j] * best_u[j] for j in range(M)) == 0
    assert all(x >= 0 for x in best_u) and sum(best_u) > 0

    q0 = sum(q0_vec[j] * best_u[j] for j in range(M))
    P0 = sum(P0_vec[j] * best_u[j] for j in range(M))
    val = mp.mpf(q0 * D_d) * GAMMA_MP + mp.mpf(P0)
    assert val > 0
    g_cont = math.gcd(abs(q0 * D_d), abs(P0))

    beta_tot = mp.mpf(D_d) * sum(best_u[j] * beta_bnd_vec[j] for j in range(M))
    assert val <= beta_tot * mp.mpf("1.000001")

    res_info = (
        float(mp.log(mp.mpf(sum(best_u)))),
        float(mp.log(val)),
        float(mp.log(beta_tot)),
        math.log(g_cont) if g_cont > 0 else 0.0,
        min(best_u),
        max(best_u),
    )
    return (d, dp, k2, M, R, max_bb_d, gs_logs[0], gs_logs[R // 2], gs_logs[-1], res_info, time.time() - t0)


def run_all():
    print("==========================================================================================================================")
    print("PART 1b: 2D PURE BERNSTEIN [d/4, 3d/4]^2 (sym) — COLUMN-SCALED LP + 1-LINE EXACT RATIONAL BETA BOUND (d = 24, 28, 32, 36)")
    print("==========================================================================================================================")
    print(f"{'d':>3} {'(dp,k2)':>8} {'M':>4} {'R':>4} | {'max_bb/d':>8} | {'b1*':>6} {'bmid*':>6} {'bR*':>7} | {'log||u||1':>9} {'log(d*I)':>9} {'log(beta)':>9} {'log(gcd)':>8} | {'t(s)':>5}")
    print("-" * 124)

    for d in [24, 28, 32, 36]:
        lo = d // 4
        hi = d - lo
        d_, dp, k2, M, R, mbb, b1, bm, bR, info, dt = solve_positive_2d_config(d, 0, lo, hi, symmetric=True)
        if info is None:
            print(f"{d_:>3} ({dp:>2},{k2:>2}) {M:>4} {R:>4} | {mbb:>8.4f} | {b1:>6.2f} {bm:>6.2f} {bR:>7.2f} | FAILED ({dt:.2f}s)")
        else:
            l1, lv, lb, lg, umin, umax = info
            tag = " <== RIGOROUS < 1 !!" if lb < 0 else ""
            print(f"{d_:>3} ({dp:>2},{k2:>2}) {M:>4} {R:>4} | {mbb:>8.4f} | {b1:>6.2f} {bm:>6.2f} {bR:>7.2f} | {l1:>9.3f} {lv:>9.3f} {lb:>9.3f} {lg:>8.2f} | {dt:>5.2f}{tag}")

    print("\n==========================================================================================================================")
    print("PART 2: 2D BORWEIN POSITIVE BASIS (2x-1)^{2k} in [0.28*dp, 0.72*dp]^2 — COLUMN-SCALED LP + BETA BOUND (d = 20..40)")
    print("==========================================================================================================================")
    print(f"{'d':>3} {'(dp,k2)':>8} {'M':>4} {'R':>4} | {'max_bb/d':>8} | {'b1*':>6} {'bmid*':>6} {'bR*':>7} | {'log||u||1':>9} {'log(d*I)':>9} {'log(beta)':>9} {'log(gcd)':>8} | {'t(s)':>5}")
    print("-" * 124)

    borwein_cfgs = [
        (16, 4, 4, 12),    # d=20
        (20, 4, 5, 15),    # d=24
        (22, 6, 6, 16),    # d=28
        (26, 6, 7, 19),    # d=32
        (28, 8, 8, 20),    # d=36
        (32, 8, 9, 23),    # d=40
    ]
    for dp, k2, lo, hi in borwein_cfgs:
        d_, dp_, k2_, M, R, mbb, b1, bm, bR, info, dt = solve_positive_2d_config(dp, k2, lo, hi, symmetric=True)
        if info is None:
            print(f"{d_:>3} ({dp_:>2},{k2_:>2}) {M:>4} {R:>4} | {mbb:>8.4f} | {b1:>6.2f} {bm:>6.2f} {bR:>7.2f} | FAILED ({dt:.2f}s)")
        else:
            l1, lv, lb, lg, umin, umax = info
            tag = " <== RIGOROUS < 1 !!" if lb < 0 else ""
            print(f"{d_:>3} ({dp_:>2},{k2_:>2}) {M:>4} {R:>4} | {mbb:>8.4f} | {b1:>6.2f} {bm:>6.2f} {bR:>7.2f} | {l1:>9.3f} {lv:>9.3f} {lb:>9.3f} {lg:>8.2f} | {dt:>5.2f}{tag}")


if __name__ == "__main__":
    run_all()
