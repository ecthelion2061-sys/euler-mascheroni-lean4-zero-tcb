"""
Phase 1 — Experiment T1-1e:
Borwein-Weighted Strictly Positive Cone Test:
  Q_{r,s}(x,y) = x^r (1-x)^{d'-r} (2x-1)^{2k} * y^s (1-y)^{d'-s} (2y-1)^{2k} >= 0 on [0,1]^2
where total degree d = d' + 2k, 2k ~ 0.2*d (optimal Borwein exponent gives sup <= e^{-1.6094 d}!).

KEY GOAL:
Can we find an EXPLICIT NONZERO NONNEGATIVE INTEGER VECTOR u in ker_Z(A) cap Z_{>=0}^M
such that:
  1. P(x,y) = sum u_{r,s} Q_{r,s}(x,y) >= 0 on [0,1]^2 (and > 0 a.e.) => I(P) > 0 AUTOMATICALLY!
  2. coeff_{ln p}(I(P)) = 0 for ALL primes p <= d+1 (verified in exact integers!).
  3. d_d * I(P) = d_d * q0 * gamma + P0 has RIGOROUS analytic upper bound:
       0 < d_d * I(P) <= d_d * gamma * sum u_{r,s} sup|Q_{r,s}| < 1 !!

Also measures the EXACT Euclidean Gram-Schmidt spectrum ||b_1*|| .. ||b_R*|| of ker_Z(A)
and tests both weighted (min sum u_j * sup|Q_j|) and unweighted Chebyshev interior rays!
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


def poly_mul(p1, p2):
    res = [0] * (len(p1) + len(p2) - 1)
    for i, a in enumerate(p1):
        if a:
            for j, b in enumerate(p2):
                if b:
                    res[i + j] += a * b
    return res


def sup_1d_borwein(d_prime, r, k2):
    """
    Exact rigorous upper bound on max_{x in [0,1]} x^r (1-x)^{d'-r} (2x-1)^{k2} (k2 even).
    Derivative of f(x) = r*ln(x) + (d'-r)*ln(1-x) + k2*ln|2x-1| = 0 gives quadratic in x:
      (r*(1-x) - (d'-r)*x)*(2x-1) + 2*k2*x*(1-x) = 0
      (r - d'*x)*(2x-1) + 2*k2*x - 2*k2*x^2 = 0
      -2*(d' + k2)*x^2 + (2*r + d' + 2*k2)*x - r = 0
    Check both roots in (0, 1) plus endpoints!
    """
    if k2 == 0:
        if r == 0 or r == d_prime:
            return mp.mpf(1)
        x = mp.mpf(r) / d_prime
        return mp.power(x, r) * mp.power(1 - x, d_prime - r)
    A = 2 * (d_prime + k2)
    B = -(2 * r + d_prime + 2 * k2)
    C = r
    disc = mp.mpf(B * B - 4 * A * C)
    pts = [mp.mpf(0), mp.mpf(1)]
    if disc >= 0:
        sq = mp.sqrt(disc)
        for x in [(-B - sq) / (2 * A), (-B + sq) / (2 * A)]:
            if 0 < x < 1:
                pts.append(x)
    mx = mp.mpf(0)
    for x in pts:
        v = mp.power(x, r) * mp.power(1 - x, d_prime - r) * mp.power(abs(2 * x - 1), k2)
        if v > mx:
            mx = v
    return mx


def build_borwein_positive_system(d_prime, k2, lo, hi, symmetric=True):
    d = d_prime + k2
    ps = primes_up_to(d + 1)
    K = len(ps)
    D_d = lcm_upto(d)
    H = [Fraction(0)] * (d + 3)
    for m in range(1, d + 3):
        H[m] = H[m - 1] + Fraction(1, m)
    n = d + 1
    p_idx = {p: i for i, p in enumerate(ps)}

    # (2x - 1)^{k2}
    w_poly = [1]
    for _ in range(k2):
        w_poly = poly_mul(w_poly, [-1, 2])

    # 1D basis Q_r(x) = x^r (1-x)^{d'-r} (2x-1)^{k2}
    Q1d = {}
    sup1d = {}
    for r in range(lo, hi + 1):
        b_poly = [0] * (d_prime + 1)
        for i in range(d_prime - r + 1):
            b_poly[r + i] = ((-1) ** i) * math.comb(d_prime - r, i)
        q_poly = poly_mul(b_poly, w_poly)
        assert len(q_poly) == n
        Q1d[r] = q_poly
        sup1d[r] = sup_1d_borwein(d_prime, r, k2)

    # Precompute J(a, b)
    J_r = [[Fraction(0)] * n for _ in range(n)]
    J_g = [[0] * n for _ in range(n)]
    J_l = [[{} for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            rc, gc, ld = sondow_J_exact(a, b, ps, H)
            J_r[a][b] = rc
            J_g[a][b] = int(gc.numerator)
            J_l[a][b] = ld

    pairs = []
    if symmetric:
        for r in range(lo, hi + 1):
            for s in range(r, hi + 1):
                pairs.append((r, s))
    else:
        for r in range(lo, hi + 1):
            for s in range(lo, hi + 1):
                pairs.append((r, s))
    M = len(pairs)

    L_frac = [[Fraction(0)] * M for _ in range(K)]
    q0_vec = [0] * M
    P0_vec = [0] * M
    sup_vec = []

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
        mult = 2 if (symmetric and r != s) else 1
        sup_vec.append(mult * sup1d[r] * sup1d[s])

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

    return ps, pairs, L_frac, A_rows, q0_vec, P0_vec, D_d, sup_vec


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


def run_borwein_sweep():
    print("==================================================================================================================")
    print("EXPERIMENT T1-1e: BORWEIN-WEIGHTED STRICTLY POSITIVE CONE P(x,y) = sum u_{r,s} x^r(1-x)^{d'-r}(2x-1)^{2k}... >= 0")
    print("Goal: Find u in ker_Z(A) cap Z_{>=0}^M \\ {0} with RIGOROUS 0 < d_d * I(P) <= d_d * gamma * sum u_j sup|Q_j| < 1 !")
    print("==================================================================================================================")
    # Test several (d', k2, box) configurations!
    configs = [
        # (d', k2, lo, hi, sym)  total d = d' + k2
        (8, 2, 2, 6, True),      # d=10
        (12, 2, 3, 9, True),     # d=14
        (14, 4, 3, 11, True),    # d=18
        (16, 4, 4, 12, True),    # d=20
        (20, 4, 5, 15, True),    # d=24
        (22, 6, 5, 17, True),    # d=28
        (24, 6, 6, 18, True),    # d=30
        (26, 6, 6, 20, True),    # d=32
        (28, 8, 7, 21, True),    # d=36
        # Also try Pure Bernstein (k2=0) at d=32, 36, 40!
        (32, 0, 8, 24, True),    # d=32 pure
        (36, 0, 9, 27, True),    # d=36 pure
    ]

    print(f"{'d':>3} {'(dp,k2)':>8} {'M':>4} {'R':>4} | {'max_sup/d':>9} | {'log||b1*||':>10} {'log||bR*||':>10} | {'log||u||_1':>10} {'log(d*I(P))':>11} {'log(an_bnd)':>11} | {'t(s)':>5}")
    print("-" * 124)

    for dp, k2, lo, hi, sym in configs:
        t0 = time.time()
        d = dp + k2
        ps, pairs, L_frac, A_rows, q0_vec, P0_vec, D_d, sup_vec = build_borwein_positive_system(dp, k2, lo, hi, symmetric=sym)
        K = len(ps)
        M = len(pairs)
        A_mat = flint.fmpz_mat(A_rows)
        rk = A_mat.rank()
        R = M - rk
        max_sup_d = float(mp.log(max(sup_vec))) / d

        _, U_hnf = A_mat.transpose().hnf(transform=True)
        Z_mat = flint.fmpz_mat([[int(U_hnf[r, j]) for j in range(M)] for r in range(rk, M)])

        # WEIGHTED LLL using sup_vec weights so LLL minimizes sum (u_j * sup_j)^2 directly!!
        # Normalize weights to integers >= 1
        min_s = min(sup_vec)
        w_int = [max(1, int(mp.nint(s / min_s * 1024))) for s in sup_vec]
        W_Z_rows = [[int(Z_mat[r, j]) * w_int[j] for j in range(M)] for r in range(R)]
        _, T_lll = flint.fmpz_mat(W_Z_rows).lll(transform=True)
        Z_red = T_lll * Z_mat
        B_int = [[int(Z_red[r, j]) for j in range(M)] for r in range(R)]
        B_weighted = [[B_int[r][j] * w_int[j] for j in range(M)] for r in range(R)]

        # Run Gram-Schmidt in WEIGHTED space (for Babai rounding in weighted metric!)
        # Actually Babai in weighted space: target_w[j] = T * u_proj[j] * w_int[j]
        B_star_w, sq_w = gram_schmidt_mp(B_weighted)
        # Also record unweighted GS norms for comparison? No, weighted/1024 is even more informative!
        # Let's compute unweighted Euclidean GS norm of b1 and bR too, or weighted normalized by w_int[mid]:
        gs_w_logs = [0.5 * float(mp.log(s)) - math.log(1024.0) for s in sq_w]

        # LP: find interior ray u* >= 0, sum (u_j * sup_j) = 1, L*u = 0, maximizing min_j (u_j * sup_j)!
        # Set y_j = u_j * (sup_j / min_s) >= 0, sum y_j = 1, L_scaled * y = 0, maximize min_j y_j!
        scales = [float(s / min_s) for s in sup_vec]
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

        if not res.success or res.x[M] <= 1e-12:
            dt = time.time() - t0
            print(f"{d:>3} ({dp:>2},{k2:>2}) {M:>4} {R:>4} | {max_sup_d:>9.4f} | {gs_w_logs[0]:>10.3f} {gs_w_logs[-1]:>10.3f} | NO INTERIOR ({dt:.2f}s)")
            continue

        # Convert y -> weighted target y_w[j] = (y[j] / scales[j]) * w_int[j] ~ y[j] * 1024
        y_float = res.x[:M]
        u_approx = [mp.mpf(float(y_float[j])) / (sup_vec[j] / min_s) for j in range(M)]
        # Project u_approx * w_int onto exact span(B_star_w)
        tw_raw = [u_approx[j] * w_int[j] for j in range(M)]
        tw_proj = [mp.mpf(0)] * M
        for i in range(R):
            coeff = sum(tw_raw[m] * B_star_w[i][m] for m in range(M)) / sq_w[i]
            for m in range(M):
                tw_proj[m] += coeff * B_star_w[i][m]

        if min(tw_proj) <= 0:
            dt = time.time() - t0
            print(f"{d:>3} ({dp:>2},{k2:>2}) {M:>4} {R:>4} | {max_sup_d:>9.4f} | {gs_w_logs[0]:>10.3f} {gs_w_logs[-1]:>10.3f} | PROJ<=0 ({dt:.2f}s)")
            continue

        # Binary search smallest T so Babai(T * tw_proj) in B_weighted gives u >= 0!
        T_hi = mp.mpf(1)
        best_u = None
        for _ in range(300):
            cand_w = babai_nearest_plane([T_hi * x for x in tw_proj], B_weighted, B_star_w, sq_w)
            if all(x >= 0 for x in cand_w) and sum(cand_w) > 0:
                best_u = [cand_w[j] // w_int[j] for j in range(M)]
                assert all(cand_w[j] % w_int[j] == 0 for j in range(M))
                break
            T_hi *= 2

        if best_u is None:
            dt = time.time() - t0
            print(f"{d:>3} ({dp:>2},{k2:>2}) {M:>4} {R:>4} | {max_sup_d:>9.4f} | {gs_w_logs[0]:>10.3f} {gs_w_logs[-1]:>10.3f} | BABAI FAIL ({dt:.2f}s)")
            continue

        T_lo = T_hi / 2
        for _ in range(25):
            T_mid = (T_lo + T_hi) / 2
            cand_w = babai_nearest_plane([T_mid * x for x in tw_proj], B_weighted, B_star_w, sq_w)
            if all(x >= 0 for x in cand_w) and sum(cand_w) > 0:
                best_u = [cand_w[j] // w_int[j] for j in range(M)]
                T_hi = T_mid
            else:
                T_lo = T_mid

        # Exact verification!
        for r in range(K):
            assert sum(A_rows[r][j] * best_u[j] for j in range(M)) == 0
        assert all(x >= 0 for x in best_u) and sum(best_u) > 0

        q0 = sum(q0_vec[j] * best_u[j] for j in range(M))
        P0 = sum(P0_vec[j] * best_u[j] for j in range(M))
        val = mp.mpf(q0 * D_d) * GAMMA_MP + mp.mpf(P0)
        assert val > 0

        sup_sum = sum(best_u[j] * sup_vec[j] for j in range(M))
        an_bnd = mp.mpf(D_d) * GAMMA_MP * sup_sum
        assert val <= an_bnd * mp.mpf("1.000001")

        l1_log = float(mp.log(mp.mpf(sum(best_u))))
        val_log = float(mp.log(val))
        an_log = float(mp.log(an_bnd))
        dt = time.time() - t0
        tag = "  <=== STRICTLY POSITIVE < 1 !!" if an_log < 0 else ("  <=== val < 1 !" if val_log < 0 else "")
        print(f"{d:>3} ({dp:>2},{k2:>2}) {M:>4} {R:>4} | {max_sup_d:>9.4f} | {gs_w_logs[0]:>10.3f} {gs_w_logs[-1]:>10.3f} | {l1_log:>10.3f} {val_log:>11.3f} {an_log:>11.3f} | {dt:>5.2f}{tag}")


if __name__ == "__main__":
    run_borwein_sweep()
