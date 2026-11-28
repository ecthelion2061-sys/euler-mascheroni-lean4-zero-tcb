"""
Phase 1 — Experiment T1-1d:
Interior Nonnegative Integer Points in the Sondow Positive Cone ker_Z(A) cap Z_{>=0}^M
======================================================================================
For P(x,y) = sum_{r,s in box} u_{r,s} B_{r,s}(x,y) with u in Z_{>=0}^M \ {0}:
  1. P(x,y) > 0 strictly on (0,1)^2 => I(P) > 0 AUTOMATICALLY (zero non-vanishing burden!).
  2. In [d/3, 2d/3]^2, every B_{r,s} has sup|B_{r,s}| <= e^{-1.273 d} << d_d^{-1} = e^{-1.000 d}!
  3. So ANY u in ker_Z(A) cap Z_{>=0}^M \ {0} with ||u||_1 < e^{+0.273 d} gives:
         0 < d_d * I(P) = d_d * q0 * gamma + P0 < 1 !!

Method:
  - Compute exact Chebyshev center u* of {u >= 0, sum u = 1, L*u = 0} (maximizing min_j u_j).
  - Compute LLL-reduced Z-basis Z_red of ker_Z(A) in Euclidean Z^M space (and record its
    Gram-Schmidt norms ||b_1*|| .. ||b_R*|| to measure the exact covering radius!).
  - Binary search smallest scale T where Babai nearest-plane rounding of T*u* onto ker_Z(A)
    lands inside Z_{>=0}^M \ {0}!
  - Report exact log(||u||_1), log(d_d * I(P)), log(d_d * gamma * sum u_j sup|B_j|), and GS spectrum!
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


def build_bernstein_box_system(d, lo, hi, symmetric=True):
    ps = primes_up_to(d + 1)
    K = len(ps)
    D_d = lcm_upto(d)
    H = [Fraction(0)] * (d + 3)
    for k in range(1, d + 3):
        H[k] = H[k - 1] + Fraction(1, k)
    n = d + 1
    p_idx = {p: i for i, p in enumerate(ps)}

    J_r = [[Fraction(0)] * n for _ in range(n)]
    J_g = [[0] * n for _ in range(n)]
    J_l = [[{} for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            rc, gc, ld = sondow_J_exact(a, b, ps, H)
            J_r[a][b] = rc
            J_g[a][b] = int(gc.numerator)
            J_l[a][b] = ld

    B1d = {}
    for r in range(lo, hi + 1):
        vec = [0] * n
        for i in range(d - r + 1):
            vec[r + i] = ((-1) ** i) * math.comb(d - r, i)
        B1d[r] = vec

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

    for col, (r, s) in enumerate(pairs):
        br = B1d[r]
        bs = B1d[s]
        rc = Fraction(0)
        gc = 0
        ld = {}
        for a in range(r, n):
            ca = br[a]
            if ca == 0:
                continue
            for b in range(s, n):
                cb = bs[b]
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

    return ps, pairs, B1d, L_frac, A_rows, q0_vec, P0_vec, D_d


def gram_schmidt_mp(B_int):
    """High-precision Gram-Schmidt for R x M integer basis B_int."""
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
        # Re-orthogonalize
        for j in range(i):
            dot_vj = sum(v[k] * B_star[j][k] for k in range(M))
            mu = dot_vj / sq_norms[j]
            for k in range(M):
                v[k] -= mu * B_star[j][k]
        B_star.append(v)
        sq_norms.append(sum(x * x for x in v))
    return B_star, sq_norms


def babai_nearest_plane(target_mp, B_int, B_star, sq_norms):
    """
    Returns exact integer lattice vector u in Z-span(B_int) near target_mp.
    """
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


def run_interior_positive_test():
    print("==============================================================================================================")
    print("EXPERIMENT T1-1d: INTERIOR NONNEGATIVE INTEGER POLYNOMIALS IN ker_Z(A) cap Z_{>=0}^M + EUCLIDEAN GS SPECTRUM")
    print("==============================================================================================================")
    for box_name, frac, sym in [
        ("Central [d/4, 3d/4]^2 (sym)", 4, True),
        ("Tight [d/3, 2d/3]^2 (sym)", 3, True),
        ("Full [d/4, 3d/4]^2 (non-sym)", 4, False),
    ]:
        print(f"\n--- {box_name} ---")
        print(f"{'d':>3} {'M':>4} {'R':>4} | {'log||b1*||':>10} {'log||b_mid*||':>13} {'log||bR*||':>10} | {'c1*M':>6} | {'log||u||_1':>10} {'log(d*I(P))':>11} {'log(an_bnd)':>11} | {'t(s)':>5}")
        print("-" * 116)
        for d in [8, 12, 16, 20, 24, 28]:
            if (not sym) and d > 20:
                continue
            t0 = time.time()
            lo = d // frac
            hi = d - lo
            ps, pairs, B1d, L_frac, A_rows, q0_vec, P0_vec, D_d = build_bernstein_box_system(d, lo, hi, symmetric=sym)
            K = len(ps)
            M = len(pairs)
            A_mat = flint.fmpz_mat(A_rows)
            rk = A_mat.rank()
            R = M - rk
            if R < 2:
                continue

            # Saturated Z-basis of ker_Z(A) reduced in Euclidean Z^M space!
            _, U_hnf = A_mat.transpose().hnf(transform=True)
            Z_mat = flint.fmpz_mat([[int(U_hnf[r, j]) for j in range(M)] for r in range(rk, M)])
            Z_red, _ = Z_mat.lll(transform=True)
            B_int = [[int(Z_red[r, j]) for j in range(M)] for r in range(R)]

            B_star, sq_norms = gram_schmidt_mp(B_int)
            gs_logs = [0.5 * float(mp.log(s)) for s in sq_norms]

            # Find Chebyshev center u* maximizing t s.t. u_j >= t, sum u_j = 1, A u = 0!
            # Variables: [u_0, ..., u_{M-1}, t] (size M+1), minimize -t
            A_eq = np.zeros((K + 1, M + 1), dtype=np.float64)
            b_eq = np.zeros(K + 1, dtype=np.float64)
            for r in range(K):
                row_f = np.array([float(x) for x in L_frac[r]], dtype=np.float64)
                mx = np.max(np.abs(row_f))
                if mx > 0:
                    A_eq[r, :M] = row_f / mx
            A_eq[K, :M] = 1.0
            b_eq[K] = 1.0

            # Inequalities: -u_j + t <= 0 for j = 0..M-1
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
                print(f"{d:>3} {M:>4} {R:>4} | {gs_logs[0]:>10.3f} {gs_logs[R//2]:>13.3f} {gs_logs[-1]:>10.3f} | NO INTERIOR")
                continue

            u_float = res.x[:M]
            c1 = float(res.x[M])

            # Project u_float orthogonally into exact ker_R(A) in 120-digit precision!
            # Using B_star (which IS an exact orthogonal basis of ker_R(A)!):
            u_mp = [mp.mpf(float(x)) for x in u_float]
            u_proj = [mp.mpf(0)] * M
            for i in range(R):
                coeff = sum(u_mp[k] * B_star[i][k] for k in range(M)) / sq_norms[i]
                for k in range(M):
                    u_proj[k] += coeff * B_star[i][k]
            min_u = min(u_proj)
            if min_u <= 0:
                print(f"{d:>3} {M:>4} {R:>4} | {gs_logs[0]:>10.3f} {gs_logs[R//2]:>13.3f} {gs_logs[-1]:>10.3f} | PROJ<=0 ({float(min_u):.2e})")
                continue

            # Binary search smallest scale T where Babai(T * u_proj) has all coords >= 0 and sum > 0!
            # Start with exponential doubling
            T_hi = mp.mpf(1)
            best_u = None
            for _ in range(300):
                cand = babai_nearest_plane([T_hi * x for x in u_proj], B_int, B_star, sq_norms)
                if all(x >= 0 for x in cand) and sum(cand) > 0:
                    best_u = cand
                    break
                T_hi *= 2

            if best_u is None:
                print(f"{d:>3} {M:>4} {R:>4} | {gs_logs[0]:>10.3f} {gs_logs[R//2]:>13.3f} {gs_logs[-1]:>10.3f} | BABAI FAIL")
                continue

            # Refine T by binary search
            T_lo = T_hi / 2
            for _ in range(25):
                T_mid = (T_lo + T_hi) / 2
                cand = babai_nearest_plane([T_mid * x for x in u_proj], B_int, B_star, sq_norms)
                if all(x >= 0 for x in cand) and sum(cand) > 0:
                    best_u = cand
                    T_hi = T_mid
                else:
                    T_lo = T_mid

            # Verify exact A * u == 0!
            for r in range(K):
                assert sum(A_rows[r][j] * best_u[j] for j in range(M)) == 0
            assert all(x >= 0 for x in best_u) and sum(best_u) > 0

            # Compute exact integral & rigorous analytic bound!
            q0 = sum(q0_vec[j] * best_u[j] for j in range(M))
            P0 = sum(P0_vec[j] * best_u[j] for j in range(M))
            val = mp.mpf(q0 * D_d) * GAMMA_MP + mp.mpf(P0)
            assert val > 0  # MUST be strictly positive because P > 0 and K_S > 0!

            sup_sum = mp.mpf(0)
            for col, (rb, sb) in enumerate(pairs):
                if best_u[col] == 0:
                    continue
                def s1(k):
                    if k == 0 or k == d:
                        return mp.mpf(1)
                    p = mp.mpf(k) / d
                    return mp.power(p, k) * mp.power(1 - p, d - k)
                mult = 2 if (sym and rb != sb) else 1
                sup_sum += best_u[col] * mult * s1(rb) * s1(sb)
            an_bnd = mp.mpf(D_d) * GAMMA_MP * sup_sum
            assert val <= an_bnd * mp.mpf("1.000001")

            l1_log = float(mp.log(mp.mpf(sum(best_u))))
            val_log = float(mp.log(val))
            an_log = float(mp.log(an_bnd))
            dt = time.time() - t0
            print(f"{d:>3} {M:>4} {R:>4} | {gs_logs[0]:>10.3f} {gs_logs[R//2]:>13.3f} {gs_logs[-1]:>10.3f} | {c1*M:>6.3f} | {l1_log:>10.3f} {val_log:>11.3f} {an_log:>11.3f} | {dt:>5.2f}")


if __name__ == "__main__":
    run_interior_positive_test()
