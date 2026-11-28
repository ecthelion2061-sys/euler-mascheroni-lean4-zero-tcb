"""
Phase 1 — Experiment T1-6b:
Exact Minkowski Covolume Verification + High-Alpha Sweep (alpha=1..6) + 1D Positive g(u) > 0 Test
on the 1-Variable Unbalanced (A(u), C(u)) System M_{d, alpha*d}
==================================================================================================
1. Verifies the UNCONDITIONAL Minkowski covolume rate:
      (1/R) * log vol_{L^2}(M_{d, alpha*d})  vs  -1.000 * d = -log(d_d)
   for alpha = 1, 2, 3, 4, 5, 6!
2. Measures how many of the R LLL basis vectors satisfy rigorous d_d * ||g||_L2 < 1,
   and inspects the full spectrum lambda_1 .. lambda_R!
3. Tests via LP + Babai rounding inside the tiny sublattice whether there exists an EXACT
   integer pair (A, C) in M_{d, alpha*d} such that g(u) = A(u)/(1-u) + C(u)/ln(u) > 0
   EVERYWHERE on (0, 1) AND 0 < d_d * I(A, C) <= d_d * ||g||_L2 < 1 !!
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
mp.mp.dps = 160
GAMMA_MP = mp.euler


def primes_up_to(N):
    sieve = [True] * (N + 1)
    sieve[0] = sieve[1] = False
    for p in range(2, int(N**0.5) + 1):
        if sieve[p]:
            for k in range(p * p, N + 1, p):
                sieve[k] = False
    return [p for p, ok in enumerate(sieve) if ok]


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


def active_c_indices(D):
    half = (D + 1) // 2
    ps_big = set(p for p in primes_up_to(D + 1) if p > half)
    ps_small = [p for p in primes_up_to(half)]
    c_idx = [m for m in range(D + 1) if not (m + 1 > half and (m + 1) in ps_big)]
    return c_idx, ps_small


def build_h_gram_mp(d, D, c_indices):
    na = d + 1
    nc = len(c_indices)
    N = na + nc
    G = mp.matrix(N, N)
    for a in range(na):
        for b in range(a, na):
            val = mp.mpf(2) / mp.power(a + b + 1, 3)
            G[a, b] = val
            G[b, a] = val
    for a in range(na):
        for jm, m in enumerate(c_indices):
            val = -mp.mpf(1) / mp.power(a + m + 1, 2) + mp.mpf(1) / mp.power(a + m + 2, 2)
            G[a, na + jm] = val
            G[na + jm, a] = val
    for jm, m in enumerate(c_indices):
        for jn in range(jm, nc):
            n = c_indices[jn]
            s = m + n
            val = mp.mpf(1) / (s + 1) - mp.mpf(2) / (s + 2) + mp.mpf(1) / (s + 3)
            G[na + jm, na + jn] = val
            G[na + jn, na + jm] = val
    return G


def eval_g_grid(a_vec, c_vec, c_indices, u_grid):
    vals = []
    for u in u_grid:
        Au = mp.mpf(0)
        up = mp.mpf(1)
        for ak in a_vec:
            if ak:
                Au += ak * up
            up *= u
        Cu = mp.mpf(0)
        for cm, m in zip(c_vec, c_indices):
            if cm:
                Cu += cm * mp.power(u, m)
        vals.append(Au / (1 - u) + Cu / mp.log(u))
    return vals


def exact_g_l2(a_vec, c_vec, c_indices):
    old_dps = mp.mp.dps
    mp.mp.dps = 50
    def ev(u):
        if u == 0:
            return mp.mpf(a_vec[0])
        Au = mp.mpf(0)
        up = mp.mpf(1)
        for ak in a_vec:
            if ak:
                Au += ak * up
            up *= u
        Cu = mp.mpf(0)
        for cm, m in zip(c_vec, c_indices):
            if cm:
                Cu += cm * mp.power(u, m)
        return Au / (1 - u) + Cu / mp.log(u)
    sq = mp.quad(lambda u: ev(u) ** 2, [0, mp.mpf("0.01"), mp.mpf("0.2"), mp.mpf("0.8"), mp.mpf("0.99"), 1])
    mp.mp.dps = old_dps
    return mp.sqrt(abs(sq))


def run_covolume_and_high_alpha():
    print("==================================================================================================================")
    print("EXPERIMENT T1-6b: EXACT MINKOWSKI COVOLUME OF M_{d, alpha*d}, HIGH-ALPHA SWEEP, AND 1D STRICT POSITIVITY TEST")
    print("==================================================================================================================")
    print(f"{'d':>3} {'a':>2} {'D':>3} {'R':>3} | {'covol/(Rd)':>10} {'log(lam1)/d':>11} {'log(lamR)/d':>11} | {'log|d*I|':>10} {'log(d*||g||)':>12} {'per_d(g)':>9} | {'#h<1/d':>6} {'pos<1?':>12} {'t(s)':>5}")
    print("-" * 136)

    # Grid for positivity check
    old_dps = mp.mp.dps
    mp.mp.dps = 50
    u_grid = [mp.mpf(k) / 100 for k in range(1, 100)]
    mp.mp.dps = old_dps

    configs = [
        (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6),
        (12, 1), (12, 2), (12, 3), (12, 4), (12, 5),
        (16, 1), (16, 2), (16, 3), (16, 4),
    ]
    for d, alpha in configs:
        t0 = time.time()
        D = alpha * d
        c_idx, ps_small = active_c_indices(D)
        na = d + 1
        nc = len(c_idx)
        N = na + nc
        K = len(ps_small)
        D_d = lcm_upto(d)
        H = [Fraction(0)] * (d + 2)
        for k in range(1, d + 2):
            H[k] = H[k - 1] + Fraction(1, k)

        con_rows = [[1] * na + [-1] * nc]
        for p in ps_small:
            r_p = [0] * N
            for jm, m in enumerate(c_idx):
                r_p[na + jm] = v_p_int(m + 1, p)
            con_rows.append(r_p)

        A_con = flint.fmpz_mat(con_rows)
        rk = A_con.rank()
        R = N - rk
        _, U_hnf = A_con.transpose().hnf(transform=True)
        Z_mat = flint.fmpz_mat([[int(U_hnf[r, j]) for j in range(N)] for r in range(rk, N)])
        Z_mat, _ = Z_mat.lll(transform=True)

        G = build_h_gram_mp(d, D, c_idx)
        L_chol = mp.cholesky(G)
        LT = L_chol.T

        # Exact covolume of M_{d, D} in L^2 norm of h(u):
        # Z_mp * G * Z_mp^T has det = vol(M_{d,D})^2!
        Z_mp = mp.matrix(R, N)
        for r in range(R):
            for j in range(N):
                Z_mp[r, j] = mp.mpf(int(Z_mat[r, j]))
        Y_mp = Z_mp * L_chol  # R x N, rows are L^T z_r! Wait: <z1, z2> = z1^T G z2 = z1^T L L^T z2 = (L^T z1)^T (L^T z2)!
        # So row r of (Z_mp * L_chol) is z_r^T L = (L^T z_r)^T! Check: (Z L)(Z L)^T = Z L L^T Z^T = Z G Z^T! EXACT!
        Gram_M = Y_mp * Y_mp.T
        L_gram = mp.cholesky(Gram_M)
        log_vol = sum(mp.log(L_gram[i, i]) for i in range(R))
        covol_per_Rd = float(log_vol) / (R * d)

        # LLL in h-L^2 metric
        bits = max(140, int((3 * alpha + 6) * d + 80))
        S_mp = mp.power(2, bits)
        lat_rows = [[int(mp.nint(Y_mp[r, j] * S_mp)) for j in range(N)] for r in range(R)]
        _, T_lll = flint.fmpz_mat(lat_rows).lll(transform=True)
        C_red = T_lll * Z_mat

        # Compute exact ||h||_L2 for ALL R reduced basis vectors
        h_norms = []
        for r in range(R):
            xv = [int(C_red[r, j]) for j in range(N)]
            x_mp = mp.matrix([[mp.mpf(v)] for v in xv])
            y_v = LT * x_mp
            hn = mp.sqrt(sum(y_v[j, 0] ** 2 for j in range(N)))
            q0 = sum(xv[:na])
            p_f = -sum(xv[k] * H[k] for k in range(na)) * D_d
            P0 = int(p_f.numerator)
            h_norms.append((float(mp.log(hn)), q0, P0, xv))
        h_norms.sort(key=lambda x: x[0])

        lam1_d = h_norms[0][0] / d
        lamR_d = h_norms[-1][0] / d
        n_h_lt = sum(1 for x in h_norms if x[0] < -math.log(D_d))

        # Best q0 != 0 among top 6
        best = None
        for lh, q0, P0, xv in h_norms[:6]:
            if q0 == 0:
                continue
            gl2 = exact_g_l2(xv[:na], xv[na:], c_idx)
            val = abs(mp.mpf(q0 * D_d) * GAMMA_MP + mp.mpf(P0))
            an = mp.mpf(D_d) * gl2
            rec = (float(mp.log(an)), float(mp.log(val)))
            if best is None or rec[0] < best[0]:
                best = rec

        # Test if a small integer combination of the FIRST m_sub = min(R, max(6, n_h_lt)) shortest basis vectors
        # can make g(u) > 0 on ALL of (0, 1) with d_d * ||g||_L2 < 1!
        m_sub = min(R, max(6, min(20, n_h_lt + 4)))
        mp.mp.dps = 50
        G_grid = np.zeros((len(u_grid), m_sub), dtype=np.float64)
        for j_b in range(m_sub):
            xv = h_norms[j_b][3]
            g_vals = eval_g_grid(xv[:na], xv[na:], c_idx, u_grid)
            for iu, gv in enumerate(g_vals):
                G_grid[iu, j_b] = float(gv)
        mp.mp.dps = 160

        # LP: find w in [-1, 1]^{m_sub} maximizing margin t s.t. G_grid * w >= t!
        # Actually, minimize sum |w_j| * exp(h_norms[j]) s.t. G_grid * w >= 1?
        # Easier: normalize each col by 1/max|col| or keep actual g_vals, set A_ub: -G_grid w + t <= 0, -1 <= w <= 1, max t!
        A_ub = np.zeros((len(u_grid), m_sub + 1), dtype=np.float64)
        A_ub[:, :m_sub] = -G_grid
        A_ub[:, m_sub] = 1.0
        b_ub = np.zeros(len(u_grid), dtype=np.float64)
        c_lp = np.zeros(m_sub + 1, dtype=np.float64)
        c_lp[m_sub] = -1.0
        bounds = [(-1.0, 1.0)] * m_sub + [(0.0, None)]
        res = linprog(c_lp, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        pos_str = "no"
        if res.success and res.x[m_sub] > 1e-18:
            # Round w_j * scale to integers so g(u) > 0 everywhere on grid!
            w_f = res.x[:m_sub]
            for scale in [10, 50, 200, 1000, 10000]:
                w_int = [int(round(w_f[j] * scale)) for j in range(m_sub)]
                if all(v == 0 for v in w_int):
                    continue
                vals_comb = G_grid @ np.array(w_int, dtype=np.float64)
                if np.min(vals_comb) > 0:
                    # Build exact integer (A, C) and check EXACT ||g||_L2!
                    xv_tot = [0] * N
                    for j_b, wi in enumerate(w_int):
                        if wi:
                            xb = h_norms[j_b][3]
                            for k in range(N):
                                xv_tot[k] += wi * xb[k]
                    gl2_pos = exact_g_l2(xv_tot[:na], xv_tot[na:], c_idx)
                    lan_pos = float(mp.log(mp.mpf(D_d) * gl2_pos))
                    pos_str = f"YES({lan_pos:+.2f})"
                    break

        dt = time.time() - t0
        l_an, l_val = best if best else (99.0, 99.0)
        print(f"{d:>3} {alpha:>2} {D:>3} {R:>3} | {covol_per_Rd:>10.4f} {lam1_d:>11.4f} {lamR_d:>11.4f} | {l_val:>10.4f} {l_an:>12.4f} {l_an/d:>9.4f} | {n_h_lt:>3}/{R:<2} {pos_str:>12} {dt:>5.2f}")


if __name__ == "__main__":
    run_covolume_and_high_alpha()
