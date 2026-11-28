"""
Phase 1 — Experiment T1-4b:
3D Pure Sondow Strictly Positive Cone on [0,1]^3: K_3(x,y,z) = 1 / ((1-xyz)(-ln(xyz))) > 0
===========================================================================================
In 3D, S_3-symmetric central Bernstein polynomials B_{r,s,t} in [lo, hi]^3 have:
  - M ~ c d^3 variables vs ONLY K + 1 = pi(d) + 1 ~ d / ln(d) constraints (zeta(2)=0 + all ln(p)=0)!
  - So covolume per dimension ~ (d^2 / ln d) / d^3 ~ 1 / (d ln d) -> 0 MUCH faster than 2D!
  - Exact 1-line rational integral bound:
      0 < K_3(x,y,z) <= 1 / ((1-x)(1-y))  =>  I_3(B_{r,s,t}) <= I_1(r) * I_1(s) * I_0(t) !
  - Exact denominator: 2 * d_d^2 (or d_d^2).
Tests d = 8, 12, 16, 20 (both pure Bernstein and Borwein (2x-1)^{2k} weighted!).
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


def F3_exact(A, B, C, primes, H1, H2):
    s = sorted([A, B, C])
    A, B, C = s[0], s[1], s[2]
    logs = {}
    if A == B == C:
        return -Fraction(1, 2) * H2[A - 1], Fraction(0), Fraction(1, 2), logs
    elif A == B or B == C:
        if A == B:
            eq, diff = A, C
        else:
            eq, diff = B, A
        denom = diff - eq
        g_c = Fraction(1, denom)
        r_c = -H1[eq - 1] / denom
        mmax = max(eq, diff) - 1
        for p in primes:
            if p > mmax:
                break
            v = v_p_fact(diff - 1, p) - v_p_fact(eq - 1, p)
            if v != 0:
                logs[p] = Fraction(v, denom * denom)
        return r_c, g_c, Fraction(0), logs
    else:
        mmax = C - 1
        dA = (B - A) * (C - A)
        dB = (A - B) * (C - B)
        dC = (A - C) * (B - C)
        for p in primes:
            if p > mmax:
                break
            v = (Fraction(v_p_fact(A - 1, p), dA)
                 + Fraction(v_p_fact(B - 1, p), dB)
                 + Fraction(v_p_fact(C - 1, p), dC))
            if v != 0:
                logs[p] = v
        return Fraction(0), Fraction(0), Fraction(0), logs


def exact_1d_integrals(dp, r, k2):
    I0 = Fraction(0)
    I1 = Fraction(0)
    for j in range(k2 + 1):
        c = ((-1) ** (k2 - j)) * math.comb(k2, j)
        a0 = r + j
        b0 = (dp - r) + (k2 - j)
        I0 += Fraction(c * math.factorial(a0) * math.factorial(b0), math.factorial(a0 + b0 + 1))
        I1 += Fraction(c * math.factorial(a0) * math.factorial(b0 - 1), math.factorial(a0 + b0))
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


def test_3d_positive_cone():
    print("========================================================================================================================")
    print("EXPERIMENT T1-4b: 3D PURE SONDOW STRICTLY POSITIVE CONE (S_3-SYMMETRIC) ON [0,1]^3")
    print("========================================================================================================================")
    print(f"{'d':>3} {'(dp,k2)':>8} {'box':>7} {'M':>4} {'R':>4} | {'max_bb/d':>8} | {'b1*':>5} {'bmid*':>5} {'bR*':>6} | {'log||u||1':>9} {'log(D*I)':>9} {'log(beta)':>9} | {'t(s)':>5}")
    print("-" * 124)

    configs = [
        # (dp, k2, lo, hi)
        (8, 0, 2, 6),      # d=8, M=35
        (12, 0, 3, 9),     # d=12, M=84
        (16, 0, 4, 12),    # d=16, M=165
        (10, 2, 3, 7),     # d=12 Borwein, M=35
        (14, 2, 4, 10),    # d=16 Borwein, M=84
        (14, 4, 4, 10),    # d=18 Borwein, M=84
        (16, 4, 5, 11),    # d=20 Borwein, M=84
    ]

    for dp, k2, lo, hi in configs:
        t0 = time.time()
        d = dp + k2
        ps = primes_up_to(d)
        K = len(ps)
        D_d = lcm_upto(d)
        D_tot = 2 * D_d * D_d
        H1 = [Fraction(0)] * (d + 3)
        H2 = [Fraction(0)] * (d + 3)
        for m in range(1, d + 3):
            H1[m] = H1[m - 1] + Fraction(1, m)
            H2[m] = H2[m - 1] + Fraction(1, m * m)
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

        # Precompute symmetric F3(a+1, b+1, c+1) for 0 <= a <= b <= c <= d
        F_table = {}
        for a in range(n):
            for b in range(a, n):
                for c in range(b, n):
                    F_table[(a, b, c)] = F3_exact(a + 1, b + 1, c + 1, ps, H1, H2)

        # S_3-symmetric basis triples lo <= r <= s <= t <= hi
        triples = [(r, s, t) for r in range(lo, hi + 1) for s in range(r, hi + 1) for t in range(s, hi + 1)]
        M = len(triples)

        # Fast contraction: for each functional (rat, gam, zeta2, ln p_i), contract along axes 0, 1, 2 using Q1d!
        # Map 1D basis indices idx = 0..w_len-1
        r_vals = list(range(lo, hi + 1))
        w_len = len(r_vals)
        Q_mat = [Q1d[r] for r in r_vals]  # w_len x n (ints)

        def contract_3d_sym_tensor(get_val_fn):
            # get_val_fn(a, b, c) for sorted a<=b<=c returns Fraction
            # Axis 0: T1[ir][b][c] for 0 <= b <= c < n
            T1 = [[[Fraction(0)] * n for _ in range(n)] for _ in range(w_len)]
            for b in range(n):
                for c in range(b, n):
                    # gather line over a=0..n-1
                    line = [get_val_fn(*sorted((a, b, c))) for a in range(n)]
                    for ir in range(w_len):
                        qr = Q_mat[ir]
                        s_v = Fraction(0)
                        for a in range(r_vals[ir], n):
                            ca = qr[a]
                            if ca and line[a]:
                                s_v += ca * line[a]
                        T1[ir][b][c] = s_v
                        T1[ir][c][b] = s_v
            # Axis 1: T2[ir][is_][c] for ir <= is_, all c
            T2 = [[[Fraction(0)] * n for _ in range(w_len)] for _ in range(w_len)]
            for ir in range(w_len):
                for is_ in range(ir, w_len):
                    qs = Q_mat[is_]
                    for c in range(n):
                        s_v = Fraction(0)
                        for b in range(r_vals[is_], n):
                            cb = qs[b]
                            if cb and T1[ir][b][c]:
                                s_v += cb * T1[ir][b][c]
                        T2[ir][is_][c] = s_v
            # Axis 2: only ir <= is_ <= it!
            out = []
            for ir in range(w_len):
                for is_ in range(ir, w_len):
                    for it in range(is_, w_len):
                        qt = Q_mat[it]
                        s_v = Fraction(0)
                        for c in range(r_vals[it], n):
                            cc = qt[c]
                            if cc and T2[ir][is_][c]:
                                s_v += cc * T2[ir][is_][c]
                        # Note: summing over all distinct perms multiplies by 1, 3, or 6, which just rescales basis!
                        # Actually Q_r(x) Q_s(y) Q_t(z) has exact integral = s_v!
                        # We can just use the SINGLE positive product Q_r(x)Q_s(y)Q_t(z) (no need to symmetrize in x,y,z since K_3 IS S_3-symmetric)!
                        # Wait: K_3 IS S_3-symmetric, so I_3(Q_r(x)Q_s(y)Q_t(z)) depends ONLY on the sorted multiset {r,s,t}!
                        # Using single term Q_r(x)Q_s(y)Q_t(z) keeps integrals 6x smaller AND keeps coefficients pure integers!
                        out.append(s_v)
            return out

        rat_vec = contract_3d_sym_tensor(lambda a, b, c: F_table[(a, b, c)][0])
        gam_vec = contract_3d_sym_tensor(lambda a, b, c: F_table[(a, b, c)][1])
        z2_vec = contract_3d_sym_tensor(lambda a, b, c: F_table[(a, b, c)][2])
        L_frac = [z2_vec]
        for p in ps:
            L_frac.append(contract_3d_sym_tensor(lambda a, b, c, p_=p: F_table[(a, b, c)][3].get(p_, Fraction(0))))

        # Integer constraint rows A_rows (size K+1 x M)
        A_rows = []
        for row in L_frac:
            rlcm = 1
            for x in row:
                rlcm = math.lcm(rlcm, x.denominator)
            irow = [int(x * rlcm) for x in row]
            g = 0
            for x in irow:
                g = math.gcd(g, abs(x))
            if g > 1:
                irow = [x // g for x in irow]
            A_rows.append(irow)

        # Rational beta bound for Q_r(x) Q_s(y) Q_t(z):
        # K_3 <= 1/((1-x)(1-y)) -> min perm of I1*I1*I0
        beta_bnd_vec = []
        for r, s, t in triples:
            b1 = I1_1d[r] * I1_1d[s] * I0_1d[t]
            b2 = I1_1d[r] * I0_1d[s] * I1_1d[t]
            b3 = I0_1d[r] * I1_1d[s] * I1_1d[t]
            bm = min(b1, b2, b3)
            beta_bnd_vec.append(mp.mpf(bm.numerator) / bm.denominator)
        max_bb_d = float(mp.log(max(beta_bnd_vec))) / d

        A_mat = flint.fmpz_mat(A_rows)
        rk = A_mat.rank()
        R = M - rk

        _, U_hnf = A_mat.transpose().hnf(transform=True)
        Z_mat = flint.fmpz_mat([[int(U_hnf[r, j]) for j in range(M)] for r in range(rk, M)])
        Z_red, _ = Z_mat.lll(transform=True)
        B_int = [[int(Z_red[r, j]) for j in range(M)] for r in range(R)]
        B_star, sq_norms = gram_schmidt_mp(B_int)
        gs_logs = [0.5 * float(mp.log(s)) for s in sq_norms]

        # LP Chebyshev center in positive orthant
        K_all = len(L_frac)
        A_eq = np.zeros((K_all + 1, M + 1), dtype=np.float64)
        b_eq = np.zeros(K_all + 1, dtype=np.float64)
        for r in range(K_all):
            row_f = np.array([float(x) for x in L_frac[r]], dtype=np.float64)
            mx = np.max(np.abs(row_f))
            if mx > 0:
                A_eq[r, :M] = row_f / mx
        A_eq[K_all, :M] = 1.0
        b_eq[K_all] = 1.0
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
            print(f"{d:>3} ({dp:>2},{k2:>2}) [{lo:>2},{hi:<2}] {M:>4} {R:>4} | {max_bb_d:>8.4f} | {gs_logs[0]:>5.2f} {gs_logs[R//2]:>5.2f} {gs_logs[-1]:>6.2f} | NO INTERIOR ({time.time()-t0:.2f}s)")
            continue

        u_mp = [mp.mpf(float(x)) for x in res.x[:M]]
        u_proj = [mp.mpf(0)] * M
        for i in range(R):
            coeff = sum(u_mp[k] * B_star[i][k] for k in range(M)) / sq_norms[i]
            for k in range(M):
                u_proj[k] += coeff * B_star[i][k]
        if min(u_proj) <= 0:
            print(f"{d:>3} ({dp:>2},{k2:>2}) [{lo:>2},{hi:<2}] {M:>4} {R:>4} | {max_bb_d:>8.4f} | {gs_logs[0]:>5.2f} {gs_logs[R//2]:>5.2f} {gs_logs[-1]:>6.2f} | PROJ<=0 ({time.time()-t0:.2f}s)")
            continue

        T_hi = mp.mpf(1)
        best_u = None
        for _ in range(300):
            cand = babai_nearest_plane([T_hi * x for x in u_proj], B_int, B_star, sq_norms)
            if all(x >= 0 for x in cand) and sum(cand) > 0:
                best_u = cand
                break
            T_hi *= 2
        T_lo = T_hi / 2
        for _ in range(25):
            T_mid = (T_lo + T_hi) / 2
            cand = babai_nearest_plane([T_mid * x for x in u_proj], B_int, B_star, sq_norms)
            if all(x >= 0 for x in cand) and sum(cand) > 0:
                best_u = cand
                T_hi = T_mid
            else:
                T_lo = T_mid

        for r in range(K_all):
            assert sum(A_rows[r][j] * best_u[j] for j in range(M)) == 0
        assert all(x >= 0 for x in best_u) and sum(best_u) > 0

        # Exact Q*gamma + P0 = D_tot * I_3(P)
        q_f = sum(gam_vec[j] * best_u[j] for j in range(M)) * D_tot
        p_f = sum(rat_vec[j] * best_u[j] for j in range(M)) * D_tot
        assert q_f.denominator == 1 and p_f.denominator == 1
        Q_int, P_int = int(q_f.numerator), int(p_f.numerator)
        # Note: if Q_int and P_int are both even, D_d^2 already suffices!
        eff_D = D_tot // 2 if (Q_int % 2 == 0 and P_int % 2 == 0) else D_tot
        if eff_D == D_tot // 2:
            Q_int //= 2
            P_int //= 2
        val = mp.mpf(Q_int) * GAMMA_MP + mp.mpf(P_int)
        assert val > 0
        beta_tot = mp.mpf(eff_D) * sum(best_u[j] * beta_bnd_vec[j] for j in range(M))
        assert val <= beta_tot * mp.mpf("1.000001")

        l1 = float(mp.log(mp.mpf(sum(best_u))))
        lv = float(mp.log(val))
        lb = float(mp.log(beta_tot))
        dt = time.time() - t0
        tag = " <== 3D RIGOROUS < 1 !!" if lb < 0 else (" <== 3D val < 1 !" if lv < 0 else "")
        print(f"{d:>3} ({dp:>2},{k2:>2}) [{lo:>2},{hi:<2}] {M:>4} {R:>4} | {max_bb_d:>8.4f} | {gs_logs[0]:>5.2f} {gs_logs[R//2]:>5.2f} {gs_logs[-1]:>6.2f} | {l1:>9.3f} {lv:>9.3f} {lb:>9.3f} | {dt:>5.2f}{tag}")


if __name__ == "__main__":
    test_3d_positive_cone()
