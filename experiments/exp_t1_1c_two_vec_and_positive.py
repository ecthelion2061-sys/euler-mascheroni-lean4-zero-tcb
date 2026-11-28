"""
Phase 1 — Experiment T1-1c:
1. Two-Vector Non-Vanishing Test on Central-Bernstein 2D Sondow Lattice Lambda_d^{box}:
   Checks if there exist TWO linearly independent (q0, P0) pairs (det != 0) BOTH having
   rigorous analytic bound d_d * gamma * ||P||_{Linf_bnd} < 1 (and tracks both 1st and 2nd
   independent minima for d = 12..32!).
2. Nonnegative Cone Test: Does ker(A) cap R_{>=0}^M contain a nonzero nonnegative Bernstein
   polynomial P(x,y) = sum u_{r,s} B_{r,s}(x,y) >= 0 (which gives AUTOMATIC I(P) > 0!)?
   Tests via exact/scipy LP on full [0,d]^2, [d/4, 3d/4]^2, and [d/3, 2d/3]^2, and if feasible,
   checks integer scaling & rigorous analytic bound d_d * gamma * sup|P|!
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
mp.mp.dps = 180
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


def legendre_u_matrix(d):
    n = d + 1
    fact = [math.factorial(k) for k in range(2 * d + 3)]
    U = [[Fraction(0)] * n for _ in range(n)]
    for j in range(n):
        for a in range(j, n):
            U[j][a] = Fraction(fact[a] * fact[a], fact[a - j] * fact[a + j + 1])
    return U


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


def test_nonnegative_bernstein_cone():
    print("======================================================================================================")
    print("TEST 2: NONNEGATIVE BERNSTEIN CONE ker(L) cap R_{>=0}^M (AUTOMATIC POSITIVITY P(x,y) > 0 => I(P) > 0!)")
    print("======================================================================================================")
    for label, box_fn in [
        ("Full [0, d]^2 (non-sym)", lambda d: (0, d, False)),
        ("Central [d/4, 3d/4]^2 (sym)", lambda d: (d // 4, d - d // 4, True)),
        ("Tight [d/3, 2d/3]^2 (sym)", lambda d: (d // 3, d - d // 3, True)),
    ]:
        print(f"\n--- {label} ---")
        for d in [4, 6, 8, 10, 12, 16, 20, 24]:
            lo, hi, sym = box_fn(d)
            if hi < lo:
                continue
            ps, pairs, B1d, L_frac, A_rows, q0_vec, P0_vec, D_d = build_bernstein_box_system(d, lo, hi, symmetric=sym)
            K = len(ps)
            M = len(pairs)
            # Build float matrix A_eq normalized row-wise for LP feasibility:
            # Find u >= 0, sum u_j = 1, L_frac * u = 0!
            A_eq = np.zeros((K + 1, M), dtype=np.float64)
            b_eq = np.zeros(K + 1, dtype=np.float64)
            for r in range(K):
                row_f = np.array([float(x) for x in L_frac[r]], dtype=np.float64)
                mx = np.max(np.abs(row_f))
                if mx > 0:
                    A_eq[r, :] = row_f / mx
            A_eq[K, :] = 1.0
            b_eq[K] = 1.0

            # Objective: minimize sup-norm weighted sum sum u_j * sup|B_{r,s}|
            c = np.zeros(M, dtype=np.float64)
            for col, (r, s) in enumerate(pairs):
                def s1(k):
                    if k == 0 or k == d:
                        return 1.0
                    p = k / d
                    return (p ** k) * ((1.0 - p) ** (d - k))
                c[col] = s1(r) * s1(s) * (2.0 if (sym and r != s) else 1.0)

            res = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
            if res.success:
                u = res.x
                # Check max residual in L_frac!
                max_res = 0.0
                for r in range(K):
                    row_f = np.array([float(x) for x in L_frac[r]], dtype=np.float64)
                    mx = np.max(np.abs(row_f))
                    if mx > 0:
                        max_res = max(max_res, abs(np.dot(row_f, u)) / mx)
                nnz = int(np.sum(u > 1e-12))
                min_pos = float(np.min(u[u > 1e-12])) if nnz > 0 else 0.0
                # Rationalized approximate check: if feasible in R_{>=0}, it's a vertex of rational polytope -> rational -> integer!
                # Compute exact vertex via basic variables if nnz <= K+2!
                supp = [i for i in range(M) if u[i] > 1e-10]
                exact_str = ""
                if len(supp) <= K + 2:
                    # Solve exact rational nullspace on supp!
                    sub_A = [[A_rows[r][j] for j in supp] for r in range(K)]
                    mat_sub = flint.fmpz_mat(sub_A)
                    ker_mat, nullity = mat_sub.nullspace()
                    if nullity == 1:
                        v_int = [int(ker_mat[i, 0]) for i in range(len(supp))]
                        if v_int[0] < 0:
                            v_int = [-x for x in v_int]
                        g_v = 0
                        for x in v_int:
                            g_v = math.gcd(g_v, abs(x))
                        v_int = [x // g_v for x in v_int]
                        if all(x >= 0 for x in v_int):
                            # EXACT NONNEGATIVE INTEGER SOLUTION!!
                            q0_e = sum(q0_vec[supp[i]] * v_int[i] for i in range(len(supp)))
                            P0_e = sum(P0_vec[supp[i]] * v_int[i] for i in range(len(supp)))
                            # Exact triangle-inequality sup bound:
                            sup_e = sum(v_int[i] * c[supp[i]] for i in range(len(supp)))
                            val_e = mp.mpf(q0_e * D_d) * GAMMA_MP + mp.mpf(P0_e)
                            an_e = D_d * float(GAMMA_MP) * sup_e
                            exact_str = (f"EXACT_INT>=0! l1={sum(v_int):.2e}, log(d*val)={float(mp.log(abs(val_e))):.3f}, "
                                         f"log(an)={math.log(an_e):.3f}, q0={q0_e}")
                        else:
                            exact_str = f"sign_flip(nullity=1, neg={sum(x<0 for x in v_int)})"
                    else:
                        exact_str = f"supp={len(supp)}, nullity={nullity}"
                print(f"  d={d:>2} M={M:>3} K={K:>2}: FEASIBLE! nnz={nnz:>2}, res={max_res:.1e}, log(d*c.u)={math.log(D_d * res.fun):.3f} | {exact_str}")
            else:
                print(f"  d={d:>2} M={M:>3} K={K:>2}: INFEASIBLE ({res.message[:40]})")


def test_two_vector_criterion():
    print("\n======================================================================================================")
    print("TEST 1: TWO-VECTOR CRITERION ON CENTRAL-BERNSTEIN [d/4, 3d/4]^2 & [d/3, 2d/3]^2 (EXACT L^2 LLL)")
    print("======================================================================================================")
    print("Checks whether Lambda_d^{box} contains TWO linearly independent (q0, P0) pairs (det != 0)")
    print("BOTH satisfying rigorous an_bnd = d_d * gamma * sum|alpha_{j,k}| < 1 (log < 0)!")
    for box_name, frac in [("[d/4, 3d/4]^2", 4), ("[d/3, 2d/3]^2", 3)]:
        print(f"\n--- Box {box_name} (symmetric) ---")
        print(f"{'d':>3} {'M':>4} {'R':>4} | {'#an<1':>5} {'rk(an<1)':>8} | {'1st log(an)':>11} {'1st log(L2)':>11} | {'2nd log(an)':>11} {'2nd log(L2)':>11} | {'log|det|':>9} {'t(s)':>5}")
        print("-" * 114)
        for d in [16, 20, 24, 28, 32]:
            t0 = time.time()
            lo = d // frac
            hi = d - lo
            ps, pairs, B1d, _, A_rows, q0_vec, P0_vec, D_d = build_bernstein_box_system(d, lo, hi, symmetric=True)
            K = len(ps)
            M = len(pairs)
            n = d + 1
            A_mat = flint.fmpz_mat(A_rows)
            rk = A_mat.rank()
            R = M - rk
            if R < 4:
                continue

            _, U_hnf = A_mat.transpose().hnf(transform=True)
            Z_mat = flint.fmpz_mat([[int(U_hnf[r, j]) for j in range(M)] for r in range(rk, M)])
            Z_mat, _ = Z_mat.lll(transform=True)

            U_frac = legendre_u_matrix(d)
            U_leg_mp = mp.matrix(n, n)
            U_ortho_mp = mp.matrix(n, n)
            for j in range(n):
                sq = mp.sqrt(2 * j + 1)
                for a in range(n):
                    v = mp.mpf(U_frac[j][a].numerator) / U_frac[j][a].denominator
                    U_leg_mp[j, a] = v
                    U_ortho_mp[j, a] = sq * v

            w_len = hi - lo + 1
            B_ortho_mat = mp.matrix(n, w_len)
            B_leg_mat = mp.matrix(n, w_len)
            for idx_b, rb in enumerate(range(lo, hi + 1)):
                vec_mp = mp.matrix(n, 1)
                for a in range(n):
                    vec_mp[a, 0] = mp.mpf(B1d[rb][a])
                bo = U_ortho_mp * vec_mp
                bl = U_leg_mp * vec_mp
                for j in range(n):
                    B_ortho_mat[j, idx_b] = bo[j, 0]
                    B_leg_mat[j, idx_b] = bl[j, 0]

            M_b = B_ortho_mat.T * B_ortho_mat
            L_b = mp.cholesky(M_b)
            L_b_T = L_b.T

            bits = max(120, int(6 * d + 80))
            S_mp = mp.power(2, bits)
            sqrt2 = mp.sqrt(2)
            lat_rows = []
            for r in range(R):
                W_b = mp.matrix(w_len, w_len)
                for col, (rb, sb) in enumerate(pairs):
                    val = int(Z_mat[r, col])
                    if val:
                        W_b[rb - lo, sb - lo] = val
                        if rb != sb:
                            W_b[sb - lo, rb - lo] = val
                H_sym = L_b_T * W_b * L_b
                row = []
                for j in range(w_len):
                    row.append(int(mp.nint(H_sym[j, j] * S_mp)))
                    for k in range(j + 1, w_len):
                        row.append(int(mp.nint(H_sym[j, k] * sqrt2 * S_mp)))
                lat_rows.append(row)

            L_mat = flint.fmpz_mat(lat_rows)
            _, T_lll = L_mat.lll(transform=True)
            C_red = T_lll * Z_mat

            vecs = []
            for r in range(R):
                u_vec = [int(C_red[r, j]) for j in range(M)]
                q0 = sum(q0_vec[j] * u_vec[j] for j in range(M))
                P0 = sum(P0_vec[j] * u_vec[j] for j in range(M))
                if q0 == 0 and P0 == 0:
                    continue
                W_u = mp.matrix(w_len, w_len)
                for col, (rb, sb) in enumerate(pairs):
                    val = u_vec[col]
                    if val:
                        W_u[rb - lo, sb - lo] = val
                        if rb != sb:
                            W_u[sb - lo, rb - lo] = val
                M_ip = B_leg_mat * W_u * B_leg_mat.T
                l2_sq = mp.mpf(0)
                linf_bnd = mp.mpf(0)
                for j in range(n):
                    for k in range(n):
                        w = (2 * j + 1) * (2 * k + 1)
                        ip = M_ip[j, k]
                        l2_sq += w * ip * ip
                        linf_bnd += w * abs(ip)
                l2_norm = mp.sqrt(l2_sq)
                an_bnd = mp.mpf(D_d) * GAMMA_MP * linf_bnd
                l_an = float(mp.log(an_bnd))
                l_l2 = float(mp.log(mp.mpf(D_d) * l2_norm))
                vecs.append((l_an, l_l2, q0, P0))

            vecs.sort(key=lambda x: x[0])
            n_lt1 = sum(1 for v in vecs if v[0] < 0.0)
            first = vecs[0]
            second = None
            det_val = 0
            for v in vecs[1:]:
                det_c = first[2] * v[3] - first[3] * v[2]
                if det_c != 0:
                    second = v
                    det_val = abs(det_c)
                    break
            rk_lt1 = 0
            if n_lt1 > 0:
                rk_lt1 = 1
                v0 = vecs[0]
                for v in vecs[1:n_lt1]:
                    if v0[2] * v[3] - v0[3] * v[2] != 0:
                        rk_lt1 = 2
                        break
            dt = time.time() - t0
            s_an = f"{second[0]:>11.4f}" if second else "       NONE"
            s_l2 = f"{second[1]:>11.4f}" if second else "       NONE"
            l_det = f"{math.log(det_val):>9.2f}" if det_val > 0 else "     0.00"
            print(f"{d:>3} {M:>4} {R:>4} | {n_lt1:>5} {rk_lt1:>8} | {first[0]:>11.4f} {first[1]:>11.4f} | {s_an} {s_l2} | {l_det} {dt:>5.2f}")


if __name__ == "__main__":
    test_nonnegative_bernstein_cone()
    test_two_vector_criterion()
