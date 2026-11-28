"""
Phase 1 — Experiment T1-1b:
Deep Exact L^2([0,1]^2)-Metric Scaling of 2D Sondow Log-Killed Integer Polynomials
===================================================================================
Key improvements from T1-1 discovery:
1. True denominator is d_d = lcm(1..d) (NOT d_{d+1}), because J(a,a) has H_a (a<=d)
   and J(a,a+1) has H_{a+1} (a<=d-1). Gamma_2(d) = {(q0, d_d*p0)} = Z^2 (index 1)!
2. Exact L^2 covolume & 2D quotient V_2 = ker(I)^perp cap ker(L) Gram matrix up to d=32:
   separates the 2D projection lower bound from the ker(I) coset covering penalty!
3. Exact L^2-metric LLL on:
   (A) FULL symmetric polynomial space P(x,y) = P(y,x) (dim (d+1)(d+2)/2, half the size!),
       pushed up to d = 22.
   (B) Central-box Bernstein basis [alpha*d, (1-alpha)*d]^2 (symmetric, dim ~ 0.15 d^2)
       using EXACT L^2([0,1]^2) Legendre metric (NOT crude diagonal bound!), pushed up to d = 32!
   NOTE: LLL NEVER sees gamma! Every analytic bound is 100% rigorous via |P_k(x)| <= 1.
"""

import math
import sys
import time
from fractions import Fraction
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


def build_symmetric_monomial_system(d):
    """
    Symmetric monomial basis of Z[x,y]_{<=(d,d)}^{sym}:
      e_{a,a} = x^a y^a                     (0 <= a <= d)
      e_{a,b} = x^a y^b + x^b y^a           (0 <= a < b <= d)
    Dimension M = (d+1)(d+2)/2.
    """
    ps = primes_up_to(d + 1)
    K = len(ps)
    D_d = lcm_upto(d)
    H = [Fraction(0)] * (d + 3)
    for k in range(1, d + 3):
        H[k] = H[k - 1] + Fraction(1, k)

    pairs = []
    for a in range(d + 1):
        for b in range(a, d + 1):
            pairs.append((a, b))
    M = len(pairs)
    p_idx = {p: i for i, p in enumerate(ps)}

    L_frac = [[Fraction(0)] * M for _ in range(K)]
    q0_vec = [0] * M
    P0_vec = [0] * M

    for col, (a, b) in enumerate(pairs):
        r1, g1, l1 = sondow_J_exact(a, b, ps, H)
        if a == b:
            rc, gc, ld = r1, g1, l1
        else:
            r2, g2, l2 = sondow_J_exact(b, a, ps, H)
            rc = r1 + r2
            gc = g1 + g2
            ld = dict(l1)
            for p, v in l2.items():
                ld[p] = ld.get(p, Fraction(0)) + v
        assert gc.denominator == 1
        q0_vec[col] = int(gc.numerator)
        v_p0 = rc * D_d
        assert v_p0.denominator == 1, f"d={d}, a={a}, b={b}, rc={rc}, D_d={D_d}"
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

    return ps, pairs, A_rows, q0_vec, P0_vec, D_d


def build_symmetric_bernstein_box_system(d, lo, hi):
    """
    Symmetric Bernstein polynomials in box [lo, hi]^2:
      B_{r,r} = x^r (1-x)^{d-r} y^r (1-y)^{d-r}
      B_{r,s} = x^r (1-x)^{d-r} y^s (1-y)^{d-s} + x^s (1-x)^{d-s} y^r (1-y)^{d-r}  (r < s)
    Returns exact integer matrices + monomial expansion map for L^2 norm.
    """
    ps = primes_up_to(d + 1)
    K = len(ps)
    D_d = lcm_upto(d)
    H = [Fraction(0)] * (d + 3)
    for k in range(1, d + 3):
        H[k] = H[k - 1] + Fraction(1, k)
    n = d + 1
    p_idx = {p: i for i, p in enumerate(ps)}

    # Precompute J(a,b) table
    J_r = [[Fraction(0)] * n for _ in range(n)]
    J_g = [[0] * n for _ in range(n)]
    J_l = [[{} for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            rc, gc, ld = sondow_J_exact(a, b, ps, H)
            J_r[a][b] = rc
            J_g[a][b] = int(gc.numerator)
            J_l[a][b] = ld

    # 1D Bernstein expansions: x^r (1-x)^{d-r} = sum_{i=0}^{d-r} (-1)^i C(d-r, i) x^{r+i}
    B1d = {}
    for r in range(lo, hi + 1):
        vec = [0] * n
        for i in range(d - r + 1):
            vec[r + i] = ((-1) ** i) * math.comb(d - r, i)
        B1d[r] = vec

    pairs = []
    for r in range(lo, hi + 1):
        for s in range(r, hi + 1):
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
                if r == s:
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

    return ps, pairs, B1d, A_rows, q0_vec, P0_vec, D_d


def eval_sym_monomial_norms(c_vec, pairs, d, U_leg_mp):
    n = d + 1
    C = mp.matrix(n, n)
    for val, (a, b) in zip(c_vec, pairs):
        if val:
            C[a, b] += val
            if a != b:
                C[b, a] += val
    M_ip = U_leg_mp * C * U_leg_mp.T
    l2_sq = mp.mpf(0)
    linf_bnd = mp.mpf(0)
    for j in range(n):
        for k in range(n):
            w = (2 * j + 1) * (2 * k + 1)
            ip = M_ip[j, k]
            l2_sq += w * ip * ip
            linf_bnd += w * abs(ip)
    return mp.sqrt(l2_sq), linf_bnd


def run_partA_full_symmetric():
    print("======================================================================================================")
    print("PART A: FULL SYMMETRIC MONOMIAL SPACE Z[x,y]_{<=(d,d)}^{sym} — EXACT L^2 LLL (d = 6..20)")
    print("======================================================================================================")
    print(f"{'d':>3} {'M':>4} {'R':>4} | {'log|q*g+p|':>11} {'log(an_bnd)':>11} {'log(d_d*L2)':>11} {'per_d(L2)':>9} | {'log|q0|':>8} {'log|q|':>8} | {'delta':>7} {'del_an':>7} | {'t(s)':>5}")
    print("-" * 124)

    for d in [6, 8, 10, 12, 14, 16, 18, 20]:
        t0 = time.time()
        ps, pairs, A_rows, q0_vec, P0_vec, D_d = build_symmetric_monomial_system(d)
        K = len(ps)
        M = len(pairs)
        n = d + 1
        A_mat = flint.fmpz_mat(A_rows)
        rk = A_mat.rank()
        R = M - rk

        _, U_hnf = A_mat.transpose().hnf(transform=True)
        Z_mat = flint.fmpz_mat([[int(U_hnf[r, j]) for j in range(M)] for r in range(rk, M)])
        Z_mat, _ = Z_mat.lll(transform=True)

        # Build exact orthonormal Legendre transform U_ortho (n x n)
        U_frac = legendre_u_matrix(d)
        U_leg_mp = mp.matrix(n, n)
        U_ortho_mp = mp.matrix(n, n)
        for j in range(n):
            sq = mp.sqrt(2 * j + 1)
            for a in range(n):
                v = mp.mpf(U_frac[j][a].numerator) / U_frac[j][a].denominator
                U_leg_mp[j, a] = v
                U_ortho_mp[j, a] = sq * v

        # Symmetric orthonormal Legendre basis:
        # For symmetric C, G = U_ortho * C * U_ortho^T is symmetric!
        # So ||P||_L2^2 = sum_{j} G[j,j]^2 + sum_{j<k} (sqrt(2) * G[j,k])^2!
        # This halves the lattice column count to M as well!
        bits = max(100, int(6 * d + 60))
        S_mp = mp.power(2, bits)
        sqrt2 = mp.sqrt(2)

        lat_rows = []
        for r in range(R):
            C = mp.matrix(n, n)
            for col, (a, b) in enumerate(pairs):
                val = int(Z_mat[r, col])
                if val:
                    C[a, b] = val
                    if a != b:
                        C[b, a] = val
            G = U_ortho_mp * C * U_ortho_mp.T
            row = []
            for j in range(n):
                row.append(int(mp.nint(G[j, j] * S_mp)))
                for k in range(j + 1, n):
                    row.append(int(mp.nint(G[j, k] * sqrt2 * S_mp)))
            lat_rows.append(row)

        L_mat = flint.fmpz_mat(lat_rows)
        _, T_lll = L_mat.lll(transform=True)
        C_red = T_lll * Z_mat

        best = None
        best_err = None
        for r in range(R):
            c_vec = [int(C_red[r, j]) for j in range(M)]
            q0 = sum(q0_vec[j] * c_vec[j] for j in range(M))
            P0 = sum(P0_vec[j] * c_vec[j] for j in range(M))
            if q0 == 0:
                continue
            # Verify prime logs
            for k_i in range(K):
                assert sum(A_rows[k_i][j] * c_vec[j] for j in range(M)) == 0
            q_full = q0 * D_d
            err = abs(mp.mpf(q_full) * GAMMA_MP + mp.mpf(P0))
            l2_norm, linf_bnd = eval_sym_monomial_norms(c_vec, pairs, d, U_leg_mp)
            an_bnd = mp.mpf(D_d) * GAMMA_MP * linf_bnd
            assert err <= an_bnd * mp.mpf("1.000001")
            l_l2 = float(mp.log(mp.mpf(D_d) * l2_norm))
            l_an = float(mp.log(an_bnd))
            l_err = float(mp.log(err))
            l_q0 = math.log(abs(q0))
            l_q = math.log(abs(q_full))
            rec = (l_l2, l_an, l_err, l_q0, l_q, r)
            if best is None or rec[0] < best[0]:
                best = rec
            if best_err is None or rec[2] < best_err[2]:
                best_err = rec

        dt = time.time() - t0
        l_l2, l_an, l_err, l_q0, l_q, r_idx = best
        delta = -l_err / l_q
        del_an = -l_an / l_q
        print(f"{d:>3} {M:>4} {R:>4} | {l_err:>11.4f} {l_an:>11.4f} {l_l2:>11.4f} {l_l2/d:>9.4f} | {l_q0:>8.3f} {l_q:>8.3f} | {delta:>7.4f} {del_an:>7.4f} | {dt:>5.2f}")
        if best_err[5] != r_idx:
            _, l_an2, l_err2, l_q02, l_q2, _ = best_err
            print(f"    -> min actual err: log|q*g+p|={l_err2:.4f}, log(an_bnd)={l_an2:.4f}, log|q0|={l_q02:.3f}, delta={-l_err2/l_q2:.4f}")


def run_partB_central_bernstein_l2():
    print("\n======================================================================================================")
    print("PART B: SYMMETRIC CENTRAL-BERNSTEIN [d/4, 3d/4]^2 — EXACT L^2 LLL (d = 12..32)")
    print("======================================================================================================")
    print(f"{'d':>3} {'box':>7} {'M':>4} {'R':>4} | {'log|q*g+p|':>11} {'log(an_bnd)':>11} {'log(d_d*L2)':>11} {'per_d(L2)':>9} | {'log|q0|':>8} {'log|q|':>8} | {'delta':>7} {'del_an':>7} | {'t(s)':>5}")
    print("-" * 132)

    for d in [12, 16, 20, 24, 28, 32]:
        t0 = time.time()
        lo = d // 4
        hi = d - lo
        ps, pairs, B1d, A_rows, q0_vec, P0_vec, D_d = build_symmetric_bernstein_box_system(d, lo, hi)
        K = len(ps)
        M = len(pairs)
        n = d + 1
        A_mat = flint.fmpz_mat(A_rows)
        rk = A_mat.rank()
        R = M - rk

        _, U_hnf = A_mat.transpose().hnf(transform=True)
        Z_mat = flint.fmpz_mat([[int(U_hnf[r, j]) for j in range(M)] for r in range(rk, M)])
        Z_mat, _ = Z_mat.lll(transform=True)

        # Build exact 1D Bernstein -> orthonormal Legendre vectors: v_r[j] = sqrt(2j+1) * int_0^1 x^r (1-x)^{d-r} P_j(x) dx
        U_frac = legendre_u_matrix(d)
        U_leg_mp = mp.matrix(n, n)
        U_ortho_mp = mp.matrix(n, n)
        for j in range(n):
            sq = mp.sqrt(2 * j + 1)
            for a in range(n):
                v = mp.mpf(U_frac[j][a].numerator) / U_frac[j][a].denominator
                U_leg_mp[j, a] = v
                U_ortho_mp[j, a] = sq * v

        # Precompute 1D projections of B1d[r]
        B_ortho = {}
        B_leg = {}
        for r_b in range(lo, hi + 1):
            vec_mp = mp.matrix(n, 1)
            for a in range(n):
                vec_mp[a, 0] = mp.mpf(B1d[r_b][a])
            B_ortho[r_b] = U_ortho_mp * vec_mp
            B_leg[r_b] = U_leg_mp * vec_mp

        # Compute exact L^2 Gram matrix on Bernstein basis? Better: project into symmetric orthonormal Legendre coords!
        # Actually n*(n+1)/2 cols at d=32 is 561 cols while R is ~140!
        # Even faster: compute Cholesky / QR of the R x (n(n+1)/2) matrix? No, we only need R columns via Gram-Schmidt!
        # Wait: exact mpmath Gram-Schmidt on R rows of length n*(n+1)/2 takes < 1s and reduces LLL to R x R!
        # Let's compute G_row[r] as n x n symmetric matrix in orthonormal Legendre coords!
        G_rows = []
        for r in range(R):
            # Sum u_{r, col} * (B_ortho[r_b] * B_ortho[s_b]^T + sym)
            # First assemble coefficient matrix W in Bernstein space (size w_len x w_len)
            w_len = hi - lo + 1
            W_b = mp.matrix(w_len, w_len)
            for col, (rb, sb) in enumerate(pairs):
                val = int(Z_mat[r, col])
                if val:
                    W_b[rb - lo, sb - lo] = val
                    if rb != sb:
                        W_b[sb - lo, rb - lo] = val
            # Build B_mat (n x w_len) once outside loop!
            G_rows.append(W_b)

        w_len = hi - lo + 1
        B_ortho_mat = mp.matrix(n, w_len)
        B_leg_mat = mp.matrix(n, w_len)
        for idx_b, rb in enumerate(range(lo, hi + 1)):
            for j in range(n):
                B_ortho_mat[j, idx_b] = B_ortho[rb][j, 0]
                B_leg_mat[j, idx_b] = B_leg[rb][j, 0]

        # Build exact R x R Gram matrix of Z_mat in L^2([0,1]^2) -> Cholesky R x R!
        # Wait: <P_1, P_2>_{L2} = Tr( (B_ortho W1 B_ortho^T) (B_ortho W2 B_ortho^T) )
        # = Tr( M_b W1 M_b W2 ) where M_b = B_ortho^T B_ortho is tiny (w_len x w_len)!
        M_b = B_ortho_mat.T * B_ortho_mat  # w_len x w_len!
        # Cholesky of M_b: M_b = L_b L_b^T -> ||P||_L2 = || L_b^T W L_b ||_F!
        # Since W is symmetric w_len x w_len, L_b^T W L_b is symmetric w_len x w_len -> ONLY M = w_len*(w_len+1)/2 coords!!
        L_b = mp.cholesky(M_b)
        L_b_T = L_b.T

        bits = max(120, int(6 * d + 80))
        S_mp = mp.power(2, bits)
        sqrt2 = mp.sqrt(2)
        lat_rows = []
        for r in range(R):
            H_sym = L_b_T * G_rows[r] * L_b
            row = []
            for j in range(w_len):
                row.append(int(mp.nint(H_sym[j, j] * S_mp)))
                for k in range(j + 1, w_len):
                    row.append(int(mp.nint(H_sym[j, k] * sqrt2 * S_mp)))
            lat_rows.append(row)

        L_mat = flint.fmpz_mat(lat_rows)
        _, T_lll = L_mat.lll(transform=True)
        C_red = T_lll * Z_mat

        best = None
        best_err = None
        for r in range(R):
            u_vec = [int(C_red[r, j]) for j in range(M)]
            q0 = sum(q0_vec[j] * u_vec[j] for j in range(M))
            P0 = sum(P0_vec[j] * u_vec[j] for j in range(M))
            if q0 == 0:
                continue
            for k_i in range(K):
                assert sum(A_rows[k_i][j] * u_vec[j] for j in range(M)) == 0
            q_full = q0 * D_d
            err = abs(mp.mpf(q_full) * GAMMA_MP + mp.mpf(P0))

            # Exact Legendre coeffs: M_ip = B_leg_mat * W_u * B_leg_mat^T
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
            assert err <= an_bnd * mp.mpf("1.000001")

            l_l2 = float(mp.log(mp.mpf(D_d) * l2_norm))
            l_an = float(mp.log(an_bnd))
            l_err = float(mp.log(err))
            l_q0 = math.log(abs(q0))
            l_q = math.log(abs(q_full))
            rec = (l_l2, l_an, l_err, l_q0, l_q, r)
            if best is None or rec[0] < best[0]:
                best = rec
            if best_err is None or rec[2] < best_err[2]:
                best_err = rec

        dt = time.time() - t0
        l_l2, l_an, l_err, l_q0, l_q, r_idx = best
        delta = -l_err / l_q
        del_an = -l_an / l_q
        print(f"{d:>3} [{lo:>2},{hi:<2}] {M:>4} {R:>4} | {l_err:>11.4f} {l_an:>11.4f} {l_l2:>11.4f} {l_l2/d:>9.4f} | {l_q0:>8.3f} {l_q:>8.3f} | {delta:>7.4f} {del_an:>7.4f} | {dt:>5.2f}")
        if best_err[5] != r_idx:
            _, l_an2, l_err2, l_q02, l_q2, _ = best_err
            print(f"    -> min actual err: log|q*g+p|={l_err2:.4f}, log(an_bnd)={l_an2:.4f}, log|q0|={l_q02:.3f}, delta={-l_err2/l_q2:.4f}")


if __name__ == "__main__":
    run_partA_full_symmetric()
    run_partB_central_bernstein_l2()
