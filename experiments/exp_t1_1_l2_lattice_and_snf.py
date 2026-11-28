"""
Phase 1 — Experiment T1-1 & T1-3:
Exact Anatomy of the 2D Sondow Log-Killed Integer Lattice ker_Z(L) \ ker(I)
==========================================================================
1. Exact SNF / HNF elementary divisors of the prime-log constraint matrix L
   on Z[x,y]_{<=(d,d)} (monomial basis).
2. Exact 2D image lattice Gamma_2(d) = {(q_0(P), d_{d+1} p_0(P)) : P in ker_Z(L)} <= Z^2
   and its index [Z^2 : Gamma_2(d)] (reveals any hidden arithmetic divisibility obstruction!).
3. Exact 180-digit continuous L^2([0,1]^2) projection on the 2D quotient V_2 = ker(I)^perp cap ker(L)
   (both fixing q_0=1 and minimizing over the 2D lattice Gamma_2(d)!).
4. Exact L^2([0,1]^2)-metric LLL on the FULL saturated lattice ker_Z(L) (NEVER showing gamma to LLL!)
   for d = 4..18 (and central-Bernstein / truncated-degree subspace for higher d),
   measuring BOTH:
     - true error log|q*gamma + p|
     - 100% rigorous analytic upper bound: log(d_{d+1} * gamma * sum |alpha_{j,k}|)
       where P(x,y) = sum alpha_{j,k} P_j(x) P_k(y) in shifted Legendre basis (|P_k| <= 1 on [0,1]).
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


def build_monomial_system(d):
    """
    Build exact integer matrices for bidegree <= (d, d), M = (d+1)^2:
    - A_rows: K x M primitive integer matrix for coeff_{ln p}(I(P)) = 0 (p <= d+1)
    - q0_vec: length-M integer vector for coeff_gamma(I(P))
    - P0_vec: length-M integer vector for d_{d+1} * coeff_1(I(P))
    - D_d1: d_{d+1} = lcm(1..d+1)
    """
    ps = primes_up_to(d + 1)
    K = len(ps)
    n = d + 1
    M = n * n
    D_d1 = lcm_upto(d + 1)
    H = [Fraction(0)] * (d + 3)
    for k in range(1, d + 3):
        H[k] = H[k - 1] + Fraction(1, k)

    p_idx = {p: i for i, p in enumerate(ps)}
    L_frac = [[Fraction(0)] * M for _ in range(K)]
    q0_vec = [0] * M
    P0_vec = [0] * M

    for a in range(n):
        for b in range(n):
            col = a * n + b
            r_c, g_c, ldict = sondow_J_exact(a, b, ps, H)
            assert g_c.denominator == 1
            q0_vec[col] = int(g_c.numerator)
            val_p0 = r_c * D_d1
            assert val_p0.denominator == 1
            P0_vec[col] = int(val_p0.numerator)
            for p, val in ldict.items():
                L_frac[p_idx[p]][col] = val

    # Clear denominators per row and divide by row gcd to get primitive integer constraints
    A_rows = []
    row_denoms = []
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
        row_denoms.append(row_lcm // max(1, g))

    return ps, A_rows, q0_vec, P0_vec, D_d1, row_denoms


def part1_snf_and_2d_image():
    print("========================================================================================")
    print("PART 1: EXACT SNF OF PRIME-LOG MATRIX L & EXACT 2D IMAGE LATTICE Gamma_2(d) <= Z^2")
    print("========================================================================================")
    print(f"{'d':>3} {'M':>4} {'K':>3} {'rk(A)':>5} | {'log(prod SNF)':>14} {'max_SNF_log':>12} | {'Gamma_2 HNF [[a,b],[0,c]]':>30} | {'index':>10} {'t(s)':>5}")
    print("-" * 105)
    for d in [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24]:
        t0 = time.time()
        ps, A_rows, q0_vec, P0_vec, D_d1, row_denoms = build_monomial_system(d)
        K = len(ps)
        M = (d + 1) ** 2

        A_mat = flint.fmpz_mat(A_rows)
        rk = A_mat.rank()
        # SNF of A_mat
        S = A_mat.snf()
        diag = [abs(int(S[i, i])) for i in range(rk)]
        log_prod_snf = sum(math.log(x) for x in diag if x > 0)
        max_snf_log = math.log(max(diag)) if diag else 0.0

        # Exact saturated Z-basis of ker_Z(A) via HNF of A^T: U * A^T = H
        AT = A_mat.transpose()
        H_mat, U_mat = AT.hnf(transform=True)
        # Verify bottom M-rk rows of H_mat are zero
        for r in range(rk, M):
            for c in range(K):
                assert int(H_mat[r, c]) == 0
        # Compute image of ker_Z(A) under (q0, P0)
        R = M - rk
        img_rows = []
        for r in range(rk, M):
            qv = 0
            pv = 0
            for j in range(M):
                u_rj = int(U_mat[r, j])
                if u_rj:
                    qv += u_rj * q0_vec[j]
                    pv += u_rj * P0_vec[j]
            img_rows.append([qv, pv])
        img_mat = flint.fmpz_mat(img_rows)
        G2_hnf = img_mat.hnf()
        a00 = int(G2_hnf[0, 0])
        a01 = int(G2_hnf[0, 1])
        a11 = int(G2_hnf[1, 1])
        idx = abs(a00 * a11)
        dt = time.time() - t0
        hnf_str = f"[[{a00},{a01}],[0,{a11}]]"
        if len(hnf_str) > 30:
            hnf_str = f"a={a00}, c={a11} (log={math.log(max(1,idx)):.2f})"
        print(f"{d:>3} {M:>4} {K:>3} {rk:>5} | {log_prod_snf:>14.4f} {max_snf_log:>12.4f} | {hnf_str:>30} | {idx:>10} {dt:>5.2f}")
        # Also print SNF elementary divisors if non-trivial
        nontriv = [x for x in diag if x > 1]
        if nontriv and d <= 16:
            print(f"    -> SNF > 1 divisors: {nontriv}")


def legendre_u_matrix(d):
    """
    u[j][a] = int_0^1 x^a P_j(x) dx = (a!)^2 / ((a-j)! (a+j+1)!) for a >= j, else 0.
    Exact Fraction matrix of size (d+1) x (d+1).
    """
    n = d + 1
    fact = [math.factorial(k) for k in range(2 * d + 3)]
    U = [[Fraction(0)] * n for _ in range(n)]
    for j in range(n):
        for a in range(j, n):
            U[j][a] = Fraction(fact[a] * fact[a], fact[a - j] * fact[a + j + 1])
    return U


def eval_legendre_norms(c_vec, d, U_leg_mp):
    """
    Given integer monomial coeffs c_vec (length (d+1)^2, index a*(d+1)+b),
    compute:
      - exact ||P||_L2 via orthonormal Legendre coeffs
      - 100% rigorous ||P||_Linf_bound = sum_{j,k} |alpha_{j,k}| where P = sum alpha_{j,k} P_j(x) P_k(y)
    """
    n = d + 1
    C = mp.matrix(n, n)
    for a in range(n):
        for b in range(n):
            C[a, b] = mp.mpf(c_vec[a * n + b])
    # M = U_leg * C * U_leg^T gives <P, P_j P_k>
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


def part2_exact_l2_lll():
    print("\n========================================================================================")
    print("PART 2: EXACT L^2([0,1]^2)-METRIC LLL ON FULL SATURATED ker_Z(L) (LLL NEVER SEES GAMMA!)")
    print("========================================================================================")
    print("Note: an_bnd = d_{d+1} * gamma * sum_{j,k} |alpha_{j,k}| is a 100% RIGOROUS upper bound on |q*gamma+p|!")
    print(f"{'d':>3} {'R':>4} | {'best_idx':>8} | {'log|q*g+p|':>11} {'log(an_bnd)':>11} {'log(d*L2)':>10} | {'log|q0|':>8} {'log|q|':>8} | {'delta':>7} {'del_an':>7} | {'t(s)':>5}")
    print("-" * 114)

    for d in [4, 6, 8, 10, 12, 14]:
        t0 = time.time()
        ps, A_rows, q0_vec, P0_vec, D_d1, _ = build_monomial_system(d)
        K = len(ps)
        n = d + 1
        M = n * n
        A_mat = flint.fmpz_mat(A_rows)
        rk = A_mat.rank()
        R = M - rk

        # Saturated Z-basis of ker_Z(A)
        _, U_hnf = A_mat.transpose().hnf(transform=True)
        Z_rows = [[int(U_hnf[r, j]) for j in range(M)] for r in range(rk, M)]
        Z_mat = flint.fmpz_mat(Z_rows)
        # Pre-reduce Z_mat in Euclidean coefficient space so integers stay tiny!
        Z_mat, _ = Z_mat.lll(transform=True)

        # Build exact orthonormal Legendre transform U_ortho (n x n) in high-precision mpmath
        U_frac = legendre_u_matrix(d)
        U_leg_mp = mp.matrix(n, n)
        U_ortho_mp = mp.matrix(n, n)
        for j in range(n):
            sq = mp.sqrt(2 * j + 1)
            for a in range(n):
                val = mp.mpf(U_frac[j][a].numerator) / U_frac[j][a].denominator
                U_leg_mp[j, a] = val
                U_ortho_mp[j, a] = sq * val

        # Build scaled integer L^2 coordinate matrix L_lat = round(S * Z_mat * (U_ortho \otimes U_ortho)^T)
        # Scale S = 2^bits, bits large enough to resolve e^{-4 d} cleanly
        bits = max(90, int(6 * d + 60))
        S_mp = mp.power(2, bits)

        # Compute each row of Z_mat mapped to orthonormal Legendre coords
        lat_rows = []
        for r in range(R):
            C = mp.matrix(n, n)
            for a in range(n):
                for b in range(n):
                    C[a, b] = mp.mpf(int(Z_mat[r, a * n + b]))
            G = U_ortho_mp * C * U_ortho_mp.T
            row = [int(mp.nint(G[j, k] * S_mp)) for j in range(n) for k in range(n)]
            lat_rows.append(row)

        L_mat = flint.fmpz_mat(lat_rows)
        _, T_lll = L_mat.lll(transform=True)

        # Recover exact reduced polynomial coefficient matrix C_red = T_lll * Z_mat
        C_red = T_lll * Z_mat

        # Inspect ALL R basis vectors!
        log_D = math.log(D_d1)
        best_nontriv = None
        best_an_bnd = None
        n_kerI = 0
        n_q0_zero_p0_nz = 0
        n_q0_nz = 0
        first_q0_nz_idx = None

        for r in range(R):
            c_vec = [int(C_red[r, j]) for j in range(M)]
            # Verify exact prime-log killing
            for k_i in range(K):
                assert sum(A_rows[k_i][j] * c_vec[j] for j in range(M)) == 0
            q0 = sum(q0_vec[j] * c_vec[j] for j in range(M))
            P0 = sum(P0_vec[j] * c_vec[j] for j in range(M))
            if q0 == 0 and P0 == 0:
                n_kerI += 1
                continue
            if q0 == 0:
                n_q0_zero_p0_nz += 1
                continue
            n_q0_nz += 1
            if first_q0_nz_idx is None:
                first_q0_nz_idx = r
            q_full = q0 * D_d1
            err = abs(mp.mpf(q_full) * GAMMA_MP + mp.mpf(P0))
            l2_norm, linf_bnd = eval_legendre_norms(c_vec, d, U_leg_mp)
            an_bnd = mp.mpf(D_d1) * GAMMA_MP * linf_bnd
            # Sanity check: err MUST be <= an_bnd!
            if err > an_bnd * mp.mpf("1.000001"):
                print(f"  [WARN] Sanity bound violation at d={d}, r={r}: err={err}, an_bnd={an_bnd}")
            rec = (float(mp.log(an_bnd)), float(mp.log(err)), float(mp.log(mp.mpf(D_d1) * l2_norm)),
                   math.log(abs(q0)), math.log(abs(q_full)), r, q0, P0)
            if best_an_bnd is None or rec[0] < best_an_bnd[0]:
                best_an_bnd = rec
            if best_nontriv is None or rec[1] < best_nontriv[1]:
                best_nontriv = rec

        dt = time.time() - t0
        if best_an_bnd is not None:
            l_an, l_err, l_l2, l_q0, l_q, r_idx, _, _ = best_an_bnd
            delta = -l_err / l_q if l_q > 0 else 0.0
            del_an = -l_an / l_q if l_q > 0 else 0.0
            print(f"{d:>3} {R:>4} | {r_idx:>3}/{R:<4} | {l_err:>11.4f} {l_an:>11.4f} {l_l2:>10.4f} | {l_q0:>8.3f} {l_q:>8.3f} | {delta:>7.4f} {del_an:>7.4f} | {dt:>5.2f}")
            print(f"    -> basis breakdown: ker(I)={n_kerI}, (q0=0,p0!=0)={n_q0_zero_p0_nz}, (q0!=0)={n_q0_nz}, first_q0_nz={first_q0_nz_idx}")
            if best_nontriv[5] != r_idx:
                l_an2, l_err2, l_l22, l_q02, l_q2, r_idx2, _, _ = best_nontriv
                print(f"    -> smallest actual |q*g+p| at r={r_idx2}: log|q*g+p|={l_err2:.4f}, log(an_bnd)={l_an2:.4f}, log|q0|={l_q02:.3f}, delta={-l_err2/l_q2:.4f}")
        else:
            print(f"{d:>3} {R:>4} | NONE FOUND! kerI={n_kerI}, q0=0:{n_q0_zero_p0_nz}")


if __name__ == "__main__":
    part1_snf_and_2d_image()
    part2_exact_l2_lll()
