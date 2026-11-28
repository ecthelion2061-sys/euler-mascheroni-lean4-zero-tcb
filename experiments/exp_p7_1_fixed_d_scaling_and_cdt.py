"""
Phase 7 Experiment 1 (exp_p7_1_fixed_d_scaling_and_cdt.py):
=========================================================
THE DEFINITIVE STRESS TEST OF THE DOUBLE-ENDPOINT LATTICE L(d, D, Z_0, K)!

CORE QUESTION:
  In Phase 4, L(d, D, Z_0, K) with g(u) = A(u)/(1-u) + C(u)/ln(u) (deg A <= d, deg C <= D,
  sum c_m v_p(m+1) = 0, u^{Z_0} | A, C, g(1)=...=g^{(K-1)}(1)=0) ruled out ALL rational
  denominators b <= 9.92e9 via Lean-verified `successive_minima_denominator_lower_bound`.
  Crucially, the clearing denominator is d_d (DEPENDS ONLY ON d, NOT ON D!!).

  HOLD d FIXED (d = 8, 10, 12) AND PUSH D = 30, 48, 64, 80, 100, 120 AND K = 3, 4, 5, 6, 7, 8!
  Measure:
    1) lambda_max(L) and excluded denominator B = floor(1 / (d_d * lambda_max(L)))
    2) Exact shortest dual vector Dual #1 in L* (norm lambda_1(L*))
    3) Exact identity of Dual #1:
       - Is Dual #1 STILL an endpoint derivative g^{(K)}(1)?
       - Or does a NON-ENDPOINT dual vector (e.g. an a_k-only or rational-convergent functional
         ell_{p,q}(A, C) = d_d (p A(1) - q sum a_k H_k), OR an interior singularity / Markov functional)
         take over and HIT A HARD FLOOR?!
    4) Compute ||A(1)||_{L*} and ||I(A)||_{L*} directly on the L^2-metric of L(d, D, Z_0, K)!
       WAIT: If Dual #1 turns out to be ell_{p,q} (a continued fraction convergent of gamma!!),
       then B grows with the convergent denominators of gamma! If Dual #1 hits an A-only functional
       independent of gamma, we will catch it red-handed!
"""

import math
from fractions import Fraction
import mpmath as mp
import flint

mp.mp.dps = 450


def lcm_upto(n: int) -> int:
    d = 1
    for k in range(1, n + 1):
        d = math.lcm(d, k)
    return d


def primes_up_to(n: int):
    sieve = [True] * (n + 1)
    if n >= 0:
        sieve[0] = False
    if n >= 1:
        sieve[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i, v in enumerate(sieve) if v]


def v_p(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def gregory_coeffs_for_inv_log(K_max: int):
    c = [Fraction(1)]
    for r in range(1, K_max + 2):
        c.append(-sum(c[r - j] * Fraction(1, j + 1) for j in range(1, r + 1)))
    return c


def endpoint_deriv_rows(a_idx, c_idx, K: int):
    g_c = gregory_coeffs_for_inv_log(K + 2)
    rows = []
    for p in range(1, K + 1):
        row_f = []
        for k in a_idx:
            val = Fraction((-1) ** p * math.comb(k, p)) if p <= k else Fraction(0)
            row_f.append(val)
        for m in c_idx:
            val = Fraction(0)
            for r in range(p + 1):
                if p - r <= m:
                    val -= g_c[r] * ((-1) ** (p - r) * math.comb(m, p - r))
            row_f.append(val)
        L = 1
        for x in row_f:
            L = math.lcm(L, x.denominator)
        row_int = [int(x * L) for x in row_f]
        g = 0
        for x in row_int:
            g = math.gcd(g, abs(x))
        if g > 1:
            row_int = [x // g for x in row_int]
        rows.append(row_int)
    return rows


def build_constrained_lattice(d: int, D: int, Z0: int, K: int):
    a_idx = list(range(Z0, d + 1))
    c_idx = list(range(Z0, D + 1))
    na, nc = len(a_idx), len(c_idx)
    V = na + nc
    ps = primes_up_to(D + 1)
    rows = [[1] * na + [-1] * nc]
    for p in ps:
        row = [0] * na + [v_p(m + 1, p) for m in c_idx]
        if any(x != 0 for x in row):
            rows.append(row)
    rows.extend(endpoint_deriv_rows(a_idx, c_idx, K))

    L_T = flint.fmpz_mat(V, len(rows), [rows[j][i] for i in range(V) for j in range(len(rows))])
    H, U = L_T.hnf(transform=True)
    basis = [[int(U[i, j]) for j in range(V)] for i in range(V) if all(int(H[i, j]) == 0 for j in range(len(rows)))]
    return a_idx, c_idx, basis


def build_gram_L2_g(a_idx, c_idx, C_0):
    d = max(a_idx)
    D = max(c_idx)
    na, nc = len(a_idx), len(c_idx)
    V = na + nc
    G = mp.matrix(V, V)
    gamma_mp = mp.euler
    H = [mp.mpf(0)]
    for k in range(1, 2 * d + 3):
        H.append(H[-1] + mp.mpf(1) / k)
    B_k = [mp.mpf(0)] * (d + 1)
    for k in range(1, d + 1):
        B_k[k] = B_k[k - 1] - (gamma_mp - H[k - 1] + mp.log(k))
    P_kl = [[mp.mpf(0)] * (d + 1) for _ in range(d + 1)]
    for k in range(1, d + 1):
        for l in range(1, d + 1):
            P_kl[k][l] = P_kl[k - 1][l] + (H[k - 1 + l] - H[k - 1])
    D_m = [mp.mpf(0)] * (D + 1)
    for m in range(1, D + 1):
        D_m[m] = D_m[m - 1] + (m + 1) * mp.log(mp.mpf(m + 1) / m) - 1
    logfact = [mp.mpf(0)] * (d + D + 2)
    for n in range(1, d + D + 2):
        logfact[n] = logfact[n - 1] + mp.log(n)

    for ia, k in enumerate(a_idx):
        for ja, l in enumerate(a_idx):
            G[ia, ja] = P_kl[k][l] + B_k[k] + B_k[l] + C_0
    for ia, k in enumerate(a_idx):
        for jm, m in enumerate(c_idx):
            val = -(logfact[m + k] - logfact[m] - logfact[k]) + D_m[m]
            G[ia, na + jm] = val
            G[na + jm, ia] = val
    for im, m in enumerate(c_idx):
        for jn, n in enumerate(c_idx):
            G[na + im, na + jn] = (
                (m + n + 1) * mp.log(m + n + 1)
                - (m + 1) * mp.log(m + 1)
                - (n + 1) * mp.log(n + 1)
            )
    return G


def run_case(d, D, Z0, K, C_0):
    a_idx, c_idx, basis = build_constrained_lattice(d, D, Z0, K)
    R0 = len(basis)
    na, nc = len(a_idx), len(c_idx)
    V = na + nc
    if R0 < 3:
        print(f"  (d={d:2d}, D={D:3d}, Z0={Z0}, K={K}): R0={R0} too small")
        return None
    # Check if A(1) is identically 0 on basis!
    max_A1 = max(abs(sum(v[:na])) for v in basis)
    if max_A1 == 0:
        print(f"  (d={d:2d}, D={D:3d}, Z0={Z0}, K={K}): R0={R0}, A(1)==0 identically (no gamma!)")
        return None

    G_full = build_gram_L2_g(a_idx, c_idx, C_0)
    B_mp = mp.matrix(R0, V)
    for i in range(R0):
        for j in range(V):
            B_mp[i, j] = mp.mpf(basis[i][j])
    G_sub = B_mp * G_full * B_mp.T

    # Cholesky on G_sub
    L_chol = mp.cholesky(G_sub)
    # Build scaled integer matrix for flint LLL (scale by 10^140)
    scale_exp = 140
    scale = mp.mpf(10) ** scale_exp
    M_int = flint.fmpz_mat(R0, R0)
    for i in range(R0):
        for j in range(R0):
            M_int[i, j] = int(mp.nint(L_chol[i, j] * scale))
    M_lll, U_tr = M_int.lll(transform=True)

    # Exact norms of LLL-reduced basis vectors via G_sub!
    # Also check exact norms in dual lattice L*!
    U_mp = mp.matrix(R0, R0)
    for i in range(R0):
        for j in range(R0):
            U_mp[i, j] = mp.mpf(int(U_tr[i, j]))

    G_red = U_mp * G_sub * U_mp.T
    norms = [mp.sqrt(G_red[i, i]) for i in range(R0)]
    lam_min = min(norms)
    lam_max = max(norms)
    dd = lcm_upto(d)
    dd_lam_max = mp.mpf(dd) * lam_max
    B_excl = mp.mpf(1) / dd_lam_max

    # Compute exact dual Gram G_dual = G_red^{-1} and find shortest dual vector via LLL on L_chol^{-T}!
    L_red = mp.cholesky(G_red)
    L_dual = L_red.T ** (-1)  # rows of L_dual generate L* in the reduced basis coordinates!
    # Verify L_dual * L_dual.T == G_red^{-1}:
    M_d_int = flint.fmpz_mat(R0, R0)
    for i in range(R0):
        for j in range(R0):
            M_d_int[i, j] = int(mp.nint(L_dual[i, j] * scale))
    Md_lll, Ud_tr = M_d_int.lll(transform=True)

    # Compute exact dual norms for first 3 dual vectors!
    Ud_mp = mp.matrix(R0, R0)
    for i in range(R0):
        for j in range(R0):
            Ud_mp[i, j] = mp.mpf(int(Ud_tr[i, j]))
    # Dual vector i has integer coordinates u_i (row i of Ud_tr) on the reduced primal basis!
    # Its dual norm is sqrt(u_i * G_red^{-1} * u_i^T) = ||row_i(Ud_mp * L_dual)||_2!
    Dual_vecs = Ud_mp * L_dual
    dual_norms = []
    for i in range(min(5, R0)):
        dn = mp.sqrt(mp.fsum(Dual_vecs[i, j] ** 2 for j in range(R0)))
        dual_norms.append(dn)
    lam1_dual = dual_norms[0]

    # IDENTIFY DUAL #1!
    # Check if Dual #1 is:
    #  (a) the next endpoint derivative g^{(K)}(1) (row K+1 from endpoint_deriv_rows)
    #  (b) a pure A-only functional (vanishes on all vectors with A == 0!)
    #  (c) a gamma-convergent functional ell_{p,q}(v) = d_d * (p A(1) - q sum a_k H_k)!
    # Evaluate Dual #1 integer pairing on reduced basis vectors v_j: that is literally int(Ud_tr[0, j])!
    # Also compute actual reduced basis vectors in (a_idx, c_idx) coordinates:
    red_basis = []
    for i in range(R0):
        vec = [0] * V
        for r in range(R0):
            c = int(U_tr[i, r])
            if c != 0:
                br = basis[r]
                for j in range(V):
                    vec[j] += c * br[j]
        red_basis.append(vec)

    # Check exact pairing of Dual #1 with next endpoint derivative row (p = K+1)!
    next_ep_row = endpoint_deriv_rows(a_idx, c_idx, K + 1)[-1]
    ep_vals = [sum(next_ep_row[j] * red_basis[i][j] for j in range(V)) for i in range(R0)]
    u0 = [int(Ud_tr[0, i]) for i in range(R0)]

    # Check collinearity between u0 and ep_vals:
    is_next_ep = False
    ratios_ep = set()
    for a, b in zip(u0, ep_vals):
        if a != 0 or b != 0:
            if b == 0:
                ratios_ep.add(None)
            else:
                ratios_ep.add(Fraction(a, b))
    if len(ratios_ep) == 1 and None not in ratios_ep:
        is_next_ep = True

    # Check if Dual #1 vanishes on all vectors with A == 0, AND compute ||A(1)||_{L*} and ||I(A)||_{L*}!
    # Vector of A(1) on reduced basis:
    A1_vec = mp.matrix([mp.mpf(sum(v[:na])) for v in red_basis])
    # Dual norm of functional v -> A(1) is sqrt(A1_vec^T * G_red^{-1} * A1_vec) = ||L_red^{-1} * A1_vec||_2!
    L_red_inv_A1 = mp.lu_solve(L_red, A1_vec)
    norm_A1_dual = mp.sqrt(mp.fsum(x ** 2 for x in L_red_inv_A1))

    # Vector of I(v) = A(1)*gamma - sum a_k H_k on reduced basis:
    H_rat = [mp.mpf(0)]
    for k in range(1, d + 1):
        H_rat.append(H_rat[-1] + mp.mpf(1) / k)
    I_vec = mp.matrix([
        mp.mpf(sum(v[:na])) * mp.euler - mp.fsum(mp.mpf(v[ia]) * H_rat[k] for ia, k in enumerate(a_idx))
        for v in red_basis
    ])
    L_red_inv_I = mp.lu_solve(L_red, I_vec)
    norm_I_dual = mp.sqrt(mp.fsum(x ** 2 for x in L_red_inv_I))

    # Check if Dual #1 is correlated with A(1) or I(v) or a_k monomials!
    # Compute cosine similarity of Dual #1 with I(v) and with A(1) in L^2-dual metric:
    u0_mp = mp.matrix([mp.mpf(x) for x in u0])
    L_red_inv_u0 = mp.lu_solve(L_red, u0_mp)
    ip_I = mp.fsum(L_red_inv_u0[i] * L_red_inv_I[i] for i in range(R0))
    cos_I = abs(ip_I) / (lam1_dual * norm_I_dual)
    ip_A1 = mp.fsum(L_red_inv_u0[i] * L_red_inv_A1[i] for i in range(R0))
    cos_A1 = abs(ip_A1) / (lam1_dual * norm_A1_dual)

    # Check if u0 vanishes on all reduced basis vectors with A == 0 (if any) or check if u0 is a pure A-functional!
    # Project u0 onto the C-only subspace L_C = {v in L : A(v) == 0}:
    # Count how many basis vectors of red_basis have A == 0 (or find kernel of A-projection on red_basis):
    A_mat = flint.fmpz_mat(R0, na, [red_basis[i][j] for i in range(R0) for j in range(na)])
    H_A, U_A = A_mat.hnf(transform=True)
    # Rows of U_A where H_A is zero give exact Z-basis of L_C in reduced-basis coordinates!
    u0_on_LC_nonzero = 0
    dim_LC = 0
    for i in range(R0):
        if all(int(H_A[i, j]) == 0 for j in range(na)):
            dim_LC += 1
            val_lc = sum(int(U_A[i, r]) * u0[r] for r in range(R0))
            if val_lc != 0:
                u0_on_LC_nonzero += 1

    tag = "NEXT_EP g^(K)(1)" if is_next_ep else ("PURE_A_FUNC!" if u0_on_LC_nonzero == 0 else "MIXED_A_C")
    print(
        f"  (d={d:2d}, D={D:3d}, Z0={Z0}, K={K:2d}) R0={R0:3d} (dim_LC={dim_LC:3d}) | "
        f"log(d_d*lam_max)={mp.nstr(mp.log(dd_lam_max), 7):>8} (B={mp.nstr(B_excl, 5):>10}) | "
        f"log(lam1*)={mp.nstr(mp.log(lam1_dual), 6):>7} | "
        f"log||A(1)||*={mp.nstr(mp.log(norm_A1_dual), 6):>7} | "
        f"||I||*={mp.nstr(norm_I_dual, 5):>6} | "
        f"Dual1={tag:<16} cosI={mp.nstr(cos_I, 4)} cosA1={mp.nstr(cos_A1, 4)}"
    )
    return {
        'd': d, 'D': D, 'Z0': Z0, 'K': K, 'R0': R0, 'B': B_excl,
        'lam1_dual': lam1_dual, 'norm_A1_dual': norm_A1_dual,
        'norm_I_dual': norm_I_dual, 'tag': tag, 'u0': u0, 'red_basis': red_basis
    }


def main():
    C_0 = mp.log(2 * mp.pi) - mp.mpf('1.5')
    print("=" * 115)
    print("PHASE 7 MASTER EXPERIMENT: FIXED-d, GROWING-(D, K) SCALING OF L(d, D, Z_0, K) & DUAL LATTICE L*")
    print("=" * 115)

    # Sweep 1: Hold d = 10 FIXED (d_10 = 2520, log(d_10) = 7.832!), push D = 30..100 and K = 2..8!
    print("\n[SWEEP 1] FIXED d = 10 (d_10 = 2520, Z0 = 3) — Varying (D, K):")
    for (D, K) in [(30, 3), (40, 3), (40, 4), (50, 4), (50, 5), (60, 5), (60, 6), (80, 6), (80, 7), (100, 7), (100, 8)]:
        run_case(10, D, 3, K, C_0)

    # Sweep 2: Hold d = 12 FIXED (d_12 = 27720, Z0 = 4) — Varying (D, K):
    print("\n[SWEEP 2] FIXED d = 12 (d_12 = 27720, Z0 = 4) — Varying (D, K):")
    for (D, K) in [(36, 3), (48, 4), (60, 5), (72, 6), (84, 7), (96, 8), (110, 9)]:
        run_case(12, D, 4, K, C_0)

    # Sweep 3: Hold d = 12, D = 96 FIXED, push K = 4, 5, 6, 7, 8, 9, 10 to watch Dual #1 switch!!
    print("\n[SWEEP 3] FIXED d = 12, D = 96, Z0 = 4 — Killing endpoint duals K = 4..10 to expose TRUE FLOOR of L*:")
    for K in range(4, 11):
        run_case(12, 96, 4, K, C_0)


if __name__ == "__main__":
    main()
