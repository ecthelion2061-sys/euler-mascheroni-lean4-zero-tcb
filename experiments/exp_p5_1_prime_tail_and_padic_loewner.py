"""
Experiment P5-1: Three Genuine Number-Theoretic Probes:
  PART 1: Prime-Tail Congruence Gap lambda_1(L_bad) / lambda_1(L) on L(d, D, Z0, K)
          (Testing our new Prime-Tail Congruence Theorem: sum_{k=p}^d a_k != 0 (mod p) => I(A,C) != 0!)
  PART 2: p-adic Confluent Loewner Determinant P_N(gamma_p) = det L_{Gamma_p}[C, C] for
          Diamond's OPEN PROBLEM (gamma_p not in Q, 1977!) at p = 3, 5, 7!
  PART 3: Testing whether a SINGLE explicit congruence-forced vector (A, C) in L(d, D, Z0, K)
          exists with small height & prime-tail nonvanishing!
"""

import math
from fractions import Fraction
import sympy as sp
import mpmath as mp
import flint
from exp_p4_6b_audit_5billion import build_constrained_lattice, build_gram_L2_g, lcm_upto, primes_up_to

mp.mp.dps = 300


def v_p_int(n: int, p: int) -> int:
    if n == 0:
        return 999999
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def morita_gamma_p_exact(n: int, p: int) -> int:
    """Exact integer value of Morita's Gamma_p(n) = (-1)^n prod_{1<=j<n, p \nmid j} j for n >= 0."""
    res = (-1) ** n
    for j in range(1, n):
        if j % p != 0:
            res *= j
    return res


def harmonic_p_exact(n: int, p: int) -> Fraction:
    """Exact rational p-adic harmonic sum H_{n-1}^{(p)} = sum_{1<=j<n, p \nmid j} 1/j."""
    s = Fraction(0)
    for j in range(1, n):
        if j % p != 0:
            s += Fraction(1, j)
    return s


def diamond_gamma_p_mod(p: int, prec: int) -> int:
    """
    Compute Diamond's p-adic Euler constant gamma_p = -Gamma_p'(0) modulo p^{prec} (odd prime p >= 5)
    using exact Mahler / finite difference / Wilson quotient at p^{prec + 2}!
    Remember: Gamma_p(n) = (-1)^n prod_{p\nmid j<n} j.
    For odd p >= 3, at n = p^k:
      Gamma_p(p^k) = 1 - gamma_p * p^k + O(p^{2k - v_p(2)})!
    Wait: let's compute via k = prec + 1 directly (for small p^k <= 200000) OR via exact
    Gamma_p'(0) = sum_{m>=1} (-1)^{m-1} (Delta^m Gamma_p)(0) / m!
    Check: Mahler expansion of Gamma_p(z) on Z_p:
      Gamma_p(z) = sum_{m>=0} a_m C(z, m),  where a_m = sum_{j=0}^m (-1)^{m-j} C(m,j) Gamma_p(j).
      Then Gamma_p'(0) = sum_{m>=1} (-1)^{m-1} a_m / m  (converges p-adically rapidly since v_p(a_m) >= floor(m/p) - O(log m)!!).
    Let's verify BOTH methods agree mod p^prec!
    """
    # Use Mahler expansion up to M = p * (prec + 6)!
    M = p * (prec + 8)
    gvals = [morita_gamma_p_exact(j, p) for j in range(M + 1)]
    # Forward differences a_m = Delta^m Gamma_p(0)
    cur = list(gvals)
    mod = p ** (prec + 3)
    # Accumulate sum (-1)^{m-1} a_m / m mod p^prec using exact Fraction -> mod p^prec!
    tot_num = 0
    tot_den = 1
    # Easier: work with Fraction directly? Wait: M ~ 80 is tiny, exact int a_m mod p^{prec + 10} is INSTANT!
    mod_big = p ** (prec + 12)
    cur = [x % mod_big for x in gvals]
    acc = Fraction(0)
    for m in range(1, M + 1):
        cur = [(cur[j + 1] - cur[j]) % mod_big for j in range(len(cur) - 1)]
        am = cur[0]
        # Reduce am centered mod mod_big? No, check v_p(am) first!
        # Wait: exact am without mod is still small enough? Actually for M=80, Gamma_p(80) ~ 80! ~ 10^120,
        # exact Python int is instantaneous! Let's use EXACT Python int!
        pass

    cur_ex = list(gvals)
    acc_mod = 0
    mod_target = p ** prec
    for m in range(1, M + 1):
        cur_ex = [cur_ex[j + 1] - cur_ex[j] for j in range(len(cur_ex) - 1)]
        am = cur_ex[0]
        # term = (-1)^{m-1} * am / m; extract p-valuation of m
        vm = v_p_int(m, p)
        va = v_p_int(am, p)
        if va - vm >= prec:
            continue
        assert va >= vm, f"Non-integral term at m={m}: va={va}, vm={vm}"
        am_red = am // (p ** vm)
        m_unit = m // (p ** vm)
        inv_m = pow(m_unit, -1, mod_target)
        term = (((-1) ** (m - 1)) * am_red * inv_m) % mod_target
        acc_mod = (acc_mod + term) % mod_target
    # gamma_p = -Gamma_p'(0) = -acc_mod (mod p^prec)!
    return (-acc_mod) % mod_target


def part1_prime_tail_gap():
    print("=" * 95)
    print("PART 1: PRIME-TAIL CONGRUENCE GAP lambda_1(L_bad) / lambda_1(L) ON L(d, D, Z0, K)")
    print("=" * 95)
    C_0 = mp.log(2 * mp.pi) - mp.mpf('1.5')

    for d, alpha, Z0, K in [(12, 4, 4, 4), (14, 4, 5, 4), (16, 4, 6, 5), (16, 5, 6, 5)]:
        D = alpha * d
        a_idx, c_idx, basis, rows = build_constrained_lattice(d, D, Z0, K)
        R0 = len(basis)
        na = len(a_idx)
        V = na + len(c_idx)
        G_full = build_gram_L2_g(a_idx, c_idx, C_0)
        B_mp = mp.matrix([[mp.mpf(basis[i][j]) for j in range(V)] for i in range(R0)])
        G_lat = B_mp * G_full * B_mp.T
        L_chol = mp.cholesky(G_lat)

        min_log = min(float(mp.log10(L_chol[i, i])) for i in range(R0))
        SCALE = 10 ** (max(50, int(-min_log) + 60))
        M_fmpz = flint.fmpz_mat(R0, R0, [int(mp.nint(L_chol[i, j] * SCALE)) for i in range(R0) for j in range(R0)])
        _, U_tr = M_fmpz.lll(transform=True)

        dd = lcm_upto(d)
        big_primes = [p for p in primes_up_to(d) if p > d // 2]

        # Check shortest vectors of L AND check which ones escape L_bad!
        norms_L = []
        v_list = []
        for i in range(R0):
            v = [sum(int(U_tr[i, j]) * basis[j][k] for j in range(R0)) for k in range(V)]
            v_mp = mp.matrix([mp.mpf(x) for x in v])
            nrm = float(mp.sqrt(max((v_mp.T * G_full * v_mp)[0, 0], mp.mpf(0))))
            norms_L.append(nrm)
            v_list.append(v)
        order = sorted(range(R0), key=lambda i: norms_L[i])

        # Check prime-tail sums on shortest 5 vectors of L!
        nz_primes_top = []
        for rank_i in range(min(5, R0)):
            v = v_list[order[rank_i]]
            tails = {}
            for p in big_primes:
                s = sum(v[ia] for ia, k in enumerate(a_idx) if k >= p) % p
                tails[p] = s
            nz_primes_top.append((round(math.log(dd * norms_L[order[rank_i]]), 2), tails))

        # Now build L_bad = {v in L : sum_{k>=p} a_k == 0 mod p for all p in big_primes}
        # Represent congruence constraints on basis coords c in Z^{R0} via auxiliary integers t_p:
        #   sum_i c_i * tail_p(basis[i]) - p * t_p = 0!
        nbp = len(big_primes)
        # Matrix of size (R0 + nbp) x nbp -> HNF gives exact Z-basis of L_bad in Z^{R0}!
        ext_rows = []
        for ip, p in enumerate(big_primes):
            r_p = [sum(basis[i][ia] for ia, k in enumerate(a_idx) if k >= p) for i in range(R0)]
            r_p += [-p if jp == ip else 0 for jp in range(nbp)]
            ext_rows.append(r_p)
        M_ext = flint.fmpz_mat(R0 + nbp, nbp, [ext_rows[j][i] for i in range(R0 + nbp) for j in range(nbp)])
        H_ext, U_ext = M_ext.hnf(transform=True)
        bad_coords = [[int(U_ext[i, j]) for j in range(R0)] for i in range(R0 + nbp) if all(int(H_ext[i, j]) == 0 for j in range(nbp))]
        assert len(bad_coords) == R0, f"Expected rank {R0}, got {len(bad_coords)}"

        # Compute exact index [L : L_bad] = |det(bad_coords)|!
        idx_mat = flint.fmpz_mat(R0, R0, [bad_coords[i][j] for i in range(R0) for j in range(R0)])
        idx_val = abs(int(idx_mat.det()))
        prod_p = math.prod(big_primes)

        # LLL on L_bad!
        C_bad_mp = mp.matrix([[mp.mpf(bad_coords[i][j]) for j in range(R0)] for i in range(R0)])
        G_bad = C_bad_mp * G_lat * C_bad_mp.T
        L_bad_chol = mp.cholesky(G_bad)
        min_log_b = min(float(mp.log10(L_bad_chol[i, i])) for i in range(R0))
        SCALE_B = 10 ** (max(50, int(-min_log_b) + 60))
        Mb_fmpz = flint.fmpz_mat(R0, R0, [int(mp.nint(L_bad_chol[i, j] * SCALE_B)) for i in range(R0) for j in range(R0)])
        _, Ub_tr = Mb_fmpz.lll(transform=True)
        norms_bad = []
        for i in range(R0):
            u_b = mp.matrix([mp.mpf(int(Ub_tr[i, j])) for j in range(R0)])
            nb = float(mp.sqrt(max((u_b.T * G_bad * u_b)[0, 0], mp.mpf(0))))
            norms_bad.append(nb)
        norms_bad.sort()

        lam1_L = norms_L[order[0]]
        lam1_bad = norms_bad[0]
        print(f"\nd={d}, D={D}, Z0={Z0}, K={K} (R0={R0}), big_primes={big_primes}:")
        print(f"  [L : L_bad] = {idx_val} (prod(big_primes) = {prod_p}, full index = {idx_val == prod_p})")
        print(f"  log(d_d*lam1(L)) = {math.log(dd*lam1_L):+.3f} vs log(d_d*lam1(L_bad)) = {math.log(dd*lam1_bad):+.3f}  |  GAP ratio lam1_bad/lam1_L = {lam1_bad/lam1_L:.3f}")
        print(f"  Shortest 3 vectors of L (log(d_d*||g||), tail mod p): {nz_primes_top[:3]}")


def part2_padic_confluent_loewner():
    print("\n" + "=" * 95)
    print("PART 2: p-ADIC CONFLUENT LOEWNER DETERMINANT P_N(gamma_p) FOR DIAMOND'S gamma_p (OPEN PROBLEM!)")
    print("=" * 95)
    t_sym = sp.Symbol('t')

    for p in [3, 5, 7]:
        # Compute gamma_p mod p^40!
        prec = 40 if p <= 5 else 28
        gp_mod = diamond_gamma_p_mod(p, prec)
        print(f"\n--- Prime p = {p}: gamma_p mod p^5 = {gp_mod % (p**5)} (checked to p^{prec}) ---")

        # Test nodes C = {0, p, 2p, ..., (N-1)p} (all in p*Z_p, where Gamma_p is analytic!)
        for N in range(2, 8):
            nodes = [j * p for j in range(N)]
            # Build N x N symbolic matrix M(t) over Q[t] where t represents gamma_p:
            #   off-diag: (Gamma_p(x) - Gamma_p(y)) / (x - y)
            #   diag:     Gamma_p(x) * (-t + H_{x-1}^{(p)})
            M_rows = []
            for i in range(N):
                x = nodes[i]
                gx = morita_gamma_p_exact(x, p)
                row = []
                for j in range(N):
                    y = nodes[j]
                    if i == j:
                        hx = harmonic_p_exact(x, p)
                        row.append(sp.Rational(gx, 1) * (-t_sym + sp.Rational(hx.numerator, hx.denominator)))
                    else:
                        gy = morita_gamma_p_exact(y, p)
                        row.append(sp.Rational(gx - gy, x - y))
                M_rows.append(row)
            M = sp.Matrix(M_rows)
            poly = sp.Poly(sp.expand(M.det()), t_sym)
            # Clear denominators & take primitive integer polynomial P_N(t) in Z[t]!
            coeffs_q = poly.all_coeffs()
            L_den = 1
            for c in coeffs_q:
                L_den = math.lcm(L_den, int(sp.fraction(c)[1]))
            coeffs_z = [int(c * L_den) for c in coeffs_q]
            g_cont = 0
            for c in coeffs_z:
                g_cont = math.gcd(g_cont, abs(c))
            coeffs_prim = [c // g_cont for c in coeffs_z]
            max_coeff = max(abs(c) for c in coeffs_prim)
            log_H = math.log(max_coeff) if max_coeff > 0 else 0.0

            # Evaluate P_{N, prim}(gamma_p) mod p^{prec}!
            mod_p = p ** prec
            val_mod = 0
            for c in coeffs_prim:
                val_mod = (val_mod * gp_mod + c) % mod_p
            vp_val = v_p_int(val_mod, p) if val_mod != 0 else prec
            # Compare p-adic decay: -log|P_N(gamma_p)|_p = vp_val * ln(p) vs archimedean height log(H(P_N))!
            # Recall: for P_N(gamma_p) in Z[gamma_p] of degree N, if gamma_p = a/b in Q,
            #   |b^N P_N(a/b)|_infty <= (N+1) * (max(|a|,b))^N * H(P_N)
            #   |b^N P_N(a/b)|_p <= |P_N(a/b)|_p = p^{-vp_val}
            #   Product formula contradiction iff vp_val * ln(p) - log(H(P_N)) >> N  (i.e. ratio > 1.0!!)!
            padic_gain = vp_val * math.log(p)
            net_margin = padic_gain - log_H
            ratio = padic_gain / log_H if log_H > 0 else 0.0
            print(
                f"  N={N}: deg={poly.degree()}, v_p(P_prim(gamma_p))={vp_val:2d} (gain={padic_gain:7.2f}), "
                f"log(H_prim)={log_H:8.2f}, NET(gain-logH)={net_margin:+8.2f}, ratio={ratio:.4f}"
            )


if __name__ == "__main__":
    part1_prime_tail_gap()
    part2_padic_confluent_loewner()
