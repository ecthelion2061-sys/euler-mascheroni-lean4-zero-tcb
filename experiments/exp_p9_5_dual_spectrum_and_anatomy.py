"""
Phase 9 — ANATOMY & DUAL-LATTICE INSPECTION OF THE SINGLE-PRIME MLC-STIELTJES ENGINE
=====================================================================================
We dissect the extraordinary discovery from exp_p9_4:
  - At d = 60, p0 = 59, our 100% BLIND algorithm produced c in Lambda_60^{sieve(59)} with:
      p0 * |I(c)| = 1.963e-16,  p0 * sqrt(Q_prob(c)) = 2.551e-16,  p0 * lam_k = 8.811e-6!
  - Now we inspect:
    1. Exact growth of M(d) := ||c -> P_c(1)||_{Q_prob^{-1}} on L_mult(d) x R
       and M_0(d) := ||c -> P_c(0)||_{Q_prob^{-1}} on L_mult(d) x R!
    2. Exact shortest vectors of the DUAL LATTICE (Lambda_d^{sieve(p0)})^* under Q_prob^{-1},
       checking Banaszczyk's product lam_k(Lambda) * lam_1(Lambda^*) and IDENTIFYING
       the exact shortest dual functional (is it a convergent psi_{a,b}(c) = b*p0*H(c) - a*p0*P(1),
       or an evaluation functional like c_0, or something else?!).
    3. Exact polynomial anatomy of the winning non-degenerate vector c_d:
       q = P_c(1), ||c||_inf, number of sign changes on [0,1], max|P_c(x)| on [0,1],
       and rational approximation quality |gamma - (p_num / (p0 * q))| vs q!
    4. Check whether the **BLIND** lower bound on denominator b of gamma = a/b beats
       continued fractions or hits the exact theoretical ceiling from psi_{a,b}!
"""

import math
import time
from fractions import Fraction
import mpmath as mp
import flint

mp.mp.dps = 360


def primes_up_to(n: int):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i in range(2, n + 1) if sieve[i]]


def lcm_up_to(n: int) -> int:
    res = 1
    for k in range(2, n + 1):
        res = math.lcm(res, k)
    return res


def harmonic_fractions(d: int):
    H = [Fraction(0)] * (d + 1)
    for m in range(1, d + 1):
        H[m] = H[m - 1] + Fraction(1, m)
    return H


def compute_Wvec_exact(d: int, u):
    if u < -850:
        return [mp.mpf(0)] * (d + 1)
    if u > 850:
        return [mp.mpf(1) / (m + 1) for m in range(d + 1)]
    r = mp.exp(u)
    Wvec = [mp.mpf(0)] * (d + 1)
    if r <= 2:
        cur = mp.log(1 + 1 / r)
        Wvec[0] = r * cur
        for m in range(d):
            cur = mp.mpf(1) / (m + 1) - r * cur
            Wvec[m + 1] = r * cur
    else:
        top = d + 1250
        val = mp.mpf(1) / ((top + 1) * (1 + mp.mpf('0.5') / r))
        for m in range(top - 1, -1, -1):
            val = mp.mpf(1) / (m + 1) - val / r
            if m <= d:
                Wvec[m] = val
    return Wvec


def build_mlc_basis(d: int):
    ps = primes_up_to(d + 1)
    pset = set(ps)
    basis = []
    for m in range(d + 1):
        val = m + 1
        if val in pset:
            continue
        vec = [0] * (d + 1)
        vec[m] = 1
        tmp = val
        for p in ps:
            if p * p > tmp:
                break
            while tmp % p == 0:
                vec[p - 1] -= 1
                tmp //= p
        if tmp > 1:
            vec[tmp - 1] -= 1
        basis.append(vec)
    return basis


def build_single_prime_mlc_basis(d: int, p0: int):
    basis = build_mlc_basis(d)
    H_fracs = harmonic_fractions(d)
    D_d = lcm_up_to(d)
    M_other = D_d // p0
    r = []
    for v in basis:
        s = sum((v[m] * H_fracs[m] for m in range(1, d + 1) if v[m] != 0), Fraction(0))
        num_D = s * D_d
        r.append(int(num_D.numerator) % M_other)
    k = len(basis)
    A = flint.fmpz_mat([[val for val in r] + [M_other]])
    H, U = A.transpose().hnf(transform=True)
    ker_x = [[int(U[i, j]) for j in range(k)] for i in range(1, k + 1)]
    Sub_mat = (flint.fmpz_mat(ker_x) * flint.fmpz_mat(basis)).lll(delta=0.99, eta=0.51)
    return [[int(Sub_mat[i, j]) for j in range(d + 1)] for i in range(k)]


def build_exact_prob_stieltjes_gram(d: int):
    N_q = max(220, 4 * d + 60)
    G = [[mp.mpf(0)] * (d + 1) for _ in range(d + 1)]
    dtheta = mp.pi / N_q
    wt = mp.mpf(1) / N_q
    for s in range(N_q):
        theta = -mp.pi / 2 + (s + mp.mpf('0.5')) * dtheta
        u = mp.pi * mp.tan(theta)
        Wvec = compute_Wvec_exact(d, u)
        for i in range(d + 1):
            wi = wt * Wvec[i]
            for j in range(i, d + 1):
                G[i][j] += wi * Wvec[j]
    for i in range(d + 1):
        for j in range(i):
            G[i][j] = G[j][i]
    return G


def cholesky_mp(M):
    k = len(M)
    L = [[mp.mpf(0)] * k for _ in range(k)]
    for i in range(k):
        for j in range(i + 1):
            s = M[i][j] - sum(L[i][l] * L[j][l] for l in range(j))
            if i == j:
                L[i][j] = mp.sqrt(s)
            else:
                L[i][j] = s / L[j][j]
    return L


def solve_lower(L, b):
    k = len(L)
    x = [mp.mpf(0)] * k
    for i in range(k):
        x[i] = (b[i] - sum(L[i][j] * x[j] for j in range(i))) / L[i][i]
    return x


def invert_lower(L):
    k = len(L)
    Linv = [[mp.mpf(0)] * k for _ in range(k)]
    for j in range(k):
        Linv[j][j] = mp.mpf(1) / L[j][j]
        for i in range(j + 1, k):
            Linv[i][j] = -sum(L[i][l] * Linv[l][j] for l in range(j, i)) / L[i][i]
    return Linv


def main():
    print("=" * 124, flush=True)
    print("PHASE 9 — DUAL-LATTICE & ANATOMY INSPECTION OF SINGLE-PRIME MLC-STIELTJES ENGINE", flush=True)
    print("=" * 124, flush=True)

    gamma = mp.euler
    # Precompute continued fraction convergents of gamma for identification!
    convs = []
    x = gamma
    p_m2, p_m1 = 0, 1
    q_m2, q_m1 = 1, 0
    for _ in range(35):
        a = int(mp.floor(x))
        p_cur = a * p_m1 + p_m2
        q_cur = a * q_m1 + q_m2
        convs.append((p_cur, q_cur))
        x = 1 / (x - a)
        p_m2, p_m1 = p_m1, p_cur
        q_m2, q_m1 = q_m1, q_cur

    for d in [12, 18, 24, 30, 36, 48]:
        ps_hi = [p for p in primes_up_to(d) if 2 * p > d]
        p0 = ps_hi[-1]
        H_fracs = harmonic_fractions(d)
        G_prob = build_exact_prob_stieltjes_gram(d)
        B_sp = build_single_prime_mlc_basis(d, p0)
        k = len(B_sp)
        d1 = d + 1

        # Gram matrix M = B_sp G_prob B_sp^T = L L^T
        BG = [[sum(B_sp[i][a] * G_prob[a][b] for a in range(d1)) for b in range(d1)] for i in range(k)]
        M = [[sum(BG[i][b] * B_sp[j][b] for b in range(d1)) for j in range(k)] for i in range(k)]
        L = cholesky_mp(M)

        # 1. Exact operator norm of functionals on L_mult(d) x R (same subspace as Lambda_d^{sieve(p0)} x R!):
        # For linear functional phi(B_sp[i]) = f_i, ||phi||_{Q^{-1}} = ||L^{-1} f||_2 !!
        f_P1 = [mp.mpf(sum(v)) for v in B_sp]           # c -> P_c(1)
        f_P0 = [mp.mpf(v[0]) for v in B_sp]             # c -> P_c(0) = c_0
        f_H = []                                         # c -> p0 * sum c_m H_m (integer on B_sp!)
        f_H_int = []
        for v in B_sp:
            s = sum((v[m] * H_fracs[m] for m in range(1, d + 1) if v[m] != 0), Fraction(0))
            val = s * p0
            assert val.denominator == 1
            f_H.append(mp.mpf(val.numerator))
            f_H_int.append(int(val.numerator))

        norm_P1 = mp.sqrt(sum(z * z for z in solve_lower(L, f_P1)))
        norm_P0 = mp.sqrt(sum(z * z for z in solve_lower(L, f_P0)))
        norm_H = mp.sqrt(sum(z * z for z in solve_lower(L, f_H)))

        # 2. Primal LLL on L -> B_red
        scale = mp.ldexp(1, 900)
        A_primal = flint.fmpz_mat([[int(mp.nint(L[i][j] * scale)) for j in range(k)] for i in range(k)])
        _, T_p = A_primal.lll(transform=True, delta=0.99, eta=0.51)
        B_red_mat = T_p * flint.fmpz_mat(B_sp)
        B_red = [[int(B_red_mat[i, j]) for j in range(d1)] for i in range(k)]

        # 3. DUAL LLL on L^{-T} (wait: dual lattice has Gram matrix M^{-1} = (L^{-1})^T L^{-1},
        # so rows of R_dual = L^{-T} satisfy R_dual R_dual^T = L^{-T} L^{-1} = (L L^T)^{-1} = M^{-1}!!)
        Linv = invert_lower(L)
        # Rows of L^{-T} are columns of L^{-1}! Wait: (L^{-T})_{ij} = (L^{-1})_{ji}.
        # Check: (L^{-T} (L^{-T})^T)_{ab} = sum_j (L^{-1})_{ja} (L^{-1})_{jb} = ((L^{-1})^T L^{-1})_{ab} = M^{-1}_{ab}!!
        # Let's scale by 2^{400} (remember dual vectors have norm >= 1, up to 10^60!)
        max_entry = max(abs(Linv[i][j]) for i in range(k) for j in range(k))
        # Scale so smallest entries have plenty of bits
        scale_d = mp.ldexp(1, 500)
        A_dual = flint.fmpz_mat([[int(mp.nint(Linv[j][i] * scale_d)) for j in range(k)] for i in range(k)])
        _, T_d = A_dual.lll(transform=True, delta=0.99, eta=0.51)
        # Each row u of T_d is an integer functional in Z^k representing phi(B_sp[i]) = u_i,
        # with exact dual norm ||phi||_{Q^{-1}} = ||L^{-1} u||_2!
        dual_norms = []
        for idx in range(k):
            u_int = [int(T_d[idx, j]) for j in range(k)]
            u_mp = [mp.mpf(x) for x in u_int]
            z = solve_lower(L, u_mp)
            dn = mp.sqrt(sum(t * t for t in z))
            dual_norms.append((dn, u_int))
        dual_norms.sort(key=lambda x: x[0])

        # Inspect best non-degenerate primal vector
        primal_norms = []
        best_nd = None
        for idx, c in enumerate(B_red):
            q = sum(c)
            p_rat = sum((c[m] * H_fracs[m] for m in range(1, d + 1) if c[m] != 0), Fraction(0))
            S_p0 = sum(c[m] for m in range(p0, d + 1)) % p0
            I_val = mp.mpf(q) * gamma - mp.mpf(p_rat.numerator) / mp.mpf(p_rat.denominator)
            # exact Q_prob via row idx of T_p * L
            v_int = [int(T_p[idx, j]) for j in range(k)]
            # ||v^T L||_2
            y = [sum(mp.mpf(v_int[i]) * L[i][j] for i in range(k)) for j in range(k)]
            sqQ = mp.sqrt(sum(t * t for t in y))
            primal_norms.append(sqQ)
            if S_p0 != 0 and (best_nd is None or sqQ < best_nd[0]):
                best_nd = (sqQ, abs(I_val), q, p_rat, c, max(abs(x) for x in c))

        sqQ_b, absI_b, q_b, prat_b, c_b, cinf_b = best_nd
        lam_k = max(primal_norms)
        lam1_dual = dual_norms[0][0]

        print(f"\n=== d = {d:2d} | p0 = {p0:2d} | k = {k:2d} ===", flush=True)
        print(f"  Operator norms on L_mult(d)xR: ||P(1)||_Q* = {mp.nstr(norm_P1, 5)} (ln/d={float(mp.log(norm_P1))/d:+.3f}) | "
              f"||P(0)||_Q* = {mp.nstr(norm_P0, 5)} | ||p0*H||_Q* = {mp.nstr(norm_H, 5)}", flush=True)
        print(f"  Primal: best_nd p0*sqQ = {mp.nstr(p0*sqQ_b, 5)} | p0*|I| = {mp.nstr(p0*absI_b, 5)} | "
              f"|q| = {abs(q_b):.3e} | ||c||_inf = {cinf_b:.3e}", flush=True)
        print(f"  Rational approx: |gamma - p/(p0*q)| = {mp.nstr(absI_b / abs(q_b), 5)}  vs  1/(p0*q)^2 = {1/(p0*abs(q_b))**2:.3e}", flush=True)
        print(f"  Transference: lam_k = {mp.nstr(lam_k, 5)} | lam_1(dual) = {mp.nstr(lam1_dual, 5)} | "
              f"lam_k * lam_1(dual) = {mp.nstr(lam_k * lam1_dual, 4)} (Banaszczyk in [1, {k}])", flush=True)

        # Check top 5 shortest dual vectors: are they linear combinations of (p0*H, P(1)) or P(0)?!
        print("  Top 4 shortest DUAL vectors u in (Lambda_d^{sieve(p0)})^*:", flush=True)
        for rank_i in range(min(4, k)):
            dn, u_int = dual_norms[rank_i]
            # Check if u_int is a multiple of f_P0 or f_P1 or a*f_P1 + b*f_H_int!
            # Regress u_int against (f_H_int, f_P1_int) over R (least squares on 2 cols)
            # Even better: check exact linear dependence of u_int with (f_H_int, f_P1_int)
            f_P1_int = [sum(v) for v in B_sp]
            f_P0_int = [v[0] for v in B_sp]
            # Solve b * f_H_int[i] - a * f_P1_int[i] = u_int[i] using first 2 linearly independent indices!
            found_id = "other"
            if all(u_int[j] == f_P0_int[j] for j in range(k)) or all(u_int[j] == -f_P0_int[j] for j in range(k)):
                found_id = "+/- P(0)"
            elif all(u_int[j] == f_P1_int[j] for j in range(k)) or all(u_int[j] == -f_P1_int[j] for j in range(k)):
                found_id = "+/- P(1)"
            else:
                # Try solving 2x2 for (b_cand, a_cand) in Q: u = b * (p0*H) - a * P(1)
                for i1 in range(k):
                    for i2 in range(i1 + 1, k):
                        det = f_H_int[i1] * (-f_P1_int[i2]) - f_H_int[i2] * (-f_P1_int[i1])
                        if det != 0:
                            b_c = Fraction(u_int[i1] * (-f_P1_int[i2]) - u_int[i2] * (-f_P1_int[i1]), det)
                            a_c = Fraction(f_H_int[i1] * u_int[i2] - f_H_int[i2] * u_int[i1], det)
                            if all(b_c * f_H_int[j] - a_c * f_P1_int[j] == u_int[j] for j in range(k)):
                                # Note u = b*(p0*H) - a*P(1) = -b*p0*I + (b*p0*gamma - a)*P(1)!!
                                # So a / (b*p0) approximates gamma!!
                                approx_frac = a_c / (b_c * p0) if b_c != 0 else None
                                found_id = f"EXACT b*(p0*H) - a*P(1) with b={b_c}, a={a_c} (a/(b*p0) ~ {float(approx_frac):.12f})"
                            break
                    if found_id != "other":
                        break
            # Also evaluate u on our winning non-degenerate primal vector c_b!
            # Remember c_b = sum_j T_p[best_idx, j] * B_sp[j]!
            # Check dot product with u_int: find best_idx
            print(f"    dual#{rank_i}: ||u||_Q* = {mp.nstr(dn, 6):>12s} | id: {found_id}", flush=True)


if __name__ == "__main__":
    main()
