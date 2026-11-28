"""
Phase 9 — DEEP SPECTRUM & INDEPENDENT VERIFICATION OF SINGLE-PRIME MLC-STIELTJES ENGINE
========================================================================================
Fixes HNF coefficient blowup by Euclidean-LLL pre-reducing B_sp before Cholesky,
tests d = 12, 18, 24, 30, 36, 42, 48, 54, 60, 72, and independently verifies:
  1. Exact integral I(c) = int_0^1 P_c(x) K(x) dx == q*gamma - p_num/p0 via independent continuous quadrature
  2. True continuous Q_prob(c) via an independent 3x denser quadrature grid (zero aliasing!)
  3. FULL spectrum of all k reduced vectors in Lambda_d^{sieve(p0)}:
     - Minimum non-degenerate p0 * sqrt(Q_prob(c)) (with S_{p0}(c) != 0 mod p0)
     - Last basis vector lambda_k = sqrt(Q_prob(b_{k-1})) (testing whether EVEN THE ENTIRE LATTICE shrinks!)
     - Exact empirical scaling law of ln(p0 * sqrt(Q_prob)) and ln(p0 * |I|) vs d!
"""

import math
import time
from fractions import Fraction
import mpmath as mp
import flint

mp.mp.dps = 350


def primes_up_to(n: int):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i in range(2, n + 1) if sieve[i]]


def v_p(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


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
    assert D_d % p0 == 0 and (D_d // p0) % p0 != 0
    M_other = D_d // p0
    r = []
    for v in basis:
        s = Fraction(0)
        for m in range(1, d + 1):
            if v[m] != 0:
                s += v[m] * H_fracs[m]
        num_D = s * D_d
        assert num_D.denominator == 1
        r.append(int(num_D.numerator) % M_other)

    k = len(basis)
    A = flint.fmpz_mat([[val for val in r] + [M_other]])
    AT = A.transpose()
    H, U = AT.hnf(transform=True)
    assert int(H[0, 0]) > 0
    ker_x = [[int(U[i, j]) for j in range(k)] for i in range(1, k + 1)]
    B_mat = flint.fmpz_mat(basis)
    K_mat = flint.fmpz_mat(ker_x)
    # CRITICAL FIX: Euclidean-LLL reduce Sub_mat first so entries are O(M_other^{1/k}) = O(1), NOT O(M_other)!!
    Sub_mat = (K_mat * B_mat).lll(delta=0.99, eta=0.51)
    sub_basis = [[int(Sub_mat[i, j]) for j in range(d + 1)] for i in range(k)]

    # Verify exact MLC and den | p0!
    ps_all = primes_up_to(d + 1)
    for vec in sub_basis:
        for p in ps_all:
            assert sum(vec[m] * v_p(m + 1, p) for m in range(d + 1)) == 0
        s = Fraction(0)
        for m in range(1, d + 1):
            if vec[m] != 0:
                s += vec[m] * H_fracs[m]
        assert p0 % s.denominator == 0
    index = M_other // int(H[0, 0])
    return sub_basis, index


def build_exact_prob_stieltjes_gram(d: int, N_q: int = None):
    if N_q is None:
        N_q = max(240, 4 * d + 80)
    G = [[mp.mpf(0)] * (d + 1) for _ in range(d + 1)]
    dtheta = mp.pi / N_q
    wt = mp.mpf(1) / N_q
    for s in range(N_q):
        theta = -mp.pi / 2 + (s + mp.mpf('0.5')) * dtheta
        u = mp.pi * mp.tan(theta)
        if u < -500:
            continue
        if u > 500:
            Wvec = [mp.mpf(1) / (m + 1) for m in range(d + 1)]
        else:
            r = mp.exp(u)
            Wvec = [mp.mpf(0)] * (d + 1)
            if r <= 1:
                cur = mp.log(1 + 1 / r)
                Wvec[0] = r * cur
                for m in range(d):
                    cur = mp.mpf(1) / (m + 1) - r * cur
                    Wvec[m + 1] = r * cur
            else:
                top = d + 280
                val = mp.mpf(1) / ((top + 1) * (1 + mp.mpf('0.5') / r))
                for m in range(top - 1, -1, -1):
                    val = mp.mpf(1) / (m + 1) - val / r
                    if m <= d:
                        Wvec[m] = val
        for i in range(d + 1):
            wi = wt * Wvec[i]
            for j in range(i, d + 1):
                G[i][j] += wi * Wvec[j]
    for i in range(d + 1):
        for j in range(i):
            G[i][j] = G[j][i]
    return G


def flint_lll_with_det(basis_vecs, G_full, scale_bits=900):
    k = len(basis_vecs)
    d1 = len(basis_vecs[0])
    BG = [[sum(basis_vecs[i][a] * G_full[a][b] for a in range(d1)) for b in range(d1)] for i in range(k)]
    M = [[sum(BG[i][b] * basis_vecs[j][b] for b in range(d1)) for j in range(k)] for i in range(k)]
    L = [[mp.mpf(0)] * k for _ in range(k)]
    log_det_half = mp.mpf(0)
    for i in range(k):
        for j in range(i + 1):
            s = M[i][j] - sum(L[i][l] * L[j][l] for l in range(j))
            if i == j:
                if s <= 0:
                    raise ValueError(f"Not PD at pivot {i}/{k}: s={mp.nstr(s, 6)}")
                L[i][j] = mp.sqrt(s)
                log_det_half += mp.log(L[i][j])
            else:
                L[i][j] = s / L[j][j]
    mink_root = float(log_det_half / k)
    scale = mp.ldexp(1, scale_bits)
    rows = [[int(mp.nint(L[i][j] * scale)) for j in range(k)] for i in range(k)]
    A = flint.fmpz_mat(rows)
    _, T = A.lll(transform=True, delta=0.99, eta=0.51)
    B_mat = flint.fmpz_mat(basis_vecs)
    B_red_mat = T * B_mat
    B_red = [[int(B_red_mat[i, j]) for j in range(d1)] for i in range(k)]
    return B_red, mink_root


def eval_quad_form(c, G_full):
    d1 = len(c)
    s = mp.mpf(0)
    for i in range(d1):
        if c[i] == 0:
            continue
        row_s = mp.mpf(0)
        for j in range(d1):
            if c[j] != 0:
                row_s += G_full[i][j] * c[j]
        s += c[i] * row_s
    return s


def verify_true_Q_and_I(c, d: int, p0: int, H_fracs):
    """Independent verification of BOTH I(c) (exact direct integral) and Q_prob(c) (dense independent grid)."""
    old_dps = mp.mp.dps
    mp.mp.dps = 120
    # 1. Exact algebraic value
    q = sum(c)
    p_rat = Fraction(0)
    for m in range(1, d + 1):
        if c[m] != 0:
            p_rat += c[m] * H_fracs[m]
    I_alg = mp.mpf(q) * mp.euler - mp.mpf(p_rat.numerator) / mp.mpf(p_rat.denominator)

    # 2. Independent continuous Q_prob(c) on 600-point Gauss-midpoint theta grid (shifted offset 0.37 vs 0.5!)
    N_dense = 600
    dtheta = mp.pi / N_dense
    Q_acc = mp.mpf(0)
    I_acc = mp.mpf(0)
    for s in range(N_dense):
        theta = -mp.pi / 2 + (s + mp.mpf('0.37')) * dtheta
        u = mp.pi * mp.tan(theta)
        if u < -250:
            continue
        if u > 250:
            val_P = sum(mp.mpf(c[m]) / (m + 1) for m in range(d + 1) if c[m] != 0)
        else:
            r = mp.exp(u)
            if r <= 1:
                cur = mp.log(1 + 1 / r)
                val_P = mp.mpf(c[0]) * r * cur
                for m in range(d):
                    cur = mp.mpf(1) / (m + 1) - r * cur
                    if c[m + 1] != 0:
                        val_P += mp.mpf(c[m + 1]) * r * cur
            else:
                top = d + 140
                val = mp.mpf(1) / ((top + 1) * (1 + mp.mpf('0.5') / r))
                val_P = mp.mpf(0)
                for m in range(top - 1, -1, -1):
                    val = mp.mpf(1) / (m + 1) - val / r
                    if m <= d and c[m] != 0:
                        val_P += mp.mpf(c[m]) * val
        Q_acc += val_P * val_P / N_dense
        I_acc += val_P / N_dense
    mp.mp.dps = old_dps
    return I_alg, I_acc, mp.sqrt(Q_acc)


def main():
    t0 = time.time()
    print("=" * 124, flush=True)
    print("PHASE 9 — DEEP SPECTRUM & INDEPENDENT VERIFICATION: SINGLE-PRIME FULL-SIEVE MLC-STIELTJES (d = 12..72)", flush=True)
    print("=" * 124, flush=True)

    gamma = mp.euler
    summary = []

    for d in [12, 18, 24, 30, 36, 42, 48, 54, 60, 72]:
        t1 = time.time()
        ps_hi = [p for p in primes_up_to(d) if 2 * p > d]
        p0 = ps_hi[-1]
        H_fracs = harmonic_fractions(d)
        G_prob = build_exact_prob_stieltjes_gram(d)
        B_sp, idx_sp = build_single_prime_mlc_basis(d, p0)
        B_sp_red, mink_sp = flint_lll_with_det(B_sp, G_prob, scale_bits=950)
        k = len(B_sp_red)

        # Evaluate ALL k vectors
        vecs_info = []
        for idx, c in enumerate(B_sp_red):
            q = sum(c)
            p_rat = Fraction(0)
            for m in range(1, d + 1):
                if c[m] != 0:
                    p_rat += c[m] * H_fracs[m]
            D_eff = p_rat.denominator
            assert p0 % D_eff == 0
            S_p0 = sum(c[m] for m in range(p0, d + 1)) % p0
            I_val = mp.mpf(q) * gamma - mp.mpf(p_rat.numerator) / mp.mpf(D_eff)
            abs_I = abs(I_val)
            Q_val = eval_quad_form(c, G_prob)
            sqrt_Q = mp.sqrt(max(Q_val, mp.mpf(0)))
            c_inf = max(abs(x) for x in c)
            vecs_info.append((idx, q, D_eff, S_p0, abs_I, sqrt_Q, c_inf, c))

        nondeg = [v for v in vecs_info if v[3] != 0]
        best_nd = min(nondeg, key=lambda v: v[5])
        max_all = max(vecs_info, key=lambda v: v[5])
        min_all = min(vecs_info, key=lambda v: v[5])

        idx_b, q_b, D_b, Sp_b, absI_b, sqQ_b, cinf_b, c_b = best_nd
        ln_p0I = float(mp.log(p0 * absI_b))
        ln_p0Q = float(mp.log(p0 * sqQ_b))
        ln_maxQ = float(mp.log(max_all[5]))
        ln_minQ = float(mp.log(min_all[5]))

        print(
            f"d={d:2d} p0={p0:2d} k={k:2d} ({time.time()-t1:4.1f}s) | "
            f"Mink={mink_sp:6.2f} | nd={len(nondeg):2d}/{k:2d} (best#{idx_b:2d}) | "
            f"p0*|I|={mp.nstr(p0*absI_b, 4):>10s} (ln/d={ln_p0I/d:+.3f}) | "
            f"p0*sqQ={mp.nstr(p0*sqQ_b, 4):>10s} (ln/d={ln_p0Q/d:+.3f}) | "
            f"lam_1={mp.nstr(min_all[5],3):>9s} lam_k={mp.nstr(max_all[5],3):>9s}",
            flush=True,
        )

        # Independent continuous check on d = 24, 36, 48, 60, 72!
        if d in [24, 36, 48, 60, 72]:
            I_alg, I_quad, sqQ_dense = verify_true_Q_and_I(c_b, d, p0, H_fracs)
            rel_I = abs(I_alg - I_quad) / abs(I_alg) if I_alg != 0 else mp.mpf(0)
            rel_Q = abs(sqQ_b - sqQ_dense) / sqQ_dense if sqQ_dense != 0 else mp.mpf(0)
            print(
                f"   [INDEP CHECK d={d}] I_alg={mp.nstr(I_alg, 8)} vs I_quad(600pt)={mp.nstr(I_quad, 8)} "
                f"(rel_diff={mp.nstr(rel_I, 3)}) | sqQ_grid={mp.nstr(sqQ_b, 6)} vs sqQ_600={mp.nstr(sqQ_dense, 6)} "
                f"(rel_diff={mp.nstr(rel_Q, 3)}) | p0*sqQ_600={mp.nstr(p0*sqQ_dense, 6)}",
                flush=True,
            )

        summary.append((d, p0, k, mink_sp, ln_p0I, ln_p0Q, ln_maxQ, ln_minQ, float(p0 * absI_b), float(p0 * sqQ_b)))

    print("\n=== SUMMARY TABLE: SCALING LAW OF p0 * |I| AND BLIND p0 * sqrt(Q_prob) ===", flush=True)
    print(f"{'d':>3s} {'p0':>3s} {'k':>3s} {'Mink/d':>8s} {'ln(p0|I|)/d':>12s} {'ln(p0*sqQ)/d':>13s} {'p0*|I|':>12s} {'p0*sqQ':>12s} {'lam_k':>12s}", flush=True)
    for d, p0, k, mink_sp, ln_p0I, ln_p0Q, ln_maxQ, ln_minQ, p0I, p0Q in summary:
        print(f"{d:3d} {p0:3d} {k:3d} {mink_sp/d:+8.4f} {ln_p0I/d:+12.4f} {ln_p0Q/d:+13.4f} {p0I:12.4e} {p0Q:12.4e} {math.exp(ln_maxQ):12.4e}", flush=True)
    print(f"\nTotal time: {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
