"""
Phase 9 — Identifying Dual#1..#3, Testing c_0 = 0 Sublattice, and Pushing MLC-Stieltjes to d = 84
==================================================================================================
1. Identify the exact nature of dual#0, dual#1, dual#2, dual#3 in (Lambda_d^{sieve(p0)})^*
   (checking P(0), P'(0), P''(0), and general combinations of (p0*H, P(1), P(0), P'(0))).
2. Test the c_0 = 0 hyperplane Lambda_d^{sieve(p0), 0} = {c in Lambda_d^{sieve(p0)} : c_0 = 0}:
   does killing the c_0 = P(0) dual mode cause lam_{k-1} (the ENTIRE lattice's last successive minimum!)
   to drop by orders of magnitude and decay exponentially?!
3. Push the zero-bug 360-digit blind MLC-Stieltjes engine to d = 72 and d = 84!
"""

import math
import time
from fractions import Fraction
import mpmath as mp
import flint

mp.mp.dps = 420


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
    if u < -980:
        return [mp.mpf(0)] * (d + 1)
    if u > 980:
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
        top = d + 1450
        val = mp.mpf(1) / ((top + 1) * (1 + mp.mpf('0.5') / r))
        for m in range(top - 1, -1, -1):
            val = mp.mpf(1) / (m + 1) - val / r
            if m <= d:
                Wvec[m] = val
    return Wvec


def build_mlc_basis(d: int, drop_c0: bool = False):
    ps = primes_up_to(d + 1)
    pset = set(ps)
    basis = []
    start_m = 1 if drop_c0 else 0
    for m in range(start_m, d + 1):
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


def build_single_prime_mlc_basis(d: int, p0: int, drop_c0: bool = False):
    basis = build_mlc_basis(d, drop_c0=drop_c0)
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
    N_q = max(240, 4 * d + 60)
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
                if s <= 0:
                    raise ValueError(f"Not PD at {i}/{k}: {mp.nstr(s, 6)}")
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


def identify_dual_vector(u_int, B_sp, H_fracs, p0):
    """
    Test if dual functional u (defined on B_sp by u_i = phi(B_sp[i])) is a small linear combination
    of {p0*H, P(1), c_0, c_1, c_2, c_3} (via exact Q linear solve)!
    """
    k = len(B_sp)
    f_H = [int((sum((v[m] * H_fracs[m] for m in range(1, len(v)) if v[m] != 0), Fraction(0)) * p0).numerator) for v in B_sp]
    f_P1 = [sum(v) for v in B_sp]
    cols = [
        ("p0*H", f_H),
        ("P(1)", f_P1),
        ("c_0", [v[0] for v in B_sp]),
        ("c_1", [v[1] for v in B_sp]),
        ("c_2", [v[2] for v in B_sp]),
        ("c_3", [v[3] for v in B_sp]),
    ]
    # Check subsets of size 1, 2, 3, 4 by exact flint rref / solve over Q
    for size, subset in [
        (1, [2]), (1, [3]), (1, [4]), (1, [5]),
        (2, [0, 1]), (2, [2, 3]), (2, [3, 4]),
        (3, [0, 1, 2]), (3, [2, 3, 4]),
        (4, [0, 1, 2, 3]), (4, [2, 3, 4, 5]),
    ]:
        # Solve over Q using first m linearly independent rows via flint fmpq_mat
        sub_cols = [cols[idx][1] for idx in subset]
        names = [cols[idx][0] for idx in subset]
        # Build k x size matrix + rhs u_int
        M_q = flint.fmpq_mat([[sub_cols[c][r] for c in range(size)] for r in range(k)])
        # Pick independent rows
        piv_rows = []
        for r in range(k):
            cand = piv_rows + [r]
            sub_m = flint.fmpq_mat([[sub_cols[c][rr] for c in range(size)] for rr in cand])
            if sub_m.rank() == len(cand):
                piv_rows = cand
                if len(piv_rows) == size:
                    break
        if len(piv_rows) < size:
            continue
        sq = flint.fmpq_mat([[sub_cols[c][rr] for c in range(size)] for rr in piv_rows])
        rhs = flint.fmpq_mat([[u_int[rr]] for rr in piv_rows])
        sol = sq.solve(rhs)
        coeffs = [sol[c, 0] for c in range(size)]
        # Verify on ALL k rows!
        ok = True
        for r in range(k):
            lhs = sum(coeffs[c] * sub_cols[c][r] for c in range(size))
            if lhs != u_int[r]:
                ok = False
                break
        if ok:
            terms = [f"({coeffs[c]})*{names[c]}" for c in range(size) if coeffs[c] != 0]
            return " + ".join(terms)
    return "higher/other"


def main():
    t0 = time.time()
    print("=" * 124, flush=True)
    print("PHASE 9 — PART A: IDENTIFYING DUAL#0..#3 & TESTING c_0 = 0 SUBLATTICE (d = 24, 36, 48)", flush=True)
    print("=" * 124, flush=True)

    gamma = mp.euler
    for d in [24, 36, 48]:
        ps_hi = [p for p in primes_up_to(d) if 2 * p > d]
        p0 = ps_hi[-1]
        H_fracs = harmonic_fractions(d)
        G_prob = build_exact_prob_stieltjes_gram(d)
        d1 = d + 1

        for drop_c0 in [False, True]:
            tag = "drop_c0=True " if drop_c0 else "drop_c0=False"
            B_sp = build_single_prime_mlc_basis(d, p0, drop_c0=drop_c0)
            k = len(B_sp)
            BG = [[sum(B_sp[i][a] * G_prob[a][b] for a in range(d1)) for b in range(d1)] for i in range(k)]
            M = [[sum(BG[i][b] * B_sp[j][b] for b in range(d1)) for j in range(k)] for i in range(k)]
            L = cholesky_mp(M)
            scale = mp.ldexp(1, 1000)
            A_p = flint.fmpz_mat([[int(mp.nint(L[i][j] * scale)) for j in range(k)] for i in range(k)])
            _, T_p = A_p.lll(transform=True, delta=0.99, eta=0.51)
            B_red_mat = T_p * flint.fmpz_mat(B_sp)
            B_red = [[int(B_red_mat[i, j]) for j in range(d1)] for i in range(k)]

            Linv = invert_lower(L)
            scale_d = mp.ldexp(1, 550)
            A_d = flint.fmpz_mat([[int(mp.nint(Linv[j][i] * scale_d)) for j in range(k)] for i in range(k)])
            _, T_d = A_d.lll(transform=True, delta=0.99, eta=0.51)
            dual_list = []
            for idx in range(k):
                u_int = [int(T_d[idx, j]) for j in range(k)]
                z = solve_lower(L, [mp.mpf(x) for x in u_int])
                dual_list.append((mp.sqrt(sum(t * t for t in z)), u_int))
            dual_list.sort(key=lambda x: x[0])

            primal_norms = []
            best_nd = None
            for idx, c in enumerate(B_red):
                q = sum(c)
                p_rat = sum((c[m] * H_fracs[m] for m in range(1, d + 1) if c[m] != 0), Fraction(0))
                S_p0 = sum(c[m] for m in range(p0, d + 1)) % p0
                I_val = mp.mpf(q) * gamma - mp.mpf(p_rat.numerator) / mp.mpf(p_rat.denominator)
                v_int = [int(T_p[idx, j]) for j in range(k)]
                y = [sum(mp.mpf(v_int[i]) * L[i][j] for i in range(k)) for j in range(k)]
                sqQ = mp.sqrt(sum(t * t for t in y))
                primal_norms.append(sqQ)
                if S_p0 != 0 and (best_nd is None or sqQ < best_nd[0]):
                    best_nd = (sqQ, abs(I_val), q, p_rat)
            sqQ_b, absI_b, q_b, _ = best_nd
            lam_k = max(primal_norms)
            print(
                f"\n[d={d:2d} p0={p0:2d} {tag} k={k:2d}] p0*sqQ={mp.nstr(p0*sqQ_b, 5)} (ln/d={float(mp.log(p0*sqQ_b))/d:+.3f}) | "
                f"p0*|I|={mp.nstr(p0*absI_b, 5)} | p0*lam_k={mp.nstr(p0*lam_k, 5)} | lam1_dual={mp.nstr(dual_list[0][0], 5)}",
                flush=True,
            )
            for r_i in range(min(3, k)):
                dn, u_int = dual_list[r_i]
                ident = identify_dual_vector(u_int, B_sp, H_fracs, p0)
                print(f"    dual#{r_i}: ||u||_Q* = {mp.nstr(dn, 6):>12s}  |  {ident}", flush=True)

    print("\n" + "=" * 124, flush=True)
    print("PHASE 9 — PART B: PUSHING ZERO-BUG BLIND MLC-STIELTJES (drop_c0=True) TO d = 60, 72, 84", flush=True)
    print("=" * 124, flush=True)
    for d in [60, 72, 84]:
        t1 = time.time()
        ps_hi = [p for p in primes_up_to(d) if 2 * p > d]
        p0 = ps_hi[-1]
        H_fracs = harmonic_fractions(d)
        G_prob = build_exact_prob_stieltjes_gram(d)
        d1 = d + 1
        B_sp = build_single_prime_mlc_basis(d, p0, drop_c0=True)
        k = len(B_sp)
        BG = [[sum(B_sp[i][a] * G_prob[a][b] for a in range(d1)) for b in range(d1)] for i in range(k)]
        M = [[sum(BG[i][b] * B_sp[j][b] for b in range(d1)) for j in range(k)] for i in range(k)]
        L = cholesky_mp(M)
        scale = mp.ldexp(1, 1150)
        A_p = flint.fmpz_mat([[int(mp.nint(L[i][j] * scale)) for j in range(k)] for i in range(k)])
        _, T_p = A_p.lll(transform=True, delta=0.99, eta=0.51)
        B_red_mat = T_p * flint.fmpz_mat(B_sp)
        B_red = [[int(B_red_mat[i, j]) for j in range(d1)] for i in range(k)]

        primal_norms = []
        best_nd = None
        for idx, c in enumerate(B_red):
            q = sum(c)
            p_rat = sum((c[m] * H_fracs[m] for m in range(1, d + 1) if c[m] != 0), Fraction(0))
            S_p0 = sum(c[m] for m in range(p0, d + 1)) % p0
            I_val = mp.mpf(q) * gamma - mp.mpf(p_rat.numerator) / mp.mpf(p_rat.denominator)
            v_int = [int(T_p[idx, j]) for j in range(k)]
            y = [sum(mp.mpf(v_int[i]) * L[i][j] for i in range(k)) for j in range(k)]
            sqQ = mp.sqrt(sum(t * t for t in y))
            primal_norms.append(sqQ)
            if S_p0 != 0 and (best_nd is None or sqQ < best_nd[0]):
                best_nd = (sqQ, abs(I_val), q, p_rat)
        sqQ_b, absI_b, q_b, _ = best_nd
        lam_k = max(primal_norms)
        print(
            f"d={d:2d} p0={p0:2d} k={k:2d} ({time.time()-t1:5.1f}s) | "
            f"p0*|I|={mp.nstr(p0*absI_b, 5):>11s} (ln/d={float(mp.log(p0*absI_b))/d:+.3f}) | "
            f"p0*sqQ={mp.nstr(p0*sqQ_b, 5):>11s} (ln/d={float(mp.log(p0*sqQ_b))/d:+.3f}) | "
            f"p0*lam_k={mp.nstr(p0*lam_k, 5):>11s} (ln/d={float(mp.log(p0*lam_k))/d:+.3f}) | "
            f"|q|={abs(q_b):.2e}",
            flush=True,
        )
    print(f"\nTotal time: {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
