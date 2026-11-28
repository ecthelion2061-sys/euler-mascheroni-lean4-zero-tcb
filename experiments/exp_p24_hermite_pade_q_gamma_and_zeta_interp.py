"""
Phase 24 — Surgical Paradigm Probes:
  [P1] Simultaneous Hermite-Pade (Type I & Type II) for {1, L(q), ln(1-q)} over Q(q)
       Targeting unconditional linear independence of {1, L(1/m), ln(1-1/m)}
       => unconditional irrationality of the pure q-Euler constant
          gamma_{1/m}^{pure} = (1 - 1/m) L(1/m) + ln(1 - 1/m)  (which -> gamma as m -> 1^+ / q -> 1^-)!
       - Type I:  A_N(q) + B_N(q) L(q) + C_N(q) ln(1-q) = O(q^{3N+2})
       - Type II: Q_N(q) L(q) - P1_N(q) = O(q^{N+M+1}), Q_N(q) ln(1-q) - P2_N(q) = O(q^{N+M+1})
         (with deg Q_N = 2M, deg P1, P2 <= 2M, order 3M+1 -> common denom Q_N(1/m) for BOTH L(1/m) and ln(1-1/m)!)
       - Measure EXACT reduced heights, errors, and Nesterenko/linear-independence exponent!
  [P2] Riemann Entire Z(s) = (s-1)*zeta(s) Interpolation at {1, 1, 0, -1, -2, ..., -N}
       (Values: Z(1)=1, Z'(1)=gamma, Z(-2m)=0, Z(-(2m-1))=B_{2m} with von Staudt-Clausen squarefree denom!)
       - Exact divided difference & optimal rational-weight linear forms with Bernoulli numbers!
       - Also check if dividing by Gamma(1-s) or sin(pi s/2) cancels the left-half-plane growth!
  [P3] Explicit Borwein q-Pochhammer + Legendre Hybrid Check on {1, L(q), ln(1-q)}
       - Check whether Type II Q_N(q) shares the tiny coefficient height of L(q) or suffers
         sigma-delta quadratic height explosion!
"""
import math
import flint
import mpmath as mp


def divisor_count(n):
    c = 0
    r = int(math.isqrt(n))
    for d in range(1, r + 1):
        if n % d == 0:
            c += 1 if d * d == n else 2
    return c


def eval_L_mp(q_mp, terms=3000):
    acc = mp.mpf(0)
    qk = q_mp
    for k in range(1, terms + 1):
        t = qk / (1 - qk)
        acc += t
        if abs(t) < mp.mpf('1e-220'):
            break
        qk *= q_mp
    return acc


def fmpq_nullspace_prim(mat_q):
    m = mat_q.nrows()
    n = mat_q.ncols()
    zmat = flint.fmpz_mat(m, n)
    for i in range(m):
        d = 1
        for j in range(n):
            d = math.lcm(d, int(mat_q[i, j].q))
        for j in range(n):
            zmat[i, j] = int((mat_q[i, j] * d).p)
    basis, nullity = zmat.nullspace()
    vec = [int(basis[j, 0]) for j in range(n)]
    g = 0
    for v in vec:
        g = math.gcd(g, abs(v))
    return [v // g for v in vec], nullity


def eval_poly_q(poly_int, qn, qd):
    q = flint.fmpq(qn, qd)
    acc = flint.fmpq(0)
    for c in reversed(poly_int):
        acc = acc * q + c
    return acc


def section_P1_hermite_pade_q_gamma():
    print("=========================================================================", flush=True)
    print("[P1] SIMULTANEOUS HERMITE-PADE FOR {1, L(q), ln(1-q)} OVER Q(q)", flush=True)
    print("=========================================================================", flush=True)

    MAX_DEG = 70
    c_L = [flint.fmpq(0)] + [flint.fmpq(divisor_count(n)) for n in range(1, MAX_DEG + 1)]
    c_ln = [flint.fmpq(0)] + [flint.fmpq(-1, n) for n in range(1, MAX_DEG + 1)]

    # --- [P1.1] TYPE II Hermite-Pade: common denominator Q(q) of deg 2M ---
    # Q(q) = sum_{j=0}^{2M} b_j q^j (2M+1 unknowns)
    # Require [q^k](Q(q) * L(q)) = 0 for k = 2M+1 .. 3M  (M equations)
    # Require [q^k](Q(q) * ln(1-q)) = 0 for k = 2M+1 .. 3M  (M equations)
    # Total = 2M equations in 2M+1 unknowns!
    # Then P1(q) = trunc_{2M}(Q*L), P2(q) = trunc_{2M}(Q*ln), and BOTH errors are O(q^{3M+1})!
    # For simultaneous approximation of (L(1/m), ln(1-1/m)):
    #   Need |Q(1/m) * L(1/m) - P1(1/m)| -> 0 AND |Q(1/m) * ln(1-1/m) - P2(1/m)| -> 0
    #   after clearing integer denominators of (Q, P1, P2) at q = 1/m!
    #   Specifically, write (Q_int, P1_int, P2_int) = D_clear * (Q(1/m), P1(1/m), P2(1/m)) in Z^3.
    #   For linear independence of {1, L(1/m), ln(1-1/m)} (via 3 independent Type II forms),
    #   we need max(|Q_int*L - P1_int|, |Q_int*ln - P2_int|) -> 0 (i.e. log|err_int| < 0 and -> -inf!!)!
    #   Wait: EVEN BETTER: the simultaneous exponent is
    #     theta_sim = -log(max(|L - P1/Q|, |ln - P2/Q|)) / log|Q_int|   (needs > 1 for irrationality of ANY linear combo A*L+B*ln!!)
    #   CHECK THAT!! If |L - P1/Q| < Q^{-1-eps} AND |ln - P2/Q| < Q^{-1-eps}, then for ANY (A,B) != (0,0):
    #     |(A*L + B*ln) - (A*P1 + B*P2)/Q| <= (|A|+|B|) Q^{-1-eps} => |Q*(A*L+B*ln) - (A*P1+B*P2)| -> 0!!
    #   So theta_sim > 1 IMMEDIATELY PROVES 1, L(1/m), ln(1-1/m) ARE Q-LINEARLY INDEPENDENT (and gamma_{1/m}^{pure} IRRATIONAL)!!
    print("\n  [P1.1] TYPE II Simultaneous Hermite-Pade for (L(q), ln(1-q)):", flush=True)
    print("         Common denom Q(q) of deg 2M, order 3M+1. Need theta_sim = -log(max err)/log(Q_int) > 1!", flush=True)

    type2_polys = {}
    for M in [3, 5, 7, 9, 11, 13]:
        degQ = 2 * M
        mat = flint.fmpq_mat(2 * M, 2 * M + 1)
        for idx in range(M):
            k = 2 * M + 1 + idx
            for j in range(2 * M + 1):
                mat[idx, j] = c_L[k - j]
                mat[M + idx, j] = c_ln[k - j]
        b_int, nullity = fmpq_nullspace_prim(mat)
        # Compute P1, P2 mod q^{2M+1}
        p1_rat = [sum((b_int[j] * c_L[k - j] for j in range(k + 1)), flint.fmpq(0)) for k in range(2 * M + 1)]
        p2_rat = [sum((b_int[j] * c_ln[k - j] for j in range(k + 1)), flint.fmpq(0)) for k in range(2 * M + 1)]
        D_poly = 1
        for x in p1_rat + p2_rat:
            D_poly = math.lcm(D_poly, int(x.q))
        Q_int = [v * D_poly for v in b_int]
        P1_int = [int((x * D_poly).p) for x in p1_rat]
        P2_int = [int((x * D_poly).p) for x in p2_rat]
        g = 0
        for v in Q_int + P1_int + P2_int:
            g = math.gcd(g, abs(v))
        Q_int = [v // g for v in Q_int]
        P1_int = [v // g for v in P1_int]
        P2_int = [v // g for v in P2_int]
        max_coeff = max(abs(v) for v in Q_int + P1_int + P2_int)
        type2_polys[M] = (Q_int, P1_int, P2_int, max_coeff, D_poly)
        print(f"    Built Type II M={M:2d} (deg={2*M:2d}, ord={3*M+1:2d}, null={nullity}): log(max|coeff|)={math.log(max_coeff):7.2f} (D_poly={math.log(D_poly):5.2f})", flush=True)

    with mp.workdps(250):
        for m in [2, 5, 10, 100, 1000, 1000000]:
            qv = mp.mpf(1) / mp.mpf(m)
            Lq = eval_L_mp(qv, terms=2000)
            lnq = mp.log(1 - qv)
            print(f"\n    --- Evaluating Type II at q = 1/{m} ---", flush=True)
            for M in [3, 5, 7, 9, 11, 13]:
                Q_int, P1_int, P2_int, _, _ = type2_polys[M]
                # Evaluate at q = 1/m and multiply by m^{2M} -> exact integers!
                Qv = eval_poly_q(Q_int, 1, m)
                P1v = eval_poly_q(P1_int, 1, m)
                P2v = eval_poly_q(P2_int, 1, m)
                D_com = math.lcm(int(Qv.q), int(P1v.q), int(P2v.q))
                Qi = int((Qv * D_com).p)
                P1i = int((P1v * D_com).p)
                P2i = int((P2v * D_com).p)
                g3 = math.gcd(abs(Qi), math.gcd(abs(P1i), abs(P2i)))
                Qi //= g3; P1i //= g3; P2i //= g3
                err1 = abs(mp.mpf(Qi) * Lq - mp.mpf(P1i))
                err2 = abs(mp.mpf(Qi) * lnq - mp.mpf(P2i))
                max_err_int = max(err1, err2)
                log_Q = float(mp.log(abs(Qi)))
                log_e1 = float(mp.log(err1))
                log_e2 = float(mp.log(err2))
                log_max_e = max(log_e1, log_e2)
                # theta_sim = 1 - log(max_err_int) / log_Q  (strictly > 1 iff log_max_e < 0!)
                theta_sim = 1.0 - log_max_e / log_Q
                print(
                    f"      M={M:2d}: log|Q|={log_Q:8.2f} | log|Q*L-P1|={log_e1:+8.2f} | "
                    f"log|Q*ln-P2|={log_e2:+8.2f} | theta_sim={theta_sim:+.4f}",
                    flush=True,
                )

    # --- [P1.2] TYPE I Hermite-Pade: A(q) + B(q)*L(q) + C(q)*ln(1-q) = O(q^{3N+2}) ---
    print("\n  [P1.2] TYPE I Hermite-Pade A(q) + B(q)*L(q) + C(q)*ln(1-q) = O(q^{3N+2}):", flush=True)
    for N in [3, 5, 7, 9, 11]:
        # Unknowns: B_0..B_N (N+1), C_0..C_N (N+1).
        # Equations: [q^k](B(q)*L(q) + C(q)*ln(1-q)) = 0 for k = N+1 .. 3N+1  (2N+1 equations in 2N+2 unknowns!)
        mat = flint.fmpq_mat(2 * N + 1, 2 * N + 2)
        for idx, k in enumerate(range(N + 1, 3 * N + 2)):
            for j in range(N + 1):
                mat[idx, j] = c_L[k - j]
                mat[idx, N + 1 + j] = c_ln[k - j]
        vec, nullity = fmpq_nullspace_prim(mat)
        B_int = vec[:N + 1]
        C_int = vec[N + 1:]
        # A(q) = -trunc_N(B*L + C*ln)
        A_rat = []
        for k in range(N + 1):
            acc = flint.fmpq(0)
            for j in range(k + 1):
                acc += B_int[j] * c_L[k - j] + C_int[j] * c_ln[k - j]
            A_rat.append(-acc)
        Dp = 1
        for x in A_rat:
            Dp = math.lcm(Dp, int(x.q))
        A_i = [int((x * Dp).p) for x in A_rat]
        B_i = [v * Dp for v in B_int]
        C_i = [v * Dp for v in C_int]
        g = 0
        for v in A_i + B_i + C_i:
            g = math.gcd(g, abs(v))
        A_i = [v // g for v in A_i]
        B_i = [v // g for v in B_i]
        C_i = [v // g for v in C_i]
        max_c = max(abs(v) for v in A_i + B_i + C_i)
        with mp.workdps(250):
            # Evaluate at q = 1/1000 and q = 1/10^6!
            res_strs = []
            for m in [10, 1000, 1000000]:
                qv = mp.mpf(1) / mp.mpf(m)
                Lq = eval_L_mp(qv, terms=1000)
                lnq = mp.log(1 - qv)
                Av = eval_poly_q(A_i, 1, m)
                Bv = eval_poly_q(B_i, 1, m)
                Cv = eval_poly_q(C_i, 1, m)
                Dc = math.lcm(int(Av.q), int(Bv.q), int(Cv.q))
                Ai, Bi, Ci = int((Av * Dc).p), int((Bv * Dc).p), int((Cv * Dc).p)
                g3 = math.gcd(abs(Ai), math.gcd(abs(Bi), abs(Ci)))
                Ai //= g3; Bi //= g3; Ci //= g3
                val = abs(mp.mpf(Ai) + mp.mpf(Bi) * Lq + mp.mpf(Ci) * lnq)
                H = max(abs(Ai), abs(Bi), abs(Ci))
                # Nesterenko dim_Q{1, L, ln} >= 1 + (-log|val|) / log(H)  (needs -log|val|/log(H) > 1 for dim >= 2, > 2 for dim = 3!)
                nes_ratio = float(-mp.log(val) / mp.log(H))
                res_strs.append(f"m={m}: logH={float(mp.log(H)):6.1f}, log|F|={float(mp.log(val)):+7.1f}, tau={nes_ratio:+.3f}")
            print(f"    N={N:2d} (log_max_c={math.log(max_c):6.2f}): " + " | ".join(res_strs), flush=True)


def section_P2_riemann_Z_bernoulli():
    print("\n=========================================================================", flush=True)
    print("[P2] RIEMANN ENTIRE Z(s) = (s-1)*zeta(s) INTERPOLATION AT {1, 1, 0, -1, ..., -N}", flush=True)
    print("=========================================================================", flush=True)

    # Exact Bernoulli numbers B_0, B_1^+, B_2, ... using flint.fmpq
    # Note Z(-k) = B_{k+1}^+ for k >= 0 (Z(0) = +1/2, Z(-1) = 1/6, Z(-2) = 0, Z(-3) = -1/30, ...)
    # Let's compute B_n via exact Akiyama-Tanigawa or standard recurrence!
    def bernoulli_plus_list(nmax):
        # B_0 = 1, sum_{k=0}^n C(n+1, k) B_k = 0 (gives B_1 = -1/2); flip B_1 to +1/2 for B_n^+!
        B = [flint.fmpq(1)]
        for n in range(1, nmax + 1):
            s = flint.fmpq(0)
            for k in range(n):
                s += math.comb(n + 1, k) * B[k]
            B.append(-s / (n + 1))
        B[1] = flint.fmpq(1, 2)
        return B

    B_plus = bernoulli_plus_list(40)
    # Check Z(1)=1, Z'(1)=gamma, Z(-k) = B_plus[k+1] for k >= 0
    # Compute exact Hermite-Newton divided difference Z[1, 1, 0, -1, ..., -N]
    # Note: nodes = [1, 1, 0, -1, ..., -N]
    with mp.workdps(180):
        gm = mp.euler
        print("  Exact Hermite divided differences Z[1, 1, 0, -1, ..., -N] (von Staudt-Clausen denoms!):", flush=True)
        for N in [2, 4, 6, 8, 10, 14, 18, 22, 26]:
            # By residue formula:
            # Z[1, 1, 0, -1, ..., -N] = (1/(N+1)!) * (gamma - H_{N+1} + sum_{k=0}^N (-1)^k C(N+1, k+1) * B_{k+1}^+ / (k+1) ... wait check sign!)
            # Let's compute directly by divided difference table so ZERO sign bugs!
            zs = sorted([1, 1] + [-k for k in range(N + 1)])
            L = len(zs)
            tr = []
            tg = []
            for z in zs:
                if z == 1:
                    tr.append(flint.fmpq(1))
                    tg.append(flint.fmpq(0))
                else:
                    k = -z
                    tr.append(B_plus[k + 1])
                    tg.append(flint.fmpq(0))
            for step in range(1, L):
                for i in range(L - 1, step - 1, -1):
                    if zs[i] == zs[i - step]:
                        assert step == 1 and zs[i] == 1
                        tr[i] = flint.fmpq(0)
                        tg[i] = flint.fmpq(1)
                    else:
                        dz = zs[i] - zs[i - step]
                        tr[i] = (tr[i] - tr[i - 1]) / dz
                        tg[i] = (tg[i] - tg[i - 1]) / dz
            cr, cg = tr[-1], tg[-1]
            # Multiply by (N+1)! so coeff of gamma is 1!
            fac = math.factorial(N + 1)
            cr_n = cr * fac
            cg_n = cg * fac
            assert cg_n == 1 or cg_n == -1, f"cg_n={cg_n}"
            D = int(cr_n.q)
            A = int(cg_n.p) * D
            B = int(cr_n.p)
            g = math.gcd(abs(A), abs(B))
            A //= g; B //= g
            val_unscaled = abs(mp.mpf(int(cr_n.p)) / int(cr_n.q) + mp.mpf(int(cg_n.p)) * gm)
            val_int = abs(mp.mpf(A) * gm + mp.mpf(B))
            print(
                f"    N={N:2d}: log|(N+1)!*DD|={float(mp.log(val_unscaled)):+9.2f} | "
                f"log(denom D)={math.log(D):7.2f} | log|A*gam+B|={float(mp.log(val_int)):+9.2f} | "
                f"log|DD|={float(mp.log(val_unscaled)) - math.lgamma(N+2):+8.2f}",
                flush=True,
            )


if __name__ == "__main__":
    section_P1_hermite_pade_q_gamma()
    section_P2_riemann_Z_bernoulli()
