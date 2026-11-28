"""
Phase 23 — Probe B:
  [B1] Fauzan / FLSZ (Nov 2026) Dual-Basis Pochhammer Hankel Determinants on Pure-Gamma Functionals:
       (B1.1) Shifted Laguerre-log moments: M_{ij} = (n+i+j)! * (gamma - H_{n+i+j})  [in Z + Z*gamma!]
       (B1.2) Shifted Bessel-K0 / Meijer-G_{0,r}^{r,0} moments: ((n+i+j)!)^r * (gamma - H_{n+i+j}) (r=2,3)
       (B1.3) Kalisch-Kaminer (Oct 2026, arXiv:2610.13919) Section 8.1 exact pure-gamma CMF recurrence:
              - Exact (p_n, q_n) with p_n/q_n -> gamma
              - Linear-in-gamma Hankel/Wynn determinant det(gamma - p_{n+i+j}/q_{n+i+j})
              - Degree-m Hankel determinant det(q_{n+i+j}*gamma - p_{n+i+j})
              - Exact prime-valuation & content cancellation check!
  [B2] Multi-Point Bost-Charles Arakelov Slope on Entire f(z) = 1/Gamma(1+z):
       Remarkable arithmetic property: at EVERY integer k in Z,
         f(k)  = 1/k! (k>=0),  0 (k<=-1)
         f'(k) = (gamma - H_k)/k! (k>=0),  (-1)^{k-1}*(|k|-1)! (k<=-1)
       (B2.1) Hermite-Newton divided differences f[z_0, ..., z_N] on:
              - non-negative integers {0, 0, 1, 2, ..., N}
              - double-multiplicity {0, 0, 1, 1, ..., N, N}
              - asymmetric two-sided {-M, ..., -1, 0, 0, 1, ..., N} (scanning M/N)
              - double-multiplicity two-sided {-M,-M, ..., -1,-1, 0,0, 1,1, ..., N,N}
       (B2.2) Nonlinear Bost-Charles / Siegel-Lemma evaluation determinant of
              {z^a * f(z)^b : 0 <= a < D, 0 <= b <= R} at integer nodes (mult 2)!
              (Since f = 1/Gamma(1+z) is hypertranscendental, det is generically nonzero!)
"""
import math
import flint
import mpmath as mp


def harmonic_q(n):
    s = flint.fmpq(0)
    for k in range(1, n + 1):
        s += flint.fmpq(1, k)
    return s


def fmpq_poly_det_linear(A_const, A_gamma):
    """Exact det(A_const + x * A_gamma) in Q[x] via exact interpolation."""
    N = len(A_const)
    vals = []
    for k in range(N + 1):
        mat = flint.fmpq_mat(N, N)
        for i in range(N):
            for j in range(N):
                mat[i, j] = A_const[i][j] + k * A_gamma[i][j]
        vals.append(mat.det())
    dd = list(vals)
    for j in range(1, N + 1):
        for i in range(N, j - 1, -1):
            dd[i] = (dd[i] - dd[i - 1]) / j
    poly = [flint.fmpq(0)] * (N + 1)
    basis = [flint.fmpq(1)]
    for k in range(N + 1):
        for idx, b in enumerate(basis):
            poly[idx] += dd[k] * b
        new_basis = [flint.fmpq(0)] * (len(basis) + 1)
        for idx, b in enumerate(basis):
            new_basis[idx] -= k * b
            new_basis[idx + 1] += b
        basis = new_basis
    return poly


def poly_content_and_denom(poly):
    D = 1
    for c in poly:
        D = math.lcm(D, int(c.q))
    ints = [int((c * D).p) for c in poly]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    return D, g


def eval_poly_mp(poly, x_mp):
    acc = mp.mpf(0)
    for c in reversed(poly):
        acc = acc * x_mp + mp.mpf(int(c.p)) / mp.mpf(int(c.q))
    return acc


def section_B1_fauzan_flsz_hankel():
    print("=========================================================================", flush=True)
    print("[B1] FAUZAN / FLSZ DUAL-BASIS HANKEL DETERMINANTS ON PURE-GAMMA FUNCTIONALS", flush=True)
    print("=========================================================================", flush=True)

    # [B1.1] & [B1.2]: Hankel determinant of ((n+i+j)!)^r * (gamma - H_{n+i+j}) for r = 1, 2, 3!
    # Every matrix entry is in Z + Z*gamma (denom = 1)!
    # So det is a polynomial P(gamma) in Z[gamma]!
    # If content g = gcd(coeffs of P) is HUGE (FLSZ super-exponential divisor!),
    # then |P(gamma)| / g = |P_prim(gamma)| could become < q^{-m} -> IRRATIONALITY!
    # Check log|P_prim(gamma)| = log|det| - log(g)!! (Needs to go to -infinity!)
    with mp.workdps(200):
        gm = mp.euler
        for r in [1, 2, 3]:
            print(f"\n  [B1.{r}] Meijer G_{{0,{r}}}^{{{r},0}} shifted moments: ((n+i+j)!)^{r} * (gamma - H_{{n+i+j}}):", flush=True)
            for n in [0, 2, 5, 10]:
                for m in [2, 3, 4, 5, 6]:
                    if r == 3 and m == 6 and n == 10:
                        continue
                    Ac = [[flint.fmpq(0)] * m for _ in range(m)]
                    Ag = [[flint.fmpq(0)] * m for _ in range(m)]
                    for i in range(m):
                        for j in range(m):
                            k = n + i + j
                            fk = math.factorial(k) ** r
                            Ac[i][j] = -flint.fmpq(fk) * harmonic_q(k)
                            Ag[i][j] = flint.fmpq(fk)
                            assert int(Ac[i][j].q) == 1
                    poly = fmpq_poly_det_linear(Ac, Ag)
                    D, g = poly_content_and_denom(poly)
                    assert D == 1
                    val = eval_poly_mp(poly, gm)
                    log_val = float(mp.log(abs(val))) if val != 0 else -999.0
                    log_g = math.log(g) if g > 0 else 0.0
                    # Benchmark divisor: prod_{i=0}^{m-1} (i! * (n+i)!)^r
                    bench = 1
                    for i in range(m):
                        bench *= (math.factorial(i) * math.factorial(n + i)) ** r
                    log_bench = math.log(bench) if bench > 1 else 0.0
                    print(
                        f"    r={r}, n={n:2d}, m={m}: log|det|={log_val:+9.2f} | log(gcd g)={log_g:9.2f} "
                        f"(bench={log_bench:9.2f}) | log|P_prim(gam)|={log_val - log_g:+9.2f}",
                        flush=True,
                    )

    # [B1.3]: Kalisch-Kaminer (Oct 2026, arXiv:2610.13919) Section 8.1 exact pure-gamma CMF recurrence!
    # Recall M_{0,t}(n)^{-T} = (1/(n+1)^4) * [[6n^2+13n+10, -8n-5, 3],
    #                                         [3n^3+3n^2-3n-6, -3n^2+3n+3, n-2],
    #                                         [n^4-2n^3-6n^2-3n+3, 6n^2+2n-1, 1-2n]]
    # With v = (0, 0, 1)^T, Phi(n)^{-T} v evolves by x_{n+1} = M(n)^{-T} x_n?
    # Wait: Phi_M(n) = M(0) M(1) ... M(n-1), so Phi_M(n)^{-T} = M(0)^{-T} M(1)^{-T} ... M(n-1)^{-T}!
    # Therefore [p_n, q_n]^T = [[1,1,0],[1,1,1]] * M(0)^{-T} * M(1)^{-T} * ... * M(n-1)^{-T} * v!
    # So row vectors evolve on the RIGHT: R_0 = [[1,1,0],[1,1,1]], R_{n+1} = R_n * M(n)^{-T}!
    print("\n  [B1.4] Kalisch-Kaminer (Oct 2026) Section 8.1 CMF Pure-Gamma Approximants & Hankel Determinants:", flush=True)
    def kk_dual_mat_num(n):
        """Integer numerator of (n+1)^4 * M_{0,t}(n)^{-T}."""
        return [
            [6 * n * n + 13 * n + 10, -8 * n - 5, 3],
            [3 * n ** 3 + 3 * n * n - 3 * n - 6, -3 * n * n + 3 * n + 3, n - 2],
            [n ** 4 - 2 * n ** 3 - 6 * n * n - 3 * n + 3, 6 * n * n + 2 * n - 1, 1 - 2 * n],
        ]

    # Compute R_n = [[1,1,0],[1,1,1]] * prod_{k=0}^{n-1} ((k+1)^4 * M(k)^{-T}) in exact integers!
    N_MAX = 40
    p_seq = []
    q_seq = []
    # R_p, R_q are 3-vectors of exact integers (using unnormalized numerator matrix -> exact integer p_n, q_n!)
    Rp = [1, 1, 0]
    Rq = [1, 1, 1]
    for n in range(N_MAX + 1):
        # Project onto v = (0, 0, 1)^T -> index 2! Wait: at n=0, Rp[2]=0, Rq[2]=1 -> check n>=1
        # Also verify convergence of Rp[2]/Rq[2] to gamma!
        p_seq.append(Rp[2])
        q_seq.append(Rq[2])
        M = kk_dual_mat_num(n)
        Rp = [sum(Rp[k] * M[k][j] for k in range(3)) for j in range(3)]
        Rq = [sum(Rq[k] * M[k][j] for k in range(3)) for j in range(3)]

    with mp.workdps(150):
        gm = mp.euler
        print("    Verification of Kalisch-Kaminer p_n/q_n -> gamma (with exact reduced gcd):", flush=True)
        for n in [5, 10, 15, 20, 25, 30, 35, 40]:
            g_pq = math.gcd(abs(p_seq[n]), abs(q_seq[n]))
            pr = p_seq[n] // g_pq
            qr = q_seq[n] // g_pq
            err = abs(mp.mpf(pr) / mp.mpf(qr) - gm)
            log_err = float(mp.log(err))
            log_q = float(mp.log(abs(qr)))
            delta_apery = -1.0 - log_err / log_q
            print(
                f"      n={n:2d}: log|q_red|={log_q:8.2f} | log|p/q - gam|={log_err:+9.3f} | "
                f"log|q*gam - p|={log_q + log_err:+8.2f} | delta={delta_apery:+.4f}",
                flush=True,
            )

        # Now test TWO Hankel determinants on Kalisch-Kaminer sequence!
        # (a) LINEAR-IN-GAMMA Hankel (Wynn-epsilon extrapolation): det_{0<=i,j<m}(gamma - p_{n+i+j}/q_{n+i+j})
        print("\n    (a) Linear-in-gamma Hankel/Wynn det_{0<=i,j<m}(gamma - p_{n+i+j}/q_{n+i+j}):", flush=True)
        for m in [2, 3, 4, 5]:
            for n in [5, 10, 15, 20]:
                if n + 2 * m - 2 > N_MAX:
                    continue
                Ac = [[flint.fmpq(-p_seq[n + i + j], q_seq[n + i + j]) for j in range(m)] for i in range(m)]
                Ag = [[flint.fmpq(1) for j in range(m)] for i in range(m)]
                # Rank-1 Ag => degree <= 1 in gamma!
                m0 = flint.fmpq_mat(m, m)
                m1 = flint.fmpq_mat(m, m)
                for i in range(m):
                    for j in range(m):
                        m0[i, j] = Ac[i][j]
                        m1[i, j] = Ac[i][j] + Ag[i][j]
                c0 = m0.det()
                c1 = m1.det() - c0
                if c1 == 0 and c0 == 0:
                    print(f"      m={m}, n={n:2d}: IDENTICALLY ZERO!", flush=True)
                    continue
                D = math.lcm(int(c0.q), int(c1.q))
                A_int = int((c1 * D).p)
                B_int = int((c0 * D).p)
                g_ab = math.gcd(abs(A_int), abs(B_int))
                A_int //= g_ab
                B_int //= g_ab
                err_int = abs(mp.mpf(A_int) * gm + mp.mpf(B_int))
                log_A = float(mp.log(abs(A_int))) if A_int != 0 else 0.0
                log_err_int = float(mp.log(err_int)) if err_int > 0 else -999.0
                # Compare error |gamma + B/A| vs |A| -> delta = -1 - log|gamma + B/A|/log|A| = -log|A*gam+B|/log|A|
                delta_w = -log_err_int / log_A if log_A > 0 else 0.0
                print(
                    f"      m={m}, n={n:2d}: log|A|={log_A:9.2f} | log|A*gam+B|={log_err_int:+9.2f} | "
                    f"delta_Wynn={delta_w:+.4f}",
                    flush=True,
                )

        # (b) DEGREE-m Hankel determinant of integer linear forms: det_{0<=i,j<m}(q_{n+i+j}*gamma - p_{n+i+j})!
        # Wait: every entry is in Z + Z*gamma, so det is a polynomial P(gamma) in Z[gamma]!
        # Check if gcd(coeffs) g divides out SO MUCH that |P_prim(gamma)| = |det|/g < 1!
        print("\n    (b) Degree-m Hankel det_{0<=i,j<m}(q_{n+i+j}*gamma - p_{n+i+j}) in Z[gamma]:", flush=True)
        for m in [2, 3, 4, 5]:
            for n in [5, 10, 15, 20]:
                if n + 2 * m - 2 > N_MAX:
                    continue
                Ac = [[flint.fmpq(-p_seq[n + i + j]) for j in range(m)] for i in range(m)]
                Ag = [[flint.fmpq(q_seq[n + i + j]) for j in range(m)] for i in range(m)]
                poly = fmpq_poly_det_linear(Ac, Ag)
                D, g = poly_content_and_denom(poly)
                if g == 0:
                    print(f"      m={m}, n={n:2d}: IDENTICALLY ZERO!", flush=True)
                    continue
                val = eval_poly_mp(poly, gm)
                log_val = float(mp.log(abs(val))) if val != 0 else -999.0
                log_g = math.log(g)
                deg = max(k for k, c in enumerate(poly) if c != 0)
                print(
                    f"      m={m}, n={n:2d} (deg={deg}): log|det|={log_val:+9.2f} | log(gcd g)={log_g:9.2f} | "
                    f"log|P_prim(gam)|={log_val - log_g:+9.2f}",
                    flush=True,
                )


def section_B2_multipoint_arakelov_inv_gamma():
    print("\n=========================================================================", flush=True)
    print("[B2] MULTI-POINT BOST-CHARLES ARAKELOV SLOPE ON ENTIRE f(z) = 1/Gamma(1+z)", flush=True)
    print("=========================================================================", flush=True)

    # Exact values of f(k) and f'(k) as (c_rat, c_gamma) in Q + Q*gamma for any integer k!
    # f(k)  = (1/k!, 0) for k >= 0;  (0, 0) for k <= -1
    # f'(k) = (-H_k/k!, 1/k!) for k >= 0;  ((-1)^{|k|-1} * (|k|-1)!, 0) for k <= -1
    def f_val(k):
        if k >= 0:
            return flint.fmpq(1, math.factorial(k)), flint.fmpq(0)
        return flint.fmpq(0), flint.fmpq(0)

    def f_der(k):
        if k >= 0:
            fk = math.factorial(k)
            return -harmonic_q(k) / fk, flint.fmpq(1, fk)
        m = -k
        return flint.fmpq(((-1) ** (m - 1)) * math.factorial(m - 1)), flint.fmpq(0)

    def hermite_divided_diff(nodes):
        """
        Compute exact Hermite-Newton divided difference f[z_0, ..., z_L] in Q + Q*gamma,
        where each distinct integer appears with multiplicity 1 or 2.
        Sort nodes so equal nodes are adjacent.
        """
        zs = sorted(nodes)
        n = len(zs)
        # Table of pairs (rat, gam)
        tr = [None] * n
        tg = [None] * n
        for i in range(n):
            tr[i], tg[i] = f_val(zs[i])
        for step in range(1, n):
            for i in range(n - 1, step - 1, -1):
                if zs[i] == zs[i - step]:
                    assert step == 1, "Multiplicity > 2 not supported"
                    tr[i], tg[i] = f_der(zs[i])
                else:
                    dz = zs[i] - zs[i - step]
                    tr[i] = (tr[i] - tr[i - 1]) / dz
                    tg[i] = (tg[i] - tg[i - 1]) / dz
        return tr[-1], tg[-1]

    # Double-check Hermite divided difference numerically against 1/Gamma(1+z)!
    with mp.workdps(120):
        gm = mp.euler
        test_nodes = [-1, 0, 0, 1, 2]
        cr, cg = hermite_divided_diff(test_nodes)
        # Verify by contour integral 1/(2pi i) oint (1/Gamma(1+z)) / ((z+1) z^2 (z-1)(z-2)) dz on |z|=5
        R = mp.mpf(5)
        def integrand(theta):
            z = R * mp.exp(1j * theta)
            return (1 / mp.gamma(1 + z)) / ((z + 1) * z * z * (z - 1) * (z - 2)) * (1j * z) / (2 * mp.pi * 1j)
        num_dd = mp.re(mp.quad(integrand, [0, 2 * mp.pi]))
        ex_dd = mp.mpf(int(cr.p)) / int(cr.q) + mp.mpf(int(cg.p)) / int(cg.q) * gm
        print(f"  Verify Hermite DD on {test_nodes}:")
        print(f"    Exact  : ({cg})*gamma + ({cr}) = {mp.nstr(ex_dd, 25)}")
        print(f"    Contour: {mp.nstr(num_dd, 25)} (err={mp.nstr(abs(num_dd - ex_dd), 4)})", flush=True)

    # [B2.1] Scan 4 node families of Hermite-Newton divided differences!
    # Every divided difference is c_gam * gamma + c_rat in Q + Q*gamma!
    # Clear denominator D = lcm(c_gam.q, c_rat.q) -> integer form A*gamma + B with gcd(A,B)=1 (after dividing out g).
    # Irrationality criterion: log|A*gamma + B| < 0 and -> -infinity!
    with mp.workdps(200):
        gm = mp.euler
        families = [
            ("Positive {0,0,1,...,N}", lambda N: [0, 0] + list(range(1, N + 1)), [4, 8, 12, 16, 20, 24, 28]),
            ("Double positive {0,0,1,1,...,N,N}", lambda N: [k for k in range(N + 1) for _ in range(2)], [3, 6, 9, 12, 15, 18]),
            ("Symmetric {-N,...,-1,0,0,1,...,N}", lambda N: list(range(-N, 0)) + [0, 0] + list(range(1, N + 1)), [3, 6, 9, 12, 15]),
            ("Asymmetric {-N//2,...,0,0,1,...,N}", lambda N: list(range(-(N // 2), 0)) + [0, 0] + list(range(1, N + 1)), [4, 8, 12, 16, 20]),
            ("Double symmetric {-N,-N,...,N,N}", lambda N: [k for k in range(-N, N + 1) for _ in range(2)], [2, 4, 6, 8, 10]),
            ("Asym M=N//4 double {-M,-M,...,N,N}", lambda N: [k for k in range(-(N // 4), N + 1) for _ in range(2)], [4, 8, 12, 16]),
        ]
        for name, node_fn, Ns in families:
            print(f"\n  [B2.1] Node family: {name}", flush=True)
            for N in Ns:
                nodes = node_fn(N)
                cr, cg = hermite_divided_diff(nodes)
                if cg == 0:
                    print(f"    N={N:2d} (L={len(nodes):2d}): c_gamma == 0!", flush=True)
                    continue
                D = math.lcm(int(cr.q), int(cg.q))
                A = int((cg * D).p)
                B = int((cr * D).p)
                g = math.gcd(abs(A), abs(B))
                A //= g
                B //= g
                val_dd = abs(mp.mpf(int(cr.p)) / int(cr.q) + mp.mpf(int(cg.p)) / int(cg.q) * gm)
                val_int = abs(mp.mpf(A) * gm + mp.mpf(B))
                log_dd = float(mp.log(val_dd)) if val_dd > 0 else -999.0
                log_D_eff = math.log(D) - math.log(g)
                log_A = float(mp.log(abs(A)))
                log_int = float(mp.log(val_int)) if val_int > 0 else -999.0
                L = len(nodes)
                Lln = L * math.log(L)
                print(
                    f"    N={N:2d} (L={L:2d}): log|DD|={log_dd:+8.2f} ({log_dd/Lln:+.3f} LlnL) | "
                    f"log(D_eff)={log_D_eff:8.2f} ({log_D_eff/Lln:+.3f} LlnL) | "
                    f"log|A*gam+B|={log_int:+8.2f} | log|A|={log_A:7.2f}",
                    flush=True,
                )

    # [B2.2] NONLINEAR Bost-Charles / Siegel-Lemma Evaluation Determinant for f(z) = 1/Gamma(1+z)!
    # Basis functions: { z^a * f(z)^b : 0 <= a < D_deg, 0 <= b <= R }  (total size M = D_deg * (R + 1))
    # Evaluated at integer nodes with multiplicity 2 (both value and derivative at k = 0, 1, ..., K-1)!
    # Wait: for b = 2, (f^2)'(k) = 2 f(k) f'(k) = 2 (gamma - H_k) / (k!)^2 -> STILL LINEAR IN gamma!!
    # In fact, for ANY b >= 1:
    #   (f^b)(k)  = 1/(k!)^b   (PURE RATIONAL, degree 0 in gamma!)
    #   (f^b)'(k) = b * (gamma - H_k) / (k!)^b  (PURELY LINEAR in gamma!!)
    # OH!! MY!! GOD!! EVERY SINGLE ENTRY OF THE NONLINEAR BOST-CHARLES EVALUATION MATRIX
    # IS STILL AT MOST LINEAR IN gamma!! (NO gamma^2, NO zeta(2)!)
    # Let's check the EXACT Bost-Charles evaluation determinant det(E_M) in Q[gamma]!!
    print("\n  [B2.2] NONLINEAR BOST-CHARLES EVALUATION DETERMINANT for {z^a * (1/Gamma(1+z))^b} at {0,0,1,1,...}:", flush=True)
    with mp.workdps(200):
        gm = mp.euler
        for R in [1, 2, 3]:
            print(f"    --- Degree R={R} in f(z)=1/Gamma(1+z) ---", flush=True)
            for D_deg in [2, 3, 4, 5]:
                M = D_deg * (R + 1)
                if M > 16:
                    continue
                # Need M evaluation functionals: use value & derivative at k = 0, 1, ..., (M//2 - 1),
                # plus value at k = M//2 if M is odd!
                # Also test including negative nodes k = -1, -2, ...!
                for shift_neg in [0, 1, 2]:
                    Ac = [[flint.fmpq(0)] * M for _ in range(M)]
                    Ag = [[flint.fmpq(0)] * M for _ in range(M)]
                    # Build M evaluation functionals (k, deriv_order in {0,1})
                    evals = []
                    k_start = -shift_neg
                    k_cur = k_start
                    while len(evals) < M:
                        evals.append((k_cur, 0))
                        if len(evals) < M:
                            evals.append((k_cur, 1))
                        k_cur += 1
                    # Columns: (b, a) for b=0..R, a=0..D_deg-1
                    cols = [(b, a) for b in range(R + 1) for a in range(D_deg)]
                    for row_i, (k, d_ord) in enumerate(evals):
                        fr, fg = f_val(k)  # fg is always 0!
                        assert fg == 0
                        fdr, fdg = f_der(k)
                        for col_j, (b, a) in enumerate(cols):
                            if d_ord == 0:
                                # k^a * f(k)^b
                                val_r = (flint.fmpq(k) ** a) * (fr ** b)
                                Ac[row_i][col_j] = val_r
                                Ag[row_i][col_j] = flint.fmpq(0)
                            else:
                                # d/dz [z^a f(z)^b] = a z^{a-1} f(z)^b + b z^a f(z)^{b-1} f'(z)
                                t1_r = (flint.fmpq(a) * (flint.fmpq(k) ** (a - 1)) * (fr ** b)) if a > 0 else flint.fmpq(0)
                                if b > 0:
                                    pref = flint.fmpq(b) * (flint.fmpq(k) ** a) * (fr ** (b - 1))
                                    t2_r = pref * fdr
                                    t2_g = pref * fdg
                                else:
                                    t2_r = flint.fmpq(0)
                                    t2_g = flint.fmpq(0)
                                Ac[row_i][col_j] = t1_r + t2_r
                                Ag[row_i][col_j] = t2_g
                    poly = fmpq_poly_det_linear(Ac, Ag)
                    D, g = poly_content_and_denom(poly)
                    if g == 0:
                        if shift_neg == 0:
                            print(f"      R={R}, D={D_deg} (M={M:2d}, start={k_start:+d}): DET == 0!", flush=True)
                        continue
                    deg = max(idx for idx, c in enumerate(poly) if c != 0)
                    val = eval_poly_mp(poly, gm)
                    log_val = float(mp.log(abs(val))) if val != 0 else -999.0
                    log_D_eff = math.log(D) - math.log(g)
                    # NOTE: Wait! The Vandermonde determinant of the nodes has size prod (k_i - k_j)!
                    # Does det(E_M) ALREADY include all p-adic savings?! YES, D/g IS the exact reduced denom!
                    print(
                        f"      R={R}, D={D_deg} (M={M:2d}, start={k_start:+d}, deg={deg:2d}): "
                        f"log|det|={log_val:+9.2f} | log(D_eff)={log_D_eff:9.2f} | "
                        f"log(D_eff*|det|)={log_D_eff + log_val:+9.2f}",
                        flush=True,
                    )


if __name__ == "__main__":
    section_B1_fauzan_flsz_hankel()
    section_B2_multipoint_arakelov_inv_gamma()
