"""
Phase 26 — Exact Algebraic, F_p-Rank, and High-Precision Numerical Probes of the Three Frontier Proposals:

  [26-A] Direction 1: Multiplicative Dirichlet-Convolution N x N Rank-1 Matrix
         G_{ij} = A_i(0) B_j(0) * gamma - R_{ij},   R_{ij} = sum_{a,b} c_{i,a} d_{j,b} H_{ab-1}.
         1. Exact F_p-rank spectrum of the leading p^{-1} polar part of R_{ij} for ALL primes p <= M^2.
         2. Exact p-adic valuation v_p(det G) and proof/test of the Hyperbolic Stairstep Obstruction
            (for p in (M^2/2, M^2), polar matrix is T^(p)_{ab} = 1_{ab > p}, giving rank ~ (1 - p/M^2)*M).
         3. Testing whether weighted / Pochhammer / Mobius / smooth-factor Dirichlet kernels
            (e.g. w(n) = 1/n, mu(n), Pochhammer weights, or Binet/Euler-Maclaurin shift H_{ab-1} + 1/(2ab))
            induce ANY Frobenius/Lucas F_p-rank collapse!

  [26-B] Direction 2: S-Arithmetic Local Log Sieve (retaining S = {2}, {2,3}, {2,3,5}) vs Baker-Matveev-Waldschmidt.
         1. 1D Stieltjes K(x) with S-relaxed MLC lattice: exact LLL shortest vector & ratio -log|Lambda|/log(H).
         2. 2D Sondow integral with S-relaxed ln-elimination: exact height & ratio -log|Lambda|/log(H).

  [26-C] Direction 3:
         C1. Multivariate Laurent interpolation on g(z) = 1/Gamma(1+z) exploiting BOTH negative-integer zeros
             g(-k) = 0 (multiplicity b for g(z)^b!) AND reflection g(z)g(-z) = sin(pi z)/(pi z) / duplication g(2z)!
         C2. Habiro-ring / cyclotomic radial degeneration q -> 1 of gamma_q: exact asymptotic expansion of
             gamma_q^pure(1-eps) and t*L(e^{-t}) + ln(t), degree vs value of D_N(q) = prod_{d=2}^N Phi_d(q),
             and natural-boundary obstruction at roots of unity zeta_m!
"""

import math
import flint
import mpmath as mp

mp.mp.dps = 120


def primes_up_to(N):
    sieve = [True] * (N + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(N**0.5) + 1):
        if sieve[i]:
            for j in range(i * i, N + 1, i):
                sieve[j] = False
    return [i for i in range(2, N + 1) if sieve[i]]


def v_p_int(n, p):
    if n == 0:
        return 10**9
    n = abs(n)
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def v_p_fmpq(q, p):
    if q == 0:
        return 10**9
    return v_p_int(int(q.p), p) - v_p_int(int(q.q), p)


def fp_rank(rows, p):
    """Exact rank of integer matrix `rows` mod prime p."""
    if not rows or not rows[0]:
        return 0
    m = len(rows)
    n = len(rows[0])
    A = [[x % p for x in r] for r in rows]
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        row_r = A[r]
        for j in range(c, n):
            row_r[j] = (row_r[j] * inv) % p
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                row_i = A[i]
                for j in range(c, n):
                    row_i[j] = (row_i[j] - f * row_r[j]) % p
        r += 1
        if r == m:
            break
    return r


def mlc_basis_1_to_M(M, keep_primes=()):
    """
    Exact integer basis of {c_1..c_M : sum_{a=1}^M c_a v_p(a) = 0 for all p <= M, p not in keep_primes}.
    Also returns a basis of the zero-sum sublattice {sum c_a = 0, MLC}.
    """
    ps = [p for p in primes_up_to(M) if p not in keep_primes]
    rows = []
    for p in ps:
        rows.append([v_p_int(a, p) for a in range(1, M + 1)])
    # Zero-sum + MLC
    rows_z = [[1] * M] + rows
    mat = flint.fmpz_mat(len(rows_z), M, [x for r in rows_z for x in r])
    null_mat, nullity = mat.nullspace()
    basis_zero = []
    for col in range(nullity):
        vec = [int(null_mat[row, col]) for row in range(M)]
        basis_zero.append(vec)
    # Full MLC = [{1:1}] + basis_zero
    e1 = [1] + [0] * (M - 1)
    return [e1] + basis_zero


# ==============================================================================
# PROBE 26-A: MULTIPLICATIVE DIRICHLET-CONVOLUTION MATRIX MOD-p RANK SPECTRUM
# ==============================================================================
def probe_26_A():
    print("=" * 88)
    print("PROBE 26-A: MULTIPLICATIVE DIRICHLET-CONVOLUTION RANK-1 MATRIX & MOD-p RANK SPECTRUM")
    print("=" * 88)

    MAX_H = 1600
    H = [flint.fmpq(0)] * (MAX_H + 1)
    for k in range(1, MAX_H + 1):
        H[k] = H[k - 1] + flint.fmpq(1, k)

    # 1. Raw hyperbolic stairstep T^(p)_{a,b} = 1_{ab > p} vs MLC-projected R_{ij}
    for M in [12, 18, 24]:
        basis = mlc_basis_1_to_M(M)
        N = len(basis)
        print(f"\n--- M = {M}, MLC dimension N = {N} (M - pi(M) = {M - len(primes_up_to(M))}) ---")
        # Build exact rational matrix R_{ij} = sum_{a,b} c_{i,a} c_{j,b} H_{ab-1}
        R = [[flint.fmpq(0)] * N for _ in range(N)]
        for i in range(N):
            bi = [(a + 1, basis[i][a]) for a in range(M) if basis[i][a] != 0]
            for j in range(i, N):
                bj = [(b + 1, basis[j][b]) for b in range(M) if basis[j][b] != 0]
                s = flint.fmpq(0)
                for a, ca in bi:
                    for b, cb in bj:
                        s += flint.fmpq(ca * cb) * H[a * b - 1]
                R[i][j] = s
                R[j][i] = s

        # Exact affine determinant det(B*x - R) where B_{00}=1, others 0
        # Wait: since basis[0] = e_1 has sum = 1 and basis[1..N-1] have sum = 0:
        # B has ONLY B_{0,0} = 1! So det(B*gamma - R) = (-1)^N det(R) + (-1)^{N-1} det(R_{1..N-1}) * gamma!
        R_mat = flint.fmpq_mat(N, N, [R[i][j] for i in range(N) for j in range(N)])
        R_sub = flint.fmpq_mat(N - 1, N - 1, [R[i][j] for i in range(1, N) for j in range(1, N)])
        det_R = R_mat.det()
        det_sub = R_sub.det()
        # Linear form: det_sub * gamma - det_R (up to sign)
        c1 = det_sub
        c0 = -det_R
        den_lin = math.lcm(int(c1.q), int(c0.q))
        A_int = int(c1.p) * (den_lin // int(c1.q))
        B_int = int(c0.p) * (den_lin // int(c0.q))
        g_int = math.gcd(abs(A_int), abs(B_int))
        A_prim, B_prim = A_int // g_int, B_int // g_int
        val_raw = mp.mpf(int(c1.p)) / mp.mpf(int(c1.q)) * mp.euler + mp.mpf(int(c0.p)) / mp.mpf(int(c0.q))
        val_prim = mp.mpf(A_prim) * mp.euler + mp.mpf(B_prim)
        log_den_lin = math.log(den_lin)
        log_den_prim = math.log(den_lin) - math.log(g_int)
        log_val_raw = float(mp.log(abs(val_raw)))
        log_val_prim = float(mp.log(abs(val_prim)))
        print(f"  Raw det_sub*gamma - det_R: log|raw|={log_val_raw:+9.2f}, log(den)={log_den_lin:8.2f}, log(gcd)={math.log(g_int):8.2f}")
        print(f"  PRIMITIVE A*gamma + B:     log|prim|={log_val_prim:+9.2f}, log|A|={math.log(abs(A_prim)):8.2f}, ratio D/L={-log_val_raw/log_den_prim:.4f}")

        # Now check EXACT F_p-rank of leading polar matrix p * R mod p for primes p in (M/2, M^2)
        ps_all = primes_up_to(M * M - 1)
        sum_rank_logp = 0.0
        sum_vp_den_logp = 0.0
        sum_vp_prim_logp = 0.0
        sample_lines = []
        for p in ps_all:
            # Compute min valuation across entries of R
            min_v = min(v_p_fmpq(R[i][j], p) for i in range(N) for j in range(N))
            # Leading polar matrix p^{-min_v} * R mod p (when min_v < 0)
            rk = 0
            if min_v < 0:
                p_pow = p ** (-min_v)
                mod_mat = []
                for i in range(N):
                    row = []
                    for j in range(N):
                        val_q = R[i][j] * flint.fmpz(p_pow)
                        num = int(val_q.p) % p
                        den = int(val_q.q) % p
                        row.append((num * pow(den, p - 2, p)) % p)
                    mod_mat.append(row)
                rk = fp_rank(mod_mat, p)
            # Actual pole order in det_sub and det_R
            v_den = max(0, -min(v_p_fmpq(c1, p), v_p_fmpq(c0, p)))
            v_prim = max(0, v_den - v_p_int(g_int, p))
            sum_rank_logp += rk * math.log(p)
            sum_vp_den_logp += v_den * math.log(p)
            sum_vp_prim_logp += v_prim * math.log(p)
            if p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 71, 101, 137, 199, 311, 401, 503):
                # Also compare raw stairstep 1_{ab > p} rank on 1..M
                raw_rk = fp_rank([[1 if a * b > p else 0 for b in range(1, M + 1)] for a in range(1, M + 1)], p)
                sample_lines.append(f"    p={p:3d} (p/M^2={p/(M*M):.2f}): min_v={min_v:2d} | raw_1_{{ab>p}}_rk={raw_rk:2d}/{M} | MLC_lead_rk={rk:2d}/{N} | actual_v_den={v_den:2d} | prim_v={v_prim:2d}")
        print("  Prime-by-prime F_p-rank & actual determinant pole order:")
        for s in sample_lines[:14]:
            print(s)
        print(f"  TOTALS: sum(lead_rk*ln p)={sum_rank_logp:.2f} | sum(v_den*ln p)={sum_vp_den_logp:.2f} | sum(v_prim*ln p)={sum_vp_prim_logp:.2f} | N^2={N*N}, M^3={M**3}")

    # 2. Test WEIGHTED / SMOOTHED multiplicative kernels:
    #    (a) Binet-shifted kernel: H_{ab-1} + 1/(2ab) = gamma + ln(ab) - Binet(ab)
    #        (cancels O(1/n) Euler-Maclaurin term!)
    #    (b) Order-2 EM-shifted kernel: H_{ab-1} + 1/(2ab) - 1/(12 (ab)^2)
    #    (c) Weighted Dirichlet basis: c_{i,a} = a * c^0_{i,a} or c_{i,a} / a (s=1 vs s=2 shift)
    print("\n--- Testing Weighted / Euler-Maclaurin-Shifted Multiplicative Kernels (M = 16) ---")
    M = 16
    basis = mlc_basis_1_to_M(M)
    N = len(basis)
    for label, shift_fn in [
        ("Raw H_{ab-1}", lambda n: H[n - 1]),
        ("Binet H_{ab-1} + 1/(2ab)", lambda n: H[n - 1] + flint.fmpq(1, 2 * n)),
        ("EM2 H_{ab-1} + 1/(2ab) - 1/(12(ab)^2)", lambda n: H[n - 1] + flint.fmpq(1, 2 * n) - flint.fmpq(1, 12 * n * n)),
        ("Half-shift H_{ab}", lambda n: H[n]),
    ]:
        R = [[flint.fmpq(0)] * N for _ in range(N)]
        for i in range(N):
            bi = [(a + 1, basis[i][a]) for a in range(M) if basis[i][a] != 0]
            for j in range(i, N):
                bj = [(b + 1, basis[j][b]) for b in range(M) if basis[j][b] != 0]
                s = flint.fmpq(0)
                for a, ca in bi:
                    for b, cb in bj:
                        s += flint.fmpq(ca * cb) * shift_fn(a * b)
                R[i][j] = s
                R[j][i] = s
        R_mat = flint.fmpq_mat(N, N, [R[i][j] for i in range(N) for j in range(N)])
        R_sub = flint.fmpq_mat(N - 1, N - 1, [R[i][j] for i in range(1, N) for j in range(1, N)])
        c1, c0 = R_sub.det(), -R_mat.det()
        den_lin = math.lcm(int(c1.q), int(c0.q))
        A_int = int(c1.p) * (den_lin // int(c1.q))
        B_int = int(c0.p) * (den_lin // int(c0.q))
        g_int = math.gcd(abs(A_int), abs(B_int))
        val_raw = mp.mpf(int(c1.p)) / mp.mpf(int(c1.q)) * mp.euler + mp.mpf(int(c0.p)) / mp.mpf(int(c0.q))
        val_prim = mp.mpf(A_int // g_int) * mp.euler + mp.mpf(B_int // g_int)
        # Count primes p > M with pole order > 0
        big_pole_sum = sum(max(0, -min(v_p_fmpq(c1, p), v_p_fmpq(c0, p)) - v_p_int(g_int, p)) * math.log(p)
                           for p in primes_up_to(M * M - 1) if p > M)
        print(f"  {label:38s} | log|raw|={float(mp.log(abs(val_raw))):+8.2f} | log(den_p)={math.log(den_lin)-math.log(g_int):7.2f} | big_p(>M)_cost={big_pole_sum:7.2f} | log|prim|={float(mp.log(abs(val_prim))):+8.2f}")


# ==============================================================================
# PROBE 26-B: S-ARITHMETIC LOCAL LOG SIEVE VS BAKER-MATVEEV-WALDSCHMIDT
# ==============================================================================
def probe_26_B():
    print("\n" + "=" * 88)
    print("PROBE 26-B: S-ARITHMETIC LOCAL LOG SIEVE (RETAINING S = {2}, {2,3}, {2,3,5}) VS BAKER")
    print("=" * 88)

    # 1. 1D Stieltjes K(x) on [0,1]: int_0^1 x^m K(x) dx = gamma - H_m + ln(m+1), m = 0..d.
    #    Relax MLC by keeping primes in S. For each S, find the L^2-optimal polynomial (minimizing int_0^1 P(x)^2 dx
    #    subject to MLC_{p not in S} and A = sum c_m != 0, or LLL-short vector in lattice!)
    #    Measure exact ratio:  R = -log|Lambda| / log(H_cleared),  where Lambda = d_d * int_0^1 P(x) K(x) dx.
    #    Remember: to beat Baker's C(S) > 10^7, we would need R -> +infinity (superlinear)!
    H = [flint.fmpq(0)] * 60
    for k in range(1, 60):
        H[k] = H[k - 1] + flint.fmpq(1, k)

    for S_name, keep_S in [("S = empty (pure gamma)", ()), ("S = {2}", (2,)), ("S = {2,3}", (2, 3)), ("S = {2,3,5}", (2, 3, 5))]:
        print(f"\n--- 1D Stieltjes K(x) with {S_name} ---")
        for d in [8, 12, 16, 20, 24]:
            # Build exact integer basis of MLC_{p not in S} on m = 0..d (m+1 in 1..d+1)
            M = d + 1
            ps = [p for p in primes_up_to(M) if p not in keep_S]
            if ps:
                rows = [[v_p_int(a, p) for a in range(1, M + 1)] for p in ps]
                mat = flint.fmpz_mat(len(rows), M, [x for r in rows for x in r])
                null_mat, r = mat.nullspace()
                B = [[int(null_mat[row, col]) for row in range(M)] for col in range(r)]
            else:
                B = [[1 if i == j else 0 for j in range(M)] for i in range(M)]
                r = M
            # Use Hilbert-matrix L^2 projection (Gram matrix G_{uv} = int_0^1 P_u(x) P_v(x) dx)
            # to find the EXACT L^2-smallest polynomial with sum c_m = 1 (normalized to integer!)
            # Actually let's use mpmath to find the exact minimum-L^2-norm vector with sum c_m = 1,
            # then round / LLL-reduce in integer basis B!
            G_mp = mp.matrix(r, r)
            s_vec = mp.matrix(r, 1)
            for u in range(r):
                s_vec[u] = mp.mpf(sum(B[u]))
                for v in range(u, r):
                    val = mp.mpf(0)
                    for i in range(M):
                        if B[u][i] == 0: continue
                        for j in range(M):
                            if B[v][j] == 0: continue
                            val += mp.mpf(B[u][i] * B[v][j]) / mp.mpf(i + j + 1)
                    G_mp[u, v] = val
                    G_mp[v, u] = val
            # Solve G * w = s_vec (exact continuous L^2 minimum subject to sum c_m = 1!)
            w = mp.lu_solve(G_mp, s_vec)
            # Scale so min L^2 norm corresponds to integer vector (via LLL on [scale*eval, coeffs])
            # Better: compute CONTINUOUS best possible decay ratio BEFORE rounding!
            # Scale w so sum c_m = 1:
            norm_s = (s_vec.T * w)[0]
            w = w / norm_s
            c_real = [sum(w[u] * B[u][m] for u in range(r)) for m in range(M)]
            # Exact L^2 norm of P(x)
            l2_norm = mp.sqrt((w.T * G_mp * w)[0])
            # Exact integral I(P) = sum c_m (gamma - H_m + ln(m+1))
            I_val = mp.mpf(0)
            for m in range(M):
                hm = mp.mpf(int(H[m].p)) / mp.mpf(int(H[m].q))
                I_val += c_real[m] * (mp.euler - hm + mp.log(m + 1))
            # Clearing denominator d_d = lcm(1..d)
            dd = 1
            for k in range(1, d + 1):
                dd = math.lcm(dd, k)
            # Height of cleared integer coefficients if scaled by ~1 (continuous lower bound on height is max(|c_m|*d_d))
            max_coeff = max(abs(x) for x in c_real)
            log_H_eff = float(mp.log(max_coeff * dd))
            log_I_cleared = float(mp.log(abs(I_val) * dd))
            ratio = -log_I_cleared / log_H_eff if log_H_eff > 0 else 0.0
            print(f"  d={d:2d} (rank={r:2d}/{M:2d}): log|I|={float(mp.log(abs(I_val))):+8.2f} | log(d_d)={math.log(dd):6.2f} | log|d_d*I|={log_I_cleared:+8.2f} | log(H_eff)={log_H_eff:7.2f} | ratio(-log|L|/log H)={ratio:+.4f}")

    # 2. 2D Sondow integral with S-relaxed ln-elimination:
    #    Fix P(x) = x^n (1-x)^n, degree 2n. Solve Q(y) (deg 2n) killing beta_m ONLY for m having a prime factor not in S!
    print("\n--- 2D Sondow I(P, Q) with P(x)=x^n(1-x)^n and S-relaxed beta_m=0 ---")
    for n in [4, 6, 8]:
        d = 2 * n
        P = [0] * (d + 1)
        for k in range(n + 1):
            P[n + k] = ((-1) ** k) * math.comb(n, k)
        # Compute exact beta_m(P, y^j) = sum_{i+j=m} ... wait:
        # From Sondow: int_0^1 int_0^1 x^i y^j / ((1-xy)(-ln(xy))) dx dy:
        # For i == j: gamma - H_i + ln(i+1) -> alpha = 1, beta_i = 1 (Wait: ln(i+1)!)
        # Wait: exact Sondow formula for I_{i,j} = int_0^1 int_0^1 x^i y^j / ((1-xy)(-ln(xy))) dx dy:
        # Using 1/(-ln(xy)) = int_0^infty (xy)^t dt and 1/(1-xy) = sum_{k>=0} (xy)^k:
        # I_{i,j} = sum_{k>=0} int_0^infty dt / ((i+k+1+t)(j+k+1+t))
        # For i = j: sum_{k>=0} 1/(i+k+1) -> diverges unless P(1)Q(1)=0!
        # Specifically for P(1)=0 or Q(1)=0:
        # For i != j: 1/((i+k+1+t)(j+k+1+t)) = (1/(j-i)) (1/(i+k+1+t) - 1/(j+k+1+t))
        # Integrating t from 0 to infty: (1/(j-i)) ln((j+k+1)/(i+k+1))!
        # Wait: summing over k=0..N:
        # sum_{k=0}^N ln((j+k+1)/(i+k+1)) = sum_{m=i+1}^j (ln(N+m+1) - ln(m))  (for j > i)
        # So the FINITE ln-part is -(1/(j-i)) sum_{m=i+1}^j ln(m)  (for j > i), and symmetric for i > j!
        # Let's build the exact matrix of ln(p) coefficients for each prime p <= d+1 as a linear functional of Q = (q_0..q_d)!
        # Note: for i == j, int_0^infty 1/(i+k+1+t)^2 dt = 1/(i+k+1) = sum_{k=0}^N 1/(i+k+1) = ln(N) + gamma - H_i (NO ln(p)!).
        # Let's verify P(1) = 0 (true since (1-x)^n vanishes at x=1!).
        # For each j in 0..d and each prime p <= d: coeff of ln(p) in I(P, y^j):
        ps_all = primes_up_to(d)
        def ln_p_coeff_for_j(j, p):
            s = flint.fmpq(0)
            for i in range(d + 1):
                if P[i] == 0 or i == j:
                    continue
                lo, hi = (i, j) if i < j else (j, i)
                # -(1/(hi - lo)) * sum_{m = lo+1}^{hi} v_p(m)
                vp_sum = sum(v_p_int(m, p) for m in range(lo + 1, hi + 1))
                s -= flint.fmpq(P[i] * vp_sum, hi - lo)
            return s

        for S_name, keep_S in [("S=empty", ()), ("S={2}", (2,)), ("S={2,3}", (2, 3))]:
            ps_kill = [p for p in ps_all if p not in keep_S]
            # Constraints on Q = (q_0..q_d): Q(1) = 0, and ln_p_coeff(Q) = 0 for p in ps_kill.
            # Clear row denominators to fmpz_mat
            q_rows = [[flint.fmpq(1)] * (d + 1)]
            for p in ps_kill:
                q_rows.append([ln_p_coeff_for_j(j, p) for j in range(d + 1)])
            z_rows = []
            for row in q_rows:
                lcm_r = 1
                for x in row:
                    lcm_r = math.lcm(lcm_r, int(x.q))
                z_rows.append([int(x.p) * (lcm_r // int(x.q)) for x in row])
            mat = flint.fmpz_mat(len(z_rows), d + 1, [x for r in z_rows for x in r])
            null_mat, r_null = mat.nullspace()
            if r_null == 0:
                print(f"  n={n} (d={d:2d}) {S_name:8s}: nullity = 0")
                continue
            # Also require non-zero gamma coeff! Check gamma coeff for each Q basis vector:
            # Recall gamma coeff of I(P, y^j) = P[j]! Wait: for i=j, H_{N+i}-H_i has gamma coeff 1,
            # while for i!=j, (1/(j-i)) sum_{m=i+1}^j ln(N+m+1) has NO gamma!
            # So gamma coeff of I(P, Q) is sum_{j=0}^d P[j] Q[j]!!
            # Let's check exact numerical integral I(P, Q) for the LLL-reduced basis vector with nonzero gamma coeff!
            # Build exact vector of gamma coeffs and L^2 norm on [0,1] for Q
            Q_basis = [[int(null_mat[row, col]) for row in range(d + 1)] for col in range(r_null)]
            # Pick best combination minimizing sup/L2 of Q(y) subject to gamma_coeff = 1 (continuous lower bound)
            G_mp = mp.matrix(r_null, r_null)
            g_vec = mp.matrix(r_null, 1)
            for u in range(r_null):
                g_vec[u] = mp.mpf(sum(P[j] * Q_basis[u][j] for j in range(d + 1)))
                for v in range(u, r_null):
                    val = mp.mpf(0)
                    for j1 in range(d + 1):
                        if Q_basis[u][j1] == 0: continue
                        for j2 in range(d + 1):
                            if Q_basis[v][j2] == 0: continue
                            val += mp.mpf(Q_basis[u][j1] * Q_basis[v][j2]) / mp.mpf(j1 + j2 + 1)
                    G_mp[u, v] = val
                    G_mp[v, u] = val
            if all(abs(g_vec[u]) < mp.mpf('1e-50') for u in range(r_null)):
                print(f"  n={n} (d={d:2d}) {S_name:8s}: nullity={r_null}, ALL gamma_coeff = 0!")
                continue
            w = mp.lu_solve(G_mp, g_vec)
            w = w / (g_vec.T * w)[0]
            Q_real = [sum(w[u] * Q_basis[u][j] for u in range(r_null)) for j in range(d + 1)]
            # Exact value of I(P, Q):
            # I(P, Q) = sum_i P[i] Q[i] (gamma - H_i) - sum_{i!=j} P[i] Q[j] / (j-i) * sum_{m=min+1}^{max} ln(m)
            I_val = mp.mpf(0)
            for i in range(d + 1):
                if P[i] == 0: continue
                hm = mp.mpf(int(H[i].p)) / mp.mpf(int(H[i].q))
                I_val += mp.mpf(P[i]) * Q_real[i] * (mp.euler - hm)
                for j in range(d + 1):
                    if i == j: continue
                    lo, hi = (i, j) if i < j else (j, i)
                    ln_s = sum(mp.log(m) for m in range(lo + 1, hi + 1))
                    I_val -= mp.mpf(P[i]) * Q_real[j] * ln_s / mp.mpf(hi - lo)
            dd = 1
            for k in range(1, d + 1):
                dd = math.lcm(dd, k)
            # Note: denominators from 1/(hi-lo) also divide d_d!
            H_eff = max(abs(x) for x in Q_real) * (2 ** d) * dd
            log_I_cl = float(mp.log(abs(I_val) * dd))
            log_H = float(mp.log(H_eff))
            print(f"  n={n} (d={d:2d}) {S_name:8s}: nullity={r_null:2d} | log|I|={float(mp.log(abs(I_val))):+8.2f} | log|d_d*I|={log_I_cl:+8.2f} | log(H)={log_H:7.2f} | ratio={-log_I_cl/log_H:+.4f}")


# ==============================================================================
# PROBE 26-C: MULTIVARIATE 1/Gamma(1+z) LAURENT DETERMINANT & HABIRO q -> 1
# ==============================================================================
def probe_26_C():
    print("\n" + "=" * 88)
    print("PROBE 26-C1: MULTIVARIATE / NEGATIVE-ZERO LAURENT INTERPOLATION ON g(z) = 1/Gamma(1+z)")
    print("=" * 88)
    # Test g(z) = 1/Gamma(1+z):
    # - At positive integers k >= 0: g(k) = 1/k!
    # - At negative integers -m (m >= 1): g(-m) = 0, AND g'(-m) = (-1)^m * (m-1)! (INTEGER!! NO DENOMINATOR!!)
    # WAIT A SECOND!! CHECK THAT!!
    # g(z) = 1/Gamma(1+z) = sin(pi z)/(pi z) * Gamma(1-z)!
    # At z = -m (m >= 1):
    #   g(-m) = 0,
    #   g'(-m) = lim_{z -> -m} (sin(pi z)/(pi z(z+m))) * Gamma(1-z) = ((-1)^m / (-m)) * m! = (-1)^{m-1} (m-1)!  (PURE INTEGER!)
    #   g''(-m) = 2 (-1)^{m-1} (m-1)! * (H_{m-1} - gamma - 1/m)  <-- CONTAINS GAMMA WITH INTEGER WEIGHT (m-1)! AND HARMONIC DENOMINATOR d_{m-1} ONLY (NOT m! DENOMINATOR)!!
    # HOLD EVERYTHING!! LET'S VERIFY g'(-m) AND g''(-m) TO 80 DIGITS RIGHT NOW!!
    print("  Checking exact derivatives of g(z) = 1/Gamma(1+z) at negative integers z = -m:")
    for m in [1, 2, 3, 4, 5]:
        def g_fn(z):
            return mp.rgamma(1 + z)
        g0 = g_fn(mp.mpf(-m))
        g1 = mp.diff(g_fn, mp.mpf(-m), 1)
        g2 = mp.diff(g_fn, mp.mpf(-m), 2)
        g1_exact = ((-1) ** (m - 1)) * math.factorial(m - 1)
        Hm_1 = sum(mp.mpf(1) / k for k in range(1, m))
        # Check formula for g''(-m):
        # g(z) = (sin(pi z)/(pi z)) * Gamma(1-z). Put z = -m + eps:
        # sin(pi(-m+eps))/(pi(-m+eps)) = (-1)^m sin(pi eps)/(pi(-m+eps))
        #   = (-1)^{m-1}/m * (eps - pi^2/6 eps^3 + ...) * (1 + eps/m + eps^2/m^2 + ...)
        #   = (-1)^{m-1}/m * (eps + eps^2/m + ...)
        # Gamma(1 + m - eps) = m! * (1 - psi(m+1) eps + ...) = m! * (1 - (H_m - gamma) eps + ...)
        # Product = (-1)^{m-1} (m-1)! * (eps + (1/m - H_m + gamma) eps^2 + ...)
        #         = (-1)^{m-1} (m-1)! * (eps + (gamma - H_{m-1}) eps^2 + ...)
        # So g''(-m) = 2 * (-1)^{m-1} (m-1)! * (gamma - H_{m-1})!!
        g2_exact = 2 * g1_exact * (mp.euler - Hm_1)
        print(f"    m={m}: g(-m)={mp.nstr(g0, 4)}, |g'(-m) - exact|={mp.nstr(abs(g1 - g1_exact), 4)}, |g''(-m) - 2(-1)^{{m-1}}(m-1)!(gamma-H_{{m-1}})|={mp.nstr(abs(g2 - g2_exact), 4)}")

    # NOW TEST THE INTERPOLATION DETERMINANT USING NEGATIVE INTEGERS z = -1, ..., -M
    # (where g(-m) = 0, g'(-m) = (-1)^{m-1}(m-1)!, g''(-m) = 2(-1)^{m-1}(m-1)!(gamma - H_{m-1})!)
    # AND/OR Hermite interpolation of g(z) at {-M, ..., -1, 0, 1, ..., L}:
    # Wait: if we interpolate F(z) = sum_{a=0}^{A-1} sum_{b=0}^{B-1} c_{a,b} z^a g(z)^b
    # at negative integers z = -1, ..., -M with multiplicity 2 (or 3) vs positive integers z = 0, ..., L:
    # Check Bost-Charles / Laurent determinant size!
    # Wait: for linear Hermite interpolation of g(z) at nodes z_0 = -1, ..., -M (multiplicity 2, giving g'(-m) in Z, g''(-m) in Z*gamma + Q)
    # and z = 0, 1, ..., L (multiplicity 1, giving g(k) = 1/k!):
    # Let's compute the EXACT divided difference [ -M, -M, ..., -1, -1, 0, 1, ..., L ] of g(z)!
    print("\n  Testing Hermite divided difference of g(z) = 1/Gamma(1+z) mixing negative & positive integers:")
    print("  Note: at z = -m (mult 3), g(-m)=0, g'(-m) in Z, g''(-m) = 2(-1)^{m-1}(m-1)!(gamma - H_{m-1})!")
    print("  Wait: in a 1D divided difference with nodes -1..-M (mult 3) and 0..L (mult 1):")
    print("  Let's compute the EXACT linear form A*gamma + B from [ -M^{(3)}, ..., -1^{(3)}, 0, ..., L ] g(z)!")
    H_f = [flint.fmpq(0)] * 60
    for k in range(1, 60):
        H_f[k] = H_f[k - 1] + flint.fmpq(1, k)

    for (M_neg, L_pos) in [(2, 4), (3, 6), (4, 8), (5, 10), (6, 12), (8, 16), (6, 0), (10, 0), (14, 0)]:
        # Nodes: each -m (m=1..M_neg) has multiplicity 3 -> Taylor coeff at -m:
        #   c0 = 0, c1 = (-1)^{m-1}(m-1)!, c2 = (-1)^{m-1}(m-1)! (gamma - H_{m-1})
        # Each k (k=0..L_pos) has multiplicity 1 -> c0 = 1/k!
        # Divided difference = sum_{poles} Res_{z=node} g(z) / prod(z - node_i)
        # Compute exact A_coeff (of gamma) and B_coeff (rational) as fmpq!
        def poly_mul(p1, p2):
            res = [flint.fmpq(0)] * (len(p1) + len(p2) - 1)
            for i, a in enumerate(p1):
                for j, b in enumerate(p2):
                    res[i + j] += a * b
            return res

        # Build W(z) = prod_{m=1}^{M_neg} (z + m)^3 * prod_{k=0}^{L_pos} (z - k)
        # Residue at z = k (simple pole): (1/k!) / W'(k)
        # Residue at z = -m (triple pole): coeff of eps^2 in g(-m+eps) / W_m(-m+eps)
        # where W_m(z) = W(z)/(z+m)^3.
        # Since g(-m+eps) = s_m * eps + s_m*(gamma - H_{m-1}) * eps^2 + O(eps^3),
        # let 1/W_m(-m+eps) = u0 + u1*eps + O(eps^2) where u0 = 1/W_m(-m), u1 = -W_m'(-m)/W_m(-m)^2.
        # Then coeff of eps^2 is:  s_m*(gamma - H_{m-1})*u0 + s_m*u1 !!
        A_gam = flint.fmpq(0)
        B_rat = flint.fmpq(0)
        for m in range(1, M_neg + 1):
            # Evaluate W_m(-m) and W_m'(-m)
            # W_m(z) = prod_{j=1..M_neg, j!=m} (z+j)^3 * prod_{k=0..L_pos} (z-k)
            val = flint.fmpq(1)
            log_deriv = flint.fmpq(0)
            for j in range(1, M_neg + 1):
                if j == m: continue
                diff = flint.fmpq(j - m)
                val *= diff ** 3
                log_deriv += flint.fmpq(3) / diff
            for k in range(0, L_pos + 1):
                diff = flint.fmpq(-m - k)
                val *= diff
                log_deriv += flint.fmpq(1) / diff
            u0 = flint.fmpq(1) / val
            u1 = -log_deriv / val
            sm = flint.fmpq(((-1) ** (m - 1)) * math.factorial(m - 1))
            A_gam += sm * u0
            B_rat += sm * (-H_f[m - 1] * u0 + u1)
        for k in range(0, L_pos + 1):
            val = flint.fmpq(1)
            for j in range(1, M_neg + 1):
                val *= flint.fmpq(k + j) ** 3
            for j in range(0, L_pos + 1):
                if j == k: continue
                val *= flint.fmpq(k - j)
            B_rat += flint.fmpq(1, math.factorial(k)) / val

        den = math.lcm(int(A_gam.q), int(B_rat.q))
        Ai = int(A_gam.p) * (den // int(A_gam.q))
        Bi = int(B_rat.p) * (den // int(B_rat.q))
        gi = math.gcd(abs(Ai), abs(Bi))
        Ap, Bp = Ai // gi, Bi // gi
        dd_val = mp.mpf(int(A_gam.p)) / mp.mpf(int(A_gam.q)) * mp.euler + mp.mpf(int(B_rat.p)) / mp.mpf(int(B_rat.q))
        prim_val = mp.mpf(Ap) * mp.euler + mp.mpf(Bp)
        print(f"    (M_neg={M_neg:2d}, L_pos={L_pos:2d}) deg={3*M_neg+L_pos:2d} | log|DD|={float(mp.log(abs(dd_val))):+8.2f} | log(den_p)={math.log(den)-math.log(gi):7.2f} | log|prim|={float(mp.log(abs(prim_val))):+8.2f}")

    # Test Laurent bivariate determinant with g(z)^b vanishing to order b at negative integers!
    # Wait: for F(z) = sum_{a<A, b<B} c_{a,b} z^a g(z)^b:
    # At z = 0: g(z)^b = 1 + b*gamma*z + ...
    # At z = -m (m >= 1): g(z)^b vanishes to order b, with leading term (g'(-m))^b (z+m)^b = ((-1)^{m-1}(m-1)!)^b (z+m)^b!
    # At z = k (k >= 1): g(k)^b = 1/(k!)^b!
    # Check Bost-Charles / Laurent slope of the 2D exponent balance!
    # On a disk |z| <= R: max |g(z)| ~ R^R e^{-R} (Wait: |1/Gamma(1+z)| on |z|=R attains exp(R ln R - R + pi/2 R) along negative real axis!!).
    # That's the KILLER growth of 1/Gamma(1+z): for z = -R + i/2, |1/Gamma(1+z)| ~ |Gamma(R)| ~ R^R e^{-R}!!
    print("\n  Checking exact Archimedean growth of |1/Gamma(1+z)| on circle |z| = R (Cauchy/Jensen bound):")
    for R in [5, 10, 20, 40]:
        # Sample angles on |z| = R
        mx = max(abs(mp.rgamma(1 + R * mp.exp(1j * 2 * mp.pi * k / 200))) for k in range(200))
        log_mx = float(mp.log(mx))
        print(f"    R={R:2d}: max_{{|z|=R}} log|1/Gamma(1+z)| = {log_mx:8.2f}  vs  R*ln(R) = {R*math.log(R):8.2f}  (ratio = {log_mx/(R*math.log(R)):.4f})")

    print("\n" + "=" * 88)
    print("PROBE 26-C2: HABIRO-RING CYCLOTOMIC RADIAL DEGENERATION q -> 1 OF gamma_q")
    print("=" * 88)
    # 1. Compare deg(D_N(q)) = sum_{d=2}^N phi(d) vs log(D_N(1)) = log(lcm(1..N))
    def phi(n):
        res = n
        x = n
        p = 2
        while p * p <= x:
            if x % p == 0:
                while x % p == 0:
                    x //= p
                res -= res // p
            p += 1
        if x > 1:
            res -= res // x
        return res

    print("  Cyclotomic LCM D_N(q) = prod_{d=2}^N Phi_d(q): degree in q vs value at q = 1:")
    for N in [10, 20, 40, 80]:
        deg_D = sum(phi(d) for d in range(2, N + 1))
        val_D1 = 1
        for k in range(1, N + 1):
            val_D1 = math.lcm(val_D1, k)
        print(f"    N={N:2d}: deg D_N(q) = {deg_D:4d} (~ 0.304*N^2 = {3/(math.pi**2)*N*N:6.1f}) | log D_N(1) = {math.log(val_D1):6.2f} (~ N)")

    # 2. Check the EXACT radial asymptotics of gamma_q^pure = (1-q)L(q) + ln(1-q) as q = 1 - eps -> 1^-
    #    AND t*L(e^{-t}) + ln(t) as t -> 0^+!
    print("\n  Radial behavior as q = e^{-t} -> 1^- (checking whether t*ln(t) vanishes & asymptotic divergence):")
    for t_str in ["1e-1", "1e-2", "1e-3", "1e-4"]:
        t = mp.mpf(t_str)
        q = mp.exp(-t)
        # Compute L(q) = sum_{k>=1} q^k / (1 - q^k) accurately via Lambert series / Clausen acceleration:
        # L(q) = sum_{n>=1} q^{n^2} (1 + q^n)/(1 - q^n)
        Lq = mp.mpf(0)
        n = 1
        while True:
            qn = q ** n
            term = (q ** (n * n)) * (1 + qn) / (1 - qn)
            Lq += term
            if abs(term) < mp.mpf('1e-60'):
                break
            n += 1
        g_pure = (1 - q) * Lq + mp.log(1 - q)
        g_exp = t * Lq + mp.log(t)
        # Check residual of g_pure - gamma vs (1/2) t ln(t)!
        # Wait: (1 - e^{-t}) L(e^{-t}) + ln(1 - e^{-t})
        #   = (t - t^2/2 + ...) * ((gamma - ln t)/t + 1/4 + ...) + (ln t - t/2 + ...)
        #   = gamma - ln t + t/4 - (t/2)(gamma - ln t) + ln t - t/2 + O(t^2 ln t)
        #   = gamma + (1/2) t ln(t) - (gamma/2 + 1/4) t + O(t^2 ln t)!!
        pred_pure = mp.euler + mp.mpf('0.5') * t * mp.log(t) - (mp.euler / 2 + mp.mpf('0.25')) * t
        pred_exp = mp.euler + mp.mpf('0.25') * t - (mp.bernoulli(2) ** 2) / (2 * 2) * (t ** 2)
        print(f"    t={t_str:4s}: gamma_q^pure - gamma = {mp.nstr(g_pure - mp.euler, 6):>14s} | err vs +0.5*t*ln(t) = {mp.nstr(abs(g_pure - pred_pure), 4)} | t*L(e^-t)+ln(t)-gamma-t/4 = {mp.nstr(g_exp - mp.euler - t/4, 6)}")

    # 3. Check natural boundary at roots of unity q = e^{2*pi*i/m} * e^{-t} (e.g. m = 2, 3, 4):
    print("\n  Natural boundary check at primitive roots of unity q = exp(2*pi*i/m - t), t = 1e-3:")
    t = mp.mpf('1e-3')
    for m in [2, 3, 4, 5]:
        q = mp.exp(2j * mp.pi / m - t)
        # L(q) = sum_{n=1}^{8000} q^n / (1 - q^n)
        Lq = sum(q**n / (1 - q**n) for n in range(1, 15000))
        # Notice multiples of m give q^{mk} = e^{-mkt}, contributing (1/m) L(e^{-mt}) ~ (1/(m^2 t)) * (-ln(mt) + gamma)!
        asymp = (-mp.log(m * t) + mp.euler) / (m * m * t)
        print(f"    m={m} (zeta_{m}): Re(L(zeta_m e^-t)) = {mp.nstr(mp.re(Lq), 8):>12s} | predicted 1/(m^2 t)*(-ln(mt)+gamma) = {mp.nstr(asymp, 8):>12s} | POLE + LOG SINGULARITY!")


if __name__ == "__main__":
    probe_26_A()
    probe_26_B()
    probe_26_C()
