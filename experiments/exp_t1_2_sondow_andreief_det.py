"""
Phase 1 — Experiment T1-2:
2D Sondow Log-Killed Andreief Determinants D_N(gamma) = d_{d+m}^N det[I(f_i * g_j)] in Z[gamma]
=================================================================================================
Tests the OpenAI / Fauzan / Litsey determinantal paradigm directly on compact-support 2D Sondow:
  - Fix N test polynomials g_1(x,y), ..., g_N(x,y) of bidegree <= (m, m).
  - Form the exact linear subspace:
      F_d(g_1..g_N) = { f in Z[x,y]_{<=(d,d)}^{sym} : coeff_{ln p}(I(f * g_j)) = 0
                        for ALL primes p <= d+m+1 and ALL j = 1..N }.
  - Run exact L^2([0,1]^2)-metric LLL on F_d(g_1..g_N) (NEVER seeing gamma!) to get short f_1..f_N.
  - Assemble the exact N x N matrix M_{i,j}(gamma) = d_{d+m} * I(f_i * g_j) in Z[gamma] (deg <= 1),
    compute EXACT determinant D_N(gamma) in Z[gamma] (deg <= N), extract exact integer content
    cont = gcd(coeffs of D_N), and check:
      1. Extra p-adic content cancellation log(cont) / N!
      2. Normalized value (1/N) * log|D_N_prim(gamma)| and analytic Hadamard bound!
      3. Non-vanishing (degree in gamma, whether D_N(gamma) != 0)!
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


def poly_det_fmpz_poly(M_linear):
    """
    Exact determinant of an N x N matrix of linear polynomials a*X + b in Z[X]
    using flint.fmpz_poly (or Bareiss / Lagrange interpolation over Z).
    Lagrange interpolation at X = 0, 1, ..., N using exact flint.fmpz_mat.det() is exact and instant!
    Wait: for N <= 10, exact determinant via flint.fmpq_poly or evaluation at 0..N + exact Vandermonde solve!
    Even cleaner: use flint.fmpz_poly directly with cofactor / Berkowitz or Bareiss!
    Wait: flint has fmpz_poly! Let's use evaluation at x = 0..N with exact fmpq_mat Vandermonde solve!
    """
    N = len(M_linear)
    # Evaluate det(A * x + B) at x = 0, 1, ..., N
    vals = []
    for x in range(N + 1):
        mat = flint.fmpz_mat([[M_linear[i][j][0] * x + M_linear[i][j][1] for j in range(N)] for i in range(N)])
        vals.append(int(mat.det()))
    # Newton forward differences -> exact polynomial coefficients in Z[X]!
    # p(x) = sum_{k=0}^N (Delta^k f(0) / k!) * x(x-1)...(x-k+1)
    # Since p(x) in Z[X], Newton coeffs are exact Fractions and final standard coeffs are exact ints!
    diffs = list(vals)
    newton = [Fraction(diffs[0])]
    fact = 1
    for k in range(1, N + 1):
        diffs = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
        fact *= k
        newton.append(Fraction(diffs[0], fact))
    # Convert Newton basis to standard monomial basis c[0] + c[1]*X + ... + c[N]*X^N
    coeffs = [Fraction(0)] * (N + 1)
    basis = [Fraction(1)]  # falling factorial x(x-1)...(x-k+1)
    for k in range(N + 1):
        ck = newton[k]
        for j, bj in enumerate(basis):
            coeffs[j] += ck * bj
        # multiply basis by (x - k)
        new_b = [Fraction(0)] * (len(basis) + 1)
        for j, bj in enumerate(basis):
            new_b[j + 1] += bj
            new_b[j] -= k * bj
        basis = new_b
    int_coeffs = []
    for c in coeffs:
        assert c.denominator == 1
        int_coeffs.append(int(c.numerator))
    return int_coeffs


def run_andreief_experiment():
    print("==============================================================================================================")
    print("EXPERIMENT T1-2: 2D SONDOW LOG-KILLED ANDREIEF DETERMINANTS D_N(gamma) = d_{d+m}^N det[I(f_i * g_j)]")
    print("==============================================================================================================")

    # Test with g_j(x,y) = (xy)^{j-1} (m = N-1) and g_j(x,y) = x^{j-1}(1-x)^{m-(j-1)} y^{j-1}(1-y)^{m-(j-1)} (Bernstein!)
    for mode in ["bernstein_diag", "x_plus_y_powers"]:
        print(f"\n--- Test functions g_j mode: {mode} ---")
        print(f"{'d':>3} {'N':>2} {'m':>2} {'M':>4} {'R':>4} | {'deg':>3} {'log(cont)/N':>11} {'log(d_{d+m})':>12} | {'log|D_p|/N':>11} {'per_d':>8} | {'log(Had)/N':>11} {'t(s)':>5}")
        print("-" * 108)

        for d, N_list in [(10, [1, 2, 3]), (12, [1, 2, 3, 4]), (14, [1, 2, 3, 4]), (16, [1, 2, 3])]:
            for N in N_list:
                t0 = time.time()
                m = max(2, N) if mode == "bernstein_diag" else (N - 1)
                D_tot = d + m
                ps = primes_up_to(D_tot + 1)
                K = len(ps)
                D_lcm = lcm_upto(D_tot)
                H = [Fraction(0)] * (D_tot + 3)
                for k in range(1, D_tot + 3):
                    H[k] = H[k - 1] + Fraction(1, k)

                # Precompute J(a, b) up to D_tot
                n_tot = D_tot + 1
                J_r = [[Fraction(0)] * n_tot for _ in range(n_tot)]
                J_g = [[0] * n_tot for _ in range(n_tot)]
                J_l = [[{} for _ in range(n_tot)] for _ in range(n_tot)]
                for a in range(n_tot):
                    for b in range(n_tot):
                        rc, gc, ld = sondow_J_exact(a, b, ps, H)
                        J_r[a][b] = rc
                        J_g[a][b] = int(gc.numerator)
                        J_l[a][b] = ld

                # Define g_j(x,y) as list of (a, b, coeff) terms (all symmetric!)
                g_polys = []
                g_sups = []
                if mode == "x_plus_y_powers":
                    # g_j(x,y) = x^j + y^j (on xy=1 gives t^j + t^{-j}, linearly independent for all j!)
                    for j in range(N):
                        if j == 0:
                            g_polys.append([(0, 0, 1)])
                            g_sups.append(mp.mpf(1))
                        else:
                            g_polys.append([(j, 0, 1), (0, j, 1)])
                            g_sups.append(mp.mpf(2))
                else:
                    start_j = (m - N + 1) // 2
                    for idx in range(N):
                        j = start_j + idx
                        p1 = [0] * (m + 1)
                        for i in range(m - j + 1):
                            p1[j + i] = ((-1) ** i) * math.comb(m - j, i)
                        terms = []
                        for a in range(j, m + 1):
                            if p1[a]:
                                for b in range(j, m + 1):
                                    if p1[b]:
                                        terms.append((a, b, p1[a] * p1[b]))
                        g_polys.append(terms)
                        if j == 0 or j == m:
                            s1 = mp.mpf(1)
                        else:
                            pr = mp.mpf(j) / m
                            s1 = mp.power(pr, j) * mp.power(1 - pr, m - j)
                        g_sups.append(s1 * s1)

                # Symmetric monomial basis of f in Z[x,y]_{<=(d,d)}^{sym}
                n = d + 1
                pairs = [(a, b) for a in range(n) for b in range(a, n)]
                M = len(pairs)
                p_idx = {p: i for i, p in enumerate(ps)}

                # Build constraints L_p(f * g_j) = 0 for all j=0..N-1 and p in ps
                # Also build q0_mat[j][col] and P0_mat[j][col] for d_{D_tot} * I(e_col * g_j)!
                L_rows_frac = []
                q0_mat = [[0] * M for _ in range(N)]
                P0_mat = [[0] * M for _ in range(N)]

                for j in range(N):
                    L_j = [[Fraction(0)] * M for _ in range(K)]
                    g_terms = g_polys[j]
                    for col, (a, b) in enumerate(pairs):
                        rc = Fraction(0)
                        gc = 0
                        ld = {}
                        # e_{a,b} = x^a y^b (+ x^b y^a if a != b)
                        e_terms = [(a, b)] if a == b else [(a, b), (b, a)]
                        for ea, eb in e_terms:
                            for ga, gb, gw in g_terms:
                                A_i, B_i = ea + ga, eb + gb
                                rc += gw * J_r[A_i][B_i]
                                gc += gw * J_g[A_i][B_i]
                                for p, v in J_l[A_i][B_i].items():
                                    ld[p] = ld.get(p, Fraction(0)) + gw * v
                        q0_mat[j][col] = gc
                        v_p0 = rc * D_lcm
                        assert v_p0.denominator == 1
                        P0_mat[j][col] = int(v_p0.numerator)
                        for p, v in ld.items():
                            if v != 0:
                                L_j[p_idx[p]][col] = v
                    L_rows_frac.extend(L_j)

                # Clear denominators per constraint row
                A_rows = []
                for row in L_rows_frac:
                    if all(x == 0 for x in row):
                        continue
                    rlcm = 1
                    for x in row:
                        rlcm = math.lcm(rlcm, x.denominator)
                    irow = [int(x * rlcm) for x in row]
                    g_c = 0
                    for x in irow:
                        g_c = math.gcd(g_c, abs(x))
                    if g_c > 1:
                        irow = [x // g_c for x in irow]
                    A_rows.append(irow)

                A_mat = flint.fmpz_mat(A_rows)
                rk = A_mat.rank()
                R = M - rk
                if R < N:
                    print(f"{d:>3} {N:>2} {m:>2} {M:>4} {R:>4} | INSUFFICIENT RANK (R={R} < N={N})")
                    continue

                _, U_hnf = A_mat.transpose().hnf(transform=True)
                Z_mat = flint.fmpz_mat([[int(U_hnf[r, c]) for c in range(M)] for r in range(rk, M)])
                Z_mat, _ = Z_mat.lll(transform=True)

                # Exact L^2([0,1]^2) metric LLL on F_d(g_1..g_N)
                U_frac = legendre_u_matrix(d)
                U_leg_mp = mp.matrix(n, n)
                U_ortho_mp = mp.matrix(n, n)
                for j in range(n):
                    sq = mp.sqrt(2 * j + 1)
                    for a in range(n):
                        v = mp.mpf(U_frac[j][a].numerator) / U_frac[j][a].denominator
                        U_leg_mp[j, a] = v
                        U_ortho_mp[j, a] = sq * v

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

                _, T_lll = flint.fmpz_mat(lat_rows).lll(transform=True)
                C_red = T_lll * Z_mat

                # Compute (q0, P0) row vectors & L^2 / Linf_bnd for all R basis vectors of F_d!
                cands = []
                for r in range(R):
                    c_vec = [int(C_red[r, col]) for col in range(M)]
                    row_q = [sum(q0_mat[j][col] * c_vec[col] for col in range(M)) for j in range(N)]
                    row_P = [sum(P0_mat[j][col] * c_vec[col] for col in range(M)) for j in range(N)]
                    if all(q == 0 and p == 0 for q, p in zip(row_q, row_P)):
                        continue
                    C = mp.matrix(n, n)
                    for col, (a, b) in enumerate(pairs):
                        val = c_vec[col]
                        if val:
                            C[a, b] = val
                            if a != b:
                                C[b, a] = val
                    M_ip = U_leg_mp * C * U_leg_mp.T
                    l2_sq = mp.mpf(0)
                    linf_b = mp.mpf(0)
                    for j in range(n):
                        for k in range(n):
                            w = (2 * j + 1) * (2 * k + 1)
                            ip = M_ip[j, k]
                            l2_sq += w * ip * ip
                            linf_b += w * abs(ip)
                    cands.append((float(mp.log(mp.sqrt(l2_sq))), mp.sqrt(l2_sq), linf_b, row_q, row_P, c_vec))

                cands.sort(key=lambda x: x[0])

                # Greedily select N shortest f_1..f_N giving NONZERO determinant D_N(gamma) (in fact, linearly independent in (q, P) at gamma=pi or symbolic)!
                chosen = []
                # Use incremental check at a generic point x = 1000003 for fast symbolic independence!
                chosen_eval = []
                for cand in cands:
                    if len(chosen) == N:
                        break
                    # Check if appending this row increases rank of [q*x0 + P] over Z
                    test_rows = chosen_eval + [[cand[3][j] * 1000003 + cand[4][j] for j in range(N)]]
                    if flint.fmpz_mat(test_rows).rank() > len(chosen):
                        chosen.append(cand)
                        chosen_eval = test_rows

                if len(chosen) < N:
                    dt = time.time() - t0
                    print(f"{d:>3} {N:>2} {m:>2} {M:>4} {R:>4} | ONLY {len(chosen)}/{N} INDEP ROWS ({dt:.2f}s)")
                    continue

                # Build exact linear polynomial matrix M_lin[i][j] = (q0_ij * D_lcm, P0_ij) representing q0*D_lcm*gamma + P0
                M_lin = [[(chosen[i][3][j] * D_lcm, chosen[i][4][j]) for j in range(N)] for i in range(N)]
                poly_coeffs = poly_det_fmpz_poly(M_lin)
                # Degree
                deg = N
                while deg > 0 and poly_coeffs[deg] == 0:
                    deg -= 1
                # Content!
                cont = 0
                for c in poly_coeffs:
                    cont = math.gcd(cont, abs(c))
                prim_coeffs = [c // cont for c in poly_coeffs]
                # Evaluate D_N_prim(gamma) in 180-digit precision!
                val_prim = mp.mpf(0)
                g_pow = mp.mpf(1)
                for c in prim_coeffs:
                    val_prim += mp.mpf(c) * g_pow
                    g_pow *= GAMMA_MP

                # Analytic Hadamard bound on |D_N_prim(gamma)|:
                # |det(M_ij)| <= N^{N/2} * prod_i (D_lcm * gamma * linf_b(f_i)) * prod_j g_sups[j]
                had_bnd = (mp.power(N, mp.mpf(N) / 2)
                           * mp.power(mp.mpf(D_lcm) * GAMMA_MP, N)
                           * mp.fprod([ch[2] for ch in chosen])
                           * mp.fprod(g_sups)
                           / mp.mpf(cont))

                l_cont = math.log(cont) / N if cont > 0 else 0.0
                l_val = float(mp.log(abs(val_prim))) / N if val_prim != 0 else -999.0
                l_had = float(mp.log(had_bnd)) / N
                dt = time.time() - t0
                print(f"{d:>3} {N:>2} {m:>2} {M:>4} {R:>4} | {deg:>3} {l_cont:>11.3f} {math.log(D_lcm):>12.3f} | {l_val:>11.4f} {l_val/d:>8.4f} | {l_had:>11.4f} {dt:>5.2f}")


if __name__ == "__main__":
    run_andreief_experiment()
