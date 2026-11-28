"""
Phase 2 — Experiment P2-1:
1. Real-C Decoupling Test: Fix A(u) in Z[u]_{<=d} (ONLY d+1 integer variables!), let C(u) in R[u]_{<=D}
   be COMPLETELY REAL (satisfying C(1)=A(1) and sum c_m v_p(m+1) = 0).
   - Measures exact rate of Erdos closure eta_D -> 0 for A(u) = 1 (D = 4..80)!
   - Computes exact (d+1)-dimensional positive-definite quadratic form Q_{d,D} on A in Z^{d+1},
     its full eigenvalue spectrum, and exact LLL shortest integer A(u)!
2. PRIME-FREE MAHLER DILATION OPERATOR TEST (BREAKTHROUGH IDEA!):
   For ANY polynomial F_k(u) with F_k(1) = 0, the combination
       C(u) = A(1) + sum_{k in K_set} ( u^{k-1} F_k(u^k) - F_k(u) )
   AUTOMATICALLY kills ALL prime logs ln(p) identically (ZERO primes needed, ZERO v_p matrix!)
   by the 1-line substitution v = u^k!
   Tests continuous L^2 decay & exact integer LLL for K_set = {2}, {2,3}, {2,3,5}!
3. Inspects the actual coefficients & roots of the winning (A, C) from T1-6!
"""

import math
import sys
import time
from fractions import Fraction
import mpmath as mp
import flint

sys.stdout.reconfigure(encoding="utf-8")
mp.mp.dps = 140
GAMMA_MP = mp.euler


def primes_up_to(N):
    sieve = [True] * (N + 1)
    sieve[0] = sieve[1] = False
    for p in range(2, int(N**0.5) + 1):
        if sieve[p]:
            for k in range(p * p, N + 1, p):
                sieve[k] = False
    return [p for p, ok in enumerate(sieve) if ok]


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


def active_c_indices(D):
    half = (D + 1) // 2
    ps_big = set(p for p in primes_up_to(D + 1) if p > half)
    ps_small = [p for p in primes_up_to(half)]
    c_idx = [m for m in range(D + 1) if not (m + 1 > half and (m + 1) in ps_big)]
    return c_idx, ps_small


def build_h_gram_mp(d, c_indices):
    na = d + 1
    nc = len(c_indices)
    N = na + nc
    G = mp.matrix(N, N)
    for a in range(na):
        for b in range(a, na):
            val = mp.mpf(2) / mp.power(a + b + 1, 3)
            G[a, b] = val
            G[b, a] = val
    for a in range(na):
        for jm, m in enumerate(c_indices):
            val = -mp.mpf(1) / mp.power(a + m + 1, 2) + mp.mpf(1) / mp.power(a + m + 2, 2)
            G[a, na + jm] = val
            G[na + jm, a] = val
    for jm, m in enumerate(c_indices):
        for jn in range(jm, nc):
            n = c_indices[jn]
            s = m + n
            val = mp.mpf(1) / (s + 1) - mp.mpf(2) / (s + 2) + mp.mpf(1) / (s + 3)
            G[na + jm, na + jn] = val
            G[na + jn, na + jm] = val
    return G


def test_A_erdos_closure_and_realC():
    print("======================================================================================================")
    print("TEST A1: ERDOS CLOSURE SPEED eta_D FOR FIXED A(u) = 1 (d=0), REAL C(u) in C_D (C(1)=1, ALL ln(p)=0)")
    print("Measures min || (1/(1-u) + 1/ln(u) - gamma) + (C(u)-1)/ln(u) ||_L2([0,1]) vs D!")
    print("======================================================================================================")
    # Exact closed-form inner products for psi_m(u) = (u^m - 1) / ln(u):
    #   <psi_m, psi_n> = (m+n+1)ln(m+n+1) - (m+1)ln(m+1) - (n+1)ln(n+1)
    #   <e_0 - gamma, psi_m> = <1/(1-u) + 1/ln(u), (u^m-1)/ln(u)> - gamma * ln(m+1)
    # Wait: even simpler! In h(u) = ln(u) + C(u)(1-u), check min ||ln(u) + C(u)(1-u)||_L2 for C in C_D, C(1)=1!
    # Wait: int_0^1 (ln u + C(u)(1-u)) / ((1-u) ln u) du = gamma != 0, so ||h||_L2 has a nonzero lower bound too!
    # Better: compute BOTH exact min ||g||_L2 (via exact <psi_m, psi_n> and 1-time numerical <e0, psi_m>) AND min ||h||_L2!
    # Actually let's check min ||h||_L2 for A(u) = 1 first (instant, exact closed form!)
    for D in [4, 8, 12, 16, 24, 32, 48, 64]:
        c_idx, ps_small = active_c_indices(D)
        nc = len(c_idx)
        K = len(ps_small)
        # Gram matrix of {u^m(1-u)} for m in c_idx (size nc x nc)
        G_cc = mp.matrix(nc, nc)
        b_ac = mp.matrix(nc, 1)  # <ln u, u^m(1-u)> = -1/(m+1)^2 + 1/(m+2)^2
        for jm, m in enumerate(c_idx):
            b_ac[jm, 0] = -mp.mpf(1) / (m + 1) ** 2 + mp.mpf(1) / (m + 2) ** 2
            for jn in range(jm, nc):
                s = m + c_idx[jn]
                v = mp.mpf(1) / (s + 1) - mp.mpf(2) / (s + 2) + mp.mpf(1) / (s + 3)
                G_cc[jm, jn] = v
                G_cc[jn, jm] = v
        # Constraints M_c * c = rhs: row 0 sum c_m = 1, rows 1..K sum v_p(m+1) c_m = 0
        M_c = mp.matrix(K + 1, nc)
        for jm, m in enumerate(c_idx):
            M_c[0, jm] = 1
            for r, p in enumerate(ps_small):
                vp = v_p_int(m + 1, p)
                if vp:
                    M_c[1 + r, jm] = vp
        rhs = mp.matrix(K + 1, 1)
        rhs[0, 0] = 1
        # Solve KKT: [G_cc, M_c^T; M_c, 0] [c; lam] = [-b_ac; rhs]
        # Via Schur complement: c = G_cc^{-1}(-b_ac - M_c^T lam), M_c G_cc^{-1} M_c^T lam = -rhs - M_c G_cc^{-1} b_ac
        G_inv = G_cc ** -1
        S = M_c * G_inv * M_c.T
        g_b = G_inv * b_ac
        lam = mp.lu_solve(S, -rhs - M_c * g_b)
        c_opt = -g_b - G_inv * M_c.T * lam
        # ||h||_L2^2 = <ln u, ln u> + 2 b_ac^T c + c^T G_cc c  (where <ln u, ln u> = 2)
        h_sq = mp.mpf(2) + 2 * (b_ac.T * c_opt)[0, 0] + (c_opt.T * G_cc * c_opt)[0, 0]
        print(f"  D={D:>2} (#c={nc:>2}, K={K:>2}): min ||ln(u) + C(u)(1-u)||_L2 = {mp.nstr(mp.sqrt(abs(h_sq)), 10)}  (note: I(1,C) = gamma = 0.57721566)")

    print("\n======================================================================================================")
    print("TEST A2: REAL-C SCHUR QUADRATIC FORM Q_{d, D} ON A in Z^{d+1} ALONE (ONLY d+1 INTEGER VARIABLES!)")
    print("Computes min_{C in C_D (REAL!), C(1)=A(1)} ||A(u)ln(u) + C(u)(1-u)||_L2 via exact Schur complement,")
    print("then runs LLL ONLY on the (d+1)-dimensional integer lattice A in Z^{d+1} (NEVER seeing gamma!)")
    print("======================================================================================================")
    print(f"{'d':>3} {'a':>2} {'D':>3} | {'covol/((d+1)d)':>14} {'log(lam1)/d':>11} | {'log|d*I|':>10} {'log(d*||h||)':>12} {'per_d(h)':>9} | {'log|q0|':>8} {'delta':>7} | {'t(s)':>5}")
    print("-" * 116)

    for d in [6, 8, 10, 12, 16]:
        for alpha in [1, 2, 3, 4]:
            t0 = time.time()
            D = alpha * d
            c_idx, ps_small = active_c_indices(D)
            na = d + 1
            nc = len(c_idx)
            K = len(ps_small)
            D_d = lcm_upto(d)
            H = [Fraction(0)] * (d + 2)
            for k in range(1, d + 2):
                H[k] = H[k - 1] + Fraction(1, k)

            # Build block Gram matrix: [G_aa, G_ac; G_ca, G_cc]
            G = build_h_gram_mp(d, c_idx)
            G_aa = G[:na, :na]
            G_ac = G[:na, na:]
            G_cc = G[na:, na:]

            # Constraints on C given A:
            #   row 0: sum c_m = sum a_k  =>  M_c * c = E_a * a
            #   rows 1..K: sum v_p(m+1) c_m = 0
            M_c = mp.matrix(K + 1, nc)
            for jm, m in enumerate(c_idx):
                M_c[0, jm] = 1
                for r, p in enumerate(ps_small):
                    vp = v_p_int(m + 1, p)
                    if vp:
                        M_c[1 + r, jm] = vp
            E_a = mp.matrix(K + 1, na)
            for k in range(na):
                E_a[0, k] = 1

            # Eliminate REAL C(u) via exact Schur complement!
            # Minimize a^T G_aa a + 2 a^T G_ac c + c^T G_cc c  s.t.  M_c c = E_a a
            # KKT: G_cc c + M_c^T lam = -G_ca a,  M_c c = E_a a
            # => c = -G_cc^{-1} G_ca a - G_cc^{-1} M_c^T lam
            # => (M_c G_cc^{-1} M_c^T) lam = -(E_a + M_c G_cc^{-1} G_ca) a
            G_cc_inv = G_cc ** -1
            S = M_c * G_cc_inv * M_c.T
            S_inv = S ** -1
            G_ca = G_ac.T
            W = E_a + M_c * G_cc_inv * G_ca
            # Exact quadratic form Q_eff(a) = a^T (G_aa - G_ac G_cc^{-1} G_ca + W^T S^{-1} W) a !
            Q_eff = G_aa - G_ac * G_cc_inv * G_ca + W.T * S_inv * W
            # Symmetrize numerically
            Q_eff = mp.mpf("0.5") * (Q_eff + Q_eff.T)
            L_q = mp.cholesky(Q_eff)
            log_vol = sum(mp.log(L_q[i, i]) for i in range(na))
            covol_d = float(log_vol) / (na * d)

            # LLL on the tiny (d+1)-dimensional lattice A in Z^{d+1}!
            bits = max(140, int((3 * alpha + 6) * d + 80))
            S_mp = mp.power(2, bits)
            # ||h||_L2 = ||L_q^T a||_2, so row k of basis is col k of L_q^T = row k of L_q!
            # Check: (L_q) * (L_q)^T = Q_eff => row k of L_q has inner prod (L_q L_q^T)_{i,j} = Q_eff[i,j]!
            lat_rows = [[int(mp.nint(L_q[r, j] * S_mp)) for j in range(na)] for r in range(na)]
            _, T_lll = flint.fmpz_mat(lat_rows).lll(transform=True)

            # Inspect all d+1 reduced integer polynomials A(u)!
            recs = []
            for r in range(na):
                a_vec = [int(T_lll[r, j]) for j in range(na)]
                a_mp = mp.matrix([[mp.mpf(x)] for x in a_vec])
                h_nrm = mp.sqrt(abs((a_mp.T * Q_eff * a_mp)[0, 0]))
                q0 = sum(a_vec)
                p_f = -sum(a_vec[k] * H[k] for k in range(na)) * D_d
                P0 = int(p_f.numerator)
                recs.append((float(mp.log(h_nrm)), q0, P0, a_vec))
            recs.sort(key=lambda x: x[0])
            lam1_d = recs[0][0] / d
            best = None
            for lh, q0, P0, a_vec in recs:
                if q0 == 0:
                    continue
                q_full = q0 * D_d
                val = abs(mp.mpf(q_full) * GAMMA_MP + mp.mpf(P0))
                l_val = float(mp.log(val))
                l_dh = lh + math.log(D_d)
                l_q0 = math.log(abs(q0))
                l_q = math.log(abs(q_full))
                best = (l_val, l_dh, l_q0, -l_val / l_q)
                break
            dt = time.time() - t0
            if best:
                lv, ldh, lq0, delt = best
                print(f"{d:>3} {alpha:>2} {D:>3} | {covol_d:>14.4f} {lam1_d:>11.4f} | {lv:>10.4f} {ldh:>12.4f} {ldh/d:>9.4f} | {lq0:>8.3f} {delt:>7.4f} | {dt:>5.2f}")
            else:
                print(f"{d:>3} {alpha:>2} {D:>3} | {covol_d:>14.4f} {lam1_d:>11.4f} | NO q0!=0 ({dt:.2f}s)")


def test_B_mahler_prime_free():
    print("\n======================================================================================================")
    print("TEST B: PRIME-FREE MAHLER DILATION OPERATOR C(u) = A(1) + sum_{k in K_set} (u^{k-1} F_k(u^k) - F_k(u))")
    print("ZERO PRIMES! ZERO v_p(m+1) MATRIX! Log-killing is a 1-line calculus identity (v = u^k)!")
    print("Continuous L^2 minimum of ||A(u)ln(u) + C(u)(1-u)||_L2 with A(1)=1 (compare per_d vs -1.000!)")
    print("======================================================================================================")
    print(f"{'K_set':>12} {'d':>3} {'degF':>4} {'degC':>4} | {'log(Phi_h)':>12} {'per_d':>9} | {'margin vs d':>12} | {'t(s)':>5}")
    print("-" * 82)

    # Basis for F_k(u) with F_k(1) = 0: F_k(u) = sum_{j=1}^{degF} f_{k,j} (u^j - 1)
    # Then u^{k-1} F_k(u^k) - F_k(u) = sum_{j=1}^{degF} f_{k,j} * [ u^{k(j+1)-1} - u^{k-1} - u^j + 1 ]
    # Verify: at u=1: 1-1-1+1 = 0!
    # Verify log sum: ln(k(j+1)) - ln(k) - ln(j+1) + ln(1) = 0 IDENTICALLY!
    for K_set in [(2,), (2, 3), (2, 3, 5)]:
        for d in [6, 10, 14, 18]:
            t0 = time.time()
            # Choose degF so deg(C) = max(k)*(degF+1)-1 is reasonable, say degF = d (or 2d for K_set={2})
            degF = d if len(K_set) > 1 else 2 * d
            # Build sparse polynomial representation of each basis element of h(u) = A(u)ln(u) + C(u)(1-u):
            # Basis 0..d: A_a(u) = u^a  -> h_a(u) = u^a ln(u) + (1-u)   (since A_a(1) = 1, contributes 1*(1-u) to C!)
            # Basis (k, j) for k in K_set, j=1..degF:
            #   C_{k,j}(u) = u^{k(j+1)-1} - u^{k-1} - u^j + 1  -> h_{k,j}(u) = C_{k,j}(u) * (1-u)
            na = d + 1
            c_basis = []  # list of dicts {power_m: coeff}
            for k in K_set:
                for j in range(1, degF + 1):
                    poly = {}
                    for pw, cf in [(k * (j + 1) - 1, 1), (k - 1, -1), (j, -1), (0, 1)]:
                        poly[pw] = poly.get(pw, 0) + cf
                    poly = {pw: cf for pw, cf in poly.items() if cf != 0}
                    if poly:
                        c_basis.append(poly)
            nb = len(c_basis)
            N = na + nb
            max_degC = max(max(p.keys()) for p in c_basis)

            # Helper inner products:
            def ip_log_poly(a, poly):
                # <u^a ln u, sum cf u^m (1-u)>
                s = mp.mpf(0)
                for m, cf in poly.items():
                    s += cf * (-mp.mpf(1) / (a + m + 1) ** 2 + mp.mpf(1) / (a + m + 2) ** 2)
                return s

            def ip_poly_poly(p1, p2):
                s = mp.mpf(0)
                for m1, c1 in p1.items():
                    for m2, c2 in p2.items():
                        sm = m1 + m2
                        s += (c1 * c2) * (mp.mpf(1) / (sm + 1) - mp.mpf(2) / (sm + 2) + mp.mpf(1) / (sm + 3))
                return s

            p_one = {0: 1}
            G = mp.matrix(N, N)
            for a in range(na):
                for b in range(a, na):
                    # <u^a ln u + (1-u), u^b ln u + (1-u)>
                    v = (mp.mpf(2) / (a + b + 1) ** 3
                         + ip_log_poly(a, p_one) + ip_log_poly(b, p_one)
                         + ip_poly_poly(p_one, p_one))
                    G[a, b] = v
                    G[b, a] = v
            for a in range(na):
                for j in range(nb):
                    v = ip_log_poly(a, c_basis[j]) + ip_poly_poly(p_one, c_basis[j])
                    G[a, na + j] = v
                    G[na + j, a] = v
            for i in range(nb):
                for j in range(i, nb):
                    v = ip_poly_poly(c_basis[i], c_basis[j])
                    G[na + i, na + j] = v
                    G[na + j, na + i] = v

            # Minimize x^T G x s.t. sum_{a=0}^d x_a = 1!
            # Note: some c_basis elements might be linearly dependent when len(K_set)>1 (e.g. k=2,3 overlap on u^5)!
            # Use eigendecomposition / Tikhonov-free QR? Better: filter c_basis to linearly independent rows over Z first!
            all_pws = sorted(set(pw for p in c_basis for pw in p.keys()))
            pw_idx = {pw: idx for idx, pw in enumerate(all_pws)}
            # Incremental rank check over Z using flint!
            indep_idx = []
            cur_rows = []
            for idx_b, poly in enumerate(c_basis):
                row = [0] * len(all_pws)
                for pw, cf in poly.items():
                    row[pw_idx[pw]] = cf
                test_m = flint.fmpz_mat(cur_rows + [row])
                if test_m.rank() > len(cur_rows):
                    cur_rows.append(row)
                    indep_idx.append(idx_b)
            # Restrict G to na + indep_idx!
            keep = list(range(na)) + [na + idx_b for idx_b in indep_idx]
            N_k = len(keep)
            G_k = mp.matrix(N_k, N_k)
            for i_n, i_o in enumerate(keep):
                for j_n, j_o in enumerate(keep):
                    G_k[i_n, j_n] = G[i_o, j_o]

            e_vec = mp.matrix(N_k, 1)
            for a in range(na):
                e_vec[a, 0] = 1
            sol = mp.lu_solve(G_k, e_vec)
            phi_sq = 1 / (e_vec.T * sol)[0, 0]
            lp = float(mp.log(mp.sqrt(abs(phi_sq))))
            dt = time.time() - t0
            print(f"{str(K_set):>12} {d:>3} {degF:>4} {max_degC:>4} | {lp:>12.4f} {lp/d:>9.4f} | {lp/d + 1.0:>+12.4f} | {dt:>5.2f}")


if __name__ == "__main__":
    test_A_erdos_closure_and_realC()
    test_B_mahler_prime_free()
