"""
Phase 2 — Experiment P2-2:
1. PRIME-FREE MAHLER INTEGER LLL (A in Z[u]_{<=d}, F_k REAL with F_k(1)=0!):
   Tests K_set = {2}, {2,3}, {2,3,5} for d = 6, 8, 10, 12, 16!
   Checks whether ZERO-PRIME Mahler dilation alone reproduces log|d_d * I| << 0 and high delta!
2. ANATOMY OF WINNING INTEGER A(u) POLYNOMIALS (from Real-C Schur Q_{d,D} & Mahler):
   Prints actual coefficients, roots, factorizations, and comparisons vs explicit classical families
   (Jacobi-Pade A_{d,D}, shifted Legendre, Sondow diagonal, Aptekarev/Hessami Pilehrood)!
3. 1D STRICT POSITIVITY WITH REAL C(u) (AND REAL MAHLER F_k):
   For the best integer A(u) (with I(A) > 0), checks via LP whether a REAL C(u) in C_D (or Mahler F_k)
   achieves 0 < g(u) = A(u)/(1-u) + C(u)/ln(u) < 1/d_d EVERYWHERE on (0, 1)!
"""

import math
import sys
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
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


def test1_mahler_integer_lll():
    print("======================================================================================================")
    print("TEST 1: PRIME-FREE MAHLER DILATION OPERATOR — REAL F_k SCHUR FORM ON INTEGER A(u) in Z^{d+1}!")
    print("ZERO PRIMES! C(u) = A(1) + sum_{k in K_set} (u^{k-1} F_k(u^k) - F_k(u)), F_k(1) = 0 (REAL!)")
    print("======================================================================================================")
    print(f"{'K_set':>11} {'d':>3} {'degF':>4} {'degC':>4} | {'covol/((d+1)d)':>14} | {'log|d*I|':>10} {'log(d*||h||)':>12} {'per_d(h)':>9} | {'log|q0|':>8} {'delta':>7} | {'pos_1D?':>12} {'t(s)':>5}")
    print("-" * 128)

    u_grid = np.linspace(0.005, 0.995, 199)

    for K_set, degF_mult in [((2,), 2), ((2, 3), 2), ((2, 3, 5), 1), ((2, 3, 5, 7), 1)]:
        for d in [6, 8, 10, 12, 16]:
            if len(K_set) >= 3 and d == 16:
                continue
            t0 = time.time()
            degF = degF_mult * d
            na = d + 1
            D_d = lcm_upto(d)
            H = [Fraction(0)] * (d + 2)
            for k in range(1, d + 2):
                H[k] = H[k - 1] + Fraction(1, k)

            # Build linearly independent Mahler basis C_{k,j}(u) = u^{k(j+1)-1} - u^{k-1} - u^j + 1
            raw_basis = []
            for k in K_set:
                for j in range(1, degF + 1):
                    poly = {}
                    for pw, cf in [(k * (j + 1) - 1, 1), (k - 1, -1), (j, -1), (0, 1)]:
                        poly[pw] = poly.get(pw, 0) + cf
                    poly = {pw: cf for pw, cf in poly.items() if cf != 0}
                    if poly:
                        raw_basis.append(poly)
            all_pws = sorted(set(pw for p in raw_basis for pw in p.keys()))
            pw_idx = {pw: idx for idx, pw in enumerate(all_pws)}
            c_basis = []
            cur_rows = []
            for poly in raw_basis:
                row = [0] * len(all_pws)
                for pw, cf in poly.items():
                    row[pw_idx[pw]] = cf
                if flint.fmpz_mat(cur_rows + [row]).rank() > len(cur_rows):
                    cur_rows.append(row)
                    c_basis.append(poly)
            nb = len(c_basis)
            max_degC = max(all_pws)

            def ip_log_poly(a, poly):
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
            G_aa = mp.matrix(na, na)
            for a in range(na):
                for b in range(a, na):
                    v = (mp.mpf(2) / (a + b + 1) ** 3
                         + ip_log_poly(a, p_one) + ip_log_poly(b, p_one)
                         + ip_poly_poly(p_one, p_one))
                    G_aa[a, b] = v
                    G_aa[b, a] = v
            G_ab = mp.matrix(na, nb)
            for a in range(na):
                for j in range(nb):
                    G_ab[a, j] = ip_log_poly(a, c_basis[j]) + ip_poly_poly(p_one, c_basis[j])
            G_bb = mp.matrix(nb, nb)
            for i in range(nb):
                for j in range(i, nb):
                    v = ip_poly_poly(c_basis[i], c_basis[j])
                    G_bb[i, j] = v
                    G_bb[j, i] = v

            # Exact Schur complement eliminating REAL F_k!
            G_bb_inv = G_bb ** -1
            Q_eff = G_aa - G_ab * G_bb_inv * G_ab.T
            Q_eff = mp.mpf("0.5") * (Q_eff + Q_eff.T)
            L_q = mp.cholesky(Q_eff)
            log_vol = sum(mp.log(L_q[i, i]) for i in range(na))
            covol_d = float(log_vol) / (na * d)

            bits = max(140, int(12 * d + 80))
            S_mp = mp.power(2, bits)
            lat_rows = [[int(mp.nint(L_q[r, j] * S_mp)) for j in range(na)] for r in range(na)]
            _, T_lll = flint.fmpz_mat(lat_rows).lll(transform=True)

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

            best = None
            for lh, q0, P0, a_vec in recs:
                if q0 == 0:
                    continue
                q_full = q0 * D_d
                val_signed = mp.mpf(q_full) * GAMMA_MP + mp.mpf(P0)
                if val_signed < 0:
                    a_vec = [-x for x in a_vec]
                    q0, P0, q_full = -q0, -P0, -q_full
                    val_signed = -val_signed
                l_val = float(mp.log(val_signed))
                l_dh = lh + math.log(D_d)
                l_q0 = math.log(abs(q0))
                l_q = math.log(abs(q_full))
                best = (l_val, l_dh, l_q0, -l_val / l_q, a_vec, float(val_signed))
                break

            # Test 1D strict positivity: does there exist REAL f in R^{nb} such that
            #   g(u) = (A(u)/(1-u) + A(1)/ln(u)) + sum f_j * (C_j(u)/ln(u)) satisfies
            #   0 < g(u) <= M_sup on u_grid? Minimize M_sup!
            pos_str = "-"
            if best:
                a_vec = best[4]
                A1 = sum(a_vec)
                g0 = np.zeros(len(u_grid), dtype=np.float64)
                for k, ak in enumerate(a_vec):
                    g0 += ak * (u_grid ** k)
                g0 = g0 / (1.0 - u_grid) + A1 / np.log(u_grid)

                B_mat = np.zeros((len(u_grid), nb), dtype=np.float64)
                inv_ln = 1.0 / np.log(u_grid)
                for j, poly in enumerate(c_basis):
                    col = np.zeros(len(u_grid), dtype=np.float64)
                    for pw, cf in poly.items():
                        col += cf * (u_grid ** pw)
                    B_mat[:, j] = col * inv_ln

                # LP: vars [f_0..f_{nb-1}, M_sup], minimize M_sup
                # s.t. g0 + B f >= 0  (i.e. -B f <= g0)
                #      g0 + B f <= M_sup  (i.e. B f - M_sup <= -g0)
                n_u = len(u_grid)
                A_ub = np.zeros((2 * n_u, nb + 1), dtype=np.float64)
                b_ub = np.zeros(2 * n_u, dtype=np.float64)
                A_ub[:n_u, :nb] = -B_mat
                b_ub[:n_u] = g0
                A_ub[n_u:, :nb] = B_mat
                A_ub[n_u:, nb] = -1.0
                b_ub[n_u:] = -g0
                c_lp = np.zeros(nb + 1, dtype=np.float64)
                c_lp[nb] = 1.0
                bounds = [(None, None)] * nb + [(0.0, None)]
                res = linprog(c_lp, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
                if res.success:
                    M_sup = res.x[nb]
                    if M_sup > 0:
                        pos_str = f"YES({math.log(D_d * M_sup):+.2f})"
                    else:
                        pos_str = "YES(0?)"
                else:
                    pos_str = "no"

            dt = time.time() - t0
            if best:
                lv, ldh, lq0, delt, a_vec, _ = best
                print(f"{str(K_set):>11} {d:>3} {degF:>4} {max_degC:>4} | {covol_d:>14.4f} | {lv:>10.4f} {ldh:>12.4f} {ldh/d:>9.4f} | {lq0:>8.3f} {delt:>7.4f} | {pos_str:>12} {dt:>5.2f}")
                if K_set == (2, 3) and d in (6, 8, 10):
                    # Print anatomy of A(u)!
                    roots = np.roots(list(reversed(a_vec)))
                    n_real01 = sum(1 for r in roots if abs(r.imag) < 1e-6 and 0 <= r.real <= 1)
                    print(f"    -> A(u) coeffs: {a_vec} | real roots in [0,1]: {n_real01}/{d}")
            else:
                print(f"{str(K_set):>11} {d:>3} {degF:>4} {max_degC:>4} | {covol_d:>14.4f} | NO q0!=0 ({dt:.2f}s)")


def test2_explicit_classical_A_families():
    print("\n======================================================================================================")
    print("TEST 2: CHECK EXPLICIT CLASSICAL POLYNOMIAL FAMILIES A(u) IN I(A) = A(1)*gamma - sum a_k H_k !")
    print("======================================================================================================")
    H = [Fraction(0)] * 80
    for k in range(1, 80):
        H[k] = H[k - 1] + Fraction(1, k)

    def eval_A(name, a_vec):
        d = len(a_vec) - 1
        D_d = lcm_upto(d)
        q0 = sum(a_vec)
        P0 = int((-sum(a_vec[k] * H[k] for k in range(d + 1)) * D_d).numerator)
        if q0 == 0:
            print(f"  {name:>32}: q0=0, P0={P0}")
            return
        val = abs(mp.mpf(q0 * D_d) * GAMMA_MP + mp.mpf(P0))
        lv = float(mp.log(val))
        lq = math.log(abs(q0 * D_d))
        print(f"  {name:>32}: log|d_d*I|={lv:+10.4f}, log|q0|={math.log(abs(q0)):+8.3f}, log|q|={lq:+8.3f}, delta={-lv/lq:+7.4f}")

    # 1. Explicit Jacobi-Pade A_{d, D}(u) = sum_{k=0}^d (-1)^k C(d,k) C(D+1+d-k, d) (1-u)^k
    print("--- Family 1: Explicit Jacobi-Pade A_{d, D}(1-t) = sum (-1)^k C(d,k) C(D+1+d-k, d) t^k ---")
    for d in [6, 10, 14, 18]:
        for alpha in [1, 2, 3]:
            D = alpha * d
            # Expand in u: (1-u)^k = sum_{j=0}^k (-1)^j C(k,j) u^j
            a_vec = [0] * (d + 1)
            for k in range(d + 1):
                ck = ((-1) ** k) * math.comb(d, k) * math.comb(D + 1 + d - k, d)
                for j in range(k + 1):
                    a_vec[j] += ck * ((-1) ** j) * math.comb(k, j)
            eval_A(f"JacobiPade(d={d}, D={D})", a_vec)

    # 2. Sondow 2D diagonal A_n(u) from P_n(x,y) = x^n(1-x)^n y^n(1-y)^n (deg d = 2n)
    print("\n--- Family 2: Sondow diagonal A_n(u) (deg d=2n) ---")
    for n in [4, 6, 8, 10]:
        d = 2 * n
        # c_{a,a} = C(n, a-n)^2, c_{a-1, a} = -C(n, a-1-n)*C(n, a-n) (with signs from (1-x)^n (1-y)^n!)
        # Actually B_n(x) = x^n (1-x)^n = sum_{j=0}^n (-1)^j C(n,j) x^{n+j}
        # A_a = c_{a,a} - c_{a-1,a}
        a_vec = [0] * (d + 1)
        for j in range(n + 1):
            c_aa = math.comb(n, j) ** 2
            c_prev = -math.comb(n, j - 1) * math.comb(n, j) if j >= 1 else 0
            a_vec[n + j] = c_aa - c_prev
        eval_A(f"SondowDiag(n={n}, d={d})", a_vec)

    # 3. Shifted Legendre squared or binomial (u-1)^d? Wait: A(1)=0 kills gamma!
    # What about Beukers / Apery A_d(u) = sum_{k=0}^d C(d,k)^2 C(d+k,k) u^k (with alternating signs)?
    print("\n--- Family 3: Shifted Legendre & Apery-like A_d(u) ---")
    for d in [6, 10, 14, 18]:
        # Shifted Legendre P_d(u) = sum (-1)^{d-k} C(d,k) C(d+k,k) u^k
        eval_A(f"ShiftedLegendre(d={d})", [((-1) ** (d - k)) * math.comb(d, k) * math.comb(d + k, k) for k in range(d + 1)])
        # Apery zeta(3) polynomial: sum C(d,k)^2 C(d+k,k)^2 (-1)^k u^k? Wait: try sum (-1)^{d-k} C(d,k)^2 C(d+k,k) u^k
        eval_A(f"AperyPoly(d={d})", [((-1) ** (d - k)) * (math.comb(d, k) ** 2) * math.comb(d + k, k) for k in range(d + 1)])


if __name__ == "__main__":
    test1_mahler_integer_lll()
    test2_explicit_classical_A_families()
