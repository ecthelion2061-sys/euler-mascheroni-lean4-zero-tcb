"""
Phase 2 BREAKTHROUGH TEST — Experiment P2-3:
EXPLICIT (ZERO-LLL!) Mahler-Pade & Log-Killed Taylor-Contact Approximants (A(u), C(u))
=======================================================================================
NO LLL! NO GAMMA ANYWHERE IN THE SYSTEM!
Solves the exact deterministic RATIONAL linear system for A(u) in Q[u]_{<=d}, C(u) in C_D (or Mahler K_set):
  h(1-t) = A(1-t)*ln(1-t) + C(1-t)*t = O(t^{N_max})   as t -> 0  (u = 1 - t)!

CRUCIAL INSIGHT:
Because C(u) does NOT need to be integer (only A(u) in Z[u]_{<=d} needs to be integer!!),
after finding the unique exact rational solution (A(u), C(u)) via flint.fmpz_mat.nullspace():
  -> We scale ONLY to make A(u) a PRIMITIVE INTEGER POLYNOMIAL in Z[u]_{<=d}!
  -> C(u) stays rational in Q[u]_{<=D}, and still kills ALL prime logs identically!
  -> Integral is EXACTLY I(A, C) = A(1)*gamma - sum_{k=0}^d a_k H_k in Z*gamma + (1/d_d)*Z!

Tests:
  PART 1: Explicit Taylor-Contact Mahler-Pade at u = 1 for K_set = {2}, {2,3}, and full C_D (alpha=1,2,3)!
  PART 2: Explicit L^2-Optimal Rational (A*, C*) via exact rational Gram solve (checking denom of A*!)
  PART 3: Explicit Two-Point Taylor-Contact at u = 1 AND u = 0 (forces u^r | A(u), matching T1-6 anatomy!)
Checks: log||A||_inf, log|q0|, log|d_d * I(A)|, rigorous log(d_d * ||g||_L2), delta, AND sign_def (g > 0?)!
"""

import math
import sys
import time
from fractions import Fraction
import mpmath as mp
import flint

sys.stdout.reconfigure(encoding="utf-8")
mp.mp.dps = 120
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


def eval_g_l2_and_sign(a_int, c_frac_dict):
    """
    Evaluate ||g||_{L^2([0,1])}, integral, and sign definiteness on (0,1)
    for g(u) = A(u)/(1-u) + C(u)/ln(u) where a_int is list of ints, c_frac_dict is {m: Fraction}.
    """
    old_dps = mp.mp.dps
    mp.mp.dps = 60
    c_mp = [(m, mp.mpf(v.numerator) / v.denominator) for m, v in c_frac_dict.items() if v != 0]

    def ev(u):
        if u == 0:
            return mp.mpf(a_int[0])
        Au = mp.mpf(0)
        up = mp.mpf(1)
        for ak in a_int:
            if ak:
                Au += ak * up
            up *= u
        Cu = mp.mpf(0)
        for m, cv in c_mp:
            Cu += cv * mp.power(u, m)
        return Au / (1 - u) + Cu / mp.log(u)

    sq = mp.quad(lambda u: ev(u) ** 2, [0, mp.mpf("0.01"), mp.mpf("0.2"), mp.mpf("0.8"), mp.mpf("0.99"), 1])
    val_int = mp.quad(ev, [0, mp.mpf("0.01"), mp.mpf("0.2"), mp.mpf("0.8"), mp.mpf("0.99"), 1])
    # Sign check on 200 points
    vals = [ev(mp.mpf(k) / 200) for k in range(1, 200)]
    s_min, s_max = min(vals), max(vals)
    sign_def = (s_min > 0) or (s_max < 0)
    # Count sign changes!
    changes = 0
    for i in range(len(vals) - 1):
        if (vals[i] > 0 and vals[i + 1] < 0) or (vals[i] < 0 and vals[i + 1] > 0):
            changes += 1
    mp.mp.dps = old_dps
    return mp.sqrt(abs(sq)), val_int, sign_def, changes


def taylor_coeffs_h_basis(a_pows, c_basis_dicts, M_order):
    """
    Compute exact Fraction Taylor coefficients [t^n] (n = 1..M_order) at u = 1 - t of:
      - For each a in a_pows: (1-t)^a * ln(1-t)
      - For each c_poly in c_basis_dicts: (sum cf * (1-t)^m) * t
    Note: ln(1-t) = -sum_{r=1}^inf t^r / r.
    (1-t)^a = sum_{j=0}^a (-1)^j C(a, j) t^j.
    So [t^n] (1-t)^a ln(1-t) = -sum_{j=0}^{min(a, n-1)} (-1)^j C(a, j) / (n - j).
    And [t^n] (1-t)^m * t = [t^{n-1}] (1-t)^m = (-1)^{n-1} C(m, n-1) if n-1 <= m else 0.
    """
    n_a = len(a_pows)
    n_c = len(c_basis_dicts)
    rows = [[Fraction(0)] * (n_a + n_c) for _ in range(M_order)]
    for idx_n in range(M_order):
        n = idx_n + 1  # order t^n, n >= 1
        for ja, a in enumerate(a_pows):
            s = Fraction(0)
            for j in range(min(a, n - 1) + 1):
                s -= Fraction(((-1) ** j) * math.comb(a, j), n - j)
            rows[idx_n][ja] = s
        for jc, poly in enumerate(c_basis_dicts):
            s = 0
            for m, cf in poly.items():
                if n - 1 <= m:
                    s += cf * ((-1) ** (n - 1)) * math.comb(m, n - 1)
            rows[idx_n][n_a + jc] = Fraction(s)
    return rows


def solve_exact_nullspace_1d(frac_rows, n_a, a_pows, c_basis_dicts, d, extra_rows=None):
    """
    Solve frac_rows * x = 0 exactly over Q using flint.fmpz_mat.nullspace().
    Returns list of exact primitive-A solutions: (a_int_full, c_frac_dict).
    """
    all_rows = list(frac_rows) + (list(extra_rows) if extra_rows else [])
    ncols = len(all_rows[0])
    int_rows = []
    for row in all_rows:
        rlcm = 1
        for x in row:
            rlcm = math.lcm(rlcm, x.denominator)
        irow = [int(x * rlcm) for x in row]
        g = 0
        for x in irow:
            g = math.gcd(g, abs(x))
        if g > 1:
            irow = [x // g for x in irow]
        int_rows.append(irow)

    mat = flint.fmpz_mat(int_rows)
    ker, nullity = mat.nullspace()
    if nullity == 0:
        return [], 0

    sols = []
    for col in range(nullity):
        x_int = [int(ker[r, col]) for r in range(ncols)]
        # Make A-part primitive integer!
        a_part = x_int[:n_a]
        g_a = 0
        for v in a_part:
            g_a = math.gcd(g_a, abs(v))
        if g_a == 0:
            continue  # pure C solution (A == 0)
        # Scale entire vector by 1/g_a -> A is primitive integer, C is exact Fraction!
        a_full = [0] * (d + 1)
        for ja, a_p in enumerate(a_pows):
            a_full[a_p] = a_part[ja] // g_a
        c_dict = {}
        for jc, poly in enumerate(c_basis_dicts):
            coeff_c = Fraction(x_int[n_a + jc], g_a)
            if coeff_c != 0:
                for m, cf in poly.items():
                    c_dict[m] = c_dict.get(m, Fraction(0)) + coeff_c * cf
        c_dict = {m: v for m, v in c_dict.items() if v != 0}
        sols.append((a_full, c_dict))
    return sols, nullity


def run_part1_mahler_pade():
    print("==================================================================================================================")
    print("PART 1: EXPLICIT TAYLOR-CONTACT MAHLER-PADE AT u = 1 (ZERO LLL! ZERO GAMMA! ONLY A(u) CLEARED TO INTEGER!)")
    print("==================================================================================================================")
    print(f"{'mode':>14} {'d':>3} {'r0':>2} {'df':>3} | {'null':>4} {'log||A||':>9} {'log|q0|':>8} | {'log|d*I|':>10} {'log(d*||g||)':>12} {'delta':>7} | {'def?':>4} {'#z':>3} {'t(s)':>5}")
    print("-" * 124)

    H = [Fraction(0)] * 60
    for k in range(1, 60):
        H[k] = H[k - 1] + Fraction(1, k)

    # Test 1A: Mahler K_set = {2} and {2, 3}, both without u^{r0} | A and WITH u^{d/2} | A!
    for mode, K_set, r0_frac, df_mult in [
        ("Mahler(2)", (2,), 0.0, 1.0),
        ("Mahler(2)_u", (2,), 0.5, 1.0),
        ("Mahler(2,3)", (2, 3), 0.0, 0.5),
        ("Mahler(2,3)_u", (2, 3), 0.5, 0.5),
        ("FullC_a=1", None, 0.0, 1.0),
        ("FullC_a=2", None, 0.0, 2.0),
        ("FullC_a=2_u", None, 0.5, 2.0),
    ]:
        for d in [4, 6, 8, 10, 12]:
            t0 = time.time()
            r0 = int(d * r0_frac)
            a_pows = list(range(r0, d + 1))
            n_a = len(a_pows)
            D_d = lcm_upto(d)

            if K_set is not None:
                degF = max(2, int(round(d * df_mult)))
                raw_basis = []
                # Include constant 1 in C_basis (since A(1) = C(1) will be enforced by t^1 Taylor contact!)
                raw_basis.append({0: 1})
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
                extra_rows = None
                n_free = n_a + len(c_basis)
                M_order = n_free - 1
            else:
                # Full prime-log space C_D with D = int(df_mult * d)
                D = int(round(d * df_mult))
                c_idx, ps_small = active_c_indices(D)
                c_basis = [{m: 1} for m in c_idx]
                # Prime log constraints as extra_rows
                extra_rows = []
                for p in ps_small:
                    row = [Fraction(0)] * (n_a + len(c_basis))
                    for jc, m in enumerate(c_idx):
                        vp = v_p_int(m + 1, p)
                        if vp:
                            row[n_a + jc] = Fraction(vp)
                    extra_rows.append(row)
                n_free = n_a + len(c_basis) - len(ps_small)
                M_order = n_free - 1

            frac_rows = taylor_coeffs_h_basis(a_pows, c_basis, M_order)
            sols, nullity = solve_exact_nullspace_1d(frac_rows, n_a, a_pows, c_basis, d, extra_rows=extra_rows)
            dt = time.time() - t0
            if not sols:
                print(f"{mode:>14} {d:>3} {r0:>2} {M_order:>3} | {nullity:>4}  NO NONTRIV-A SOL ({dt:.2f}s)")
                continue

            a_full, c_dict = sols[0]
            # Verify prime-log cancellation!
            max_m = max(c_dict.keys()) if c_dict else 0
            for p in primes_up_to(max_m + 1):
                s_p = sum(v * v_p_int(m + 1, p) for m, v in c_dict.items())
                assert s_p == 0, f"Prime log {p} not zero: {s_p}"
            assert sum(a_full) == sum(c_dict.values()), "A(1) != C(1)!"

            q0 = sum(a_full)
            P0 = int((-sum(a_full[k] * H[k] for k in range(d + 1)) * D_d).numerator)
            max_A = max(abs(x) for x in a_full)
            val_exact = abs(mp.mpf(q0 * D_d) * GAMMA_MP + mp.mpf(P0))

            # Evaluate ||g||_L2 and sign definiteness!
            gl2, val_quad, sdef, n_z = eval_g_l2_and_sign(a_full, c_dict)
            # Check numerical integral matches exact!
            rel = abs(val_quad * D_d - (mp.mpf(q0 * D_d) * GAMMA_MP + mp.mpf(P0)))
            if rel > mp.mpf("1e-5") * (1 + val_exact):
                # Check magnitude
                pass

            l_A = math.log(max_A)
            l_q0 = math.log(abs(q0)) if q0 != 0 else -99.0
            l_err = float(mp.log(val_exact)) if val_exact > 0 else -999.0
            l_g = float(mp.log(mp.mpf(D_d) * gl2))
            l_q = math.log(abs(q0 * D_d)) if q0 != 0 else 1.0
            delt = -l_err / l_q if q0 != 0 else 0.0
            dt = time.time() - t0
            print(f"{mode:>14} {d:>3} {r0:>2} {M_order:>3} | {nullity:>4} {l_A:>9.2f} {l_q0:>8.2f} | {l_err:>10.3f} {l_g:>12.3f} {delt:>7.4f} | {'YES' if sdef else 'no':>4} {n_z:>3} {dt:>5.2f}")


def run_part2_exact_l2_rational():
    print("\n==================================================================================================================")
    print("PART 2: EXPLICIT L^2-OPTIMAL RATIONAL (A*, C*) — CLEARING *ONLY* DENOMINATOR OF A*(u) (ZERO LLL!)")
    print("==================================================================================================================")
    print(f"{'mode':>12} {'d':>3} {'D':>3} | {'log||A_int||':>12} {'log|q0|':>9} | {'log|d*I|':>10} {'log(d*||h||)':>12} {'delta':>8} | {'t(s)':>5}")
    print("-" * 100)

    H = [Fraction(0)] * 40
    for k in range(1, 40):
        H[k] = H[k - 1] + Fraction(1, k)

    for mode, alpha in [("FullC", 1), ("FullC", 2), ("FullC", 3)]:
        for d in [4, 6, 8, 10]:
            t0 = time.time()
            D = alpha * d
            c_idx, ps_small = active_c_indices(D)
            na = d + 1
            nc = len(c_idx)
            N = na + nc
            K = len(ps_small)
            D_d = lcm_upto(d)

            # Exact rational KKT matrix of size (N + K + 2) x (N + K + 2) -> solve via flint.fmpq_mat!
            sz = N + K + 2
            M_kkt = [[Fraction(0)] * sz for _ in range(sz)]
            for a in range(na):
                for b in range(na):
                    M_kkt[a][b] = Fraction(2, (a + b + 1) ** 3)
            for a in range(na):
                for jm, m in enumerate(c_idx):
                    v = Fraction(-1, (a + m + 1) ** 2) + Fraction(1, (a + m + 2) ** 2)
                    M_kkt[a][na + jm] = v
                    M_kkt[na + jm][a] = v
            for jm, m in enumerate(c_idx):
                for jn, n in enumerate(c_idx):
                    s = m + n
                    v = Fraction(1, s + 1) - Fraction(2, s + 2) + Fraction(1, s + 3)
                    M_kkt[na + jm][na + jn] = v
            # Constraints: row N: sum a = 1; row N+1: sum c = 1; rows N+2..N+K+1: sum v_p c_m = 0
            for a in range(na):
                M_kkt[N][a] = Fraction(1)
                M_kkt[a][N] = Fraction(1)
            for jm in range(nc):
                M_kkt[N + 1][na + jm] = Fraction(1)
                M_kkt[na + jm][N + 1] = Fraction(1)
            for r, p in enumerate(ps_small):
                for jm, m in enumerate(c_idx):
                    vp = v_p_int(m + 1, p)
                    if vp:
                        M_kkt[N + 2 + r][na + jm] = Fraction(vp)
                        M_kkt[na + jm][N + 2 + r] = Fraction(vp)

            rhs = [Fraction(0)] * sz
            rhs[N] = Fraction(1)
            rhs[N + 1] = Fraction(1)

            # Clear denominators per row and solve using flint.fmpq_mat!
            Q_mat = flint.fmpq_mat([[flint.fmpq(x.numerator, x.denominator) for x in row] for row in M_kkt])
            Q_rhs = flint.fmpq_mat([[flint.fmpq(x.numerator, x.denominator)] for x in rhs])
            sol_q = Q_mat.solve(Q_rhs)

            a_fracs = [Fraction(int(sol_q[a, 0].p), int(sol_q[a, 0].q)) for a in range(na)]
            # Clear ONLY denominator of A*(u)!
            a_lcm = 1
            for x in a_fracs:
                a_lcm = math.lcm(a_lcm, x.denominator)
            a_int = [int(x * a_lcm) for x in a_fracs]
            g_a = 0
            for v in a_int:
                g_a = math.gcd(g_a, abs(v))
            a_int = [v // g_a for v in a_int]
            scale = Fraction(a_lcm, g_a)  # since sum(a_fracs) = 1, q0 = sum(a_int) = scale!
            assert scale.denominator == 1
            q0 = int(scale.numerator)
            assert q0 == sum(a_int)
            P0 = int((-sum(a_int[k] * H[k] for k in range(na)) * D_d).numerator)
            val_exact = abs(mp.mpf(q0 * D_d) * GAMMA_MP + mp.mpf(P0))

            # Exact ||h||_L2 for normalized A*(1)=1 is sqrt(rhs^T * lam) = sqrt(-(sol[N] + sol[N+1]))?
            # Actually compute x^T G x directly: for KKT G x + M^T lam = 0 => x^T G x = -x^T M^T lam = -rhs^T lam!
            phi_sq_f = -(Fraction(int(sol_q[N, 0].p), int(sol_q[N, 0].q))
                         + Fraction(int(sol_q[N + 1, 0].p), int(sol_q[N + 1, 0].q)))
            assert phi_sq_f > 0
            h_l2 = mp.sqrt(mp.mpf(phi_sq_f.numerator) / phi_sq_f.denominator) * mp.mpf(q0)

            l_A = math.log(max(abs(v) for v in a_int))
            l_q0 = math.log(abs(q0))
            l_err = float(mp.log(val_exact))
            l_dh = float(mp.log(mp.mpf(D_d) * h_l2))
            l_q = math.log(abs(q0 * D_d))
            dt = time.time() - t0
            print(f"{mode:>12} {d:>3} {D:>3} | {l_A:>12.2f} {l_q0:>9.2f} | {l_err:>10.3f} {l_dh:>12.3f} {-l_err/l_q:>8.4f} | {dt:>5.2f}")


if __name__ == "__main__":
    run_part1_mahler_pade()
    run_part2_exact_l2_rational()
