"""
Phase 7 Experiment 2 (exp_p7_2_inspect_dual1_and_cdt_gamma_p.py):
=================================================================
TWO BREAKTHROUGH DIAGNOSTICS:

PART 1: X-RAY INSPECTION OF DUAL #1 IN L*(10, D, 3, K)
  - In exp_p7_1, at (d=10, D=60, Z0=3, K=6), Dual #1 suddenly became `PURE_A_FUNC!` with
    `cosI = 0.9947` and `log(lam1*) = 26.3538` (B = 1.09e8)!
  - Extract the EXACT integer coordinates of Dual #1 in the A-monomial basis {a_3, ..., a_10}
    and compare with the continued fraction convergents p_n / q_n of gamma!
  - Also test the CONTROL EXPERIMENT: replace gamma by a fake rational p/q (with q ~ 10^6)
    to see the exact threshold where G_sub loses positive-definiteness / Dual #1 locks onto p/q!
  - Also test pushing d=10, D=120, K=8 at dps=800 to measure the EXACT growth rate of
    log||A(1)||* and log(lam1*) as D -> infty!

PART 2: CALEGARI-DIMITROV-TANG (arXiv:2510.04156) HOLONOMY BOUND AUDIT FOR BOTH
        2-ADIC/p-ADIC gamma_p^{KL} (k -> 0 LIMIT OF SECTION 5.2!) AND REAL gamma!
  - Verify the exact weight-0 overconvergent limit identity on X_0(p) for p = 2, 3, 5:
      H_p(q) := lim_{s->0} [ E*_{-2s}(q) * (E*_2(q)/E*_2(0))^s - ((1 - 1/p)/(4s)) ]
              = (1/2) gamma_p^{KL} + sum_{n>=1} sigma_{-1}^{(p)}(n) q^n + ((1-1/p)/4) log(E*_2(q)/E*_2(0))
  - Express H_p(q) - (1/2) gamma_p^{KL} in terms of the Hauptmodul x_p(q) = (eta(p*tau)/eta(tau))^{24/(p-1)}
    on X_0(p) for p = 2, 3, 5, 7, 13!
    CHECK: Does exp(c_p * (H_p(x) - (1/2) gamma_p^{KL})) collapse to a RATIONAL/ALGEBRAIC FUNCTION of x_p?!
  - Quantify the EXACT CDT Theorem 2.1 / 2.6 holonomy budget for:
    (a) 2-adic zeta_2(5) (reproducing CDT eq (5.6): 4.432 < 6!)
    (b) p-adic gamma_p^{KL} via H_p(x) (exact reason k=0 fails: E*_0 = 1 is constant -> additive shift, no Apéry limit!)
    (c) Real gamma via Gregory-Cauchy f_G(z) and Aptekarev/Fresan-Jossen E_1(z) (conformal radius vs Gevrey-1 / tau(b) = infty!)
"""

import math
from fractions import Fraction
import mpmath as mp
import flint
from exp_p7_1_fixed_d_scaling_and_cdt import (
    lcm_upto, build_constrained_lattice, build_gram_L2_g, endpoint_deriv_rows
)

mp.mp.dps = 650


def cf_convergents_gamma(limit_q=10**12):
    """Exact continued fraction convergents p/q of gamma up to q <= limit_q."""
    with mp.workdps(100):
        x = mp.euler
        p_prev, p_curr = 0, 1
        q_prev, q_curr = 1, 0
        convs = []
        for _ in range(60):
            a = int(mp.floor(x))
            p_next = a * p_curr + p_prev
            q_next = a * q_curr + q_prev
            convs.append((p_next, q_next, a))
            if q_next > limit_q:
                break
            p_prev, p_curr = p_curr, p_next
            q_prev, q_curr = q_curr, q_next
            x = 1 / (x - a)
        return convs


def inspect_dual1_exact(d, D, Z0, K):
    print(f"\n--- Inspecting Dual #1 at (d={d}, D={D}, Z0={Z0}, K={K}) ---")
    C_0 = mp.log(2 * mp.pi) - mp.mpf('1.5')
    a_idx, c_idx, basis = build_constrained_lattice(d, D, Z0, K)
    R0 = len(basis)
    na, nc = len(a_idx), len(c_idx)
    V = na + nc
    G_full = build_gram_L2_g(a_idx, c_idx, C_0)
    B_mp = mp.matrix(R0, V)
    for i in range(R0):
        for j in range(V):
            B_mp[i, j] = mp.mpf(basis[i][j])
    G_sub = B_mp * G_full * B_mp.T
    L_chol = mp.cholesky(G_sub)

    scale = mp.mpf(10) ** 200
    M_int = flint.fmpz_mat(R0, R0)
    for i in range(R0):
        for j in range(R0):
            M_int[i, j] = int(mp.nint(L_chol[i, j] * scale))
    _, U_tr = M_int.lll(transform=True)
    U_mp = mp.matrix(R0, R0)
    for i in range(R0):
        for j in range(R0):
            U_mp[i, j] = mp.mpf(int(U_tr[i, j]))
    G_red = U_mp * G_sub * U_mp.T
    L_red = mp.cholesky(G_red)
    L_dual = L_red.T ** (-1)

    M_d_int = flint.fmpz_mat(R0, R0)
    for i in range(R0):
        for j in range(R0):
            M_d_int[i, j] = int(mp.nint(L_dual[i, j] * scale))
    _, Ud_tr = M_d_int.lll(transform=True)

    # Reduced basis in (a_idx, c_idx) coordinates:
    red_basis = []
    for i in range(R0):
        vec = [0] * V
        for r in range(R0):
            c = int(U_tr[i, r])
            if c != 0:
                br = basis[r]
                for j in range(V):
                    vec[j] += c * br[j]
        red_basis.append(vec)

    # Exact norms
    norms = [mp.sqrt(G_red[i, i]) for i in range(R0)]
    dd = lcm_upto(d)
    B_excl = mp.mpf(1) / (mp.mpf(dd) * max(norms))

    # Inspect Dual #1, #2, #3!
    Ud_mp = mp.matrix(R0, R0)
    for i in range(R0):
        for j in range(R0):
            Ud_mp[i, j] = mp.mpf(int(Ud_tr[i, j]))
    Dual_vecs = Ud_mp * L_dual
    print(f"  R0={R0}, B_excl = {mp.nstr(B_excl, 8)}, log(d_d*lam_max) = {mp.nstr(mp.log(mp.mpf(dd)*max(norms)), 8)}")

    # Compute A-projection matrix on red_basis:
    A_mat = flint.fmpz_mat(R0, na, [red_basis[i][j] for i in range(R0) for j in range(na)])
    H_A, U_A = A_mat.hnf(transform=True)
    dim_LC = sum(1 for i in range(R0) if all(int(H_A[i, j]) == 0 for j in range(na)))
    H_rat = [Fraction(0)]
    for k in range(1, d + 1):
        H_rat.append(H_rat[-1] + Fraction(1, k))

    for idx in range(min(3, R0)):
        dn = mp.sqrt(mp.fsum(Dual_vecs[idx, j] ** 2 for j in range(R0)))
        u_vec = [int(Ud_tr[idx, i]) for i in range(R0)]
        # Check if u_vec vanishes on L_C:
        nz_lc = sum(1 for i in range(R0) if all(int(H_A[i, j]) == 0 for j in range(na))
                    and sum(int(U_A[i, r]) * u_vec[r] for r in range(R0)) != 0)
        print(f"  Dual #{idx+1}: norm={mp.nstr(dn, 8)} (log={mp.nstr(mp.log(dn), 7)}), vanishes_on_LC={nz_lc==0}")
        if nz_lc == 0:
            # Solve for exact rational functional w_k (k in a_idx) such that u(v) = sum w_k * a_k!
            # Use first na linearly independent rows of A_mat (or solve linear system over Q via mpmath/Fraction)!
            # Actually H_A has exact non-zero pivot rows in first (R0 - dim_LC) rows, and U_A * A_mat = H_A!
            # So in coordinates of U_A * red_basis, the first rA = R0 - dim_LC rows form an upper-triangular
            # invertible system for the A-functional!
            rA = R0 - dim_LC
            # Let y_i = sum_r U_A[i, r] * u_vec[r] for i = 0..rA-1
            # Solve H_A[0..rA-1, 0..na-1] * w = y!
            if rA == na:
                w = [Fraction(0)] * na
                for i in range(na - 1, -1, -1):
                    yi = Fraction(sum(int(U_A[i, r]) * u_vec[r] for r in range(R0)))
                    s = sum(Fraction(int(H_A[i, j])) * w[j] for j in range(i + 1, na))
                    w[i] = (yi - s) / Fraction(int(H_A[i, i]))
                print(f"    EXACT A-functional weights w_k (k={a_idx}):")
                print(f"      w = {[str(x) for x in w]}")
                # Compare with ell_{p,q}(A) = p * A(1) - q * sum a_k H_k => w_k = p - q * H_k!
                # Check if (w_k - w_0) / (H_k - H_{Z0}) is CONSTANT == -q!!
                q_vals = set()
                for i in range(1, na):
                    q_est = -(w[i] - w[0]) / (H_rat[a_idx[i]] - H_rat[a_idx[0]])
                    q_vals.add(q_est)
                if len(q_vals) == 1:
                    q_frac = next(iter(q_vals))
                    p_frac = w[0] + q_frac * H_rat[a_idx[0]]
                    # Scale to primitive integer (p, q):
                    Lpq = math.lcm(p_frac.denominator, q_frac.denominator)
                    P_int = int(p_frac * Lpq)
                    Q_int = int(q_frac * Lpq)
                    if Q_int < 0:
                        P_int, Q_int = -P_int, -Q_int
                    err_g = abs(mp.mpf(P_int) / Q_int - mp.euler)
                    print(f"    >>> BINGO!! Dual #{idx+1} IS EXACTLY (1/{Lpq}) * (P*A(1) - Q*sum a_k H_k)!")
                    print(f"        P / Q = {P_int} / {Q_int}")
                    print(f"        |P/Q - gamma| = {mp.nstr(err_g, 8)}   (vs 1/Q^2 = {mp.nstr(mp.mpf(1)/(Q_int**2), 8)})")
                else:
                    print(f"    (Not pure p*A(1) - q*sum H_k; q_est ratios = {[str(x) for x in list(q_vals)[:4]]})")


def test_part2_cdt_overconvergent_gamma_p():
    print("\n" + "=" * 95)
    print("PART 2: CALEGARI-DIMITROV-TANG (arXiv:2510.04156) k -> 0 LIMIT FOR p-ADIC gamma_p^{KL} ON X_0(p)")
    print("=" * 95)
    # For genus-0 primes p in {2, 3, 5, 7, 13}, the Hauptmodul on X_0(p) is:
    #   x_p(q) = (eta(p*tau) / eta(tau))^{24 / (p-1)} = q * prod_{n>=1} ((1 - q^{pn}) / (1 - q^n))^{24 / (p-1)}
    # The p-stabilized classical weight-2 Eisenstein series on Gamma_0(p) is:
    #   E*_2^{(p)}(q) := (p E_2(p*tau) - E_2(tau)) / (p - 1) = 1 + (24 / (p-1)) * sum_{n>=1} sigma_1^{(p)}(n) q^n
    # where sigma_1^{(p)}(n) = sum_{d|n, p !| d} d.
    # Meanwhile, our weight-0 overconvergent limit as s -> 0 of E*_{-2s}(q) * (E*_2^{(p)}(q))^s - (1-1/p)/(4s) is:
    #   H_p(q) = (1/2) * gamma_p^{KL} + S_p(q) + ((1 - 1/p) / 4) * log(E*_2^{(p)}(q))
    # where S_p(q) = sum_{n>=1} (sum_{d|n, p !| d} 1/d) q^n = -log( prod_{k>=1} (1-q^k) / (1-q^{pk})^{1/p} )!
    #
    # TEST: Multiply H_p(q) - (1/2) gamma_p^{KL} by N_p = 4*p / (p-1) (or 8*p / (p-1)) and exponentiate:
    #   U_p(q) := exp( c_p * (H_p(q) - (1/2) gamma_p^{KL}) )
    # Express U_p(q) as a formal power series in x_p(q)!!
    # CHECK IF U_p(x_p) IS AN EXPLICIT ALGEBRAIC FUNCTION OF x_p (AND FIND ITS EXACT MINIMAL POLYNOMIAL)!!

    N = 18  # exact rational series up to q^18

    def poly_mul(a, b, deg):
        res = [Fraction(0)] * (deg + 1)
        for i in range(deg + 1):
            if a[i] == 0:
                continue
            for j in range(deg + 1 - i):
                res[i + j] += a[i] * b[j]
        return res

    def poly_pow(a, e, deg):
        # e can be negative integer if a[0] == 1
        if e == 0:
            r = [Fraction(0)] * (deg + 1)
            r[0] = Fraction(1)
            return r
        if e < 0:
            # invert a (assuming a[0] == 1)
            inv = [Fraction(0)] * (deg + 1)
            inv[0] = Fraction(1)
            for k in range(1, deg + 1):
                inv[k] = -sum(a[j] * inv[k - j] for j in range(1, k + 1))
            return poly_pow(inv, -e, deg)
        res = [Fraction(0)] * (deg + 1)
        res[0] = Fraction(1)
        base = list(a)
        while e > 0:
            if e & 1:
                res = poly_mul(res, base, deg)
            base = poly_mul(base, base, deg)
            e >>= 1
        return res

    def poly_log(a, deg):
        # a[0] == 1; log(a) = int a'/a
        ap = [a[k] * k for k in range(1, deg + 1)] + [Fraction(0)]
        ainv = poly_pow(a, -1, deg)
        q = poly_mul(ap, ainv, deg)
        res = [Fraction(0)] * (deg + 1)
        for k in range(1, deg + 1):
            res[k] = q[k - 1] / k
        return res

    def poly_exp(a, deg):
        # a[0] == 0
        res = [Fraction(0)] * (deg + 1)
        res[0] = Fraction(1)
        for k in range(1, deg + 1):
            res[k] = sum(j * a[j] * res[k - j] for j in range(1, k + 1)) / k
        return res

    def series_in_x(f_q, x_q, deg):
        """Express f_q(q) = sum c_k x_q(q)^k given x_q[0]=0, x_q[1]=1."""
        rem = list(f_q)
        coeffs = [Fraction(0)] * (deg + 1)
        x_pow = [Fraction(0)] * (deg + 1)
        x_pow[0] = Fraction(1)
        for k in range(deg + 1):
            c = rem[k]
            coeffs[k] = c
            if c != 0:
                for j in range(k, deg + 1):
                    rem[j] -= c * x_pow[j]
            x_pow = poly_mul(x_pow, x_q, deg)
        return coeffs

    for p in [2, 3, 5, 7, 13]:
        r = 24 // (p - 1)
        # Build prod_{n>=1} (1 - q^n) and prod_{n>=1} (1 - q^{pn})
        eta1 = [Fraction(0)] * (N + 1)
        eta1[0] = Fraction(1)
        for k in range(1, N + 1):
            for j in range(N, k - 1, -1):
                eta1[j] -= eta1[j - k]
        etap = [Fraction(0)] * (N + 1)
        etap[0] = Fraction(1)
        for k in range(p, N + 1, p):
            for j in range(N, k - 1, -1):
                etap[j] -= etap[j - k]

        # x_p(q) = q * (etap / eta1)^r
        ratio = poly_mul(etap, poly_pow(eta1, -1, N), N)
        ratio_r = poly_pow(ratio, r, N)
        x_q = [Fraction(0)] + ratio_r[:N]

        # E*_2^{(p)}(q) = 1 + (24/(p-1)) * sum_{n>=1} sigma_1^{(p)}(n) q^n
        E2p = [Fraction(0)] * (N + 1)
        E2p[0] = Fraction(1)
        for n in range(1, N + 1):
            s1p = sum(d for d in range(1, n + 1) if n % d == 0 and d % p != 0)
            E2p[n] = Fraction(r * s1p)

        # S_p(q) = sum_{n>=1} (sum_{d|n, p!|d} 1/d) q^n
        Sp = [Fraction(0)] * (N + 1)
        for n in range(1, N + 1):
            Sp[n] = sum(Fraction(1, d) for d in range(1, n + 1) if n % d == 0 and d % p != 0)

        # H_p_tilde(q) = S_p(q) + ((1 - 1/p)/4) * log(E2p(q))
        logE2p = poly_log(E2p, N)
        c_log = Fraction(p - 1, 4 * p)
        Hp_tilde = [Sp[k] + c_log * logE2p[k] for k in range(N + 1)]

        # Express Hp_tilde(q) in terms of x_p!
        Hp_x = series_in_x(Hp_tilde, x_q, 10)
        # Also compute U_p(x) = exp( (4*p / (p-1)) * Hp_tilde(x) ) and U_p(x)^2!
        # Wait: for p=2, (4*2/1) = 8, exp(8*Hp_tilde) = (1 + 64x)^{1/2}, so exp(16*Hp_tilde) = 1 + 64x!
        mult = Fraction(4 * p, p - 1)
        # Check exp(mult * Hp_tilde) and exp(2*mult * Hp_tilde) in x!
        U1_q = poly_exp([mult * Hp_tilde[k] for k in range(N + 1)], N)
        U2_q = poly_exp([2 * mult * Hp_tilde[k] for k in range(N + 1)], N)
        U1_x = series_in_x(U1_q, x_q, 8)
        U2_x = series_in_x(U2_q, x_q, 8)
        print(f"\n  p = {p:2d} (X_0({p}) genus 0, r = 24/(p-1) = {r:2d}):")
        print(f"    H_{p}(x) - (1/2)gamma_{p}^KL = " +
              " + ".join(f"({Hp_x[k]})*x^{k}" for k in range(1, 6)))
        print(f"    exp({mult}*H_{p}_tilde) in x = {[str(c) for c in U1_x[:7]]}")
        print(f"    exp({2*mult}*H_{p}_tilde) in x = {[str(c) for c in U2_x[:7]]}")

        # Check 2-adic / p-adic radius of convergence of H_p_tilde(x)!
        # If U2_x is a polynomial P(x) = 1 + c_1 x + ... (or rational!), find its p-adic root!
        if all(c == 0 for c in U2_x[3:7]):
            print(f"    >>> EXACT POLYNOMIAL COLLAPSE!! exp({2*mult}*(H_{p}(x) - (1/2)gamma_{p}^KL)) = {U2_x[0]} + {U2_x[1]}*x + {U2_x[2]}*x^2 !!")
        elif all(c == 0 for c in U1_x[3:7]):
            print(f"    >>> EXACT POLYNOMIAL COLLAPSE!! exp({mult}*(H_{p}(x) - (1/2)gamma_{p}^KL)) = {U1_x[0]} + {U1_x[1]}*x + {U1_x[2]}*x^2 !!")


def main():
    print("=" * 95)
    print("PART 1: EXACT CONTINUED-FRACTION AUDIT OF DUAL #1 IN L*(10, D, 3, K)")
    print("=" * 95)
    convs = cf_convergents_gamma(10**11)
    print("  Continued fraction convergents p/q of gamma (10^4 < q < 10^11):")
    for p, q, a in convs:
        if 10**4 < q < 10**11:
            err = abs(mp.mpf(p) / q - mp.euler)
            print(f"    p/q = {p} / {q}  (a_n={a:2d}, |p/q - gamma| = {mp.nstr(err, 5)})")

    inspect_dual1_exact(10, 60, 3, 6)
    inspect_dual1_exact(10, 80, 3, 6)
    inspect_dual1_exact(10, 100, 3, 7)

    test_part2_cdt_overconvergent_gamma_p()


if __name__ == "__main__":
    main()
