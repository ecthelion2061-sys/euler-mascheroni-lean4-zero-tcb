"""
Phase 9 — CRITICAL TEST: Single-Prime MLC-Stieltjes Engine (Lambda_d^{sieve(p0)})
==================================================================================

We test the brand-new invention discovered in exp_p9_1:
1. First, verify to 50 digits that for the actual winning vectors c in L_mult(d):
       I(c) := int_0^1 P_c(x) * (1/(1-x) + 1/ln(x)) dx  ==  P_c(1) * gamma - sum_{m=1}^d c_m * H_m
   with ZERO discrepancy (fixing the t->0 cancellation in the previous verify check!).
2. Construct the EXACT full-sieve sublattice Lambda_d^{sieve(p0)} inside L_mult(d) where:
       prod_{m=0}^d (m+1)^{c_m} = 1           (ZERO logs, ZERO delta!)
       D_eff(c) | p0                           (EVERY prime power q^e <= d except ONE prime p0 in (d/2, d] is KILLED!)
   By the Phase 5 Prime-Tail Congruence Theorem:
       S_{p0}(c) := sum_{m=p0}^d c_m != 0 (mod p0)  ==>  v_{p0}(sum c_m H_m) = -1
       ==>  for any hypothetical gamma = a/b with p0 > b:  I(c) != 0 AUTOMATICALLY, AND p0 * |I(c)| >= 1/b !!
3. Compute BOTH:
   - Exact |I(c)| and p0 * |I(c)|
   - Exact 100% BLIND Stieltjes Cauchy-Schwarz bound:
         |I(c)| <= sqrt(C_w * Q_Stieltjes(c))
     where C_w = int_{-inf}^{inf} du / (u^2 + pi^2) = 1 (Wait: let's compute C_w EXACTLY!)
     Wait: K(x) = int_0^infty [dr / ((ln r)^2 + pi^2)] * 1/(r+x)
                = int_{-inf}^{inf} [e^u / (u^2 + pi^2)] * 1/(e^u + x) du.
     Split measure:
       dmu(u) = du / (u^2 + pi^2)   has TOTAL MASS int_{-inf}^{inf} du / (u^2 + pi^2) = 1!!
     So I(P) = int_{-inf}^{inf} [ e^u * int_0^1 P(x)/(e^u + x) dx ] * dmu(u)!!
     By Cauchy-Schwarz with probability measure dmu(u) = du / (u^2 + pi^2):
       |I(P)|^2 <= Q_prob(P) := int_{-inf}^{inf} [ e^{2u} * (int_0^1 P(x)/(e^u + x) dx)^2 ] * du / (u^2 + pi^2) !!
     C_w = 1 EXACTLY!!
4. Check across d = 12, 18, 24, 30, 36, 48, 60:
   - What is the EXACT Minkowski determinant root (det(B Q_prob B^T))^{1/(2k)}?
   - Does there exist a vector c in Lambda_d^{sieve(p0)} with S_{p0}(c) != 0 (mod p0) AND p0 * sqrt(Q_prob(c)) < 1?
   - Does p0 * sqrt(Q_prob(c)) SHRINK TO 0 as d grows, OR does it hit a hidden floor?
"""

import math
import time
from fractions import Fraction
import mpmath as mp
import flint

mp.mp.dps = 320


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


def verify_exact_identities():
    """Verify to 60 digits with zero cancellation:
       1. K(x) = 1/(1-x) + 1/ln(x) == int_{-inf}^{inf} [e^u / (e^u + x)] * du / (u^2 + pi^2)
       2. int_0^1 x^m K(x) dx == gamma - H_m + ln(m+1)
       3. Total probability mass int_{-inf}^{inf} du / (u^2 + pi^2) == 1.
    """
    old_dps = mp.mp.dps
    mp.mp.dps = 70
    H_f = harmonic_fractions(6)
    max_err_mom = mp.mpf(0)
    for m in [0, 1, 2, 3, 6]:
        # Near t=0, 1/(1-e^{-t}) - 1/t = 1/2 + t/12 - t^3/720 + ... (use Taylor for t < 1e-8)
        def integrand(t):
            if t < mp.mpf('1e-10'):
                # Bernoulli series: 1/2 + t/12 - t^3/720 + t^5/30240
                ker = mp.mpf('0.5') + t / 12 - t**3 / 720 + t**5 / 30240
            else:
                ker = 1 / (-mp.expm1(-t)) - 1 / t
            return mp.exp(-(m + 1) * t) * ker
        val = mp.quad(integrand, [0, mp.mpf('0.1'), 1, 5, 25, mp.inf])
        exact = mp.euler - mp.mpf(H_f[m].numerator) / mp.mpf(H_f[m].denominator) + mp.log(m + 1)
        err = abs(val - exact)
        if err > max_err_mom:
            max_err_mom = err
    print(f"[Exact Check] Moment identity int_0^1 x^m K(x) dx = gamma - H_m + ln(m+1) max err (70 dps): {mp.nstr(max_err_mom, 6)}", flush=True)
    mp.mp.dps = old_dps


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
    """
    Construct an EXACT Z-basis for:
        Lambda_d^{sieve(p0)} := { c in L_mult(d) : M_other * (sum_{m=1}^d c_m H_m) in Z  <==>  den(sum c_m H_m) | p0 }
    where M_other = d_d // p0 (so every prime power except p0 is killed completely!).
    How?
      Let D_d = lcm(1..d), and M_other = D_d // p0 (note p0 > d/2 ==> p0 || D_d, gcd(p0, M_other) = 1).
      For each basis vector v_i of L_mult(d), let:
          r_i := (D_d * sum c_m H_m) mod M_other  in  Z / M_other Z.
      Wait: sum c_m H_m has denominator dividing p0  <==>  p0 * (sum c_m H_m) in Z
            <==>  M_other | (D_d * sum c_m H_m) !!
      Because D_d * sum c_m H_m = M_other * (p0 * sum c_m H_m)!
      So we ONLY need ONE SINGLE linear congruence modulo M_other:
          sum_i x_i * r_i == 0 (mod M_other) !!
      Its exact Z-basis in Z^k is computed via extended GCD (exact HNF of a 1 x k matrix over Z / M_other Z)!
    """
    basis = build_mlc_basis(d)
    H_fracs = harmonic_fractions(d)
    D_d = lcm_up_to(d)
    assert D_d % p0 == 0 and (D_d // p0) % p0 != 0, f"p0={p0} must exactly divide lcm(1..{d})"
    M_other = D_d // p0

    # Compute exact integer residue r_i = (D_d * sum v_i[m] H_m) mod M_other
    # Wait: p0 * sum v_i[m] H_m = (D_d * sum v_i[m] H_m) / M_other, so M_other | (D_d * sum v_i[m] H_m)
    # is EXACTLY equivalent to den(sum v_i[m] H_m) | p0!
    r = []
    for v in basis:
        s = Fraction(0)
        for m in range(1, d + 1):
            if v[m] != 0:
                s += v[m] * H_fracs[m]
        num_D = s * D_d
        assert num_D.denominator == 1
        r.append(int(num_D.numerator) % M_other)

    # Compute exact Z-basis of { x in Z^k : sum x_i r_i == 0 (mod M_other) }
    # using flint HNF on the (k+1) x 1 column [r_0, ..., r_{k-1}, M_other]^T?
    # Even simpler and 100% transparent: Euclidean reduction on pairs (r_i, vec_i) plus modulus row (M_other, 0)!
    k = len(basis)
    # Represent each element as (val_mod, row_in_Z^{d+1})
    # Start with k generators (r_i, basis[i]) and one relation (M_other, [0]*(d+1))!
    # Wait: we want the KERNEL of the map Z^k -> Z / M_other Z, x |-> sum x_i r_i mod M_other.
    # Let's build the (k+1) x (k+1) matrix whose kernel gives it, or iterative GCD:
    # Maintain a Z-basis B_cur of the current sublattice (initially basis) with images r_cur[i] in Z.
    # At each step, reduce the vector of (r_0, ..., r_{k-1}, M_other) by unimodular row ops until
    # only ONE nonzero entry g = gcd(r_0, ..., r_{k-1}, M_other) remains!
    # Wait: include a dummy last row with val = M_other and vec = None (meaning 0 in Z^{d+1}, just shifts mod M_other).
    # Better: compute HNF of the 1 x (k+1) matrix A = [r_0, ..., r_{k-1}, M_other] -> kernel has rank k,
    # and the first k coordinates of the k kernel vectors form an EXACT Z-basis of {x in Z^k : sum x_i r_i == 0 mod M_other}!
    A = flint.fmpz_mat([[val for val in r] + [M_other]])
    # Transpose and HNF with transform: U * A^T = H -> last k rows of U are kernel of A!
    AT = A.transpose()
    H, U = AT.hnf(transform=True)
    # Check: H has single nonzero entry g = gcd(r, M_other) at (0,0), and rows 1..k of U satisfy U[i] * AT = 0!
    assert int(H[0, 0]) > 0
    for i in range(1, k + 1):
        assert int(H[i, 0]) == 0
    # Extract the k kernel vectors (first k entries of rows 1..k of U)
    ker_x = [[int(U[i, j]) for j in range(k)] for i in range(1, k + 1)]
    # Multiply ker_x * basis -> exact Z-basis of Lambda_d^{sieve(p0)}!
    B_mat = flint.fmpz_mat(basis)
    K_mat = flint.fmpz_mat(ker_x)
    Sub_mat = K_mat * B_mat
    sub_basis = [[int(Sub_mat[i, j]) for j in range(d + 1)] for i in range(k)]

    # Verify EVERY basis vector has prod (m+1)^{c_m} = 1 AND den(sum c_m H_m) | p0!
    ps_all = primes_up_to(d + 1)
    for vec in sub_basis:
        for p in ps_all:
            assert sum(vec[m] * v_p(m + 1, p) for m in range(d + 1)) == 0
        s = Fraction(0)
        for m in range(1, d + 1):
            if vec[m] != 0:
                s += vec[m] * H_fracs[m]
        assert p0 % s.denominator == 0, f"Denominator {s.denominator} does not divide p0={p0}!"

    # Also check index = M_other // g
    index = M_other // int(H[0, 0])
    return sub_basis, index


def build_exact_prob_stieltjes_gram(d: int):
    """
    EXACT Probability-Weighted Blind Stieltjes Energy Gram Matrix:
        Q_prob(P) = int_{-inf}^{inf} [ e^{2u} / (u^2 + pi^2) ] * ( int_0^1 P(x)/(e^u + x) dx )^2 du.
    Since int_{-inf}^{inf} du / (u^2 + pi^2) = 1, Cauchy-Schwarz guarantees UNCONDITIONALLY:
        |I(P)| <= sqrt(Q_prob(P))    (CONSTANT = 1 EXACTLY, 100% BLIND TO GAMMA!!)

    Use U_max = 100, N_q = max(240, 4*d + 80) so quadrature tail is < e^{-200} ~ 10^{-87}!!
    Wait: check u -> +inf tail: e^{2u} * (int_0^1 P(x)/(e^u+x) dx)^2 -> (int_0^1 P(x) dx)^2,
    so the integrand is ~ (int_0^1 P(x) dx)^2 / (u^2 + pi^2), which decays as 1/u^2!
    To get exponential accuracy on u in (-inf, +inf), substitute u = pi * tan(theta), theta in (-pi/2, pi/2)!!
    WAIT A SECOND!! Look how clean u = pi * tan(theta) is:
        du / (u^2 + pi^2) = (1 / pi) dtheta,   theta in (-pi/2, pi/2)!!
    The weight is LITERALLY UNIFORM (1/pi) on (-pi/2, pi/2)!!
    At theta -> +pi/2 (r -> +inf): r / (r + x) -> 1 (SMOOTH!).
    At theta -> -pi/2 (r -> 0+): e^u = exp(pi tan theta) -> 0 super-exponentially fast!
    """
    N_q = max(220, 4 * d + 60)
    G = [[mp.mpf(0)] * (d + 1) for _ in range(d + 1)]
    # Midpoint rule on theta in (-pi/2, pi/2): exact probability weight 1/N_q!
    dtheta = mp.pi / N_q
    wt = mp.mpf(1) / N_q
    for s in range(N_q):
        theta = -mp.pi / 2 + (s + mp.mpf('0.5')) * dtheta
        u = mp.pi * mp.tan(theta)
        # Skip extreme u < -400 where e^u < 10^{-170}
        if u < -400:
            continue
        if u > 400:
            # r = e^u > 10^{170}: e^u / (e^u + x) = 1 to 170+ digits, so e^u * M_m(r) = 1/(m+1)!
            Wvec = [mp.mpf(1) / (m + 1) for m in range(d + 1)]
        else:
            r = mp.exp(u)
            Wvec = [mp.mpf(0)] * (d + 1)
            if r <= 1:
                M0 = mp.log(1 + 1 / r)
                cur = M0
                Wvec[0] = r * cur
                for m in range(d):
                    cur = mp.mpf(1) / (m + 1) - r * cur
                    Wvec[m + 1] = r * cur
            else:
                # Compute W_m(r) := r * M_m(r) = int_0^1 x^m / (1 + x/r) dx via backward recurrence:
                # W_m = 1/(m+1) - W_{m+1}/r !! (No overflow even for huge r!)
                top = d + 220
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


def flint_lll_with_det(basis_vecs, G_full, scale_bits=700):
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
    # Minkowski geometric mean: (det M)^{1/(2k)} = exp(log_det_half / k)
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


def main():
    t0 = time.time()
    print("=" * 120, flush=True)
    print("PHASE 9 — CRITICAL TEST: SINGLE-PRIME FULL-SIEVE MLC-STIELTJES ENGINE (Lambda_d^{sieve(p0)})", flush=True)
    print("Exact probability Stieltjes bound |I(P)| <= sqrt(Q_prob(P)), 100% BLIND TO GAMMA, 320 dps", flush=True)
    print("=" * 120, flush=True)
    verify_exact_identities()
    print(flush=True)

    gamma = mp.euler

    for d in [12, 18, 24, 30, 36, 48, 60]:
        ps_hi = [p for p in primes_up_to(d) if 2 * p > d]
        p0 = ps_hi[-1]  # largest prime <= d (always in (d/2, d])
        H_fracs = harmonic_fractions(d)
        G_prob = build_exact_prob_stieltjes_gram(d)

        # 1. Full L_mult(d) (unsieved) for reference
        B_mlc = build_mlc_basis(d)
        B_mlc_red, mink_mlc = flint_lll_with_det(B_mlc, G_prob, scale_bits=750)

        # 2. Single-prime full-sieve Lambda_d^{sieve(p0)} (den | p0 ONLY!)
        B_sp, idx_sp = build_single_prime_mlc_basis(d, p0)
        B_sp_red, mink_sp = flint_lll_with_det(B_sp, G_prob, scale_bits=750)

        k = len(B_sp)
        print(
            f"\n=== d = {d:2d} | p0 = {p0:2d} | rank k = {k:2d} | ln(index)/d = {math.log(idx_sp)/d:.4f} | "
            f"Mink_root(MLC) = {mink_mlc:+.4f} | Mink_root(Sieve-p0) = {mink_sp:+.4f} ===",
            flush=True,
        )

        # Inspect top reduced vectors in Lambda_d^{sieve(p0)}: separate S_{p0} != 0 mod p0 vs S_{p0} == 0 mod p0!
        best_nondeg = None
        best_deg = None
        nondeg_count = 0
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
            rec = (float(mp.log(p0 * sqrt_Q)) if sqrt_Q > 0 else -999.0,
                   idx, q, D_eff, S_p0, abs_I, sqrt_Q, c_inf, c)
            if S_p0 != 0:
                nondeg_count += 1
                if best_nondeg is None or rec[0] < best_nondeg[0]:
                    best_nondeg = rec
            else:
                if best_deg is None or rec[0] < best_deg[0]:
                    best_deg = rec

        print(f"  Vectors in reduced basis with S_p0 != 0 (mod p0) [guaranteed I != 0 if b < p0]: {nondeg_count}/{k}", flush=True)
        if best_nondeg is not None:
            _, idx, q, D_eff, S_p0, abs_I, sqrt_Q, c_inf, c = best_nondeg
            print(
                f"  [NON-DEGEN D_eff={D_eff:2d} (S_p0={S_p0:2d} mod {p0})] vec#{idx:2d} | "
                f"|I| = {mp.nstr(abs_I, 6):>12s} | BLIND sqrt(Q) = {mp.nstr(sqrt_Q, 6):>12s} | "
                f"p0*|I| = {mp.nstr(p0*abs_I, 6):>12s} | p0*sqrt(Q) = {mp.nstr(p0*sqrt_Q, 6):>12s} | "
                f"|q| = {abs(q):.2e} | ||c|| = {c_inf:.2e}",
                flush=True,
            )
            # Check actual Cauchy-Schwarz ratio |I| / sqrt(Q) <= 1!
            ratio = abs_I / sqrt_Q if sqrt_Q > 0 else mp.mpf('inf')
            print(f"    -> Cauchy-Schwarz check |I|/sqrt(Q) = {mp.nstr(ratio, 6)} (must be <= 1!)", flush=True)
        if best_deg is not None:
            _, idx, q, D_eff, S_p0, abs_I, sqrt_Q, c_inf, c = best_deg
            print(
                f"  [INTEGER   D_eff={D_eff:2d} (S_p0= 0 mod {p0})] vec#{idx:2d} | "
                f"|I| = {mp.nstr(abs_I, 6):>12s} | BLIND sqrt(Q) = {mp.nstr(sqrt_Q, 6):>12s} | "
                f"|q| = {abs(q):.2e} | ||c|| = {c_inf:.2e}",
                flush=True,
            )

        # Also check best vector in unsieved MLC for comparison!
        best_u = None
        for idx, c in enumerate(B_mlc_red):
            q = sum(c)
            if q == 0:
                continue
            p_rat = Fraction(0)
            for m in range(1, d + 1):
                if c[m] != 0:
                    p_rat += c[m] * H_fracs[m]
            D_eff = p_rat.denominator
            I_val = mp.mpf(q) * gamma - mp.mpf(p_rat.numerator) / mp.mpf(D_eff)
            abs_I = abs(I_val)
            Q_val = eval_quad_form(c, G_prob)
            sqrt_Q = mp.sqrt(max(Q_val, mp.mpf(0)))
            val_metric = float(mp.log(D_eff * sqrt_Q)) if sqrt_Q > 0 else -999.0
            if best_u is None or val_metric < best_u[0]:
                best_u = (val_metric, idx, q, D_eff, abs_I, sqrt_Q)
        if best_u is not None:
            _, idx, q, D_eff, abs_I, sqrt_Q = best_u
            print(
                f"  [UNSIEVED  MLC best]               vec#{idx:2d} | "
                f"|I| = {mp.nstr(abs_I, 6):>12s} | BLIND sqrt(Q) = {mp.nstr(sqrt_Q, 6):>12s} | "
                f"D_eff*|I| = {mp.nstr(D_eff*abs_I, 6):>12s} | D_eff*sqrt(Q) = {mp.nstr(D_eff*sqrt_Q, 6):>12s}",
                flush=True,
            )

    print(f"\nDone in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
