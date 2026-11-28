"""
Experiment P4-3: Real Number Theory Probe — CM Points, Kronecker Limit Formula,
Borcherds Regularized Theta Lift, Alpoge's CM Inert-Prime Derivation Divisibility (D^p = 0 mod p),
and p-adic Euler Constant gamma_p (Morita / Diamond).

Goals (Pure Number Theory — Zero Calculus Clichés):
1. Kronecker's First Limit Formula & Chowla-Selberg across ALL 9 Heegner class-number-1 CM fields
   D in {3, 4, 7, 8, 11, 19, 43, 67, 163}:
   Compute exact 60-digit values of:
     - E_const(tau_D) = 2*pi*(gamma - ln(2) - ln(sqrt(y_D) * |eta(tau_D)|^2))
     - L'(1, chi_{-D}) / L(1, chi_{-D})  and  L'(0, chi_{-D}) / L(0, chi_{-D})
   Verify the EXACT arithmetic coupling of gamma across CM points and check via PSLQ whether
   combining multiple Heegner fields cancels ln|eta(tau_D)| or isolates gamma.
2. Borcherds Singular Theta Lift / Quasi-Modular E_2(tau) & Alpoge Item 2 (D^p = 0 mod p on CM curve!):
   On the CM elliptic curve E_i (j = 1728, K = Q(i), inert primes p = 3 mod 4) and E_rho (j = 0, K = Q(sqrt(-3)),
   inert primes p = 2 mod 3):
   Verify Alpoge's Item 2 divisibility (p^{a/p + a/p^3 + ...}) directly on the algebraic Ramanujan
   differential ring (E_2, E_4, E_6) evaluated at tau = i and tau = rho, AND test whether Borcherds'
   theta-lift constant term (containing gamma - ln(2*pi)) inherits p-adic supersingular divisibility!
3. p-adic Number Theory (Diamond / Morita p-adic Euler constant gamma_p):
   Compute gamma_p = -Gamma_p'(0) to high p-adic precision for p = 3, 5, 7, 11, 13 via Mahler expansion
   and check whether gamma_p satisfies any low-height algebraic/rational relation or Kummer congruence
   coupling across primes!
4. RH-Enabled (Nov 2026!) Prime-Power / Mertens / Explicit Formula Check:
   Measure exact precision of sum_{n<=X} Lambda(n)/n - ln(X) + gamma vs O(ln^2 X / sqrt(X))
   and Robin's sigma(n) / (e^gamma n ln ln n) to nail down exact number-theoretic leverage of RH.
"""

import math
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 60


def dedekind_eta(tau):
    """High-precision Dedekind eta(tau) = q^{1/24} prod_{n>=1} (1 - q^n), q = exp(2*pi*i*tau)."""
    q = mp.exp(2j * mp.pi * tau)
    prod = mp.mpc(1)
    qn = q
    for n in range(1, 200):
        term = 1 - qn
        prod *= term
        if abs(qn) < mp.mpf('1e-65'):
            break
        qn *= q
    return mp.exp(2j * mp.pi * tau / 24) * prod


def kronecker_symbol(a: int, n: int) -> int:
    """Exact Kronecker symbol (a / n) for fundamental discriminant a < 0."""
    if n == 0:
        return 1 if abs(a) == 1 else 0
    if n < 0:
        raise ValueError("n must be >= 0")
    # Factor out 2s
    res = 1
    while n % 2 == 0:
        n //= 2
        if a % 2 == 0:
            return 0
        r = a % 8
        if r in (3, 5):
            res = -res
    # Now n is odd >= 1: Jacobi symbol (a | n)
    a_mod = a % n
    while a_mod != 0:
        while a_mod % 2 == 0:
            a_mod //= 2
            if n % 8 in (3, 5):
                res = -res
        a_mod, n = n, a_mod
        if a_mod % 4 == 3 and n % 4 == 3:
            res = -res
        a_mod %= n
    return res if n == 1 else 0


def dirichlet_L_and_deriv(D: int):
    """
    Compute L(1, chi_{-D}), L'(1, chi_{-D}), L(0, chi_{-D}), L'(0, chi_{-D})
    via Hurwitz zeta decomposition:
      L(s, chi) = D^{-s} sum_{a=1}^{D-1} chi(a) zeta(s, a/D).
    EXACT to 60 digits!
    """
    chi_vals = [kronecker_symbol(-D, a) for a in range(1, D)]
    # At s = 0: zeta(0, x) = 1/2 - x, zeta'(0, x) = ln(Gamma(x)) - 1/2 ln(2*pi)
    L0 = mp.fsum(chi_vals[a - 1] * (mp.mpf('0.5') - mp.mpf(a) / D) for a in range(1, D))
    # L'(0, chi) = -ln(D)*L(0, chi) + sum chi(a) * ln(Gamma(a/D))   (since sum chi(a) = 0!)
    Lp0 = -mp.log(D) * L0 + mp.fsum(chi_vals[a - 1] * mp.loggamma(mp.mpf(a) / D) for a in range(1, D))
    # By functional equation:
    #   Lambda(s) = (D/pi)^{s/2} Gamma((s+1)/2) L(s, chi) = Lambda(1-s)
    # So L(1, chi) = (pi / sqrt(D)) * L(0, chi)  (since Gamma(1/2)/Gamma(1) = sqrt(pi))!
    # Wait: (D/pi)^{1/2} Gamma(1) L(1) = (D/pi)^0 Gamma(1/2) L(0) => L(1) = pi / sqrt(D) * L(0)!
    L1 = (mp.pi / mp.sqrt(D)) * L0
    # And logarithmic derivative of functional equation:
    #   Lp1/L1 + Lp0/L0 = -ln(D/pi) - 1/2 (psi(1/2) + psi(1)) = gamma + ln(2*pi/D)!
    Lp1_over_L1 = mp.euler + mp.log(2 * mp.pi / D) - Lp0 / L0
    return L0, Lp0, L1, Lp1_over_L1


def v_p(n: int, p: int) -> int:
    if n == 0:
        return 999999
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def main():
    print("=" * 80)
    print("EXPERIMENT P4-3: REAL NUMBER THEORY PROBE (CM POINTS, BORCHERDS, ALPOGE D^p, p-ADIC)")
    print("=" * 80)

    gamma_mp = mp.euler

    # ------------------------------------------------------------------
    # PART 1: Kronecker First Limit Formula across all 9 Heegner CM fields!
    # ------------------------------------------------------------------
    print("\n--- PART 1: KRONECKER LIMIT FORMULA & CHOWLA-SELBERG ON ALL 9 HEEGNER CM FIELDS ---")
    heegner = [3, 4, 7, 8, 11, 19, 43, 67, 163]
    # For fundamental discriminant -D, tau_D = (D%2 + i*sqrt(D)) / 2 (gives norm-1 ideal lattice!)
    eta_logs = {}
    L_ratios_1 = {}
    L_ratios_0 = {}
    for D in heegner:
        tau = (mp.mpf(D % 2) + 1j * mp.sqrt(D)) / 2
        y = mp.im(tau)
        eta_val = dedekind_eta(tau)
        # Kronecker's formula for class number 1:
        #   L'(1, chi_{-D}) / L(1, chi_{-D}) = gamma + ln(2*pi/D) - L'(0)/L(0)
        # AND Chowla-Selberg:
        #   sqrt(y) * |eta(tau)|^2 = (1 / sqrt(2*pi*sqrt(D))) * prod Gamma(a/D)^{...}
        # Let's verify exact identity: L'(0)/L(0) + ln(D)/2 + ln(2*pi) + 2*ln(sqrt(y)|eta(tau)|^2) = 0?
        L0, Lp0, L1, Lp1_L1 = dirichlet_L_and_deriv(D)
        # Exact Kronecker identity for h(-D) = 1:
        #   -L'(0, chi)/L(0, chi) = ln(2*pi) + ln(sqrt(D))? Let's check exact residue!
        # Actually: zeta_K(s) = zeta(s) L(s, chi) has constant term gamma_K = gamma + L'(1)/L(1)
        # And Kronecker limit formula says for h=1:
        #   gamma_K = 2*gamma - ln(sqrt(D)) - 2*ln(sqrt(y)*|eta(tau)|^2) - 2*ln(2*pi)? Let's check!
        val_eta = mp.log(mp.sqrt(y) * abs(eta_val) ** 2)
        # Compute gamma_K = gamma + Lp1_L1
        gamma_K = gamma_mp + Lp1_L1
        # Check relation between Lp0/L0, val_eta, ln(D), ln(2*pi) (NO gamma!)
        diff_cs = (Lp0 / L0) + 2 * val_eta + mp.log(2 * mp.pi) + mp.mpf('0.5') * mp.log(D)
        # Wait: let's test PSLQ on [Lp0/L0, val_eta, ln(2*pi), ln(D), gamma, ln(2)]!
        rel_cs = mp.pslq([Lp0 / L0, val_eta, mp.log(2 * mp.pi), mp.log(D), gamma_mp, mp.log(2)], tol=mp.mpf('1e-40'), maxcoeff=100)
        eta_logs[D] = val_eta
        L_ratios_1[D] = Lp1_L1
        L_ratios_0[D] = Lp0 / L0
        print(f"  D={D:3d}: L'(0)/L(0)={mp.nstr(Lp0/L0, 14):>16s}, ln(sqrt(y)|eta|^2)={mp.nstr(val_eta, 14):>16s}, PSLQ(L'0/L0, eta, ln2pi, lnD, gamma, ln2)={rel_cs}")

    # Crucial Number-Theoretic Check:
    # Verify that across ALL 9 Heegner fields, L'(1)/L(1) + 2*ln(sqrt(y)|eta(tau)|^2) = gamma - ln(...)!
    print("\n  [CHECK] Isolating gamma from Kronecker Limit Formula across Heegner D:")
    for D in [3, 4, 7, 8, 11]:
        # From functional eq: L'(1)/L(1) = gamma + ln(2*pi/D) - L'(0)/L(0)
        # And Chowla-Selberg: L'(0)/L(0) = -ln(2*pi) - 2*ln(sqrt(y)|eta|^2) - (1/2)ln(D) ?? Check!
        cand = L_ratios_1[D] - 2 * eta_logs[D] - mp.log(4 * mp.pi ** 2 / mp.sqrt(D))
        # Let's use PSLQ on [gamma, L'(1)/L(1), ln(sqrt(y)|eta|^2), ln(2*pi), ln(D), ln(2)]
        rel_g = mp.pslq([gamma_mp, L_ratios_1[D], eta_logs[D], mp.log(2 * mp.pi), mp.log(D), mp.log(2)], tol=mp.mpf('1e-40'), maxcoeff=100)
        print(f"  D={D:2d}: PSLQ(gamma, L'1/L1, ln(sqrt(y)|eta|^2), ln(2pi), ln(D), ln(2)) = {rel_g}")

    # ------------------------------------------------------------------
    # PART 2: ALPOGE ITEM 2 — CM INERT-PRIME DIVISIBILITY D^p = 0 (mod p)
    # Test on the Ramanujan Differential Ring (E_2, E_4, E_6) at CM points!
    # ------------------------------------------------------------------
    print("\n--- PART 2: ALPOGE ITEM 2 (D^p = 0 mod p ON CM CURVES) FOR RAMANUJAN RING (E2, E4, E6) ---")
    # Ramanujan's differential system (theta = q d/dq = (1/2pi i) d/dtau):
    #   theta E2 = (E2^2 - E4) / 12
    #   theta E4 = (E2*E4 - E6) / 3
    #   theta E6 = (E2*E6 - E4^2) / 2
    # At CM point tau = i (j = 1728, K = Q(i)):
    #   E6(i) = 0, E2*(i) = E2(i) - 3/pi = 0 => E2(i) = 3/pi, E4(i) = 3 * (Gamma(1/4)^4 / (4 pi^3))^2!
    # Use the SERRE DERIVATIVE / algebraic invariant derivation D on the CM elliptic curve y^2 = 4x^3 - g2 x (g3 = 0):
    # Normalize E4(i) = 1, E6(i) = 0, and substitute E2(i) = 0 (this is the *non-holomorphic* weight-2
    # modular derivative partial_k = theta - k/12 * E2, i.e. the Ramanujan-Serre / Maass-Shimura operator
    # acting on modular forms evaluated at tau = i!!).
    # Wait: for modular form f of weight k, Serre derivative is partial(f) = theta(f) - (k/12)*E2*f!
    # Let's compute the exact integer sequence a_n := (12^n * partial^n(E4))|_{E4=1, E6=0, E2=0}
    # Wait: the Maass-Shimura / Katz algebraic derivative on E_i (with E2* = 0 at tau = i!) satisfies:
    #   D(E2*) = -E4 / 12   (since theta E2* = (E2*^2 - E4)/12 at E2*=0 -> -E4/12!)
    #   D(E4)  = -E6 / 3    (Wait: theta(E4) - (4/12) E2* E4 = -E6/3!)
    #   D(E6)  = -E4^2 / 2  (theta(E6) - (6/12) E2* E6 = -E4^2/2!)
    # Wait: let's iterate the EXACT Ramanujan operator theta as a polynomial in (e2, e4, e6)
    # and evaluate at (e2, e4, e6) = (0, 1, 0) (which IS the Katz algebraic derivative D^a / Omega^a
    # at the CM point tau = i, because the Hodge-splitting / antiholomorphic E2* vanishes at tau = i!!)!
    # Let's represent polynomials as dict {(i,j,k): Fraction} for e2^i e4^j e6^k!
    def ramanujan_theta(poly):
        out = {}
        def add(mon, coeff):
            if coeff == 0:
                return
            out[mon] = out.get(mon, Fraction(0)) + coeff
            if out[mon] == 0:
                del out[mon]
        for (i, j, k), c in poly.items():
            if i > 0:
                # i * e2^{i-1} e4^j e6^k * (e2^2 - e4)/12
                add((i + 1, j, k), c * Fraction(i, 12))
                add((i - 1, j + 1, k), -c * Fraction(i, 12))
            if j > 0:
                # j * e2^i e4^{j-1} e6^k * (e2*e4 - e6)/3
                add((i + 1, j, k), c * Fraction(j, 3))
                add((i, j - 1, k + 1), -c * Fraction(j, 3))
            if k > 0:
                # k * e2^i e4^j e6^{k-1} * (e2*e6 - e4^2)/2
                add((i + 1, j, k), c * Fraction(k, 2))
                add((i, j + 2, k - 1), -c * Fraction(k, 2))
        return out

    # Start with f = E4 (weight 4) and apply theta^a, evaluating at (e2=0, e4=1, e6=0)
    # Wait: at tau = i, (theta^a E4)|_{e2=0, e4=1, e6=0} is nonzero only for a = 0 mod 2!
    # Also compute (theta^a E2)|_{e2=0, e4=1, e6=0} — these are Hurwitz numbers H_{2a}!!
    poly_e2 = {(1, 0, 0): Fraction(1)}
    print("  Testing Alpoge Item 2 (inert primes p = 3 mod 4 in Q(i)) on CM derivatives (theta^a E2)|_{CM(i)}:")
    # Remember: theta^a E2 at (0, 1, 0) equals (-1)^... * Hurwitz numbers (up to 12^a / powers of 2,3)!
    # Multiply by 12^a? Wait: let's look directly at v_p(val) for odd primes p >= 5!
    vals_e2_cm = []
    cur = poly_e2
    for a in range(1, 35):
        cur = ramanujan_theta(cur)
        val = sum(c for (i, j, k), c in cur.items() if i == 0 and k == 0)
        vals_e2_cm.append((a, val))

    # Print v_p for inert primes p=7, 11, 19 (3 mod 4) vs split primes p=5, 13, 17 (1 mod 4)!
    for a, val in vals_e2_cm:
        if val != 0 and a in [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 29, 33]:
            num = abs(val.numerator)
            den = val.denominator
            # For odd primes p >= 5, den only has 2,3 (Wait: let's check!)
            inert_vp = " ".join(f"p={p}:{v_p(num,p)-v_p(den,p)}(pred={a//p + a//(p**3)})" for p in [7, 11, 19] if p <= a)
            split_vp = " ".join(f"p={p}:{v_p(num,p)-v_p(den,p)}" for p in [5, 13, 17] if p <= a)
            print(f"    a={a:2d}: INERT(3 mod 4) [{inert_vp}] | SPLIT(1 mod 4) [{split_vp}]")

    # ------------------------------------------------------------------
    # PART 3: CHECKING BORCHERDS / HURWITZ-NUMBERS vs GAMMA!
    # Wait: the CM values (theta^{2k-1} E2)|_{i} are HURWITZ NUMBERS (which give L(2k, chi_{-4}) / Omega^{2k})!
    # Now check: WHAT ABOUT p-adic Euler constant gamma_p (Diamond 1977) for p = 3, 5, 7, 11?
    # ------------------------------------------------------------------
    print("\n--- PART 3: p-ADIC EULER CONSTANT gamma_p (DIAMOND / MORITA) ---")
    # Diamond's exact formula: gamma_p = -Gamma_p'(0) = lim_{k->infty} (1/p^k) sum_{1<=j<p^k, p \nmid j} log_p(j)
    # Wait: by Mahler / Morita, Gamma_p(n) = (-1)^n prod_{1<=j<n, p \nmid j} j.
    # For n = p^k: Gamma_p(p^k) = (-1)^{p^k} prod_{1<=j<p^k, p \nmid j} j = -1 + p^k * (...) (Wilson's theorem mod p^k!)
    # Specifically, by Diamond / Washington:
    #   Gamma_p(0) = 1, and (Gamma_p(p^k) - 1) / p^k -> Gamma_p'(0) = -gamma_p  (for odd p >= 3)!
    # Wait: check sign! Gamma_p(n+1) = -n Gamma_p(n) if p \nmid n, else -Gamma_p(n).
    # Since Gamma_p(0) = 1, Gamma_p(1) = -1, Gamma_p(2) = +1, ..., Gamma_p(p^k) = (-1)^{p^k} * (p^k)!_p!
    # For odd p: (-1)^{p^k} = -1, and by generalized Wilson's theorem, prod_{1<=j<p^k, p\nmid j} j = -1 (mod p^k),
    # so Gamma_p(p^k) = (-1)*(-1 + c*p^k) = 1 - c*p^k!
    # Therefore: gamma_p = -Gamma_p'(0) = -(Gamma_p(p^k) - 1)/p^k (mod p^k) = (1 + prod_{p\nmid j<p^k} j) / p^k (mod p^k)!!
    # Let's verify this Wilson-quotient congruence for p = 3, 5, 7, 11!
    for p in [3, 5, 7, 11]:
        # Compute gamma_p mod p^3 via k=3 (check stability k=1,2,3!)
        rems = []
        for k in [1, 2, 3]:
            pk = p ** k
            mod = p ** (2 * k)
            prod = 1
            for j in range(1, pk):
                if j % p != 0:
                    prod = (prod * j) % mod
            # Gamma_p(pk) = (-1)^pk * prod = -prod (mod p^{2k})
            # gamma_p = -(Gamma_p(pk) - 1)/pk = (prod + 1) / pk (mod p^k)
            assert (prod + 1) % pk == 0, f"Wilson failed for p={p}, k={k}!"
            gp_mod = ((prod + 1) // pk) % pk
            rems.append((k, gp_mod))
        # Check consistency: rems[k] mod p^{k-1} == rems[k-1]!
        ok = (rems[1][1] % p == rems[0][1]) and (rems[2][1] % (p * p) == rems[1][1])
        print(f"  p={p:2d}: gamma_p mod p, p^2, p^3 = {[r[1] for r in rems]} (p-adic Cauchy consistent: {ok})")

    # ------------------------------------------------------------------
    # PART 4: EXACT NUMBER-THEORETIC CHECK OF RH-ENABLED VON MANGOLDT SUM FOR gamma
    # ------------------------------------------------------------------
    print("\n--- PART 4: RH-ENABLED VON MANGOLDT SUM sum_{n<=X} Lambda(n)/n = ln(X) - gamma + O(ln^2 X / sqrt(X)) ---")
    X_max = 10000
    is_prime = [True] * (X_max + 1)
    is_prime[0] = is_prime[1] = False
    for i in range(2, int(X_max ** 0.5) + 1):
        if is_prime[i]:
            for j in range(i * i, X_max + 1, i):
                is_prime[j] = False
    lam_sum = mp.mpf(0)
    lam_arr = [mp.mpf(0)] * (X_max + 1)
    for p in range(2, X_max + 1):
        if is_prime[p]:
            lp = mp.log(p)
            pk = p
            while pk <= X_max:
                lam_arr[pk] = lp
                pk *= p
    checkpoints = {100, 500, 1000, 2000, 5000, 10000}
    for n in range(1, X_max + 1):
        lam_sum += lam_arr[n] / n
        if n in checkpoints:
            est = mp.log(n) - lam_sum
            err = est - gamma_mp
            scaled = err * mp.sqrt(n)
            print(f"  X={n:5d}: (ln X - sum Lambda(n)/n) - gamma = {mp.nstr(err, 8):>13s}, sqrt(X)*err = {mp.nstr(scaled, 6)}")


if __name__ == "__main__":
    main()
