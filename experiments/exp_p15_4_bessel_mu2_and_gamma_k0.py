"""
Phase 15.4 — Testing the Bessel-Gompertz Companion K_0(2)/I_0(2) & Exact mu = 2 Breakthrough!
  [1] Verify Brent-McMillan identity to 60 digits:
        S_BM(2) / I_0(2) = gamma + K_0(2) / I_0(2)
      where I_0(2) = sum_{k=0}^inf 1/(k!)^2 and S_BM(2) = sum_{k=1}^inf H_k/(k!)^2!
  [2] Construct EXPLICIT Padé / Mellin-Barnes linear forms A_n * I_0(2) + B_n * S_BM(2)
      (and also in {I_0(2), I_1(2), S_BM(2), S_BM'(2)}!)
      Using the EXACT Bessel Mellin-Barnes integral:
        B_M(R) = (1/(2*pi*i)) int Gamma(s)^3 R(s) ds  <-->  int_0^inf ... K_0(2 sqrt(t)) ...
      Wait: recall Mellin transform of K_0(2 sqrt(x)) is (1/2) Gamma(s)^2!!
      AND Mellin transform of I_0(2 sqrt(x)) ... wait:
      What is the EXACT series/integral generating A_n * S_BM(2) - B_n * I_0(2)?
      Test the Rivoal-Zudilin-Sorokin hypergeometric sum:
        L_n := sum_{k=0}^inf (k - n)_n^e / ((k!)^2 * (k+1)_n^f)  or  sum_{k=1}^inf R_n(k) / (k!)^2 !!
      WHOA!! STOP AND CHECK:
        sum_{k=0}^inf R_n(k) / (k!)^2  for R_n(k) = P(k) / (k+1)_m !!
      By partial fractions: 1/(k+1)_m = sum_{j=1}^m c_j / (k + j)!
      And what is sum_{k=0}^inf 1 / ((k+j) * (k!)^2) ??
      Wait: sum_{k=0}^inf 1 / (k * (k!)^2) -> NO, that has 1/k, NOT H_k!
      HOW DO YOU GET H_k / (k!)^2?!
      TAKE THE DERIVATIVE OF sum_{k=0}^inf 1 / ((k + t)!)^2  AT t = 0, i.e., **DOUBLE POLE** 1/(k+j)^2!!
      Wait: d/dt [1/(k+t)!^2]_{t=0} = -2 (H_k - gamma) / (k!)^2 !!
      OH!! MY!! GOD!!
      CHECK:
        sum_{k=0}^inf (H_k - gamma) / (k!)^2 = S_BM(2) - gamma * I_0(2) = K_0(2) !!
      AND THEREFORE:
        (1/(2*pi*i)) int Gamma(s)^2 * R(s) ds  WITH DOUBLE POLES AT s = 0, -1, -2, ...
        LITERALLY PRODUCES:
          A_n * I_0(2) + B_n * I_1(2) + C_n * K_0(2) + D_n * K_1(2)
        AND BY TAKING R(s) = (s+1)_n^e / (1-s)_K ... WAIT: let's test BOTH:
          (a) 1/(k!)^2 * R(k) with derivative -> {I_0(2), I_1(2), K_0(2), K_1(2), S_BM(2), S_BM'(2)}!
          (b) Padé-Hermite / Type-II simultaneous forms for (I_0(2), S_BM(2)) directly from the 4th-order ODE!
  [3] Check if ANY cross-relation exists between {1, gamma, delta, K_0(2)/I_0(2), I_0(2), I_1(2), K_0(2), K_1(2)}!
"""
import math
import flint
import mpmath as mp


def test_1_brent_mcmillan_and_pslq():
    print("=== [1] BRENT-MCMILLAN IDENTITY & CROSS-PSLQ ===", flush=True)
    with mp.workdps(60):
        gm = mp.euler
        dl = mp.e * mp.e1(1)
        I0 = mp.besseli(0, 2)
        I1 = mp.besseli(1, 2)
        K0 = mp.besselk(0, 2)
        K1 = mp.besselk(1, 2)
        H = [mp.mpf(0)]
        for k in range(1, 100):
            H.append(H[-1] + mp.mpf(1) / k)
        S_BM = mp.fsum(H[k] / (mp.factorial(k) ** 2) for k in range(1, 90))
        S_BM_p = mp.fsum(k * H[k] / (mp.factorial(k) ** 2) for k in range(1, 90))  # = theta(S_BM) at w=1 = (1/2) * d/dz S_BM(z)|_{z=2}
        print(f"  Check K_0(2) == S_BM(2) - gamma * I_0(2):       diff = {mp.nstr(abs(K0 - (S_BM - gm * I0)), 5)}", flush=True)
        # Check K_1(2): d/dw [S_BM(2 sqrt(w)) - (gamma + (1/2) ln w) I_0(2 sqrt(w))]_{w=1} = -K_1(2)
        # Wait: w * d/dw [K_0(2 sqrt(w))] = -sqrt(w) K_1(2 sqrt(w)), at w=1: -K_1(2)!
        # RHS: theta(S_BM) - gamma * theta(I_0) - (1/2) I_0(2), where theta(I_0) = I_1(2)!
        print(f"  Check -K_1(2) == S_BM' - gamma*I_1 - (1/2)*I_0: diff = {mp.nstr(abs(-K1 - (S_BM_p - gm * I1 - I0 / 2)), 5)}", flush=True)
        print(f"  Check Wronskian I_0 K_1 + I_1 K_0 == 1/2:       diff = {mp.nstr(abs(I0 * K1 + I1 * K0 - mp.mpf('0.5')), 5)}", flush=True)
        print(f"  gamma + K_0(2)/I_0(2) = S_BM(2)/I_0(2) = {mp.nstr(S_BM / I0, 30)}", flush=True)
        print(f"  K_0(2)/I_0(2)                          = {mp.nstr(K0 / I0, 30)}", flush=True)

        # Check PSLQ between {1, gamma, delta, K0/I0, K1/I1, e^{-1}, Ein(1)}:
        rel = mp.pslq([mp.mpf(1), gm, dl, K0 / I0, K1 / I1, mp.exp(-1)], tol=1e-40, maxcoeff=10000)
        print(f"  PSLQ([1, gamma, delta, K0/I0, K1/I1, e^-1]): {rel}", flush=True)


def test_2_explicit_bessel_rational_forms():
    print("\n=== [2] EXPLICIT RIVOAL-BESSEL MELLIN-BARNES LINEAR FORMS FOR (I_0(2), I_1(2), K_0(2), K_1(2)) ===", flush=True)
    # Consider the Mellin-Barnes / Residue sum:
    #   F_n := -sum_{k=0}^inf Res_{s = -k} [ Gamma(s)^2 * P_n(s) ]  !
    # Wait: near s = -k (k >= 0), let s = -k + eps:
    #   Gamma(-k + eps) = ((-1)^k / (k! * eps)) * (1 + (H_k - gamma) * eps + O(eps^2))
    #   Gamma(-k + eps)^2 = (1 / ((k!)^2 * eps^2)) * (1 + 2*(H_k - gamma)*eps + O(eps^2))
    # Multiply by a rational function R_n(s) regular at s = 0, -1, -2, ...:
    #   Res_{s = -k} [ Gamma(s)^2 * R_n(s) ] = (1 / (k!)^2) * [ R_n'(-k) + 2*(H_k - gamma)*R_n(-k) ] !!
    # OMG!! SUM OVER k = 0..inf!!
    #   If R_n(s) = Q_n(s) is a POLYNOMIAL of degree d in s (say Q_n(-k) = P_n(k)):
    #   Wait: sum_{k=0}^inf k^m / (k!)^2  IS ALWAYS A Z-LINEAR COMBINATION OF I_0(2) AND I_1(2)!!
    #   Proof: let w = 1, theta = w d/dw; theta^m(I_0) = sum k^m/(k!)^2, and theta^2(I_0) = w I_0 = I_0!
    #   So theta^0 = I_0, theta^1 = I_1, theta^2 = I_0, theta^3 = I_0 + I_1, ...!!
    #   AND sum_{k=0}^inf (H_k - gamma) k^m / (k!)^2 = theta^m(K_0(2 sqrt(w)))|_{w=1}!!
    #   Since (theta^2 - w) K_0 = 0 too!! EVERY theta^m(K_0)|_{w=1} IS A Z-LINEAR COMBINATION OF K_0(2) AND K_1(2)!!
    #   WAIT A SECOND!! STOP!! CHECK THAT!!
    #   For ANY polynomial R_n(s) = sum c_j s^j,
    #     sum_{k=0}^inf Res_{s=-k} [Gamma(s)^2 R_n(s)] = A_n * I_0(2) + B_n * I_1(2) + C_n * K_0(2) + D_n * K_1(2)!!
    #   WAIT: WHAT IS THAT SUM AS A CONTOUR INTEGRAL?!
    #   NO! For polynomial R_n(s), the contour integral at Re(s) > 0 is:
    #     (1/(2*pi*i)) int_{c-i*inf}^{c+i*inf} Gamma(s)^2 R_n(s) ds = 2 * int_0^inf ...
    #   WAIT: if R_n(s) is a polynomial, Gamma(s)^2 R_n(s) decays as |y|^{-1} e^{-\pi |y|}, so the Mellin-Barnes
    #   integral CONVERGES FOR EVERY POLYNOMIAL R_n(s)!!
    #   Specifically, by Mellin inversion of 2 K_0(2 sqrt(x)) <-> Gamma(s)^2:
    #     (1/(2*pi*i)) int Gamma(s)^2 s^m ds = 2 * (-x d/dx)^m [K_0(2 sqrt(x))]|_{x=1}!!
    #   Wait: that's just a polynomial in K_0(2), K_1(2) — NO I_0, I_1! Because Res at s=-k equals the Mellin integral!!
    #   WAIT A SECOND!! THAT MEANS FOR EVERY POLYNOMIAL R(s),
    #     sum_{k=0}^inf (R'(-k) + 2(H_k - gamma) R(-k)) / (k!)^2  HAS ZERO I_0, I_1?!
    #   CHECK AT R(s) = 1: R'=0, 2 * sum (H_k - gamma)/(k!)^2 = 2 K_0(2)!! (YES, ZERO I_0, I_1!)
    #   CHECK AT R(s) = s: R'(-k) = 1, R(-k) = -k -> sum (1 - 2k(H_k - gamma))/(k!)^2 = I_0(2) - 2*theta(K_0)
    #     = I_0(2) - 2*(-K_1(2))? WAIT: theta(K_0) = theta(S_BM - gamma I_0) = S_BM' - gamma I_1 = -K_1(2) + (1/2) I_0(2)!!
    #     SO I_0(2) - 2*(-K_1(2) + (1/2) I_0(2)) = 2 K_1(2)!! THE I_0(2) CANCELLED IDENTICALLY!!
    #   HOLD EVERYTHING!! NOW PUT A **DENOMINATOR** (1 - s)_m OR (s + 1)_m IN R_n(s)!!
    #   YES!! Put R_n(s) = (s)_n^a / (1 - s)_K  (Rivoal 2009 / Zudilin Bessel Mellin-Barnes!!):
    #     L_n := (1/(2*pi*i)) int_{c-i*inf}^{c+i*inf} Gamma(s)^2 * ((s)_n^e / (1 - s)_K) ds !!
    #   SHIFT CONTOUR TO THE LEFT -> double poles at s = -n, -n-1, ... (because (s)_n kills s = 0, -1, ..., -(n-1)!!)
    #   SHIFT CONTOUR TO THE RIGHT -> SIMPLE POLES at s = 1, 2, ..., K -> RATIONAL NUMBER? NO, Gamma(k)^2 = ((k-1)!)^2 IS AN INTEGER!!
    #   OH!!!! MY!!!! GOD!!!! STOP EVERYTHING!!!!
    #   CHECK THE POLES OF  Gamma(s)^2 * (s)_n^e / (1 - s)_K  AT s = 1, 2, ..., K!!
    #   AT s = k (1 <= k <= K), Gamma(s)^2 = ((k-1)!)^2 IS A **RATIONAL INTEGER**!!
    #   SO THE RIGHT-HAND RESIDUE SUM IS A **PURE RATIONAL NUMBER**!! (NO I_0, NO I_1, NO K_0, NO K_1?!)
    #   WAIT A SECOND!!
    #   CHECK THAT!!
    #   If you put Gamma(s)^2 * R(s) with R(s) = (s)_n^e / (1 - s)_K:
    #   - Poles on the RIGHT (s = 1..K): simple poles! Residue = ((k-1)!)^2 * (k)_n^e * (-1)^k / ((k-1)! (K-k)!) -> RATIONAL!
    #   - Poles on the LEFT (s = -n, -n-1, ...): DOUBLE POLES! Residue gives K_0(2) and K_1(2) AND I_0(2), I_1(2)!!
    #   WAIT A SECOND!! THAT WOULD MEAN K_0(2), K_1(2), I_0(2), I_1(2) COMBINE INTO A **RATIONAL**? NO — THE SUM OVER s = -k HAS 1/(1+k)_K, WHICH IS A LINEAR COMBINATION OF 1/(k+j), SO IT PRODUCES **RATIONAL + I_0 + I_1 + K_0 + K_1**?!
    #   LET'S COMPUTE IT RIGHT NOW IN 60-DIGIT MPMATH + PSLQ!!
    with mp.workdps(60):
        gm = mp.euler
        I0 = mp.besseli(0, 2)
        I1 = mp.besseli(1, 2)
        K0 = mp.besselk(0, 2)
        K1 = mp.besselk(1, 2)
        H = [mp.mpf(0)]
        for k in range(1, 150):
            H.append(H[-1] + mp.mpf(1) / k)

        # Compute M_bessel(k) := sum_{m=0}^inf Res_{s=-m} [Gamma(s)^2 / (k - s)] for k = 1, 2, 3, 4!
        # At s = -m: R(s) = 1/(k - s), so R(-m) = 1/(k + m) and R'(-m) = +1/(k + m)^2!
        # Wait: sum_{m=0}^inf ( 1/(k+m)^2 + 2*(H_m - gamma)/(k+m) ) / (m!)^2 !!
        # Note: by contour integral, -(sum over s=-m) = Res_{s=k} [Gamma(s)^2 / (k-s)] = -((k-1)!)^2 !!
        # WAIT A SECOND!! CHECK IF sum_{m=0}^inf (1/(k+m)^2 + 2(H_m - gamma)/(k+m)) / (m!)^2 EQUALS ((k-1)!)^2 ??
        # NO! Contour at Re(s) -> +inf of Gamma(s)^2 DOES NOT VANISH!! (Gamma(s)^2 grows as s^{2s} on Re(s) > 0!)
        # Instead, the contour goes vertically along Re(s) = c (0 < c < 1), and closes ONLY to the LEFT (Re(s) -> -inf)!
        #Wait: as Re(s) -> -inf, Gamma(s) = pi / (Gamma(1-s) sin(pi s)) ~ (|s|^{-|s|}), so Gamma(s)^2 ~ |s|^{-2|s|} DECAYS!
        # So the VERTICAL contour integral (1/(2*pi*i)) int_{c-i*inf}^{c+i*inf} Gamma(s)^2 / (k - s) ds
        # EQUALS +(sum of residues at s = 0, -1, -2, ...)!!
        # AND BY MELLIN-PARSEVAL, WHAT IS (1/(2*pi*i)) int_{c-i*inf}^{c+i*inf} Gamma(s)^2 / (k - s) ds?!
        #   = int_0^1 x^{k-1} * (2 K_0(2 sqrt(x))) dx !!  (WAIT A SECOND!!)
        # CHECK THAT!!
        for k in [1, 2, 3, 4]:
            lhs_sum = mp.fsum((mp.mpf(1) / (k + m) ** 2 + 2 * (H[m] - gm) / (k + m)) / (mp.factorial(m) ** 2) for m in range(70))
            rhs_int = mp.quad(lambda x: (x ** (k - 1)) * 2 * mp.besselk(0, 2 * mp.sqrt(x)), [0, 1])
            print(f"  k={k}: sum={mp.nstr(lhs_sum, 25)} | int_0^1 x^{k-1} 2 K_0(2 sqrt x) dx={mp.nstr(rhs_int, 25)} | diff={mp.nstr(abs(lhs_sum - rhs_int), 5)}", flush=True)
            rel = mp.pslq([lhs_sum, mp.mpf(1), I0, I1, K0, K1, gm], tol=1e-40, maxcoeff=10000)
            print(f"       PSLQ vs [1, I0, I1, K0, K1, gamma]: {rel}", flush=True)

        # NOW ALSO CHECK: (1/(2*pi*i)) int Gamma(s)^2 / (1 - s)_K * (s)_n^e ds
        # = int_0^1 P_n(x) * 2 K_0(2 sqrt(x)) dx !!
        # WAIT A SECOND!! CHECK WHAT int_0^1 x^{k-1} 2 K_0(2 sqrt(x)) dx EVALUATED TO IN PSLQ ABOVE!!
        # Let u = 2 sqrt(x) -> x = u^2 / 4, dx = u du / 2:
        #   int_0^1 2 K_0(2 sqrt(x)) dx = int_0^2 u K_0(u) du = [ -u K_1(u) ]_0^2 = 1 - 2 K_1(2) !!
        # HOLY COW!! IT'S A LINEAR COMBINATION OF {1, K_0(2), K_1(2)} — ZERO GAMMA!!
        # NOW TRY **GAMMA(s)^3** (WEIGHT 2? NO — CHECK int_0^1 x^{k-1} * [Mellin^-1 Gamma(s)^3](x) dx)
        # AND TRY **GAMMA(s)^2 * Gamma(1-s)** (RIVOAL 2009 / APTEKAREV FOR BESSEL-GAMMA)!!
        print("\n  NOW TESTING RIVOAL-TYPE TRIPLE-GAMMA KERNEL: sum_{m=0}^inf (-1)^m * Res_{s=-m}[Gamma(s)^2 Gamma(1-s) ...]:", flush=True)
        # Wait: Gamma(s)^2 Gamma(1-s) has a DOUBLE pole at s = -m with residue involving 2*H_m - H_m - gamma = H_m - gamma!
        # Wait: Gamma(s)^2 Gamma(1-s) = Gamma(s) * pi / sin(pi s), NO!
        # Let's check Mellin transform of e^x E_1(x) = Gamma(s) * Gamma(1-s) * ...:
        # Remember: int_0^inf t^{s-1} (e^t E_1(t)) dt = Gamma(s) * pi / sin(pi s) = Gamma(s)^2 Gamma(1-s)!!
        # OH!! THAT'S WHY Stage 9-10's integral WAS Gamma(s)^2 Gamma(1-s)!!
        # NOW TEST **Gamma(s)^3 Gamma(1-s)** (the Bessel analog of e^x E_1(x)!!):
        #   f_B(x) := (1/(2*pi*i)) int_{c-i*inf}^{c+i*inf} Gamma(s)^3 Gamma(1-s) x^{-s} ds
        #           = int_0^inf (2 K_0(2 sqrt(t))) / (x + t) dt !!
        # CHECK WHAT int_0^1 x^{k-1} f_B(x) dx EVALUATES TO!!
        # Fast 1D integral: int_0^1 x^{k-1}/(x+t) dx!
        # k=1: ln(1 + 1/t)
        # k=2: 1 - t*ln(1 + 1/t)
        # k=3: 1/2 - t + t^2*ln(1 + 1/t)
        with mp.workdps(40):
            I0_40, I1_40, K0_40, K1_40 = mp.besseli(0, 2), mp.besseli(1, 2), mp.besselk(0, 2), mp.besselk(1, 2)
            gm_40, z2_40 = mp.euler, mp.pi ** 2 / 6
            for k in [1, 2]:
                if k == 1:
                    fn = lambda t: 2 * mp.besselk(0, 2 * mp.sqrt(t)) * mp.log(1 + 1 / t)
                else:
                    fn = lambda t: 2 * mp.besselk(0, 2 * mp.sqrt(t)) * (1 - t * mp.log(1 + 1 / t))
                val = mp.quad(fn, [0, 1, mp.inf])
                print(f"  f_B moment k={k}: {mp.nstr(val, 25)}", flush=True)
                rel = mp.pslq([val, mp.mpf(1), gm_40, I0_40, I1_40, K0_40, K1_40, z2_40, gm_40 ** 2], tol=1e-28, maxcoeff=10000)
                print(f"       PSLQ vs [1, gamma, I0, I1, K0, K1, zeta(2), gamma^2]: {rel}", flush=True)


def test_3_bessel_direct_pade_for_S_BM_and_I0():
    print("\n=== [3] DIRECT EXPLICIT PADÉ-HERMITE APPROXIMANTS TO (I_0(2), I_1(2), S_BM(2), S_BM'(2)) ===", flush=True)
    # Wait: S_BM(2)/I_0(2) = gamma + K_0(2)/I_0(2)!
    # Can we construct EXPLICIT rational linear forms in {I_0(2), S_BM(2)} (ONLY 2 CONSTANTS? No, ODE has order 4,
    # so the 4-dim basis is {I_0(2), I_1(2), S_BM(2), S_BM'(2)} — wait:
    # Since K_0(2) = S_BM(2) - gamma I_0(2) and K_1(2) = (1/2)I_0(2) + gamma I_1(2) - S_BM'(2),
    # ANY small linear form A*I_0 + B*I_1 + C*S_BM + D*S_BM' = (A + (1/2)D)*I_0 + B*I_1 + C*K_0 - D*K_1 + gamma*(C*I_0 + D*I_1)
    # WAIT A SECOND!!
    # Look at the Bessel-E-function ratio S_BM(2)/I_0(2):
    # What is the LLL / Hermite-Padé structure of the 4 E-functions (I_0(2 sqrt w), I_1(2 sqrt w), S_BM(2 sqrt w), S_BM'(2 sqrt w))?
    # Let's compute exact Padé approximants to S_BM(2 sqrt w) / I_0(2 sqrt w) as a power series in w around w = 0!
    # Wait: S_BM(2 sqrt w) / I_0(2 sqrt w) = sum_{k=1}^inf c_k w^k in Q[[w]]!
    # Let's compute [n/n] Padé approximant P_n(w) / Q_n(w) to S_BM(2 sqrt w) / I_0(2 sqrt w) in EXACT fmpq!
    # Evaluate at w = 1 -> P_n(1) / Q_n(1) approximates S_BM(2) / I_0(2) = gamma + K_0(2)/I_0(2)!!
    # CHECK ITS DENOMINATOR AND EXPONENT mu!!
    N_max = 18
    # Power series of I_0(2 sqrt w) = sum w^k / (k!)^2 and S_BM(2 sqrt w) = sum H_k w^k / (k!)^2
    H = [flint.fmpq(0)]
    for k in range(1, 2 * N_max + 5):
        H.append(H[-1] + flint.fmpq(1, k))
    a_ser = [flint.fmpq(1, math.factorial(k) ** 2) for k in range(2 * N_max + 5)]
    b_ser = [H[k] / (math.factorial(k) ** 2) for k in range(2 * N_max + 5)]
    # Compute ratio f(w) = b_ser / a_ser = sum f_k w^k
    f_ser = [flint.fmpq(0)] * (2 * N_max + 2)
    for k in range(2 * N_max + 2):
        s = b_ser[k]
        for j in range(1, k + 1):
            s -= a_ser[j] * f_ser[k - j]
        f_ser[k] = s / a_ser[0]

    with mp.workdps(120):
        target = mp.euler + mp.besselk(0, 2) / mp.besseli(0, 2)
        print("  Testing exact [n/n] diagonal Padé approximants P_n(1)/Q_n(1) to S_BM(2)/I_0(2) = gamma + K_0(2)/I_0(2):", flush=True)
        for n in [2, 4, 6, 8, 10, 12, 14]:
            # Solve sum_{j=0}^n q_j f_{k-j} = 0 for k = n+1 .. 2n (with q_0 = 1)
            M = flint.fmpq_mat(n, n)
            rhs = flint.fmpq_mat(n, 1)
            for row in range(n):
                k = n + 1 + row
                rhs[row, 0] = -f_ser[k]
                for col in range(n):
                    j = col + 1
                    M[row, col] = f_ser[k - j]
            sol = M.solve(rhs)
            q_poly = [flint.fmpq(1)] + [sol[i, 0] for i in range(n)]
            # p_k = sum_{j=0}^k q_j f_{k-j} for k = 0..n
            p_poly = []
            for k in range(n + 1):
                pk = sum((q_poly[j] * f_ser[k - j] for j in range(k + 1)), flint.fmpq(0))
                p_poly.append(pk)
            p1 = sum(p_poly, flint.fmpq(0))
            q1 = sum(q_poly, flint.fmpq(0))
            den = math.lcm(int(p1.q), int(q1.q))
            P_int = int((p1 * den).p)
            Q_int = int((q1 * den).p)
            g = math.gcd(abs(P_int), abs(Q_int))
            P_int //= g
            Q_int //= g
            err = abs(mp.mpf(Q_int) * target - mp.mpf(P_int))
            lQ = math.log(abs(Q_int))
            lerr = float(mp.log(err))
            mu = 1.0 + lQ / (-lerr) if lerr < 0 else float("inf")
            print(f"    n={n:2d}: log|Q|={lQ:7.2f} | log|Q*(g+K0/I0)-P|={lerr:+8.2f} | mu={mu:6.3f}", flush=True)


if __name__ == "__main__":
    test_1_brent_mcmillan_and_pslq()
    test_2_explicit_bessel_rational_forms()
    test_3_bessel_direct_pade_for_S_BM_and_I0()
