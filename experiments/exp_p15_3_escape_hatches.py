"""
Phase 15.3 — Deep Structural Assault on the e^{-1}-Locking Line & Hidden p-adic Cancellations:
  [1] Exact Verification of our Universal Cauchy-Residue e^{-1}-Locking Theorem:
        C_delta(R) - e^{-1} C_gamma(R) = -e^{-1} int_0^1 Res_{t=inf} (e^{-t} R(x, t)) dx
      Verify in exact FLINT fmpq + 50-digit mpmath on:
        (a) Stage 10 critical MB kernel R(x,t) = t^n x^n (1-x)^{2n} / (x+t)^{n+1}
        (b) Two-denominator kernel R(x,t) = t^a x^b (1-x)^c / ((x+t)^m (1+t)^r)
        (c) Three-pole kernel WITH pole at t = -2 (delta_2-cancelled linear combination!)
            Confirming that KILLING delta_2 snaps C_delta - e^{-1} C_gamma RIGHT BACK to -e^{-1} int Res_{t=inf}!
  [2] Weight-2 Mellin-Barnes & J_1-Cancellation Test:
        J_k = int_0^1 x^{k-1} (-ln x) e^x E_1(x) dx
      Remember our exact recurrence from exp_p15_1: J_{m+1} + m J_m = I_m + 1/m^2!
      Check:
        (a) Exact PSLQ of J_1 against weight-2 constants {1, gamma, delta, e^-1, e, Ein(1), zeta(2), gamma^2, Ein_2(1), e*E1_2, E1_2, W_0}!
        (b) Exact PSLQ of W_0 = int_0^inf e^{-t}(-ln t)/(1+t) dt against weight-2 constants!
        (c) If we take int_0^1 P_n(x) (-ln x) e^x E_1(x) dx (keeping J_1!), does the 4-dim system {1, gamma, delta, J_1}
            break e^{-1}-locking OR does J_1 ALSO lock to a weight-2 E-function combination?!
  [3] Hidden p-adic / Extra-Divisibility Scan on Stage 10 & Generalized MB & Double-Denominator Forms:
        Check EXACT reduced denominator `den_exact` vs `C(2n, n) * d_{2n}` AND check `gcd(A_n, B_n, C_n)`!
        Is there ANY hidden Zudilin/Apéry-style prime cancellation Phi_n we missed?!
  [4] Non-Diagonal & Multi-Pole Hermite-Padé around z = 1 for {1, e^z E_1(z), e^{-z}, Ein(z)}:
        Since y(1-u) = delta * e^{-u} + f(u) where f(u) in Q[[u]], check the EXACT Padé approximants
        to f(u) around u = 0 and check what happens when evaluated at u -> 1 (where f(u) ~ -ln(1-u))!
"""
import math
import flint
import mpmath as mp


def lcm_upto(m):
    r = 1
    for i in range(1, m + 1):
        r = math.lcm(r, i)
    return r


def test_1_cauchy_residue_locking_theorem():
    print("=== [1] VERIFYING UNIVERSAL CAUCHY-RESIDUE e^{-1}-LOCKING THEOREM ===", flush=True)
    # Test (c): Three-pole kernel R(x, t) = (alpha + beta * t) * x * (1-x)^2 / ((x+t) * (1+t) * (2+t))
    # Choose alpha, beta in Q so that the coefficient of delta_2 = e^2 E_1(2) VANISHES IDENTICALLY!
    # Wait: Res_{t=-2} e^{-t} R(x, t) = e^2 * (alpha - 2*beta) * x*(1-x)^2 / ((x-2)*(1-2))
    #   = -e^2 * (alpha - 2*beta) * x*(1-x)^2 / (x - 2)!
    # Notice if alpha = 2*beta, then (2 + t) cancels!
    # So instead make alpha(x) depend on x:
    #   R(x, t) = (A * x + B) * (1-x) / ((x+t) * (1+t) * (2+t))
    # Wait: the integral of Res_{t=-2} over x in [0, 1] is:
    #   -e^2 * int_0^1 (A*x + B)*(1-x)/(x-2) dx!
    # That has ln 2! Wait: (A*x + B)*(1-x) / (x - 2) = poly(x) + const/(x-2) -> ONLY rational if x - 2 divides (A*x+B)(1-x),
    # OR if we use TWO terms with DIFFERENT powers of (2+t) so ln 2 cancels!
    # BETTER: take R(x, t) = (1-x) / ((x+t)(1+t)) * (1/(2+t) - c/(2+t)^2) where c is chosen so int_0^1 Res_{t=-2}(e^{-t} R) dx = 0!!
    # Let's compute DIRECTLY in 50-digit mpmath:
    #   R_1(x, t) = (1-x)^2 / ((x+t)(1+t)(2+t))  ? Wait: at t=-2, Res = e^2 (1-x)^2 / ((x-2)(-1)) = e^2 (1-x)^2 / (2-x) -> has ln 2!
    # To avoid ln 2 in x-integral, multiply numerator by (2 - x)^2!
    #   R_1(x, t) = x*(1-x)^2*(2-x)^2 / ((x+t)(1+t)(2+t))
    #   R_2(x, t) = x*(1-x)^2*(2-x)^2 / ((x+t)(1+t)(2+t)^2)
    # Check Res_{t=-2} of e^{-t} R_1: e^2 * x(1-x)^2 (2-x)^2 / ((x-2)(-1)) = e^2 * x(1-x)^2(2-x) -> POLYNOMIAL in x!
    # Check Res_{t=-2} of e^{-t} R_2: d/dt [e^{-t} x(1-x)^2(2-x)^2 / ((x+t)(1+t))]_{t=-2} -> ALSO POLYNOMIAL in x!
    with mp.workdps(55):
        gm = mp.euler
        einv = mp.exp(-1)
        dl = mp.e * mp.e1(1)
        dl2 = mp.exp(2) * mp.e1(2)

        # Compute exact Res_{t=-2}(e^{-t} R_1) / e^2 integrated over x in [0,1]:
        # f1(x) = x(1-x)^2(2-x) -> int_0^1 f1(x) dx = int_0^1 (2x - 5x^2 + 4x^3 - x^4) dx = 1 - 5/3 + 1 - 1/5 = 2/15
        r1 = mp.quad(lambda x: x * (1 - x) ** 2 * (2 - x), [0, 1])
        # For R_2: g(t) = e^{-t}/((x+t)(1+t)) at t = -2:
        # g(-2) = e^2 / (2 - x)
        # g'(t)/g(t) = -1 - 1/(x+t) - 1/(1+t) -> at t=-2: -1 + 1/(2-x) + 1 = 1/(2-x)!!
        # So Res_{t=-2}(e^{-t} R_2) / e^2 = x(1-x)^2(2-x)^2 * (1/(2-x)) * (1/(2-x)) = x(1-x)^2!!
        # int_0^1 x(1-x)^2 dx = 1/12!
        r2 = mp.quad(lambda x: x * (1 - x) ** 2, [0, 1])
        print(f"  Exact delta_2 coeffs: r1 = {mp.nstr(r1, 15)} (2/15), r2 = {mp.nstr(r2, 15)} (1/12)", flush=True)
        # So R(x, t) = 5 * R_1(x, t) - 8 * R_2(x, t) has C_{delta_2} == 0 IDENTICALLY!!
        # Wait: 5*(2/15) - 8*(1/12) = 2/3 - 2/3 = 0!!
        # Note: R(x, t) = x*(1-x)^2*(2-x)^2 / ((x+t)(1+t)) * (5/(2+t) - 8/(2+t)^2)
        #               = x*(1-x)^2*(2-x)^2 * (5t + 2) / ((x+t)(1+t)(2+t)^2)!
        # Compute I(R) numerically to 45 digits and PSLQ against {1, gamma, delta} ONLY!
        def R_val(x, t):
            return x * ((1 - x) ** 2) * ((2 - x) ** 2) * (5 * t + 2) / ((x + t) * (1 + t) * ((2 + t) ** 2))

        I_R = mp.quad(lambda t, x: mp.exp(-t) * R_val(x, t), [0, mp.inf], [0, 1])
        rel = mp.pslq([I_R, mp.mpf(1), gm, dl], tol=1e-35, maxcoeff=1000000)
        print(f"  Three-pole delta_2-killed I(R) = {mp.nstr(I_R, 30)}", flush=True)
        print(f"  PSLQ(I(R) vs [1, gamma, delta]): {rel}", flush=True)
        if rel and rel[0] != 0:
            c1 = -mp.mpf(rel[1]) / rel[0]
            cg = -mp.mpf(rel[2]) / rel[0]
            cd = -mp.mpf(rel[3]) / rel[0]
            defect = cd - einv * cg
            # Now compute -e^{-1} int_0^1 Res_{t=inf}(e^{-t} R(x, t)) dx via contour integral |t| = 5!
            # (1/(2*pi*i)) oint_{|t|=5} e^{-t} R(x, t) dt = sum of ALL residues at {-x, -1, -2}!
            # Since Res_{t=-2} integrates to 0, this MUST EQUAL e * (cd - e^{-1}*cg)!!
            def contour_x(x):
                rad = mp.mpf(5)
                # (1/(2*pi*i)) oint_{|t|=rad} f(t) dt = (1/(2*pi)) int_0^{2*pi} rad*e^{i*th} f(rad*e^{i*th}) dth
                val = mp.quad(lambda th: rad * mp.exp(1j * th) * mp.exp(-rad * mp.exp(1j * th)) * R_val(x, rad * mp.exp(1j * th)), [0, 2 * mp.pi])
                return mp.re(val) / (2 * mp.pi)

            res_inf = einv * mp.quad(contour_x, [0, 1])
            print(f"  EXACT C_delta - e^-1 C_gamma = {mp.nstr(defect, 25)}", flush=True)
            print(f"  CAUCHY RESIDUE AT INFINITY   = {mp.nstr(res_inf, 25)}", flush=True)
            print(f"  |DIFFERENCE|                 = {mp.nstr(abs(defect - res_inf), 6)}", flush=True)


def test_2_weight2_J1_and_W0():
    print("\n=== [2] WEIGHT-2 CONSTANTS: EXACT PSLQ IDENTIFICATION OF J_1 AND W_0 ===", flush=True)
    with mp.workdps(55):
        gm = mp.euler
        einv = mp.exp(-1)
        e1 = mp.e
        dl = e1 * mp.e1(1)
        z2 = mp.pi ** 2 / 6
        ein1 = gm + einv * dl
        ein2 = mp.fsum(((-1) ** (n - 1)) / (mp.mpf(n) ** 2 * mp.factorial(n)) for n in range(1, 90))
        E1_2 = mp.quad(lambda t: mp.e1(t) / t, [1, mp.inf])  # = (gamma^2 + zeta(2))/2 - Ein_2(1)
        H = [mp.mpf(0)]
        for n in range(1, 100):
            H.append(H[-1] + mp.mpf(1) / n)
        J_1 = mp.fsum(((H[n] - gm) / (n + 1) ** 2 + mp.mpf(2) / (n + 1) ** 3) / mp.factorial(n) for n in range(90))
        W_0 = mp.quad(lambda t: mp.exp(-t) * (-mp.log(t)) / (1 + t), [0, 1, mp.inf])
        I_00011 = mp.quad(lambda x: (mp.exp(x) * mp.e1(x) - dl) / (1 - x), [0, mp.mpf("0.5"), 1])
        G_log = mp.quad(lambda t: mp.exp(-t) * mp.log(1 + t) / t, [0, 1, mp.inf])  # = int_0^inf E_1(x)/(1+x) dx

        names = ["1", "gamma", "delta", "zeta(2)", "gamma^2", "gamma*delta", "delta^2", "Ein_2(1)", "e*E1_2", "E1_2", "e*Ein_2(1)", "e*zeta(2)", "e*gamma^2"]
        vals = [mp.mpf(1), gm, dl, z2, gm ** 2, gm * dl, dl ** 2, ein2, e1 * E1_2, E1_2, e1 * ein2, e1 * z2, e1 * gm ** 2]

        for nm, v in [("J_1", J_1), ("W_0", W_0), ("I(0,0,0,1,1)", I_00011), ("G_log = int E_1/(1+x)", G_log)]:
            rel = mp.pslq([v] + vals, tol=1e-35, maxcoeff=10000)
            print(f"  PSLQ({nm:22s}): {rel}", flush=True)
            if rel and rel[0] != 0:
                terms = [f"({-c}/{rel[0]})*{bn}" for bn, c in zip(names, rel[1:]) if c != 0]
                print(f"      --> {nm} = {' + '.join(terms)}", flush=True)

        # Also check relations AMONG {J_1, W_0, I_00011, G_log, 1, gamma, delta, zeta(2), gamma^2, Ein_2(1), e*E1_2}!
        all_names = ["J_1", "W_0", "I_00011", "G_log", "1", "gamma", "delta", "zeta(2)", "gamma^2", "Ein_2(1)", "e*E1_2"]
        all_vals = [J_1, W_0, I_00011, G_log, mp.mpf(1), gm, dl, z2, gm ** 2, ein2, e1 * E1_2]
        # Test each pair with [1, gamma, delta, zeta(2), gamma^2, Ein_2(1), e*E1_2]
        rel_JW = mp.pslq([J_1, W_0, mp.mpf(1), gm, dl, z2, gm ** 2, ein2, e1 * E1_2], tol=1e-35, maxcoeff=10000)
        print(f"  PSLQ([J_1, W_0, 1, gamma, delta, z2, g^2, Ein2, e*E1_2]): {rel_JW}", flush=True)
        rel_JG = mp.pslq([J_1, G_log, mp.mpf(1), gm, dl, z2, gm ** 2, ein2, e1 * E1_2], tol=1e-35, maxcoeff=10000)
        print(f"  PSLQ([J_1, G_log, 1, gamma, delta, z2, g^2, Ein2, e*E1_2]): {rel_JG}", flush=True)
        rel_WG = mp.pslq([W_0, G_log, mp.mpf(1), gm, dl, z2, gm ** 2, ein2, e1 * E1_2], tol=1e-35, maxcoeff=10000)
        print(f"  PSLQ([W_0, G_log, 1, gamma, delta, z2, g^2, Ein2, e*E1_2]): {rel_WG}", flush=True)
        # Wait: check W_0 + G_log vs e*E1_2!!
        # Remember: G_log = int_0^inf e^{-t} ln(1+t)/t dt, W_0 = int_0^inf e^{-t} (-ln t)/(1+t) dt!
        # What is int_0^inf e^{-t} ln(t/(1+t)) ...? Wait:
        # int_0^inf e^{-t} (-ln t)/(1+t) dt + int_0^inf e^{-t} ln(1+t)/t dt: check PSLQ with gamma*delta!
        rel_WG2 = mp.pslq([W_0, G_log, I_00011, J_1, mp.mpf(1), gm, dl, z2, gm ** 2, gm * dl, dl ** 2, e1 * E1_2], tol=1e-35, maxcoeff=10000)
        print(f"  PSLQ([W_0, G_log, I_00011, J_1, ...]): {rel_WG2}", flush=True)


def test_3_hidden_padic_divisibility_scan():
    print("\n=== [3] HIDDEN p-ADIC / EXTRA-DIVISIBILITY SCAN ON STAGE 10 CRITICAL MB ===", flush=True)
    # Check exact gcd(A_n, B_n, C_n) and exact denom(c1, cg, cd) vs C(2n,n)*d_{2n} for n = 1..20!
    def rising(k, n):
        r = 1
        for i in range(n):
            r *= (k + i)
        return r

    for n in range(1, 21):
        c1, cg, cd = flint.fmpq(0), flint.fmpq(0), flint.fmpq(0)
        sd, s1 = flint.fmpq(0), flint.fmpq(0)
        for m in range(2 * n + 1):
            if m == 0:
                sd += flint.fmpq(1)
            else:
                t = flint.fmpq((-1) ** m, math.factorial(m))
                sd += t
                s1 += t / m
            rn = rising(m + 1, n)
            coeff = flint.fmpq(rn * rn, math.factorial(2 * n - m))
            cg += coeff
            cd += coeff * sd
            c1 += coeff * s1
        den_exact = math.lcm(int(c1.q), int(cg.q), int(cd.q))
        sc_our = math.comb(2 * n, n) * lcm_upto(2 * n)
        ratio = sc_our // den_exact
        assert sc_our % den_exact == 0
        # Wait: ALSO check gcd of the cleared (A_n, B_n, C_n) = (c1*den_exact, cg*den_exact, cd*den_exact)!
        A = int((c1 * den_exact).p)
        B = int((cg * den_exact).p)
        C = int((cd * den_exact).p)
        g = math.gcd(abs(A), abs(B), abs(C))
        if n <= 12 or n in [15, 18, 20]:
            print(
                f"  n={n:2d}: log(sc_our)={math.log(sc_our):6.2f} | log(den_exact)={math.log(den_exact):6.2f} | "
                f"saving=log(sc/den)={math.log(ratio):5.2f} ({math.log(ratio)/n:.3f}*n) | gcd(A,B,C)={g}",
                flush=True,
            )


def test_4_padé_around_z1_and_weight2_MB():
    print("\n=== [4] WEIGHT-2 DOUBLE-POLE MELLIN-BARNES M_2(P) = int_0^1 P_n(x) (-ln x) e^x E_1(x) dx ===", flush=True)
    # Test P_n(x) = x^n (1-x)^{2n} or Stage 10's P_n(x) = ((-1)^n/(2n)!) x^n (d^n/dx^n)(x^n (1-x)^{2n})!
    # Wait: for ANY P(x) = sum_{k=0}^d p_k x^k:
    # Using our exact recurrence J_{k+1} = -k J_k + I_k + 1/k^2 (where J_k = int_0^1 x^{k-1} (-ln x) e^x E_1(x) dx):
    # Every J_k is an EXACT rational linear combination of {1, gamma, delta, J_1}!
    # Let's compute exact (c1, cg, cd, cJ1) for:
    #   (i) P_n(x) = x^n (1-x)^n
    #   (ii) P_n(x) = x^n (1-x)^{2n}
    #   (iii) Stage 10's P_n(x) = ((-1)^n/(2n)!) x^n (d^n/dx^n)(x^n (1-x)^{2n})
    # AND CHECK: What is cJ1, what is cd/cg vs e^{-1}, and what happens when we eliminate J_1 between n and n+1?!
    def get_IJ_tables(max_k):
        # I_k = int_0^1 x^{k-1} e^x E_1(x) dx -> (c1, cg, cd)
        I_tab = {}
        for k in range(1, max_k + 1):
            m = k - 1
            Q = [flint.fmpq(((-1) ** (m - j)) * math.factorial(m), math.factorial(j)) for j in range(m + 1)]
            q0 = Q[0]
            q1 = sum(Q, flint.fmpq(0))
            c1 = sum((Q[j] / j for j in range(1, m + 1)), flint.fmpq(0))
            I_tab[k] = (c1, q0, q1)
        # J_k = (c1, cg, cd, cJ1)
        J_tab = {1: (flint.fmpq(0), flint.fmpq(0), flint.fmpq(0), flint.fmpq(1))}
        for k in range(1, max_k):
            j1, jg, jd, jJ = J_tab[k]
            i1, ig, id_ = I_tab[k]
            J_tab[k + 1] = (
                -k * j1 + i1 + flint.fmpq(1, k * k),
                -k * jg + ig,
                -k * jd + id_,
                -k * jJ,
            )
        return I_tab, J_tab

    I_tab, J_tab = get_IJ_tables(50)

    def eval_J_poly(P):
        c1, cg, cd, cJ = flint.fmpq(0), flint.fmpq(0), flint.fmpq(0), flint.fmpq(0)
        for m, pm in enumerate(P):
            if pm == 0:
                continue
            j1, jg, jd, jJ = J_tab[m + 1]
            c1 += pm * j1
            cg += pm * jg
            cd += pm * jd
            cJ += pm * jJ
        return c1, cg, cd, cJ

    with mp.workdps(60):
        gm = mp.euler
        einv = mp.exp(-1)
        dl = mp.e * mp.e1(1)
        H = [mp.mpf(0)]
        for n in range(1, 100):
            H.append(H[-1] + mp.mpf(1) / n)
        J1_val = mp.fsum(((H[n] - gm) / (n + 1) ** 2 + mp.mpf(2) / (n + 1) ** 3) / mp.factorial(n) for n in range(90))

        print("  Testing P_n(x) = x^n (1-x)^n in int_0^1 P_n(x) (-ln x) e^x E_1(x) dx:", flush=True)
        prev = None
        for n in range(1, 12):
            P = [flint.fmpq(0)] * n + [flint.fmpq(((-1) ** j) * math.comb(n, j)) for j in range(n + 1)]
            c1, cg, cd, cJ = eval_J_poly(P)
            val = (mp.mpf(int(c1.p)) / int(c1.q) + mp.mpf(int(cg.p)) / int(cg.q) * gm +
                   mp.mpf(int(cd.p)) / int(cd.q) * dl + mp.mpf(int(cJ.p)) / int(cJ.q) * J1_val)
            # Check cJ != 0! Wait: what is cJ for x^n (1-x)^n?
            # Since J_{m+1} has cJ = (-1)^m m!, cJ(P) = sum_m p_m (-1)^m m! = Q(0) = C_gamma(I(P))!!
            # WHOA!! CHECK THAT!!
            # Wait: what is C_delta(J(P)) / C_gamma(J(P))?!
            r_dg = float(mp.mpf(int(cd.p)) / int(cd.q) / (mp.mpf(int(cg.p)) / int(cg.q))) if cg != 0 else float("inf")
            if n in [2, 4, 6, 8, 10]:
                print(
                    f"    n={n:2d}: log|val|={float(mp.log(abs(val))):+7.2f} | cd/cg = {r_dg:+.10f} (e^-1={float(einv):.10f}) | "
                    f"cd/cg - e^-1 = {r_dg - float(einv):+.4e}",
                    flush=True,
                )
            # NOW ELIMINATE J_1 BETWEEN n AND n+1 TO GET A PURE {1, gamma, delta} FORM!!
            if prev is not None and cJ != 0 and prev[3] != 0:
                p1, pg, pd, pJ = prev
                e1_ = cJ * p1 - pJ * c1
                eg_ = cJ * pg - pJ * cg
                ed_ = cJ * pd - pJ * cd
                den = math.lcm(int(e1_.q), int(eg_.q), int(ed_.q))
                A, B, C = int((e1_ * den).p), int((eg_ * den).p), int((ed_ * den).p)
                H_ = max(abs(A), abs(B), abs(C))
                L_ = A + B * gm + C * dl
                r_elim = float(mp.mpf(C) / mp.mpf(B) - einv) if B != 0 else float("inf")
                if n in [3, 5, 7, 9, 11]:
                    print(
                        f"      [J1-ELIM n={n-1},{n}]: logH={math.log(H_+1):6.2f} | log|L|={float(mp.log(abs(L_))):+7.2f} | "
                        f"|C/B - e^-1|={abs(r_elim):.4e}",
                        flush=True,
                    )
            prev = (c1, cg, cd, cJ)


if __name__ == "__main__":
    test_1_cauchy_residue_locking_theorem()
    test_2_weight2_J1_and_W0()
    test_3_hidden_padic_divisibility_scan()
    test_4_padé_around_z1_and_weight2_MB()
