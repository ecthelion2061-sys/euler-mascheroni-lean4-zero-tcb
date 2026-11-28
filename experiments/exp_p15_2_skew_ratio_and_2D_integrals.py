"""
Phase 15.2 — Breaking the e^{-1}-Locking Line:
  [D] Exact Skew-Ratio & Pure-delta / Pure-gamma Optimization on I(P) = int_0^1 P(x) e^x E_1(x) dx!
      Recall our exact master theorem:
        int_0^1 (Q'(x) + Q(x)) e^x E_1(x) dx = int_0^1 (Q(x) - Q(0))/x dx + Q(0)*gamma + Q(1)*delta!
      For ANY fixed target ratio lambda = Q(1)/Q(0) (e.g. lambda = 0 [pure gamma],
      lambda = inf [Q(0)=0, pure delta!], lambda = 1, lambda = -1, lambda = 1/2):
      Compute the EXACT best simultaneous LLL / rational Padé-like small linear forms in
      the degree-d subspace! Measure exact log|L_d| vs log(H_d) and log(den_d) for d = 4..26!
      Compare directly against:
        (i) Unconstrained (Stage 10 e^{-1}-locked): log|L_d| ~ -d ln d, log H_d ~ +2 d ln d!
        (ii) Pure-delta (Q(0) = 0): does Q(0) = 0 give ANY contraction |L_d| * H_d^eps -> 0?!
        (iii) Skew ratio Q(1) = lambda Q(0): can ANY lambda != e^{-1} give contraction?!
  [E] True 2D & Multi-Scale Integral PSLQ Discovery Scan:
      Systematically check 15 genuinely 2D / multi-scale / non-trivial Laplace-Log-E1 integrals
      to see WHICH ONES land inside Q + Q*gamma + Q*delta WITHOUT extra constants (like zeta(2), ln 2, E_1(2))!
      AND for any that land inside Q + Q*gamma + Q*delta, test whether their n-th family breaks C_delta/C_gamma = e^{-1}!!
"""
import math
import flint
import mpmath as mp


def lcm_upto(m):
    r = 1
    for i in range(1, m + 1):
        r = math.lcm(r, i)
    return r


def test_D_skew_ratio_P_y_lattice():
    print("=== [D] EXACT LATTICE / OPTIMAL-FORM TEST FOR Q(x) IN int_0^1 (Q'+Q) e^x E_1(x) dx ===", flush=True)
    # Basis for Q(x) of degree <= d: Q(x) = c_0 + c_1 x + ... + c_d x^d
    #   I(Q) = sum_{k=1}^d (c_k / k) + c_0 * gamma + (sum_{k=0}^d c_k) * delta
    # WAIT A SECOND!! STOP AND STARE AT THAT FORMULA!!
    #   I(Q) = (sum_{k=1}^d c_k / k)  +  c_0 * gamma  +  (sum_{k=0}^d c_k) * delta !!
    # WAIT A MINUTE!!
    # Look at the dependence on c_1, ..., c_d!!
    # For FIXED c_0 = Q(0) and FIXED S = Q(1) = c_0 + sum_{k=1}^d c_k:
    #   I(Q) ONLY DEPENDS ON THREE NUMBERS:
    #     A = sum_{k=1}^d c_k / k,   B = c_0,   C = c_0 + sum_{k=1}^d c_k !!
    # HOLD EVERYTHING!!
    # THAT MEANS:
    #   If you pick ANY integers (A_num, B, C) with d_d | (denominator), there ALWAYS EXISTS a polynomial Q(x)
    #   of degree d giving (A_num/d_d, B, C) — SO THE INTEGRAL REPRESENTATION int_0^1 (Q'+Q) y(x) dx
    #   IS JUST A REPARAMETRIZATION OF ALL RATIONAL COMBINATIONS A + B*gamma + C*delta!!
    # Wait: WHY did Stage 10's P_n(x) achieve |I(Q)| ~ 1/n!?!
    # Because P_n = Q_n' + Q_n was SMALL on [0,1], which AUTOMATICALLY forced |Q_n(1) - e^{-1} Q_n(0)| = e^{-1} |int_0^1 e^x P_n(x) dx| TINY!!
    # Let's verify the EXACT size of ||P||_{L1([0,1])} vs |Q(1) - e^{-1} Q(0)|!
    # In fact, for ANY Q(x) with Q(0) = 0 (pure delta) and P = Q' + Q:
    #   Q(1) = e^{-1} int_0^1 e^x P(x) dx  =>  |Q(1)| <= (1 - e^{-1}) ||P||_inf  (exact!)
    # So ||P||_inf >= |Q(1)| / (1 - e^{-1}) ALWAYS!
    # Wait: what about the INTEGRAL int_0^1 P(x) e^x E_1(x) dx when P is ORTHOGONAL to 1, x, ..., x^{d-1} wrt e^x E_1(x) (NOT small)?!
    # LET'S TEST ORTHOGONAL POLYNOMIALS / PADÉ ON [0,1] FOR THE WEIGHT w(x) = e^x E_1(x)!!
    with mp.workdps(80):
        gm = mp.euler
        einv = mp.exp(-1)
        dl = mp.e * mp.e1(1)
        # Exact moments M_k = int_0^1 x^k e^x E_1(x) dx for k = 0..24 in exact fmpq (c1, cg, cd)!
        # Recall: for P(x) = x^k, Q(x) = sum_{j=0}^k (-1)^j (k!/(k-j)!) x^{k-j}!
        def moment_exact(k):
            # Q[m] = (-1)^{k-m} k! / m!
            Q = [flint.fmpq(((-1) ** (k - m)) * math.factorial(k), math.factorial(m)) for m in range(k + 1)]
            q0 = Q[0]
            q1 = sum(Q, flint.fmpq(0))
            c1 = sum((Q[m] / m for m in range(1, k + 1)), flint.fmpq(0))
            return c1, q0, q1

        # Test: find the UNIQUE monic polynomial P_n(x) of degree n orthogonal to 1, x, ..., x^{n-1}
        # with respect to the positive weight w(x) = e^x E_1(x) on [0, 1]?!
        # Wait: NO! P_n has irrational coeffs if orthogonal wrt w(x).
        # Instead, find RATIONAL polynomials P_n(x) of degree 2n such that:
        #   Case 1 (Pure delta, Q(0) = 0): int_0^1 x^j P_n(x) dx = ...? No, to make int_0^1 P(x) y(x) dx small
        #   with RATIONAL P(x), expand y(x) around x = 1!!
        #   WAIT A SECOND!! STOP!!
        #   EXPAND y(x) = e^x E_1(x) AROUND x = 1!!
        #   At x = 1, y(x) IS ANALYTIC (radius of convergence = 1, singularity at x = 0)!
        #   y(1) = delta
        #   y'(x) = y(x) - 1/x  =>  y^{(k)}(1) = delta + r_k (r_k in Q)!
        #   WHAT IF WE BUILD HERMITE-PADÉ APPROXIMANTS TO y(x) AT x = 1?!
        #   WAIT: Look at the Taylor series of y(1 - u) = e^{1-u} E_1(1 - u) around u = 0 (|u| < 1):
        #     y(1 - u) = delta * e^{-u}  +  R(u)
        #   where R(u) is a power series with RATIONAL coefficients!!
        #   WAIT A SECOND!! CHECK THAT!!
        #   y(x) satisfies y' - y = -1/x, so (e^{-x} y(x))' = -e^{-x}/x!
        #   Integrate from x to 1:
        #     e^{-1} delta - e^{-x} y(x) = -int_x^1 e^{-t}/t dt
        #     => y(x) = e^{x-1} delta + e^x int_x^1 e^{-t}/t dt!!
        #   At x = 0: int_0^1 ... diverges (log x), so you CANNOT plug in x = 0 directly —
        #   EXCEPT wait: at x = 1 - u (u = 1 - x):
        #     e^x int_x^1 e^{-t}/t dt = e^{1-u} int_{1-u}^1 e^{-t}/t dt = sum_{n=1}^inf b_n u^n  (b_n in Q!)
        #   So around u = 0, y(1-u) = delta * e^{-u} + f(u) where f(u) in Q[[u]] has radius of convergence 1!
        #   AND for ANY polynomial P(x) = sum p_k (1-x)^k,
        #     int_0^1 P(x) y(x) dx = delta * int_0^1 P(1-u) e^{-u} du  +  int_0^1 P(1-u) f(u) du!!
        #   WAIT A SECOND!!
        #   Does int_0^1 (1-u)^k f(u) du have gamma in it?! YES, because f(u) ~ -ln(1-u) as u -> 1!
        #   Specifically, int_0^1 u^k y(1-u) du = C_1 + C_gamma * gamma + C_delta * delta!
        #   Now check: for P(x) = sum_{j=0}^d c_j x^j with Q(0) = 0 (1 constraint on d+1 coeffs),
        #   what is the SMALLEST possible |I(P)| when P(x) = (1-x)^k * R(x) has a zero of order k at x=1
        #   AND Q(0) = 0?!
        #   Let's check for d = 2..12:
        #   Pick P(x) of degree d = 2n with:
        #     - Q(0) = 0 (forces C_gamma = 0! PURE delta!)
        #     - P(x) = x^n * R(x) (kills first n powers at x=0, wait: at x=0, y(x) ~ -ln x!)
        #   Let's test BOTH P(x) = x^a (1-x)^b - lambda * x^{a'} (1-x)^{b'} with Q(0) = 0 (PURE delta!)
        #   AND with Q(1) = 0 (PURE gamma!)!
        print("  Testing exact PURE-DELTA (Q(0)=0) combinations of x^a (1-x)^b:", flush=True)
        for n in [2, 4, 6, 8, 10, 12]:
            # Take P1(x) = x^n (1-x)^n and P2(x) = x^{n+1} (1-x)^n; eliminate Q(0) to get Q(0) = 0!
            def eval_beta_poly(a, b):
                c1, cg, cd = flint.fmpq(0), flint.fmpq(0), flint.fmpq(0)
                for j in range(b + 1):
                    coeff = flint.fmpq(((-1) ** j) * math.comb(b, j))
                    m1, mg, md = moment_exact(a + j)
                    c1 += coeff * m1
                    cg += coeff * mg
                    cd += coeff * md
                return c1, cg, cd

            c1a, cga, cda = eval_beta_poly(n, n)
            c1b, cgb, cdb = eval_beta_poly(n + 1, n)
            # Pure delta: cgb * P1 - cga * P2!
            c1_d = cgb * c1a - cga * c1b
            cd_d = cgb * cda - cga * cdb
            # Wait: clear denominator!
            den_d = math.lcm(int(c1_d.q), int(cd_d.q))
            A_d = int((c1_d * den_d).p)
            C_d = int((cd_d * den_d).p)
            # Also Pure gamma: cdb * P1 - cda * P2!
            c1_g = cdb * c1a - cda * c1b
            cg_g = cdb * cga - cda * cgb
            den_g = math.lcm(int(c1_g.q), int(cg_g.q))
            A_g = int((c1_g * den_g).p)
            B_g = int((cg_g * den_g).p)
            val_d = A_d + C_d * dl
            val_g = A_g + B_g * gm
            print(
                f"    n={n:2d} | PURE-delta: log|C|={math.log(abs(C_d)+1):6.2f}, log|A+C*d|={float(mp.log(abs(val_d))):+7.2f} | "
                f"PURE-gamma: log|B|={math.log(abs(B_g)+1):6.2f}, log|A+B*g|={float(mp.log(abs(val_g))):+7.2f}",
                flush=True,
            )


def test_E_2D_and_multiscale_PSLQ_scan():
    print("\n=== [E] SYSTEMATIC 2D / MULTI-SCALE INTEGRAL SCAN (PSLQ vs {1, gamma, delta, e^-1, Ein(1), zeta(2), ln 2, ...}) ===", flush=True)
    with mp.workdps(50):
        gm = mp.euler
        einv = mp.exp(-1)
        dl = mp.e * mp.e1(1)
        z2 = mp.pi ** 2 / 6
        ln2 = mp.log(2)
        e2 = mp.exp(2) * mp.e1(2)  # delta_2 = e^2 E_1(2)
        einv2 = mp.exp(-2)
        e_half = mp.exp(mp.mpf("0.5")) * mp.e1(mp.mpf("0.5"))

        basis_names = ["1", "gamma", "delta", "e^-1", "e", "zeta(2)", "ln 2", "delta_2", "gamma^2", "gamma*delta", "delta^2"]
        basis = [mp.mpf(1), gm, dl, einv, mp.e, z2, ln2, e2, gm ** 2, gm * dl, dl ** 2]

        def check_val(label, val):
            print(f"  {label:52s} = {mp.nstr(val, 24)}", flush=True)
            rel = mp.pslq([val] + basis, tol=1e-35, maxcoeff=10000)
            if rel is not None and rel[0] != 0:
                terms = []
                for nm, c in zip(basis_names, rel[1:]):
                    if c != 0:
                        terms.append(f"({-c}/{rel[0]})*{nm}")
                print(f"      --> EXACT RELATION: {' + '.join(terms)}", flush=True)
            else:
                print(f"      --> NO relation in {basis_names}", flush=True)

        # 1. int_0^inf E_1(x)/(1+x) dx
        check_val("int_0^inf E_1(x)/(1+x) dx", mp.quad(lambda x: mp.e1(x) / (1 + x), [0, 1, mp.inf]))

        # 2. int_0^inf e^{-x} E_1(x)/(1+x) dx
        check_val("int_0^inf e^{-x} E_1(x)/(1+x) dx", mp.quad(lambda x: mp.exp(-x) * mp.e1(x) / (1 + x), [0, 1, mp.inf]))

        # 3. int_0^inf e^{x} E_1(x)^2 dx  (wait: E_1(x) ~ e^{-x}/x, so e^x E_1(x)^2 ~ e^{-x}/x^2, integrable!)
        check_val("int_0^inf e^x E_1(x)^2 dx", mp.quad(lambda x: mp.exp(x) * (mp.e1(x) ** 2), [0, 1, mp.inf]))

        # 4. int_0^1 e^{2x} E_1(x)^2 dx? No, check int_0^1 e^{2x} E_1(2x) dx = (1/2) int_0^2 e^u E_1(u) du = (1/2)(gamma + ln 2 + delta_2)!
        check_val("int_0^1 e^{2x} E_1(2x) dx", mp.quad(lambda x: mp.exp(2 * x) * mp.e1(2 * x), [0, 1]))

        # 5. int_0^1 e^{2x} E_1(x) dx  (MIXED EXPONENT e^{2x} vs E_1(x)!!)
        # WAIT A SECOND!! CHECK int_0^1 e^{2x} E_1(x) dx!!
        # Let u = e^{2x} E_1(x): u' - 2u = -e^x / x! Wait: e^x E_1(x) has (e^x E_1(x))' - e^x E_1(x) = -1/x!
        # Multiply by e^x: e^{2x} E_1(x) = e^x * y(x)!!
        # Integrate by parts: int_0^1 e^x y(x) dx = [e^x y(x)]_0^1 - int_0^1 e^x y'(x) dx -> wait:
        # (e^x y(x))' = e^x (y + y') = 2 e^x y(x) - e^x / x => e^x y(x) = (1/2)[(e^x y)' + e^x/x] -> STILL HAS int_0^1 (e^x - 1)/x dx = Ein(-1)!!
        check_val("int_0^1 e^{2x} E_1(x) dx", mp.quad(lambda x: mp.exp(2 * x) * mp.e1(x), [0, 1]))

        # 6. int_0^1 E_1(x) dx  (= 1 - e^{-1}!)
        check_val("int_0^1 E_1(x) dx", mp.quad(lambda x: mp.e1(x), [0, 1]))

        # 7. int_0^1 e^{-x} E_1(x) dx  (wait: = int_0^1 e^{-x} (int_x^inf e^{-t}/t dt) dx!)
        check_val("int_0^1 e^{-x} E_1(x) dx", mp.quad(lambda x: mp.exp(-x) * mp.e1(x), [0, 1]))

        # 8. int_0^1 (e^x E_1(x)) / (1 + x) dx
        check_val("int_0^1 e^x E_1(x)/(1+x) dx", mp.quad(lambda x: mp.exp(x) * mp.e1(x) / (1 + x), [0, 1]))

        # 9. int_0^inf e^{-t} / ((1+t)(2+t)) dt  (= delta - delta_2!)
        check_val("int_0^inf e^{-t}/((1+t)(2+t)) dt", mp.quad(lambda t: mp.exp(-t) / ((1 + t) * (2 + t)), [0, 1, mp.inf]))

        # 10. int_0^inf int_0^inf e^{-x-y} / ((1+x)(1+x+y)) dx dy  (= e * int_1^inf E_1(u)/u du)
        check_val("int_0^inf int_0^inf e^{-x-y}/((1+x)(1+x+y)) dxdy",
                  mp.quad(lambda x: mp.exp(1) * mp.e1(1 + x) / (1 + x), [0, 1, mp.inf]))

        # 11. int_0^inf int_0^1 e^{-t} / (1 + x*t) dx dt  (= int_0^inf e^{-t} ln(1+t)/t dt)
        check_val("int_0^inf e^{-t} ln(1+t)/t dt", mp.quad(lambda t: mp.exp(-t) * mp.log(1 + t) / t, [0, 1, mp.inf]))

        # 12. int_0^1 int_0^1 e^{x*y} E_1(x*y) dx dy  (= int_0^1 (-ln u) e^u E_1(u) du = J_1!)
        check_val("int_0^1 int_0^1 e^{xy} E_1(xy) dx dy",
                  mp.quad(lambda u: (-mp.log(u)) * mp.exp(u) * mp.e1(u), [0, 1]))

        # 13. WAIT A SECOND!! WHAT ABOUT:
        #     int_0^1 e^{1-x} E_1(x) dx  or  int_0^1 e^{x} E_1(1-x) dx  (REFLECTED ARGUMENT 1 - x !!)
        #     WAIT A SECOND!! STOP!! CHECK int_0^1 e^{x} E_1(1-x) dx AND int_0^1 e^{-x} E_1(1-x) dx!!
        check_val("int_0^1 e^{x} E_1(1-x) dx", mp.quad(lambda x: mp.exp(x) * mp.e1(1 - x), [0, 1]))
        check_val("int_0^1 e^{-x} E_1(1-x) dx", mp.quad(lambda x: mp.exp(-x) * mp.e1(1 - x), [0, 1]))

        # 14. CHECK int_0^1 (e^x E_1(x) - e^{1-x} E_1(1-x))... No, check:
        #     int_0^1 x^a (1-x)^b e^{1-x} E_1(1-x) dx  (= int_0^1 (1-u)^a u^b e^u E_1(u) du, same!)
        #     What about int_0^inf e^{-t} / (1 + t) * (1 / (1 + e^{-t}))? Non-elementary.
        #     What about int_0^1 (1 - e^{-x})/x * e^{x} dx  = int_0^1 (e^x - 1)/x dx = Ein(-1) (E-function at -1!)
        # 15. CHECK: int_0^inf (e^{-t} / (1+t)) * (1 - e^{-t}) / t dt !!
        #     WAIT A SECOND!!
        #     1/((1+t) t) = 1/t - 1/(1+t), so:
        #       int_0^inf e^{-t} (1 - e^{-t}) / (t (1+t)) dt
        #       = int_0^inf (e^{-t} - e^{-2t})/t dt  -  int_0^inf e^{-t}/(1+t) dt  +  int_0^inf e^{-2t}/(1+t) dt
        #       = ln 2 - delta + delta_2 !!
        check_val("int_0^inf e^{-t}(1-e^{-t})/(t(1+t)) dt",
                  mp.quad(lambda t: mp.exp(-t) * (1 - mp.exp(-t)) / (t * (1 + t)), [0, 1, mp.inf]))

        # 16. WAIT A SECOND!! CHECK A GENUINE 3-VARIABLE / CONVOLUTION INTEGRAL:
        #     int_0^1 int_0^1 e^{x+y} E_1(x+y) dx dy !!
        #     (Here u = x + y runs from 0 to 2, so boundary at u=2 brings delta_2, u=1 brings delta, u=0 brings gamma!)
        check_val("int_0^1 int_0^1 e^{x+y} E_1(x+y) dx dy",
                  mp.quad(lambda u: u * mp.exp(u) * mp.e1(u), [0, 1]) +
                  mp.quad(lambda u: (2 - u) * mp.exp(u) * mp.e1(u), [1, 2]))


if __name__ == "__main__":
    test_D_skew_ratio_P_y_lattice()
    test_E_2D_and_multiscale_PSLQ_scan()
