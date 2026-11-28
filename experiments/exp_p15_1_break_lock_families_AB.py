"""
Phase 15.1 — Breaking the e^{-1}-Locking Line:
  [A] Double-Pole Mellin-Barnes Integrals M( P(s) / (1-s)_K^2 ) = int_0^1 (-ln x) P_poly(x) e^x E_1(x) dx
      - Compute exact 60-digit values of J_k := int_0^1 x^{k-1} (-ln x) e^x E_1(x) dx for k=1..6
      - Run PSLQ against {1, gamma, delta, zeta(2), gamma^2, gamma*delta, delta^2, e^{-1}, Ein(1), Ein_2(1), ln 2, ...}
      - Check whether ANY linear combination eliminates extra constants and leaves a NON-e^{-1}-locked form in {1, gamma, delta}!
  [B] Two-Denominator Coupled Double Integral:
        I(a, b, c, m, r) = int_0^inf int_0^1 e^{-t} t^a x^b (1-x)^c / ((x+t)^m (1+t)^r) dx dt
      - Exact symbolic decomposition into C_1 + C_gamma * gamma + C_delta * delta (when c >= m + r - 1 or exact cancellation!)
      - Check C_delta / C_gamma vs e^{-1} AND check if ANY (a, b, c, m, r) family breaks C_delta/C_gamma -> e^{-1} while staying small!
  [C] Weighted Laguerre-Log Integral:
        W(n, m) = int_0^inf e^{-t} t^n / (1+t)^m * (-ln t) dt  and  int_0^inf e^{-t} t^n / (1+t)^m dt
      - Check exact closed form in {1, gamma, delta, extra?} via PSLQ!
"""
import math
import flint
import mpmath as mp


def test_A_double_pole_MB():
    print("=== [A] DOUBLE-POLE MELLIN-BARNES: J_k = int_0^1 x^{k-1} (-ln x) e^x E_1(x) dx ===", flush=True)
    with mp.workdps(60):
        gm = mp.euler
        einv = mp.exp(-1)
        dl = mp.e * mp.e1(1)
        z2 = mp.pi ** 2 / 6
        ein1 = gm + einv * dl
        # Compute J_k via high-precision series!
        # Wait: e^x E_1(x) = e^x * (-gamma - ln x - sum_{m=1}^inf (-x)^m / (m * m!))
        # Let's expand e^x E_1(x) = -e^x * (gamma + ln x) + sum_{n=1}^inf c_n x^n!
        # Wait: e^x * (-sum_{m=1}^inf (-x)^m/(m*m!)):
        # Coefficient of x^n is -sum_{m=1}^n (-1)^m / (m * m! * (n-m)!)
        # Actually by binomial identity: int_0^1 x^{k-1} (-ln x) x^n dx = 1/(k+n)^2,
        # and int_0^1 x^{k-1} (-ln x)^2 x^n dx = 2/(k+n)^3!
        # Wait: let's compute J_k DIRECTLY by series (exact to 55 digits, super fast!):
        #   e^x E_1(x) = (-gamma - ln x) * sum_{n=0}^inf x^n / n!  +  sum_{n=1}^inf a_n x^n
        # where a_n = -sum_{m=1}^n (-1)^m / (m * m! * (n-m)!)
        # Wait: -sum_{m=1}^n (-1)^m C(n, m) / m = H_n!!
        # OMG!! a_n = H_n / n! !!
        # CHECK THAT!!
        # e^x * (-sum_{m=1}^inf (-x)^m/(m*m!)) = sum_{n=1}^inf (x^n/n!) * (-sum_{m=1}^n (-1)^m C(n,m)/m) = sum_{n=1}^inf H_n x^n / n! !!
        # Verify at x = 0.5!
        H = [mp.mpf(0)]
        for n in range(1, 100):
            H.append(H[-1] + mp.mpf(1) / n)
        x0 = mp.mpf("0.5")
        val_direct = mp.exp(x0) * mp.e1(x0)
        val_ser = (-gm - mp.log(x0)) * mp.exp(x0) + mp.fsum(H[n] * (x0 ** n) / mp.factorial(n) for n in range(1, 80))
        print(f"  Sanity check e^x E_1(x) = (-gamma - ln x)e^x + sum H_n x^n/n! at x=0.5: diff = {mp.nstr(abs(val_direct - val_ser), 5)}", flush=True)

        # THEREFORE, FOR EVERY k >= 1:
        #   I_k := int_0^1 x^{k-1} e^x E_1(x) dx
        #        = sum_{n=0}^inf (1/n!) * ( -gamma/(n+k) + 1/(n+k)^2 + H_n/(n+k) )
        #   J_k := int_0^1 x^{k-1} (-ln x) e^x E_1(x) dx
        #        = sum_{n=0}^inf (1/n!) * ( -gamma/(n+k)^2 + 2/(n+k)^3 + H_n/(n+k)^2 ) !!
        # CHECK I_1 = gamma + delta? Wait: int_0^1 (-ln x) x^n dx = +1/(n+1)^2, so:
        #   I_k = sum_{n=0}^inf (1/n!) * ( (H_n - gamma)/(n+k) + 1/(n+k)^2 ) !
        I1_check = mp.fsum(((H[n] - gm) / (n + 1) + mp.mpf(1) / (n + 1) ** 2) / mp.factorial(n) for n in range(80))
        print(f"  Check I_1 == gamma + delta: diff = {mp.nstr(abs(I1_check - (gm + dl)), 5)}", flush=True)

        # NOW COMPUTE J_k for k = 1..6 and test linear relations among {J_1, ..., J_6, 1, gamma, delta, zeta(2)}!
        Js = []
        for k in range(1, 7):
            Jk = mp.fsum(((H[n] - gm) / (n + k) ** 2 + mp.mpf(2) / (n + k) ** 3) / mp.factorial(n) for n in range(85))
            Js.append(Jk)
            print(f"  J_{k} = {mp.nstr(Jk, 30)}", flush=True)

        # Wait: integrate by parts on J_k = int_0^1 x^{k-1} (-ln x) y(x) dx using y' - y = -1/x!!
        # Let's check if J_2 - J_1 or combinations of J_1..J_k eliminate the transcendental part!!
        # Wait: for Q(x) = x^m (-ln x), Q'(x) + Q(x) = (m x^{m-1} + x^m)(-ln x) - x^{m-1}!
        # Integrate (Q' + Q) y from 0 to 1!
        # At x = 1: Q(1) = 0! At x = 0: Q(x) y(x) ~ x^m (ln x)^2 -> 0 for m >= 1!
        # So for ALL m >= 1:
        #   m J_m + J_{m+1} - I_m = int_0^1 Q(x)/x dx = int_0^1 x^{m-1} (-ln x) dx = 1/m^2 !!
        # WHOA!! CHECK THAT RECURRENCE!!
        #   J_{m+1} = -m J_m + I_m + 1/m^2 !!
        print("\n  Checking EXACT recurrence J_{m+1} + m * J_m - I_m - 1/m^2 == 0:", flush=True)
        for m in range(1, 6):
            Im = mp.fsum(((H[n] - gm) / (n + m) + mp.mpf(1) / (n + m) ** 2) / mp.factorial(n) for n in range(85))
            res = Js[m] + m * Js[m - 1] - Im - mp.mpf(1) / (m * m)
            print(f"    m={m}: |J_{m+1} + {m}*J_{m} - I_{m} - 1/{m}^2| = {mp.nstr(abs(res), 5)}", flush=True)

        # OMG!! EVERY J_k IS A RATIONAL COMBINATION OF {1, gamma, delta, J_1}!!
        # WAIT A SECOND!! WHAT IS J_1?!
        # Let's run PSLQ on J_1 against {1, gamma, delta, e^{-1}, e, zeta(2), gamma^2, gamma*delta, delta^2, Ein(1), ln 2, ...}!
        basis_names = ["J_1", "1", "gamma", "delta", "e^{-1}", "e", "zeta(2)", "gamma^2", "gamma*delta", "delta^2", "ln 2"]
        basis_vals = [Js[0], mp.mpf(1), gm, dl, einv, mp.e, z2, gm ** 2, gm * dl, dl ** 2, mp.log(2)]
        rel = mp.pslq(basis_vals, tol=1e-45, maxcoeff=100000)
        print(f"  PSLQ(J_1 vs {basis_names[1:]}): {rel}", flush=True)

        # Wait: WHAT IS J_1 IN TERMS OF GENERALIZED HYPERGEOMETRIC / E-FUNCTIONS?!
        # Notice:
        #   int_0^1 (Q'(x)+Q(x)) (-ln x) e^x E_1(x) dx  with Q(0) = 0 STILL HAS ONLY {1, gamma, delta, J_1} —
        #   NO!! For m >= 1, J_{m+1} + m J_m = I_m + 1/m^2 HAS **ZERO J_1**!!
        #   Wait: that means if you take P(x) = Q'(x) + Q(x) with Q(0) = 0, then
        #     int_0^1 (-ln x) P(x) e^x E_1(x) dx = sum c_m (m J_m + J_{m+1}) = sum c_m (I_m + 1/m^2)
        #   Wait: I_m = int_0^1 x^{m-1} e^x E_1(x) dx! So P(x)(-ln x) JUST COLLAPSES BACK TO int_0^1 (Q(x)/x) e^x E_1(x) dx + rational!!
        #   CHECK THAT!!
        #   If Q(0) = 0, int_0^1 (Q'(x) + Q(x)) (-ln x) y(x) dx = int_0^1 (Q(x)/x) y(x) dx + int_0^1 (Q(x)/x)(-ln x) dx!
        #   WAIT A SECOND!! WHAT IF WE KEEP J_1 (i.e. 4-dim space {1, gamma, delta, J_1})?!
        #   Wait: what is J_1's relation to Ein_2(1) = sum_{n=1}^inf (-1)^{n-1}/(n^2 n!) and int_1^inf E_1(t)/t dt?!
        ein2 = mp.fsum(((-1) ** (n - 1)) / (mp.mpf(n) ** 2 * mp.factorial(n)) for n in range(1, 85))
        e1_2 = mp.quad(lambda t: mp.e1(t) / t, [1, mp.inf])  # = int_1^inf E_1(t)/t dt = G_{2,3}^{3,0}(1| 1,1; 0,0,0)
        rel2 = mp.pslq([Js[0], mp.mpf(1), gm, dl, z2, gm ** 2, ein2, mp.e * e1_2, e1_2], tol=1e-40, maxcoeff=10000)
        print(f"  PSLQ(J_1 vs [1, gamma, delta, zeta(2), gamma^2, Ein_2(1), e*E1_2, E1_2]): {rel2}", flush=True)
        # Check exact identity: J_1 = int_0^1 (-ln x) e^x E_1(x) dx vs e * int_1^inf E_1(t)/t dt!
        # By integration by parts on y' - y = -1/x against (-ln x):
        #   [(-ln x) y(x)]_eps^1 - int_eps^1 (y(x)/(-x) + (-ln x)(-1/x)) dx ...
        #   At x=eps: (-ln eps)(-gamma - ln eps) = gamma ln eps + (ln eps)^2!
        #   And int_eps^1 (y(x)/x) dx: y(x)/x = (-gamma - ln x)/x + O(ln x) -> int = gamma ln eps + (1/2)(ln eps)^2!
        #   Wait: int_0^1 (e^x E_1(x) + gamma + ln x)/x dx!!


def test_B_two_denominator_double_integral():
    print("\n=== [B] TWO-DENOMINATOR INTEGRAL I(a,b,c,m,r) = int_0^inf int_0^1 e^{-t} t^a x^b (1-x)^c / ((x+t)^m (1+t)^r) dx dt ===", flush=True)
    # Wait: let's compute I(a, b, c, m, r) via 1D x-integral of f(x) = int_0^inf e^{-t} t^a / ((x+t)^m (1+t)^r) dt!
    # Notice: for ANY fixed x in (0,1), by partial fractions in t:
    #   t^a / ((x+t)^m (1+t)^r) = poly(t) + sum_{i=1}^m A_i(x)/(x+t)^i + sum_{j=1}^r B_j(x)/(1+t)^j
    # where int_0^inf e^{-t}/(x+t)^i dt = (-1)^{i-1}/(i-1)! * y^{(i-1)}(x) (y(x) = e^x E_1(x)),
    # and int_0^inf e^{-t}/(1+t)^j dt = (-1)^{j-1}/(j-1)! * y^{(j-1)}(1)!
    # Notice y^{(k)}(x) = y(x) + rational(1/x)!
    #Wait: let's compute EXACT (C_1, C_gamma, C_delta) for c >= m + r - 1 (NO poles at x = 1!)
    # AND ALSO test c < m + r - 1 (e.g. c = 0!) numerically + PSLQ!!
    with mp.workdps(55):
        gm = mp.euler
        einv = mp.exp(-1)
        dl = mp.e * mp.e1(1)
        z2 = mp.pi ** 2 / 6
        ln2 = mp.log(2)

        # First test c = 0, a = 0, b = 0, m = 1, r = 1:
        # I(0,0,0,1,1) = int_0^1 (e^x E_1(x) - delta) / (1 - x) dx!
        def y_val(x):
            return mp.exp(x) * mp.e1(x)

        I_00011 = mp.quad(lambda x: (y_val(x) - dl) / (1 - x), [0, mp.mpf("0.5"), 1])
        print(f"  I(0,0,0,1,1) = int_0^1 (e^x E_1(x) - delta)/(1-x) dx = {mp.nstr(I_00011, 30)}", flush=True)
        rel = mp.pslq([I_00011, mp.mpf(1), gm, dl, einv, mp.e, z2, ln2, gm ** 2, gm * dl, dl ** 2], tol=1e-40, maxcoeff=10000)
        print(f"  PSLQ(I(0,0,0,1,1)): {rel}", flush=True)

        # Test c = 0, a = 0, b = 0, m = 1, r = 2:
        # 1/((x+t)(1+t)^2) = 1/(1-x)^2 * (1/(x+t) - 1/(1+t)) - 1/((1-x)(1+t)^2)
        # int e^{-t}/(1+t)^2 dt = 1 - delta!
        # Wait: (y(x) - delta)/(1-x)^2 - (1 - delta)/(1-x) = (y(x) - delta - (1-delta)(1-x)) / (1-x)^2
        # Check Taylor of y(x) at x=1: y(1)=delta, y'(1)=delta - 1, so y(x) = delta + (delta-1)(x-1) + O((x-1)^2)!
        # So numerator IS O((x-1)^2) — smooth at x = 1!
        I_00012 = mp.quad(lambda x: (y_val(x) - dl - (1 - dl) * (1 - x)) / ((1 - x) ** 2), [0, mp.mpf("0.5"), 1])
        print(f"  I(0,0,0,1,2) = {mp.nstr(I_00012, 30)}", flush=True)
        rel2 = mp.pslq([I_00012, I_00011, mp.mpf(1), gm, dl, z2], tol=1e-40, maxcoeff=10000)
        print(f"  PSLQ(I(0,0,0,1,2) vs [I(0,0,0,1,1), 1, gamma, delta, zeta(2)]): {rel2}", flush=True)

    # NOW! Test the EXACT polynomial-residue case c >= m + r - 1!
    # Wait: if we have ANY polynomial P(x) and denominator (x+t)^m (1+t)^r with (1-x)^{m+r-1} | P(x):
    # Let's write an EXACT FLINT evaluator for I(a, b, c, m, r) when c >= m + r - 1!
    # Wait: even simpler! By elementary algebra on t:
    # Let u = x + t, so t = u - x, 1 + t = u + (1 - x).
    # Actually, let's compute exact (C_1, C_gamma, C_delta) of
    #   I(n) = int_0^inf int_0^1 e^{-t} t^n x^n (1-x)^{3n} / ((x+t)^{n+1} (1+t)^{n+1}) dx dt
    # and variations with (a, b, c, m, r)!
    # How to evaluate int_0^1 (1-x)^c x^b * [int_0^inf e^{-t} t^a / ((x+t)^m (1+t)^r) dt] dx EXACTLY in FLINT?
    # Step 1: Compute exact polynomial partial fraction of t^a (1-x)^c / ((x+t)^m (1+t)^r) as rational in t with POLYNOMIAL coefficients in x (since c >= m+r-1)!
    # Step 2: Use exact recurrence for E_k(x) := int_0^inf e^{-t}/(x+t)^k dt:
    #   E_1(x) = y(x)
    #   E_{k+1}(x) = (1/k) * (1/x^k - E_k(x))   [Check: d/dt(-e^{-t}/(k(x+t)^k)) = e^{-t}/(x+t)^{k+1} + e^{-t}/(k(x+t)^k),
    #                so int_0^inf e^{-t}/(x+t)^{k+1} dt = 1/(k x^k) - (1/k) int_0^inf e^{-t}/(x+t)^k dt! YES!]
    # Step 3: For each term A_i(x) E_i(x): notice total sum MUST have no pole at x=0 if b >= m - 1!
    # So we can just expand the polynomial coefficient of y(x) (which is a poly P(x) in x), the rational poly in x, and the coefficient of delta!
    # Let's implement this exact symbolic engine cleanly using flint.fmpq_poly!!
    print("\n  [B2] EXACT FLINT EVALUATION OF TWO-DENOMINATOR FAMILY (c >= m + r - 1, b >= m - 1):", flush=True)

    def eval_two_denom(a, b, c, m, r):
        """
        Exact (c1, cg, cd) in fmpq for:
          I = int_0^inf int_0^1 e^{-t} t^a x^b (1-x)^c / ((x+t)^m (1+t)^r) dx dt
        Requires c >= m + r - 1 and b >= m - 1 (so ALL partial-fraction coefficients are polynomials in x
        and all 1/x^k terms cancel or are divisible by x^k!).
        """
        assert c >= m + r - 1
        assert b >= m - 1
        # Work in polynomials in x over fmpq!
        # Represent poly as list of fmpq [p_0, p_1, ...].
        def poly_add(p, q):
            L = max(len(p), len(q))
            return [(p[i] if i < len(p) else flint.fmpq(0)) + (q[i] if i < len(q) else flint.fmpq(0)) for i in range(L)]

        def poly_sub(p, q):
            L = max(len(p), len(q))
            return [(p[i] if i < len(p) else flint.fmpq(0)) - (q[i] if i < len(q) else flint.fmpq(0)) for i in range(L)]

        def poly_mul(p, q):
            if not p or not q:
                return []
            res = [flint.fmpq(0)] * (len(p) + len(q) - 1)
            for i, pi in enumerate(p):
                if pi == 0:
                    continue
                for j, qj in enumerate(q):
                    if qj != 0:
                        res[i + j] += pi * qj
            return res

        def poly_scale(p, s):
            return [pi * s for pi in p]

        def poly_pow(p, k):
            res = [flint.fmpq(1)]
            for _ in range(k):
                res = poly_mul(res, p)
            return res

        def poly_deriv(p):
            return [p[i] * i for i in range(1, len(p))]

        def poly_int01(p):
            return sum((p[i] / (i + 1) for i in range(len(p))), flint.fmpq(0))

        def poly_eval(p, v):
            res = flint.fmpq(0)
            pw = flint.fmpq(1)
            for ci in p:
                res += ci * pw
                pw *= v
            return res

        def integrate_P_y(P):
            # int_0^1 P(x) e^x E_1(x) dx = C1 + Q(0)*gamma + Q(1)*delta
            # where Q(x) = sum_{j>=0} (-1)^j P^{(j)}(x)
            Q = []
            cur = list(P)
            sgn = flint.fmpq(1)
            while cur:
                Q = poly_add(Q, poly_scale(cur, sgn))
                cur = poly_deriv(cur)
                sgn = -sgn
            q0 = Q[0] if Q else flint.fmpq(0)
            q1 = poly_eval(Q, flint.fmpq(1))
            # (Q(x) - Q(0))/x has coeffs Q[1:]
            c1 = poly_int01(Q[1:]) if len(Q) > 1 else flint.fmpq(0)
            return c1, q0, q1

        # Partial fraction of t^a / ((x+t)^m (1+t)^r) multiplied by x^b (1-x)^c!
        # Write t^a / ((t+x)^m (t+1)^r):
        # 1) Polynomial quotient in t (if a >= m + r):
        #    Actually compute directly by expanding t^a in powers of (t+x) or polynomial division!
        #    Let's do exact partial fraction in t over Q(x), then multiply by x^b (1-x)^c!
        #    Better yet: work with Laurent/Taylor expansion around t = -x and t = -1!
        #    - Around t = -x: let u = t + x, so t = u - x, t + 1 = u + (1 - x).
        #      We need coefficients of u^0 .. u^{m-1} in:
        #        (u - x)^a * x^b * (1-x)^c / (u + (1-x))^r
        #      = (u - x)^a * x^b * (1-x)^{c-r} * (1 + u/(1-x))^{-r}
        #      = (u - x)^a * x^b * sum_{k=0}^{m-1} (-1)^k C(r+k-1, k) u^k (1-x)^{c-r-k}  (mod u^m)!
        #      Since c >= m + r - 1 and k <= m - 1, c - r - k >= 0 ALWAYS!! NO DENOMINATORS IN (1-x)!!
        #      Then coefficient of u^p (0 <= p <= m-1) is the numerator A_{m-p}(x) of 1/(t+x)^{m-p}!
        #    - Around t = -1: let v = t + 1, so t = v - 1, t + x = v - (1 - x) = -(1-x)(1 - v/(1-x)).
        #      We need coefficients of v^0 .. v^{r-1} in:
        #        (v - 1)^a * x^b * (1-x)^c / (-(1-x))^m / (1 - v/(1-x))^m
        #      = (-1)^m (v - 1)^a * x^b * sum_{k=0}^{r-1} C(m+k-1, k) v^k (1-x)^{c-m-k}  (mod v^r)!
        #      Since c >= m + r - 1 and k <= r - 1, c - m - k >= 0 ALWAYS!!
        #      Coefficient of v^q (0 <= q <= r-1) is numerator B_{r-q}(x) of 1/(t+1)^{r-q}!
        #    - Polynomial part in t (only if a >= m + r):
        #      t^a = Q_t(t, x) * (t+x)^m (t+1)^r + rem, easy by synthetic division in t!
        assert a < m + r, "keep a < m + r so no polynomial quotient in t"

        one_mx = [flint.fmpq(1), flint.fmpq(-1)]
        xb = [flint.fmpq(0)] * b + [flint.fmpq(1)]

        # Compute A_i(x) for i = 1..m (coeff of 1/(t+x)^i):
        # Expansion of (u - x)^a in u: coeff of u^j is C(a, j) (-x)^{a-j}
        # Multiply by sum_{k=0}^{m-1} (-1)^k C(r+k-1, k) u^k (1-x)^{c-r-k}
        A = {i: [] for i in range(1, m + 1)}
        for p in range(m):
            # coeff of u^p -> goes to i = m - p
            i = m - p
            poly_i = []
            for j in range(min(a, p) + 1):
                k = p - j
                # term: C(a, j) * (-1)^{a-j} x^{a-j} * (-1)^k C(r+k-1, k) (1-x)^{c-r-k} * x^b
                coeff_num = flint.fmpq(((-1) ** (a - j + k)) * math.comb(a, j) * math.comb(r + k - 1, k))
                mon_x = [flint.fmpq(0)] * (b + a - j) + [coeff_num]
                term = poly_mul(mon_x, poly_pow(one_mx, c - r - k))
                poly_i = poly_add(poly_i, term)
            A[i] = poly_i

        # Compute B_j(x) for j = 1..r (coeff of 1/(t+1)^j):
        B = {j: [] for j in range(1, r + 1)}
        for q in range(r):
            j_idx = r - q
            poly_j = []
            for u_idx in range(min(a, q) + 1):
                k = q - u_idx
                # term: (-1)^m * C(a, u_idx) * (-1)^{a-u_idx} * C(m+k-1, k) * x^b * (1-x)^{c-m-k}
                coeff_num = flint.fmpq(((-1) ** (m + a - u_idx)) * math.comb(a, u_idx) * math.comb(m + k - 1, k))
                term = poly_mul(poly_scale(xb, coeff_num), poly_pow(one_mx, c - m - k))
                poly_j = poly_add(poly_j, term)
            B[j_idx] = poly_j

        # Now integrate over t in (0, inf):
        # E_k(x) = int_0^inf e^{-t}/(x+t)^k dt:
        #   E_1(x) = y(x)
        #   E_{k}(x) = (-1)^{k-1}/(k-1)! * y(x)  +  sum_{l=1}^{k-1} (-1)^{k-1-l} * (l-1)! / ((k-1)! * x^l)
        # Wait: check k=2: E_2(x) = 1/x - y(x) -> (-1)^1/1! y(x) + (+1)*0!/(1! x) = -y(x) + 1/x. YES!
        # Check k=3: E_3(x) = (1/2)(1/x^2 - E_2(x)) = 1/(2x^2) - 1/(2x) + (1/2) y(x)
        #   l=1: (-1)^1 * 0! / (2! x) = -1/(2x); l=2: (-1)^0 * 1! / (2! x^2) = 1/(2x^2). YES!
        # For each A_i(x) E_i(x), notice A_i(x) is divisible by x^b and b >= m - 1 >= i - 1!
        # So A_i(x) / x^l is ALWAYS a polynomial!!
        P_y = []      # total polynomial multiplying y(x)
        P_rat = []    # total rational polynomial in x to integrate over [0,1]
        for i in range(1, m + 1):
            Ai = A[i]
            if not Ai:
                continue
            P_y = poly_add(P_y, poly_scale(Ai, flint.fmpq((-1) ** (i - 1), math.factorial(i - 1))))
            for l in range(1, i):
                # Check divisibility by x^l:
                assert all(Ai[d] == 0 for d in range(min(l, len(Ai))))
                shifted = Ai[l:]
                sc = flint.fmpq(((-1) ** (i - 1 - l)) * math.factorial(l - 1), math.factorial(i - 1))
                P_rat = poly_add(P_rat, poly_scale(shifted, sc))

        c1_y, cg_y, cd_y = integrate_P_y(P_y)
        c1_tot = c1_y + poly_int01(P_rat)
        cg_tot = cg_y
        cd_tot = cd_y

        # Now add B_j(x) * E_j(1):
        # E_j(1) = (-1)^{j-1}/(j-1)! * delta + sum_{l=1}^{j-1} (-1)^{j-1-l} (l-1)! / (j-1)!
        for j_idx in range(1, r + 1):
            Bj = B[j_idx]
            if not Bj:
                continue
            int_Bj = poly_int01(Bj)
            cd_tot += int_Bj * flint.fmpq((-1) ** (j_idx - 1), math.factorial(j_idx - 1))
            rat_Ej = sum(
                (flint.fmpq(((-1) ** (j_idx - 1 - l)) * math.factorial(l - 1), math.factorial(j_idx - 1))
                 for l in range(1, j_idx)),
                flint.fmpq(0),
            )
            c1_tot += int_Bj * rat_Ej

        return c1_tot, cg_tot, cd_tot

    # Sanity check against direct 2D numerical quadrature!
    with mp.workdps(35):
        gm = mp.euler
        einv = mp.exp(-1)
        dl = mp.e * mp.e1(1)
        for params in [(1, 1, 3, 2, 2), (2, 2, 5, 3, 3), (3, 3, 6, 4, 3)]:
            a, b, c, m, r = params
            c1, cg, cd = eval_two_denom(a, b, c, m, r)
            alg = (mp.mpf(int(c1.p)) / int(c1.q)) + (mp.mpf(int(cg.p)) / int(cg.q)) * gm + (mp.mpf(int(cd.p)) / int(cd.q)) * dl
            # Numerical via t-integral inside? Just integrate x in [0,1] using exact E_k(x) or 2D quad:
            num = mp.quad(lambda t, x: mp.exp(-t) * (t ** a) * (x ** b) * ((1 - x) ** c) / (((x + t) ** m) * ((1 + t) ** r)), [0, mp.inf], [0, 1])
            print(f"  Sanity check {params}: |alg - num| = {mp.nstr(abs(alg - num), 5)} | cd/cg - e^-1 = {mp.nstr(mp.mpf(int(cd.p))/int(cd.q)/(mp.mpf(int(cg.p))/int(cg.q)) - einv, 8)}", flush=True)

    # NOW SCAN SCALING FAMILIES OF I(a, b, c, m, r)!!
    families = [
        ("Balanced (n, n, 2n+1, n+1, n+1)", lambda n: (n, n, 2 * n + 1, n + 1, n + 1)),
        ("Heavy-r (n, n, 3n+1, n+1, 2n+1)", lambda n: (n, n, 3 * n + 1, n + 1, 2 * n + 1)),
        ("Heavy-a (2n, n, 2n+1, n+1, n+1)", lambda n: (2 * n, n, 2 * n + 1, n + 1, n + 1)),
        ("Min-b (n, n, 3n+1, n+1, 2n+1) vs (2n, n, 3n+1, n+1, 2n+1)", lambda n: (2 * n, n, 3 * n + 1, n + 1, 2 * n + 1)),
        ("Heavy-m (2n, 2n, 3n+1, 2n+1, n+1)", lambda n: (2 * n, 2 * n, 3 * n + 1, 2 * n + 1, n + 1)),
        ("Asym (0, n, 2n+1, n+1, n+1)", lambda n: (0, n, 2 * n + 1, n + 1, n + 1)),
        ("Asym-a (3n, 2n, 4n+1, 2n+1, 2n+1)", lambda n: (3 * n, 2 * n, 4 * n + 1, 2 * n + 1, 2 * n + 1)),
    ]
    print("\n  Scanning Two-Denominator Families for e^{-1}-Locking Defect |C_delta/C_gamma - e^{-1}| & mu:", flush=True)
    for name, fn in families:
        print(f"\n  Family: {name}", flush=True)
        for n in [2, 4, 6, 8]:
            a, b, c, m, r = fn(n)
            c1, cg, cd = eval_two_denom(a, b, c, m, r)
            den = math.lcm(int(c1.q), int(cg.q), int(cd.q))
            A = int((c1 * den).p)
            B = int((cg * den).p)
            C = int((cd * den).p)
            H = max(abs(A), abs(B), abs(C))
            with mp.workdps(max(200, int(2.5 * math.log10(H + 10)) + 100)):
                gm = mp.euler
                einv = mp.exp(-1)
                dl = mp.e * mp.e1(1)
                L = A + B * gm + C * dl
                E = B * einv - C
                lH = math.log(H) if H > 0 else 0.0
                lL = float(mp.log(abs(L))) if L != 0 else -9999.0
                lE = float(mp.log(abs(E))) if E != 0 else -9999.0
                ratio_diff = float(abs(mp.mpf(C) / mp.mpf(B) - einv)) if B != 0 else float("inf")
                mu = 1.0 + lH / (-lL) if lL < 0 else float("inf")
                print(
                    f"    n={n}: logH={lH:6.2f} | log|L|={lL:+7.2f} | log|Be^-1-C|={lE:+7.2f} | "
                    f"|C/B - e^-1|={ratio_diff:.3e} | mu={mu:6.2f}",
                    flush=True,
                )


def test_C_weighted_laguerre_log():
    print("\n=== [C] WEIGHTED LAGUERRE-LOG INTEGRAL int_0^inf e^{-t} t^a (-ln t) / (1+t)^m dt ===", flush=True)
    with mp.workdps(55):
        gm = mp.euler
        einv = mp.exp(-1)
        dl = mp.e * mp.e1(1)
        z2 = mp.pi ** 2 / 6
        ln2 = mp.log(2)
        # Compute W_0 = int_0^inf e^{-t} (-ln t) / (1 + t) dt and W_1 = int_0^inf e^{-t} t (-ln t) / (1+t) dt!
        W0 = mp.quad(lambda t: mp.exp(-t) * (-mp.log(t)) / (1 + t), [0, 1, mp.inf])
        W1 = mp.quad(lambda t: mp.exp(-t) * t * (-mp.log(t)) / (1 + t), [0, 1, mp.inf])
        W02 = mp.quad(lambda t: mp.exp(-t) * (-mp.log(t)) / ((1 + t) ** 2), [0, 1, mp.inf])
        # Note: W0 + W1 = int_0^inf e^{-t} (-ln t) dt = gamma!!
        print(f"  Check W0 + W1 == gamma: diff = {mp.nstr(abs(W0 + W1 - gm), 5)}", flush=True)
        print(f"  W0  = {mp.nstr(W0, 30)}", flush=True)
        print(f"  W02 = {mp.nstr(W02, 30)}", flush=True)
        # Integrate by parts on W02:
        # d/dt(-e^{-t} (-ln t)/(1+t)) = e^{-t} (-ln t)/(1+t)^2 + e^{-t}(-ln t)/(1+t) + e^{-t}/(t(1+t)) -> diverges at 0
        # Instead check PSLQ on W0 and W02!
        rel0 = mp.pslq([W0, mp.mpf(1), gm, dl, z2, gm ** 2, gm * dl, dl ** 2, einv, ln2], tol=1e-40, maxcoeff=10000)
        rel02 = mp.pslq([W02, W0, mp.mpf(1), gm, dl, z2], tol=1e-40, maxcoeff=10000)
        print(f"  PSLQ(W0): {rel0}", flush=True)
        print(f"  PSLQ(W02 vs [W0, 1, gamma, delta, zeta(2)]): {rel02}", flush=True)


if __name__ == "__main__":
    test_A_double_pole_MB()
    test_B_two_denominator_double_integral()
    test_C_weighted_laguerre_log()
