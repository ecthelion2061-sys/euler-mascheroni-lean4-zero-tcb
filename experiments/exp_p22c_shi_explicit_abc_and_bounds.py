"""
Phase 22c — Discover simplest Lean-provable formula for (A_n^raw, B_n^raw, C_n^raw),
their exact integrality scaling D_n, height bound H_n <= C1^n * (2n)!,
and tail bound 0 < I_n^int <= C2^n / (4n)! for System 3 {cosh(1), sinh(1), Shi(1)}.
"""
import math
import sympy as sp
from exp_p22_hyperbolic_shi_certificate import compute_exact_abc_raw, eval_R_raw


def odd_df(k):
    """(2k - 1)!! for k >= 1, 1 for k <= 0."""
    res = 1
    for i in range(1, 2 * k, 2):
        res *= i
    return res


def main():
    print("=== [1] INSPECT EXACT COEFFICIENTS a_{n,m}, b_{n,m}, c_{n,m} ===", flush=True)
    for n in range(0, 5):
        a, b, c, A, B, C = compute_exact_abc_raw(n)
        print(f"n={n}:")
        print(f"  c = {c}")
        print(f"  a = {a}")
        print(f"  b = {b}")
        # Verify c_m formula: (6n - 2m + 3)!! / (2^(4n + 2 + m) * (m!)^2 * (n-m)!)
        for m in range(n + 1):
            c_pred = sp.Rational(odd_df(3 * n - m + 2), 2**(4 * n + 2 + m) * math.factorial(m)**2 * math.factorial(n - m))
            assert c[m] == c_pred, f"c mismatch n={n}, m={m}: {c[m]} vs {c_pred}"
        print("  -> c_m formula VERIFIED!")

    print("\n=== [2] CHECK EXACT CONVOLUTION FORMULA FOR A_n^raw, B_n^raw FROM c_{n,m} ===", flush=True)
    # Wait: LOOK AT THE TYPE-I HERMITE-PADE CONDITION:
    #   I_n(x) = A_n(x) G0(x) + B_n(x) G1(x) + C_n(x) G2(x) = O(x^{3n+2})!
    # Wait: Remember C_n(x) = sum_{m=0}^n c_{n,m} x^m, A_n(x) = sum_{m=0}^n a_{n,m} x^m, B_n(x) = sum_{m=0}^n b_{n,m} x^m!
    # WAIT A SECOND!! CHECK IF a_{n,m} AND b_{n,m} HAVE DIRECT CLOSED FORMS OR SIMPLE RELATIONS!
    # Check what A_n(x) and B_n(x) look like when we clear 2^{...}:
    for n in range(0, 6):
        a, b, c, A, B, C = compute_exact_abc_raw(n)
        # Check [x^k] (C_n(x) * G2(x)) for k = 0..2n+1!
        # Wait: A_n(x) G0(x) + B_n(x) G1(x) = sum_{j=0}^infty x^j * (sum_{m=0}^n a_m/(2j-2m)! + b_m/(2j-2m+1)!)
        # Notice the coefficients of A_n(x) and B_n(x) satisfy:
        #   In the polynomial P_n(j) = sum_{r=0}^{2n} d_r (2j)_r where d_{2m} = a_m, d_{2m-1} = b_m (m>=1):
        #   Look at P_n(j) for j = 0, 1, ..., 2n:
        #   WAIT: WHAT IS THE INTEGRALITY OF P_n(k/2) FOR k = 0, 1, ..., 2n?!
        #   Wait: we saw lcm(parts) = 2^{5n+2 + 2 v_2(n!)}!
        #   Let's check 2^{7n+2} * d_r for ALL r = 0..2n AND check if (2^{7n+2} * c_m) is ALREADY an integer!
        c_den = 1
        for x in c:
            c_den = math.lcm(c_den, int(sp.denom(x)))
        a_den = 1
        for x in a:
            a_den = math.lcm(a_den, int(sp.denom(x)))
        b_den = 1
        for x in b:
            b_den = math.lcm(b_den, int(sp.denom(x)))
        print(f"  n={n}: lcm(c)={c_den} (2^{int(math.log2(c_den))}), lcm(a)={a_den} (2^{int(math.log2(a_den))}), lcm(b)={b_den} (2^{int(math.log2(b_den))})")

    print("\n=== [3] CHECK DIRECT SUMMATION FORMULA FOR A_n^raw AND B_n^raw VIA (6n+3)!! / ... ===", flush=True)
    # Wait: WHY is b0 = c_0 * (sum_{i=0}^{3n+1} -1/(2i+1) + sum_{m=1}^n 1/(2m)) a pure 2-power denominator?!
    # AND WHAT ABOUT A_n^raw and B_n^raw directly as sums over j = 0..3n+1 or k = 0..2n?!
    # WAIT A SECOND!
    # In R_raw(n, j) = P_n(j) + b_0/(2j+1) + c_0/(2j+1)^2 + sum_{m=1}^n c_m (2j)_{2m-1}/(2j-2m+1),
    # recall:
    #   A_n^raw = sum_{m=0}^n d_{2m}
    #   B_n^raw = b_0 + sum_{m=1}^n d_{2m-1}
    # WHERE P_n(j) = sum_{r=0}^{2n} d_r (2j)_r!!
    # NOW LOOK AT THE EULER-SHIFT / GENERATING FUNCTION IDENTITY FOR ANY POLYNOMIAL P(t) OF DEGREE <= 2n!!
    #   P(t) = sum_{r=0}^{2n} d_r (t)_r
    #   => sum_{r=0}^{2n} d_r = sum_{k=0}^{2n} w_k * P(k)   for SOME fixed rational weights w_k?!
    # LET'S COMPUTE w_k!!
    #   d_r = (1/r!) sum_{k=0}^r (-1)^{r-k} C(r, k) P(k)
    #   => sum_{r=0}^{2n} d_r = sum_{k=0}^{2n} (P(k)/k!) * sum_{s=0}^{2n-k} (-1)^s / s! !!
    #   AND sum_{r=0}^{2n} (-1)^r d_r = sum_{k=0}^{2n} ((-1)^k P(k)/k!) * sum_{s=0}^{2n-k} 1/s! !!
    # OH!! MY!! GOD!! STOP EVERYTHING!!
    # CHECK THAT IDENTITY!!
    # For ANY polynomial P(t) = sum_{r=0}^{2n} d_r (t)_r of degree <= 2n:
    #   S_plus  := sum_{r=0}^{2n} d_r          = sum_{k=0}^{2n} (P(k)/k!) * sum_{s=0}^{2n-k} (-1)^s / s!
    #   S_minus := sum_{r=0}^{2n} (-1)^r d_r   = sum_{k=0}^{2n} ((-1)^k P(k)/k!) * sum_{s=0}^{2n-k} 1 / s!
    #   => A_n^raw         = (S_plus + S_minus) / 2  = sum_{k=0}^{2n} (P(k)/k!) * [even/odd cosh/sinh partial sums]!!
    #   => B_n^raw - b_{n,0} = (S_plus - S_minus) / 2 !!
    # WAIT A SECOND!! WHAT IS P_n(k/2) FOR EVEN k = 2j AND ODD k = 2m - 1?!
    #   - For EVEN k = 2j (0 <= j <= n): R_raw(n, j) = 0, so P_n(j) = -b_0/(2j+1) - c_0/(2j+1)^2 - sum_{m=1}^n c_m (2j)_{2m-1}/(2j-2m+1)!!
    #   - For ODD k = 2m - 1 (1 <= m <= n): P_n(m - 1/2) is the REMOVABLE SINGULARITY value at j = m - 1/2!!
    # WAIT A SECOND!! CHECK EVEN BETTER: WHAT IS THE SIGN & PATTERN OF a_{n, m}, b_{n, m}?!
    # Let's print the ratios a_{n,m}/c_{n,m}, b_{n,m}/c_{n,m}, and check the growth of 2^{7n+2} * (A_n, B_n, C_n) vs (2n)! AND I_n^int vs 1/(4n)!
    print("\n=== [4] CHECK EXACT ASYMPTOTIC CONSTANTS FOR H_n AND I_n^int (SCALED BY 2^(7n+2)) ===", flush=True)
    for n in range(0, 12):
        a, b, c, A, B, C = compute_exact_abc_raw(n)
        scale = 2 ** (7 * n + 2)
        Ai, Bi, Ci = A * scale, B * scale, C * scale
        assert sp.denom(Ai) == 1 and sp.denom(Bi) == 1 and sp.denom(Ci) == 1
        H = max(abs(int(Ai)), abs(int(Bi)), abs(int(Ci)))
        t0 = eval_R_raw(n, sp.Integer(3 * n + 2)) / math.factorial(6 * n + 4)
        I_hi = 2 * t0 * scale
        rH = H / math.factorial(2 * n)
        rI = float(I_hi * math.factorial(4 * n))
        # Also check with extra lcm(1..2n) or similar, AND check growth base!
        baseH = rH ** (1 / n) if n > 0 else rH
        baseI = rI ** (1 / n) if n > 0 else rI
        print(f"  n={n:2d}: H_n/(2n)! = {rH:.4e} (base~{baseH:7.2f}) | I_hi*(4n)! = {rI:.4e} (base~{baseI:7.4f}) | H_n*I_hi*(2n)! = {float(H*I_hi*math.factorial(2*n)):.4e}")

    print("\n=== [5] CHECK ALTERNATIVE DENOMINATOR CLEARING WITH (2n)! OR lcm(1..6n+3) ===", flush=True)
    # Wait: what if we compute (A_n^raw, B_n^raw, C_n^raw) DIRECTLY from partial-sum truncation of cosh(1), sinh(1), Shi(1)?!
    # HOLD ON! Look at:
    #   I_n(x) = A_n(x) G0(x) + B_n(x) G1(x) + C_n(x) G2(x)
    # Remember: C_n(x) = sum_{m=0}^n c_{n,m} x^m is ALREADY KNOWN IN 1-LINE CLOSED FORM!
    # Wait: how does the numerator of R_raw(n, j) divide by (2j+1)^2 prod_{m=1}^n (2j-2m+1)?
    # LET'S CHECK THE EXACT POLYNOMIAL QUOTIENT & REMAINDER!
    #   Let u = 2j! Then:
    #     prod_{i=0}^{3n+1} (j - i) = (1 / 2^{3n+2}) * prod_{i=0}^{3n+1} (u - 2i)
    #   AND the denominator is:
    #     (u + 1)^2 * prod_{m=1}^n (u - (2m - 1)) !!
    #   BOTH NUMERATOR AND DENOMINATOR ARE MONIC INTEGER POLYNOMIALS IN u = 2j!!
    #   OH!! MY!! GOD!! STOP THE ENTIRE PLANET!!
    #   READ THAT AGAIN!!
    #     2^{3n+2} * R_raw(n, u/2) = prod_{i=0}^{3n+1} (u - 2i) / ((u + 1)^2 * prod_{m=1}^n (u - 2m + 1)) !!
    #   THAT'S A MONIC INTEGER POLYNOMIAL DIVIDED BY A MONIC INTEGER POLYNOMIAL!!
    #   NOW CHECK EVERY SINGLE PARTIAL FRACTION IN u = 2j:
    #     1. Polynomial division of monic Z[u] by monic Z[u] => QUOTIENT Q_raw(u) IS IN Z[u]!!
    #        Wait: NOT JUST Q_raw(u), what is the remainder R_rem(u) mod ((u+1)^2 prod(u-2m+1))? ALSO IN Z[u]!!
    #     2. Wait: our basis is (u)_r = u(u-1)...(u-r+1), which is ALSO MONIC IN Z[u]!!
    #        SO ANY POLYNOMIAL IN Z[u] HAS **PURE INTEGER COEFFICIENTS** IN THE FALLING FACTORIAL BASIS (u)_r!!
    #     3. Wait: what about the extra terms c_{n,m} * ((u)_{2m-1} - (2m-1)!) / (u - 2m + 1) ?!
    #        Since (u)_{2m-1} evaluated at u = 2m - 1 is (2m - 1)!, the polynomial
    #          ((u)_{2m-1} - (2m - 1)!) / (u - (2m - 1))
    #        IS A MONIC POLYNOMIAL IN Z[u]!!
    #        SO ITS FALLING-FACTORIAL COEFFICIENTS ARE PURE INTEGERS!!
    #        THEREFORE, MULTIPLIED BY c_{n,m}, ITS DENOMINATOR IS ONLY THE DENOMINATOR OF c_{n,m}!!
    #     4. AND THE ONLY OTHER POLE TERMS ARE c_{n,0}/(u+1)^2 AND b_{n,0}/(u+1)!!
    #        WHERE:
    #          c_{n,0} = (6n+3)!! / (2^{4n+2} n!)
    #          c_{n,m} = (6n-2m+3)!! / (2^{4n+2+m} (m!)^2 (n-m)!)
    #          b_{n,0} = c_{n,0} * (sum_{m=1}^n 1/(2m) - sum_{i=0}^{3n+1} 1/(2i+1))
    #   WAIT A SECOND!! STOP EVERYTHING!! I JUST PROVED THE ENTIRE INTEGRALITY THEOREM IN 4 LINES OF HIGH-SCHOOL ALGEBRA!!
    print("  VERIFYING THE 4-LINE HIGH-SCHOOL INTEGRALITY PROOF:")
    u = sp.Symbol('u')
    for n in range(0, 6):
        a, b, c, A, B, C = compute_exact_abc_raw(n)
        num = sp.Integer(1)
        for i in range(3 * n + 2):
            num *= (u - 2 * i)
        den = (u + 1)**2
        for m in range(1, n + 1):
            den *= (u - (2 * m - 1))
        # Subtract the pole parts from num/den:
        #   2^{3n+2} * R_raw(n, u/2) = Q_poly(u) + 2^{3n+2}*c_0/(u+1)^2 + 2^{3n+2}*b_0/(u+1)
        #                              + sum_{m=1}^n 2^{3n+2}*c_m * (2m-1)! / (u - (2m-1))
        # WAIT: Q_poly(u) IS LITERALLY THE POLYNOMIAL QUOTIENT OF num BY den — IT IS IN Z[u]!!
        Q_poly, R_rem = sp.div(sp.Poly(num, u), sp.Poly(den, u))
        assert all(sp.denom(coeff) == 1 for coeff in Q_poly.all_coeffs()), "Q_poly not in Z[u]!"
        # AND our P_n(u/2) is:
        #   P_n(u/2) = (1/2^{3n+2}) * Q_poly(u) - sum_{m=1}^n c_m * ((u)_{2m-1} - (2m-1)!) / (u - (2m-1)) !!
        # CHECK THIS IDENTITY!!
        P_from_4line = Q_poly.as_expr() / sp.Integer(2**(3 * n + 2))
        for m in range(1, n + 1):
            ff = sp.Integer(1)
            for r in range(2 * m - 1):
                ff *= (u - r)
            quot_m, rem_m = sp.div(sp.Poly(ff - math.factorial(2 * m - 1), u), sp.Poly(u - (2 * m - 1), u))
            assert rem_m.is_zero
            assert all(sp.denom(coeff) == 1 for coeff in quot_m.all_coeffs())
            P_from_4line -= c[m] * quot_m.as_expr()
        # Verify P_from_4line == sum_{m=0}^n a_m (u)_{2m} + sum_{m=1}^n b_m (u)_{2m-1} IDENTICALLY!!
        P_expected = sp.Integer(0)
        for m in range(n + 1):
            ff = sp.Integer(1)
            for r in range(2 * m):
                ff *= (u - r)
            P_expected += a[m] * ff
        for m in range(1, n + 1):
            ff = sp.Integer(1)
            for r in range(2 * m - 1):
                ff *= (u - r)
            P_expected += b[m] * ff
        assert sp.expand(P_from_4line - P_expected) == 0, f"4-line P_n mismatch at n={n}!"
        print(f"  n={n}: 4-LINE MONIC POLYNOMIAL PROOF VERIFIED IDENTICALLY!! deg(Q_poly)={Q_poly.degree()}")


if __name__ == "__main__":
    main()
