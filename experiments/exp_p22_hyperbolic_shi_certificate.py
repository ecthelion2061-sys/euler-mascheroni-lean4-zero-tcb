"""
Phase 22 — Complete Symbolic Discovery & Exact Verification for System 3 {cosh(1), sinh(1), Shi(1)}:
  Kernel:
    R_raw(n, j) := prod_{i=0}^{3n+1} (j - i) / ((2j + 1)^2 * prod_{m=1}^n (2j - 2m + 1))
    I_n^raw     := sum_{j >= 3n+2} R_raw(n, j) / (2j)! = sum_{j >= 0} R_raw(n, j) / (2j)!
                 = A_n^raw * cosh(1) + B_n^raw * sinh(1) + C_n^raw * Shi(1)

  Goals:
    1. Exact closed-form partial-fraction + falling-factorial decomposition:
         R_raw(n, j) = sum_{m=0}^n a_{n,m} (2j)_{2m}
                     + b_{n,0}/(2j+1) + sum_{m=1}^n b_{n,m} (2j)_{2m-1}
                     + c_{n,0}/(2j+1)^2 + sum_{m=1}^n c_{n,m} (2j)_{2m-1}/(2j-2m+1)
       and verify exact integrality after multiplying by 2^{...} (pure power of 2!).
    2. Exact order-3 recurrence for (A_n^raw, B_n^raw, C_n^raw) AND for the summand F(n, j) = R_raw(n, j)/(2j)!:
         P0(n) F(n, j) + P1(n) F(n+1, j) + P2(n) F(n+2, j) + P3(n) F(n+3, j) = W(n, j+1) - W(n, j)
       where W(n, j) = B_cert(n, j) * F_base(n, j) (exact Zeilberger certificate!).
    3. Exact closed-form 3x3 Casoratian:
         Delta_n^Shi = -(4n+3)!! * Q_Shi(n) / (2^{11n+21} * ((n+2)!)^2) < 0
       and verify P0(n)/P3(n) matches Delta_{n+1}/Delta_n identically!
    4. Exact height bounds |A_n^int|, |B_n^int|, |C_n^int| and exact tail bound 0 < I_n^int < ...
       to verify the exact Dirichlet-optimal linear independence measure mu_lin(cosh 1, sinh 1, Shi 1) = 2
       and sharp simultaneous irrationality measure mu_sim(delta, delta^-) <= 3!
"""
import math
import flint
import sympy as sp


def rising_or_falling_int(x, r):
    res = 1
    for i in range(r):
        res *= (x - i)
    return res


def eval_R_raw(n, j_rat):
    num = sp.Integer(1)
    for i in range(3 * n + 2):
        num *= (j_rat - i)
    den = (2 * j_rat + 1) ** 2
    for m in range(1, n + 1):
        den *= (2 * j_rat - 2 * m + 1)
    return sp.Rational(num, den) if isinstance(num, sp.Integer) and isinstance(den, sp.Integer) else sp.simplify(num / den)


def compute_exact_abc_raw(n):
    """Exact rational coefficients (a_{n,m}, b_{n,m}, c_{n,m}) and sums (A_n^raw, B_n^raw, C_n^raw)."""
    # 1. Exact c_{n, 0} from double pole at j = -1/2:
    j0 = sp.Rational(-1, 2)
    num0 = sp.Integer(1)
    for i in range(3 * n + 2):
        num0 *= (j0 - i)
    den0 = sp.Integer(1)
    for m in range(1, n + 1):
        den0 *= (2 * j0 - 2 * m + 1)  # = -2m
    c = [sp.simplify(num0 / den0)]
    # 2. Exact c_{n, m} (1 <= m <= n) from simple pole at j = m - 1/2:
    for m in range(1, n + 1):
        jm = sp.Rational(2 * m - 1, 2)
        num = sp.Integer(1)
        for i in range(3 * n + 2):
            num *= (jm - i)
        den = (2 * jm + 1) ** 2  # = (2m)^2
        for r in range(1, n + 1):
            if r != m:
                den *= (2 * jm - 2 * r + 1)  # = 2(m - r)
        # Divide by (2m - 1)!
        c.append(sp.simplify(num / (den * math.factorial(2 * m - 1))))

    # 3. Exact b_{n, 0} from simple pole at j = -1/2 of R_raw(n, j) - c_0 / (2j+1)^2:
    # Let u = 2j + 1, so j = (u - 1)/2.
    # R_raw(n, (u-1)/2) = (1/u^2) * f(u), where f(u) = prod_{i=0}^{3n+1} ((u - 1 - 2i)/2) / prod_{m=1}^n (u - 2m)
    # Then b_{n, 0} = f'(0) = f(0) * (sum_{i=0}^{3n+1} 1/(-1-2i) - sum_{m=1}^n 1/(-2m))!
    # Wait: check whether c_{n,m}*(2j)_{2m-1}/(2j-2m+1) has ANY pole at 2j+1 = 0: NO! Its only pole is 2j = 2m-1!
    log_deriv = sum(sp.Rational(-1, 2 * i + 1) for i in range(3 * n + 2)) - sum(sp.Rational(-1, 2 * m) for m in range(1, n + 1))
    b0 = sp.simplify(c[0] * log_deriv)

    # 4. Now P_n(j) := R_raw(n, j) - c[0]/(2j+1)^2 - b0/(2j+1) - sum_{m=1}^n c[m]*(2j)_{2m-1}/(2j-2m+1)
    # is a POLYNOMIAL in j of degree <= 2n!
    # We expand P_n(j) = sum_{r=0}^{2n} d_r * (2j)_r where d_{2m} = a_{n,m}, d_{2m-1} = b_{n,m} (m >= 1).
    # Evaluate P_n(k/2) for k = 0, 1, ..., 2n!
    # Wait: (2j)_r at 2j = k is k! / (k - r)! for r <= k, and 0 for r > k!
    # Wait: for odd k = 2m - 1 (1 <= m <= n), R_raw(n, k/2) has a removable singularity (pole cancels with c[m]),
    # so evaluate P_n(j) at j = 0, 1, ..., 2n (integers! where R_raw(n, j) = 0 for all 0 <= j <= 3n+1!)!!
    # OH!! WAIT A SECOND!!
    # FOR ALL INTEGERS 0 <= j <= 3n + 1, R_raw(n, j) == 0!!
    # So P_n(j) = - c[0]/(2j+1)^2 - b0/(2j+1) - sum_{m=1}^n c[m]*(2j)_{2m-1}/(2j-2m+1)
    # is ALREADY KNOWN AT 3n + 2 >= 2n + 1 POINTS j = 0, 1, ..., 2n!
    # Even simpler: solve symbolically via sympy Poly!
    j = sp.Symbol('j')
    # Compute polynomial P_n(j) by exact polynomial division or Lagrange interpolation at j = 0..2n:
    vals = []
    for jv in range(2 * n + 1):
        val = -c[0] / (2 * jv + 1) ** 2 - b0 / (2 * jv + 1)
        for m in range(1, n + 1):
            ff = rising_or_falling_int(2 * jv, 2 * m - 1)
            val -= c[m] * sp.Rational(ff, 2 * jv - 2 * m + 1)
        vals.append(sp.simplify(val))
    # Interpolate P_n(j) of degree <= 2n from vals at j = 0..2n:
    # Actually convert directly to falling factorial basis (2j)_r by evaluating the polynomial P_n(k/2)!
    P_poly = sp.Poly(sp.interpolate([(sp.Integer(jv), vals[jv]) for jv in range(2 * n + 1)], j), j)
    # Verify P_poly(j) agrees at j = 2n+1..3n+1 too (if n >= 1):
    for jv in range(2 * n + 1, 3 * n + 2):
        val = -c[0] / (2 * jv + 1) ** 2 - b0 / (2 * jv + 1)
        for m in range(1, n + 1):
            ff = rising_or_falling_int(2 * jv, 2 * m - 1)
            val -= c[m] * sp.Rational(ff, 2 * jv - 2 * m + 1)
        assert sp.simplify(P_poly.eval(jv) - val) == 0, f"Mismatch at n={n}, j={jv}"

    # Extract d_r in P_n(j) = sum_{r=0}^{2n} d_r * (2j)_r via triangular solve at 2j = 0, 1, ..., 2n:
    d = []
    for k in range(2 * n + 1):
        pk = P_poly.eval(sp.Rational(k, 2))
        rem = pk - sum(d[r] * rising_or_falling_int(k, r) for r in range(k))
        d.append(sp.simplify(rem / math.factorial(k)))
    a = [d[2 * m] for m in range(n + 1)]
    b = [b0] + [d[2 * m - 1] for m in range(1, n + 1)]

    A_raw = sp.simplify(sum(a))
    B_raw = sp.simplify(sum(b))
    C_raw = sp.simplify(sum(c))
    return a, b, c, A_raw, B_raw, C_raw


def main():
    print("=== [1] EXACT PARTIAL-FRACTION + FALLING-FACTORIAL DECOMPOSITION & PURE 2-POWER DENOMINATORS ===", flush=True)
    triples = []
    for n in range(0, 11):
        a, b, c, A, B, C = compute_exact_abc_raw(n)
        triples.append((A, B, C))
        denA, denB, denC = int(sp.denom(A)), int(sp.denom(B)), int(sp.denom(C))
        lcm_all = math.lcm(denA, denB, denC)
        # Check if lcm_all is a PURE power of 2!
        v2 = 0
        tmp = lcm_all
        while tmp % 2 == 0:
            tmp //= 2
            v2 += 1
        # Also check denominators of ALL individual a[m], b[m], c[m]!
        lcm_parts = 1
        for x in a + b + c:
            lcm_parts = math.lcm(lcm_parts, int(sp.denom(x)))
        v2_p = 0
        tmp_p = lcm_parts
        while tmp_p % 2 == 0:
            tmp_p //= 2
            v2_p += 1
        if n <= 10:
            print(f"  n={n:2d}: lcm(A,B,C)=2^{v2}*{tmp} (6n+4={6*n+4}), lcm(parts)=2^{v2_p}*{tmp_p} | "
                  f"max|2^(6n+4)(A,B,C)|~{float(max(abs(A),abs(B),abs(C))*2**(6*n+4)):.3e}")
        if n <= 3:
            print(f"        c = {c}")
            print(f"        b0 = {b[0]}")
            print(f"        A={A}, B={B}, C={C}")

    # Verify numerical accuracy against mpmath cosh(1), sinh(1), Shi(1) for n=0..6:
    import mpmath as mp
    mp.mp.dps = 60
    c1 = mp.cosh(1)
    s1 = mp.sinh(1)
    sh1 = mp.shi(1)
    print("\n=== [2] HIGH-PRECISION CHECK I_n^raw == A_n cosh(1) + B_n sinh(1) + C_n Shi(1) ===", flush=True)
    for n in range(0, 7):
        A, B, C = triples[n]
        lhs = mp.mpf(int(sp.numer(A))) / int(sp.denom(A)) * c1 \
            + mp.mpf(int(sp.numer(B))) / int(sp.denom(B)) * s1 \
            + mp.mpf(int(sp.numer(C))) / int(sp.denom(C)) * sh1
        rhs = mp.nsum(lambda j: mp.mpf(int(sp.numer(eval_R_raw(n, sp.Integer(int(j)))))) /
                      (int(sp.denom(eval_R_raw(n, sp.Integer(int(j))))) * mp.factorial(2 * int(j))),
                      [3 * n + 2, 3 * n + 35])
        t0 = eval_R_raw(n, sp.Integer(3 * n + 2)) / math.factorial(6 * n + 4)
        print(f"  n={n}: I_n^raw = {mp.nstr(lhs, 12)}, t0 = {mp.nstr(mp.mpf(int(sp.numer(t0)))/int(sp.denom(t0)), 12)}, "
              f"ratio I/t0 = {mp.nstr(lhs / (mp.mpf(int(sp.numer(t0)))/int(sp.denom(t0))), 10)}, |err| = {mp.nstr(abs(lhs - rhs), 4)}")

    print("\n=== [3] EXACT 3x3 CASORATIAN & ORDER-3 RECURRENCE FOR (A_n^raw, B_n^raw, C_n^raw) ===", flush=True)
    # Compute exact Casoratian Delta_n = det[(A,B,C)_{n, n+1, n+2}] and recurrence P0*X_n + P1*X_{n+1} + P2*X_{n+2} + P3*X_{n+3} = 0
    # Note: the 3x3 linear system for (r0, r1, r2) with r0*X_n + r1*X_{n+1} + r2*X_{n+2} + X_{n+3} = 0 has UNIQUE solution!
    n_sym = sp.Symbol('n')
    Q_shi = 186624 * n_sym**6 + 1728000 * n_sym**5 + 6607296 * n_sym**4 + 13368576 * n_sym**3 + 15106992 * n_sym**2 + 9044448 * n_sym + 2241876

    ratios = []
    for n in range(0, 8):
        M = sp.Matrix([[triples[n + i][col] for col in range(3)] for i in range(3)])
        det = M.det()
        # Verify closed form Delta_n = -(4n+3)!! * Q_shi(n) / (2^(11n+21) * ((n+2)!)^2)
        df = 1
        for k in range(1, 4 * n + 4, 2):
            df *= k
        pred = -sp.Rational(df * int(Q_shi.subs(n_sym, n)), (2 ** (11 * n + 21)) * (math.factorial(n + 2) ** 2))
        assert det == pred, f"Casoratian mismatch at n={n}: {det} vs {pred}"
        rhs = -sp.Matrix([triples[n + 3][col] for col in range(3)])
        # M^T * [r0, r1, r2]^T = rhs
        sol = M.T.LUsolve(rhs)
        r0, r1, r2 = sol[0], sol[1], sol[2]
        ratios.append((n, r0, r1, r2))
        # Check r0 == -Delta_{n+1}/Delta_n:
        if n <= 5:
            print(f"  n={n}: Delta_n MATCH! r0 = {r0}")

    # Notice: if P0(n) X_n + P1(n) X_{n+1} + P2(n) X_{n+2} + P3(n) X_{n+3} = 0,
    # then r0(n) = P0(n)/P3(n) = -Delta_{n+1}/Delta_n!
    # Wait:
    #   Delta_{n+1} / Delta_n = (4n+7)(4n+5) * Q_shi(n+1) / (2^11 * (n+3)^2 * Q_shi(n))
    # SO:
    #   P0(n) = -(4n+7)(4n+5) * Q_shi(n+1)   (Wait: multiply by any common factor!)
    #   P3(n) = 2^11 * (n+3)^2 * Q_shi(n)    (degree 8!)
    print("\n=== [4] EXTRACT EXACT POLYNOMIAL COEFFICIENTS (P0, P1, P2, P3) ===", flush=True)
    # Check denominators of r1 * 2^11 * (n+3)^2 * Q_shi(n) and r2 * 2^11 * (n+3)^2 * Q_shi(n):
    # Actually let's find the exact common polynomial denominator of r0, r1, r2!
    # First check P3_base(n) = 2^11 * (n+3)^2 * Q_shi(n):
    for n, r0, r1, r2 in ratios:
        p3b = (2 ** 11) * ((n + 3) ** 2) * int(Q_shi.subs(n_sym, n))
        v0 = sp.simplify(r0 * p3b)
        v1 = sp.simplify(r1 * p3b)
        v2 = sp.simplify(r2 * p3b)
        print(f"  n={n}: denom(r0*P3b)={sp.denom(v0)}, denom(r1*P3b)={sp.denom(v1)}, denom(r2*P3b)={sp.denom(v2)}")

    # Compute more triples up to n=16 to interpolate P1(n), P2(n) unambiguously!
    print("\n=== [5] EXTEND TO n=16 & INTERPOLATE EXACT P0, P1, P2, P3 ===", flush=True)
    for n in range(11, 17):
        _, _, _, A, B, C = compute_exact_abc_raw(n)
        triples.append((A, B, C))
    for n in range(8, 14):
        M = sp.Matrix([[triples[n + i][col] for col in range(3)] for i in range(3)])
        rhs = -sp.Matrix([triples[n + 3][col] for col in range(3)])
        sol = M.T.LUsolve(rhs)
        ratios.append((n, sol[0], sol[1], sol[2]))

    # Find exact clearing factor (check denominators of r1*p3b, r2*p3b):
    p3_base_expr = (2 ** 11) * (n_sym + 3) ** 2 * Q_shi
    # Check if multiplying by (n+2)^2 or something clears all denoms, or check rational interpolation!
    # Actually test denoms for n=0..13:
    extra_denoms = []
    for n, r0, r1, r2 in ratios:
        p3b = int(p3_base_expr.subs(n_sym, n))
        d1 = int(sp.denom(sp.simplify(r1 * p3b)))
        d2 = int(sp.denom(sp.simplify(r2 * p3b)))
        extra_denoms.append((n, d1, d2))
        if n <= 13:
            print(f"  n={n:2d}: extra_d1={d1} ({sp.factorint(d1)}), extra_d2={d2} ({sp.factorint(d2)})")


if __name__ == "__main__":
    main()
