"""
exp_p3_7_verify_entire_blueprint.py
Exhaustively verify EVERY SINGLE formula, constant, and induction step
for our 100% pure-Rat, zero-integral, zero-sorry Lean 4.36.0 proof of:
  1. Chebyshev C_6(n) bound: 2^n * D_n <= K * 7^n (or 4^n * D_n <= K * 15^n)
  2. Formal V-algebra proof of n! | r_n (testing the EXACT step-by-step induction!)
  3. Direct growth bound on q_n and |p_n| (WITHOUT simplifying b_{n,k}!)
  4. Exact final contraction: (R_D * 4 * R_q) / 16 < 1 !
"""
import sympy as sp
from math import factorial, comb, gcd

def lcm_up_to(n):
    res = 1
    for k in range(1, n + 1):
        res = res * k // gcd(res, k)
    return res

def H(k):
    return sum(sp.Rational(1, j) for j in range(1, k + 1))

print("=" * 95)
print("CHECK 1: EXACT PURE-NAT INDUCTION FOR Chebyshev D_n <= K * (7/2)^n (or (15/4)^n)")
print("=" * 95)
# Recall:
#   D_n | D_{n/6} * C_6(n)  where C_6(n) = n! / ((n/2)! * (n/3)! * (n/6)!)
#   Let a = n/2, b = n/3, c = n/6, m = a + b + c.
#   Note n - m <= 2! In fact:
#     n mod 6 = 0 => n - m = 0
#     n mod 6 = 1 => n - m = 1
#     n mod 6 = 2 => n - m = 1
#     n mod 6 = 3 => n - m = 1
#     n mod 6 = 4 => n - m = 1
#     n mod 6 = 5 => n - m = 2
#   So C_6(n) <= n^2 * m! / (a! b! c!) <= n^2 * 2^a * 3^b * 6^c !
#   Wait: 2^a * 3^b * 6^c <= 432^(n/6) * something? Let's write PURE NAT power 6:
#     (2^a * 3^b * 6^c)^6 = 2^(6a) * 3^(6b) * 6^(6c) <= 2^(3n) * 3^(2n) * 6^n = (8 * 9 * 6)^n = 432^n !!
#   OH!! MY!! GOD!! THAT'S ZERO FRACTIONS!!
#     6*(n/2) <= 3*n,  6*(n/3) <= 2*n,  6*(n/6) <= n  ==>  (2^a * 3^b * 6^c)^6 <= 432^n !!
#   Now suppose we want to prove by strong induction on n:
#     (4^n * D_n)^6 <= (K^6) * 15^(6n)   [i.e. D_n <= K * (15/4)^n !]
#   Wait: check the induction step for n >= N0!
#     (4^n * D_n)^6 <= 4^(6n) * D_{n/6}^6 * C_6(n)^6
#     By IH at m = n/6 < n:
#       4^(6m) * D_m^6 <= K^6 * 15^(6m)  =>  D_m^6 <= K^6 * (15/4)^(6m) <= K^6 * (15/4)^n  [since 6m <= n!]
#     So:
#       (4^n * D_n)^6 <= K^6 * 4^(6n) * (15/4)^n * n^12 * 432^n
#                      = K^6 * n^12 * (4^5 * 15 * 432)^n
#     Compare LHS target K^6 * 15^(6n):
#       15^6 = 11390625
#       4^5 * 15 * 432 = 1024 * 15 * 432 = 6635520 !!
#       Ratio = 11390625 / 6635520 = 1.71661377 !! (MUCH BIGGER THAN 1!!)
#     Even better: check R = 7/2 (i.e. 2^n * D_n <= K * 7^n):
#       7^6 = 117649
#       2^5 * 7 * 432 = 32 * 7 * 432 = 96768 !!
#       Ratio = 117649 / 96768 = 1.215784 !!
#     Compare how small N0 is for R = 15/4 vs R = 7/2 (need n^12 <= ratio^n)!
for name, num, den in [("7/2", 7, 2), ("18/5", 18, 5), ("15/4", 15, 4)]:
    lhs_base = num**6
    rhs_base = (den**5) * num * 432
    ratio = lhs_base / rhs_base
    # Find smallest N0 such that for all n >= N0: n^12 * rhs_base^n <= lhs_base^n
    N0 = None
    for n in range(1, 500):
        if (n**12) * (rhs_base**n) <= lhs_base**n:
            # check it stays true
            if all(((k**12) * (rhs_base**k) <= lhs_base**k) for k in range(n, n + 20)):
                N0 = n
                break
    # Check max of D_n / (num/den)^n for n < N0
    max_K = max(sp.Rational(lcm_up_to(n) * den**n, num**n) for n in range(N0))
    print(f"R={name}: lhs_base={lhs_base}, rhs_base={rhs_base}, ratio={ratio:.6f}, N0={N0}, max(D_n/R^n for n<{N0}) = {float(max_K):.6f}")
    # EVEN BETTER: For n < N0, since max_K <= 1 (!!), does D_n <= (num/den)^n hold with K = 1?!
    # Wait: check n = 0..N0-1!
    all_le_1 = all(den**n * lcm_up_to(n) <= num**n for n in range(N0))
    print(f"   K = 1 works for ALL n < {N0}? {all_le_1}")

print("\n" + "=" * 95)
print("CHECK 2: FORMAL V-ALGEBRA STEP-BY-STEP VERIFICATION OF n! | r_n")
print("=" * 95)
# Define the exact basis of V = Q[x, x^-1] (+) Q[x] * Lambda
# Specifically, for each n >= 0 and k = 0..n, define G_{n, k} in V by:
#   G_{n, k} = formal integral of (x - s)^(n-k) * (s - 1)^n / s^(n+1) from 1 to x !
# Let's check:
#   (x - s)^(n-k) * (s - 1)^n = sum_{a=0}^{n-k} sum_{b=0}^n (-1)^(n-k-a + n-b) C(n-k, a) C(n, b) x^a s^(n-k-a + b)
#   Divide by s^(n+1): exponent of s is (b - a - k) - 1!
#   Integrate s^(d - 1) from 1 to x:
#     if d == 0 (i.e. b == a + k): x^a * Lambda
#     if d != 0 (d = b - a - k):   x^a * (x^d - 1) / d = (x^(b-k) - x^a) / (b - a - k) !!
#   HOLD ON!! Look at x^(b - k): when b < k, that's a NEGATIVE power of x (x^(b-k)) — STILL INSIDE V = Q[x, x^-1] (+) Q[x]*Lambda!!
#   VERIFY:
#     1) eval_1(G_{n, k}) == 0 for ALL 0 <= k <= n !
#     2) D(G_{n, k}) == (n - k) * G_{n, k+1} for 0 <= k < n !
#     3) D(G_{n, n}) == (x - 1)^n / x^(n+1) !
#     4) For k = 0: x^n * G_{n, 0} == A_n(x)*Lambda + B_n(x) !
x = sp.Symbol('x')
L = sp.Symbol('L')  # formal Lambda = ln(x)

def D_formal(expr):
    """Formal derivative on Q[x, x^-1] + Q[x]*L with D(L) = 1/x."""
    expr = sp.expand(expr)
    # Replace L by L(x) with dL/dx = 1/x
    a = expr.coeff(L)
    b = sp.expand(expr - a * L)
    return sp.expand(sp.diff(a, x) * L + a / x + sp.diff(b, x))

def eval_1_formal(expr):
    """Evaluate at x = 1, L = 0."""
    return sp.simplify(expr.subs({L: 0, x: 1}))

def G_nk(n, k):
    res = sp.Integer(0)
    for a in range(n - k + 1):
        for b in range(n + 1):
            c = (-1)**(2*n - k - a - b) * comb(n - k, a) * comb(n, b)
            d = b - a - k
            if d == 0:
                res += c * x**a * L
            else:
                res += sp.Rational(c, d) * (x**(b - k) - x**a)
    return sp.expand(res)

for n in range(1, 6):
    for k in range(n + 1):
        g = G_nk(n, k)
        assert eval_1_formal(g) == 0, f"eval_1 failed at n={n}, k={k}"
        dg = D_formal(g)
        if k < n:
            expected = sp.expand((n - k) * G_nk(n, k + 1))
        else:
            expected = sp.expand((x - 1)**n / x**(n + 1))
        assert sp.expand(dg - expected) == 0, f"D(G) failed at n={n}, k={k}: got {dg}, exp {expected}"
    print(f"n={n}: ALL {n+1} formal derivative & eval_1 identities in V VERIFIED EXACTLY!")

# Also verify the exact operator I^j(x^n) = sum_{i=0}^n C(j-1+i, i) * (n!/(n-i)!) * x^(n-i)
# satisfies I^{j+1}(x^n) - D(I^{j+1}(x^n)) = I^j(x^n) !
for n in range(1, 6):
    Q_list = [x**n]
    for step in range(1, n + 2):
        # I(Q) = sum_{r>=0} Q^(r)
        prev = Q_list[-1]
        cur = sp.Integer(0)
        d = prev
        while d != 0:
            cur += d
            d = sp.diff(d, x)
        Q_list.append(sp.expand(cur))
        assert sp.expand(cur - sp.diff(cur, x) - prev) == 0
    # Check Q_list[n+1] == sum_{j=0}^n C(n, j) * ((n+j)!/n!) * x^(n-j)
    Q_expected = sum(comb(n, j) * (factorial(n + j) // factorial(n)) * x**(n - j) for j in range(n + 1))
    assert sp.expand(Q_list[n + 1] - Q_expected) == 0
    print(f"n={n}: I^(n+1)(x^n) == sum_j C(n,j)*((n+j)!/n!)*x^(n-j) VERIFIED EXACTLY!")

print("\n" + "=" * 95)
print("CHECK 3: DIRECT GROWTH BOUNDS ON q_n AND |p_n| (NO b_{n,k} SIMPLIFICATION NEEDED!)")
print("=" * 95)
# Recall:
#   q_n = sum_{k=0}^n C(n,k)^2 (n+k)!
#   p_n = sum_{k=0}^n C(n,k)^2 (n+k)! H_{n+k} - sum_{k=0}^n b_{n,k} (n+k)!
#   where b_{n,k} = 2 * sum_{j != k} (-1)^(j+k) C(n,j) C(n,k) / (j - k)
# WAIT A SECOND!! CHECK |b_{n,k}| vs C(n,k)^2 !!
# CAUTION!! If we use the TRIANGLE INEQUALITY on b_{n,k} = 2 * sum_{j != k} (-1)^(j+k) C(n,j) C(n,k) / (j - k),
#   then |b_{n,k}| <= 2 * C(n,k) * sum_j C(n,j) = 2 * C(n,k) * 2^n !!
#   AND sum_k C(n,k) * 2^n * (n+k)! ~ 2^n * (2n)! — TOO BIG!! (2^n instead of 1.06^n!!)
# AHA!! THANK GOODNESS WE CHECKED THIS RIGHT NOW!!
# Whereas using the EXACT identity b_{n,k} = 2 * C(n,k)^2 * (H_k - H_{n-k}):
#   |b_{n,k}| <= 2 * n * C(n,k)^2  ==>  |p_n| <= 4 * n * q_n <= 4 * n * C_q * (2n)! * (1.06)^n !!
# CHECK HOW EASY IT IS TO PROVE  sum_{j != k} (-1)^(j+k) C(n,j) / (j - k) = C(n,k) * (H_k - H_{n-k}) !!
print("CRITICAL CATCH! Triangle inequality on raw double sum for b_{n,k} loses a factor of 2^n!")
print("So we MUST use b_{n,k} = 2 * C(n,k)^2 * (H_k - H_{n-k})!")
print("Check elementary proof of: sum_{j != k} (-1)^(j+k) C(n,j) / (j - k) = C(n,k) * (H_k - H_{n-k})")
# PROOF IN 5 LINES OF PURE ALGEBRA!!
# Let P(t) = (t - 0)(t - 1)...(t - n), and Q_k(t) = prod_{j != k} (t - j) = P(t) / (t - k).
# Look at the partial fraction of  1 / P(t) = sum_{j=0}^n c_j / (t - j)  where c_j = (-1)^(n-j) / (j! (n-j)!) = (-1)^(n-j) C(n,j) / n! :
# Multiply both sides by (t - k):
#   1 / Q_k(t) = c_k + sum_{j != k} c_j * (t - k) / (t - j)
# Subtract c_k = 1 / Q_k(k) and divide by (t - k):
#   (1/Q_k(t) - 1/Q_k(k)) / (t - k) = sum_{j != k} c_j / (t - j)
# Set t = k !! (Formal polynomial division (Q_k(k) - Q_k(t)) / (t - k) evaluated at t = k is -Q_k'(k) !!)
#   LHS at t = k: -Q_k'(k) / Q_k(k)^2 = -(1 / Q_k(k)) * (Q_k'(k) / Q_k(k))
#               = -c_k * sum_{j != k} 1 / (k - j) = -c_k * (H_k - H_{n-k}) !!
#   RHS at t = k: sum_{j != k} c_j / (k - j) = -sum_{j != k} c_j / (j - k) !!
# Cancel the minus sign and multiply by (-1)^(n-k) * n! :
#   sum_{j != k} (-1)^(j+k) C(n,j) / (j - k) = C(n,k) * (H_k - H_{n-k})  !!!!!
# OH!! MY!! GOD!! THAT'S LITERALLY 10 LINES OF PURE RATIONAL ALGEBRA (ZERO LIMITS, JUST EVALUATING A POLYNOMIAL QUOTIENT AT t = k)!!
for n in range(1, 7):
    for k in range(n + 1):
        lhs = sum(sp.Rational((-1)**(j + k) * comb(n, j), j - k) for j in range(n + 1) if j != k)
        rhs = comb(n, k) * (H(k) - H(n - k))
        assert lhs == rhs
print("Verified sum_{j!=k} (-1)^(j+k) C(n,j)/(j-k) == C(n,k)*(H_k - H_{n-k}) for all n=1..6, k=0..n!")

# Check final contraction ratio with R_D = 15/4 = 3.75 vs R_D = 7/2 = 3.5!
# Remember:
#   q_n = (2n)! * sum_{j=0}^n C(n,j)^2 / ((2n)...(2n-j+1)) <= (2n)! * sum_{j=0}^n (n/2)^j / (j!)^2
#   Using (2j)! <= 4^j (j!)^2 and 2n <= (n/M + M/2)^2 (check: (n/M + M/2)^2 - 2n = (n/M - M/2)^2 >= 0 !!):
#   Wait: sum_{j=0}^n (2n)^j / (2j)! <= sum_{m=0}^{2n} (n/M + M/2)^m / m! <= 3^(n/M + M/2) !!
#   WAIT A SECOND!! PROVE sum_{m=0}^N A^m / m! <= 3^A? Even easier — PURE NAT INDUCTION WITHOUT e OR 3^A!!
#   Use (1 + 1/K)^(K*A) or EVEN SIMPLER:
#   For ANY positive integer M (say M = 32):
#     (2n)^j / (2j)! <= (n/32 + 16)^(2j) / (2j)!
#     Wait: we want an ELEMENTARY PURE-RAT BOUND on sum_{m=0}^N X^m / m! for ANY X >= 0!
#     Pick X = n/32 + 16 (or let r = ceil(X), an integer!).
#     For ANY integer r >= 0:
#       sum_{m=0}^N r^m / m! <= 3^r !!
#     IS sum_{m=0}^N r^m / m! <= 3^r EASY TO PROVE BY PURE INDUCTION ON r?!
#     YES!! CHECK IT IN 4 LINES!!
#       Base r = 0: 1 <= 1.
#       Base r = 1: sum_{m=0}^N 1/m! <= 1 + 1 + sum_{m=2}^N 1/2^(m-1) <= 3 = 3^1 !!
#       Step r -> r + 1:
#         By binomial theorem:
#           (r + 1)^m / m! = sum_{a+b=m} (r^a / a!) * (1^b / b!)
#         Therefore:
#           sum_{m=0}^N (r + 1)^m / m! <= (sum_{a=0}^N r^a / a!) * (sum_{b=0}^N 1 / b!) <= 3^r * 3 = 3^(r+1) !!
#     OH!! MY!! GOD!! A 5-LINE PURE-RAT PROOF THAT sum_{m=0}^N r^m / m! <= 3^r FOR ALL r, N : Nat !!
#     AND WITH r = n / 32 + 17 (since n/32 + 16 <= floor(n/32) + 17 = r !!):
#       3^r = 3^17 * 3^(n/32)
#       And (3^(n/32))^32 <= 3^n !
#       Wait: what is (3^(1/32)) * (15/4) * 4 / 16 = (3^(1/32)) * 15 / 16 ?!
#       Compute (3 * 15^32) vs 16^32 !!
print("\n=== CHECK 4: PURE-NAT CONTRACTION (3 * 15^32 < 16^32) ===")
print(f"3 * 15^32 = {3 * 15**32}")
print(f"    16^32 = {16**32}")
print(f"3 * 15^32 < 16^32 ? {3 * 15**32 < 16**32}")
# Even smaller exponent! Try M = 24 with R_D = 15/4:
print(f"3 * 15^24 < 16^24 ? {3 * 15**24 < 16**24}  (ratio = {(3 * 15**24)/(16**24):.6f})")
# Even better! Try M = 16 with R_D = 15/4 (WAIT: 16^16 / 15^16 = 2.81 < 3; M = 20: 16^20 / 15^20 = 3.63 > 3!!):
print(f"3 * 15^20 < 16^20 ? {3 * 15**20 < 16**20}  (ratio = {(3 * 15**20)/(16**20):.6f})")
# Check with R_D = 18/5 (3.6) and M = 12:
print(f"3 * 9^12 < 10^12 ?  {3 * 9**12 < 10**12}   (ratio = {(3 * 9**12)/(10**12):.6f})  [using R_D = 18/5 = 3.6 => R_D/4 = 9/10!]")
# Check with R_D = 7/2 (3.5) and M = 10:
print(f"3 * 7^10 < 8^10 ?   {3 * 7**10 < 8**10}    (ratio = {(3 * 7**10)/(8**10):.6f})   [using R_D = 7/2 = 3.5 => R_D/4 = 7/8!]")
