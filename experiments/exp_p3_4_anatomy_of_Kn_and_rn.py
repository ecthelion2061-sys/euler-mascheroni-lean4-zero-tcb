"""
exp_p3_4_anatomy_of_Kn_and_rn.py
Deep algebraic anatomy of:
  K_n(x) = x^n * (x-1)^(2n+1) * int_0^1 u^n (1-u)^n / (x(1-u) + u)^(n+1) du
         = A_n(x) * ln(x) + B_n(x)
Specifically:
1. Verify closed-form formula for A_n(x) and find closed-form formula for B_n(x)!
2. Check integrality / divisibility by n! of q_n, p_n, r_n (and D_n * p_n, D_n * r_n, etc.) for n = 0..10!
3. Check the EXACT closed-form formula for r_n (by comparing with Laguerre / Stieltjes / binomial sums)!
4. Check WHY n! | r_n AND WHY (n!)^2 | Delta_n^(qp), Delta_n^(qr), Delta_n^(pr)!
5. Verify a 100% polynomial (sqrt-free!) SOS proof of 16*x*(1-x)^2*u*(1-u) <= x*(1-u)+u on [0,1]^2,
   AND a sqrt-free proof of x*(x-1)^2*u*(1-u) <= (x-1)^2*(x*(1-u)+u) on [1,inf)x[0,1]!
"""
import sympy as sp
from math import factorial, comb, gcd
from functools import reduce

x, u, t = sp.symbols('x u t')

def lcm_up_to(n):
    res = 1
    for k in range(1, n + 1):
        res = res * k // gcd(res, k)
    return res

def harmonic_exact(k):
    return sum(sp.Rational(1, j) for j in range(1, k + 1))

def eval_AB(n):
    """Fast exact A_n(x), B_n(x) from K_n(x) = A_n(x) ln(x) + B_n(x)."""
    # Use substitution s = x(1-u) + u = x - (x-1)u, u = (x - s)/(x - 1), 1 - u = (s - 1)/(x - 1), du = -ds/(x-1)
    # Wait!! OH!! LOOK AT THAT SUBSTITUTION!!
    # s = x(1-u) + u runs from x (at u=0) to 1 (at u=1)!!
    # u = (x - s)/(x - 1),  1 - u = (s - 1)/(x - 1),  du = -ds/(x - 1)!!
    # SO:
    # K_n(x) = x^n * (x-1)^(2n+1) * int_1^x [ ((x-s)/(x-1))^n * ((s-1)/(x-1))^n / s^(n+1) ] * ds / (x-1)
    #        = x^n * int_1^x (x - s)^n * (s - 1)^n / s^(n+1) ds  !!!!!
    # WAIT A SECOND!! STOP EVERYTHING!!
    # ALL FACTORS OF (x-1)^(2n+1) CANCELLED OUT IDENTICALLY!!!!
    s = sp.Symbol('s')
    poly_s = sp.expand((x - s)**n * (s - 1)**n)
    # Divide by s^(n+1) and integrate term by term from 1 to x!!
    # int_1^x s^(m - n - 1) ds:
    #   if m == n: ln(x)
    #   if m != n: (x^(m-n) - 1) / (m - n)
    A_expr = sp.Integer(0)
    B_expr = sp.Integer(0)
    for m in range(2*n + 1):
        cm = sp.expand(poly_s.coeff(s, m))
        if m == n:
            A_expr += sp.expand(x**n * cm)
        else:
            B_expr += sp.expand(x**n * cm * (x**(m - n) - 1) / (m - n))
    return sp.expand(A_expr), sp.expand(B_expr)

print("=" * 95)
print("MIRACLE CHECK: K_n(x) = x^n * int_1^x (x - s)^n * (s - 1)^n / s^(n+1) ds")
print("=" * 95)
for n in range(7):
    A, B = eval_AB(n)
    # Check A_n(x) == sum_{k=0}^n C(n,k)^2 x^(n+k)
    A_expected = sum(comb(n, k)**2 * x**(n + k) for k in range(n + 1))
    # Compute explicit B_n(x) coefficients!
    B_poly = sp.Poly(B, x) if B != 0 else sp.Poly(0, x)
    # Also compute q_n, p_n, r_n!
    A_poly = sp.Poly(A, x)
    q = sum(A_poly.nth(k) * factorial(k) for k in range(A_poly.degree() + 1))
    p = (sum(A_poly.nth(k) * factorial(k) * harmonic_exact(k) for k in range(A_poly.degree() + 1))
         + (sum(B_poly.nth(k) * factorial(k) for k in range(B_poly.degree() + 1)) if B != 0 else 0))
    # r_n via int_0^inf t^m e^(-t) ln(t+1) dt
    deg = max(A_poly.degree(), 0)
    M_d, M_c = [sp.Integer(1)], [sp.Integer(0)]
    for m in range(1, deg + 1):
        M_d.append(-M_d[-1]); M_c.append(sp.Integer(factorial(m - 1)) - M_c[-1])
    I_d, I_c = [sp.Integer(1)], [sp.Integer(0)]
    for m in range(1, deg + 1):
        I_d.append(m*I_d[-1] + M_d[m]); I_c.append(m*I_c[-1] + M_c[m])
    K_c = [sum(comb(k, m) * I_c[m] for m in range(k + 1)) for k in range(deg + 1)]
    r_A = -sum(A_poly.nth(k) * K_c[k] for k in range(A_poly.degree() + 1))
    r_B = sum(B_poly.nth(k) * sum(comb(k, m) * factorial(m) for m in range(k + 1))
              for k in range(B_poly.degree() + 1)) if B != 0 else sp.Integer(0)
    r = r_A - r_B

    fn = factorial(n)
    Dn = lcm_up_to(n)
    print(f"n={n}: A==expected? {sp.expand(A - A_expected)==0} | q%n!={q%fn}, (Dn*p)%n!={(Dn*p)%fn}, r%n!={r%fn}")
    if n <= 4:
        print(f"      B_{n}(x) = {B}")

print("\n" + "=" * 95)
print("CHECKING EXPLICIT FORMULA FOR r_n AND WHY n! | r_n !!")
print("=" * 95)
# Wait: Look at e * I_n^[1, inf) = e * int_1^inf x^n * (int_1^x (x-s)^n (s-1)^n / s^(n+1) ds) e^(-x) dx !!
# SWAP THE ORDER OF INTEGRATION (FUBINI ON 1 <= s <= x < inf)!!
#   e * I_n^[1, inf) = e * int_1^inf (s-1)^n / s^(n+1) * (int_s^inf x^n (x-s)^n e^(-x) dx) ds !!
# SUBSTITUTE x = s + v (v >= 0):
#   int_s^inf x^n (x-s)^n e^(-x) dx = e^(-s) * int_0^inf (s + v)^n v^n e^(-v) dv
#   = e^(-s) * sum_{j=0}^n C(n, j) s^(n-j) (n+j)!  !!!!!
# OH!! MY!! GOD!! EVERY SINGLE TERM HAS (n+j)! WHICH IS DIVISIBLE BY n! !!!!!
# NOW PLUG BACK INTO THE s-INTEGRAL (with s = t + 1, t >= 0):
#   e * I_n^[1, inf) = sum_{j=0}^n C(n,j) (n+j)! * int_0^inf t^n / (t+1)^(j+1) * e^(-t) dt  !!!!!
# WAIT A SECOND!! CHECK THAT FORMULA RIGHT NOW!!
for n in range(7):
    # Compute int_0^inf t^n / (t+1)^(j+1) e^(-t) dt = c_d * delta + c_0
    # Let J(a, b) = int_0^inf t^a / (t+1)^b e^(-t) dt:
    #   For b = 0: J(a, 0) = a! (0*delta + a!)
    #   For a = 0, b = 1: J(0, 1) = delta (1*delta + 0)
    #   For a = 0, b >= 2: IBP with u = e^(-t), dv = (t+1)^(-b) dt:
    #     J(0, b) = 1/(b-1) - 1/(b-1) * J(0, b-1) !!
    #   For a >= 1, b >= 1: t^a = t^(a-1)*(t+1) - t^(a-1) => J(a, b) = J(a-1, b-1) - J(a-1, b) !!
    memo = {}
    def J(a, b):
        if (a, b) in memo:
            return memo[(a, b)]
        if b == 0:
            res = (sp.Integer(0), sp.Integer(factorial(a)))
        elif a == 0:
            if b == 1:
                res = (sp.Integer(1), sp.Integer(0))
            else:
                d_prev, c_prev = J(0, b - 1)
                res = (-d_prev / (b - 1), (sp.Integer(1) - c_prev) / (b - 1))
        else:
            d1, c1 = J(a - 1, b - 1)
            d2, c2 = J(a - 1, b)
            res = (d1 - d2, c1 - c2)
        memo[(a, b)] = res
        return res

    tot_d = sp.Integer(0)
    tot_c = sp.Integer(0)
    for j in range(n + 1):
        dj, cj = J(n, j + 1)
        w = comb(n, j) * factorial(n + j)
        tot_d += w * dj
        tot_c += w * cj
        # Check if w * cj is divisible by n! or has denominator!
    print(f"n={n}: Fubini gives delta*{tot_d} + ({tot_c})  [so q={tot_d}, r={-tot_c}]")
    # Print each term's w * dj and w * cj divided by n!
    terms_r = [comb(n, j) * factorial(n + j) * J(n, j + 1)[1] / factorial(n) for j in range(n + 1)]
    print(f"      individual terms of (-r_n / n!): {terms_r}")

print("\n" + "=" * 95)
print("CHECKING SQRT-FREE POLYNOMIAL INEQUALITIES FOR ELEMENTARY BOUNDS")
print("=" * 95)
# Inequality 1 (on [0, 1]^2): 16 * x * (1-x)^2 * u * (1-u) <= x*(1-u) + u
# Wait: in s-coordinates! K_n(x) = -x^n * int_x^1 (s - x)^n * (1 - s)^n / s^(n+1) ds  for x in (0, 1)!
# LOOK AT THE INTEGRAND IN s-COORDINATES (0 < x <= s <= 1)!!
#   (x * (s - x) * (1 - s)) / s  !!!
# OH!! MY!! GOD!! NO u AT ALL!! JUST 0 < x <= s <= 1!!
# CHECK THE MAXIMUM OF  x * (s - x) * (1 - s) / s  FOR 0 < x <= s <= 1!!
# BY AM-GM ON TWO NUMBERS:
#   1) x * (s - x) <= (s / 2)^2 = s^2 / 4   [because (s - 2x)^2 >= 0 !!]
#   2) Therefore:  x * (s - x) * (1 - s) / s <= (s / 4) * (1 - s) <= (1 / 4) * (1 / 4) = 1 / 16  [because (1 - 2s)^2 >= 0 !!]
# WAIT A SECOND!! STOP EVERYTHING!!
# CHECK THAT TWO-LINE PURE POLYNOMIAL PROOF!!
#   16 * x * (s - x) * (1 - s) <= s
#   Proof:
#     s - 16 * x * (s - x) * (1 - s) = s*(1 - 2*s)^2 + 4*(1 - s)*(s - 2*x)^2 >= 0  !!!!!
s = sp.Symbol('s')
diff_01 = sp.expand(s - 16 * x * (s - x) * (1 - s))
sos_01 = sp.expand(s * (1 - 2*s)**2 + 4 * (1 - s) * (s - 2*x)**2)
print("Identity on [0,1]: s - 16*x*(s-x)*(1-s) == s*(1-2s)^2 + 4*(1-s)*(s-2x)^2 ?",
      diff_01 == sos_01)

# NOW CHECK ON [1, inf)!! For 1 <= s <= x:
#   K_n(x) = x^n * int_1^x (x - s)^n * (s - 1)^n / s^(n+1) ds
#   Look at  x * (x - s) * (s - 1) / s  for 1 <= s <= x!!
#   We claim:  x * (x - s) * (s - 1) / s <= (x - 1)^2  (in fact <= (x - 1)^2 * ... wait!)
#   Wait: (x - s)*(s - 1) <= ... no, let's check s*(x - 1)^2 - x*(x - s)*(s - 1) !!
diff_1inf = sp.expand(s * (x - 1)**2 - x * (x - s) * (s - 1))
print("On [1, inf): s*(x-1)^2 - x*(x-s)*(s-1) =", sp.factor(diff_1inf))
# Also check s*(x-1)*x - ... wait: what is the tightest polynomial bound on x*(x-s)*(s-1)/s?
# By AM-GM: x*(s-1) + s*(x-s)? No: (x - s)*(s - 1)/s = (x + 1) - s - x/s = (x + 1) - (sqrt(s) - sqrt(x/s))^2 - 2*sqrt(x) = (sqrt(x) - 1)^2 !!
# So x*(x-s)*(s-1)/s <= x*(sqrt(x) - 1)^2 <= (x - 1)^2!
# Check factor of s*(x-1)^2 - x*(x-s)*(s-1)!!
