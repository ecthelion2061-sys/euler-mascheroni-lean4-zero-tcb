"""
exp_p3_3_verify_elementary_proof.py
Fast exact partial-fraction evaluation of:
   K_n(x) := int_0^inf x^n * y^n * (x-1)^(2n+1) / ((x*y+1)^(n+1) * (y+1)^(n+1)) dy
Note: For any rational function in y of the form sum_{j=1}^{n+1} A_j / (x*y+1)^j + B_j / (y+1)^j:
  - j = 1: since it's O(1/y^2) as y->inf, A_1 / x + B_1 = 0 => A_1 = -x * B_1,
           and int_0^inf (x/(x*y+1) - 1/(y+1)) dy = ln(x), so the log coeff is -B_1 = A_1 / x !
  - j >= 2: int_0^inf dy / (x*y+1)^j = 1 / ((j-1)*x),
            int_0^inf dy / (y+1)^j   = 1 / (j-1) !
"""
import sympy as sp
import mpmath as mp
from math import factorial, comb

mp.mp.dps = 60
GAMMA = mp.euler
E_VAL = mp.e
DELTA = mp.quad(lambda t: mp.exp(-t) / (1 + t), [0, mp.inf])

x, y = sp.symbols('x y')

def harmonic_exact(k):
    return sum(sp.Rational(1, j) for j in range(1, k + 1))

def eval_K_fast(n):
    """Exact partial fraction in y!"""
    # Let u = y + 1 => y = u - 1, x*y + 1 = x*u - (x - 1)
    # Wait: even simpler, let's expand by residue / Taylor around y = -1 and y = -1/x!
    # At y = -1: let t = y + 1 => y = t - 1, x*y + 1 = (1 - x) + x*t.
    #   f(y) = x^n * (x-1)^(2n+1) * (t-1)^n / (t^(n+1) * ((1-x) + x*t)^(n+1))
    #   We need the series of (t-1)^n / ((1-x) + x*t)^(n+1) up to t^n:
    #   (1 - x + x*t)^(-(n+1)) = (1-x)^(-(n+1)) * sum_{r>=0} C(n+r, r) * (-x/(1-x))^r * t^r
    #   (t - 1)^n = sum_{s=0}^n C(n, s) (-1)^(n-s) t^s
    #   Coeff of t^m (0 <= m <= n) gives B_{n+1-m}(x)!
    # At y = -1/x: let s = x*y + 1 => y = (s-1)/x, y + 1 = ((x-1) + s)/x.
    #   f(y) = x^n * (x-1)^(2n+1) * ((s-1)/x)^n / (s^(n+1) * ((x-1+s)/x)^(n+1))
    #        = x^(n+1) * (x-1)^(2n+1) * (s-1)^n / (s^(n+1) * (x-1 + s)^(n+1))
    #   Coeff of s^m (0 <= m <= n) gives A_{n+1-m}(x)!
    A = {}  # j -> coeff of 1/(x*y+1)^j
    B = {}  # j -> coeff of 1/(y+1)^j
    for m in range(n + 1):
        j = n + 1 - m
        # B_j:
        # x^n * (x-1)^(2n+1) * (1-x)^(-(n+1)) * sum_{s=0}^m C(n,s) (-1)^(n-s) * C(n+m-s, m-s) * (-x/(1-x))^(m-s)
        # Note (x-1)^(2n+1) * (1-x)^(-(n+1)) = (-1)^(n+1) * (x-1)^n
        b_expr = sp.Integer(0)
        for s in range(m + 1):
            r = m - s
            # (-1)^(n+1) * (-1)^(n-s) * (-1)^r / (-1)^r = (-1)^(1-s) ... let's keep exact powers of (1-x) and (x-1)!
            term = (comb(n, s) * (-1)**(n - s) * comb(n + r, r)
                    * (-x)**r * x**n * (x - 1)**(2*n + 1) / (1 - x)**(n + 1 + r))
            b_expr += term
        B[j] = sp.simplify(sp.cancel(b_expr))
        # A_j:
        a_expr = sp.Integer(0)
        for s in range(m + 1):
            r = m - s
            term = (comb(n, s) * (-1)**(n - s) * comb(n + r, r)
                    * (-1)**r * x**(n + 1) * (x - 1)**(2*n + 1 - (n + 1 + r)))
            a_expr += term
        A[j] = sp.simplify(sp.cancel(a_expr))

    # Sanity check A_1 + x * B_1 == 0
    assert sp.simplify(A[1] + x * B[1]) == 0, f"Log mismatch at n={n}"
    A_log = sp.expand(-B[1])
    R_rat = sp.Integer(0)
    for j in range(2, n + 2):
        R_rat += A[j] / ((j - 1) * x) + B[j] / (j - 1)
    R_rat = sp.expand(sp.cancel(R_rat))
    return A_log, R_rat

def gen_eq8(x0, x1, x2, N):
    arr = [sp.Integer(x0), sp.Integer(x1), sp.Integer(x2)]
    for n in range(2, N):
        rhs = ((128*n**3 + 40*n**2 - 82*n - 45)*arr[n]
               - n**2*(256*n**3 - 240*n**2 + 64*n - 7)*arr[n-1]
               + n**2*(n-1)**2*(16*n+1)*arr[n-2])
        assert rhs % (16*n - 15) == 0
        arr.append(rhs // (16*n - 15))
    return arr

ps = gen_eq8(0, 2, 31, 9)
qs = gen_eq8(1, 3, 50, 9)
rs = gen_eq8(0, 1, 24, 9)

print("=" * 95)
print("1. EXACT PARTIAL-FRACTION EVALUATION OF K_n(x) = A_n(x)*ln(x) + B_n(x) FOR n = 0..6")
print("=" * 95)
for n in range(7):
    A_expr, B_expr = eval_K_fast(n)
    A_poly = sp.Poly(A_expr, x)
    B_poly = sp.Poly(B_expr, x) if B_expr != 0 else sp.Poly(0, x)
    # Compute exact integrals!
    # 1) [0, inf): int_0^inf (A(x) ln(x) + B(x)) e^(-x) dx = p_K - gamma * q_K
    q_K = sum(A_poly.nth(k) * factorial(k) for k in range(A_poly.degree() + 1))
    p_A = sum(A_poly.nth(k) * factorial(k) * harmonic_exact(k) for k in range(A_poly.degree() + 1))
    p_B = sum(B_poly.nth(k) * factorial(k) for k in range(B_poly.degree() + 1)) if B_expr != 0 else sp.Integer(0)
    p_K = p_A + p_B

    # 2) [1, inf): e * int_1^inf (A(x) ln(x) + B(x)) e^(-x) dx = delta * q_K - r_K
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
              for k in range(B_poly.degree() + 1)) if B_expr != 0 else sp.Integer(0)
    r_K = r_A - r_B

    # Numerical check of double integral on [0,1] and [1,inf) vs exact linear forms!
    K_fn = sp.lambdify(x, A_expr * sp.log(x) + B_expr, 'mpmath')
    I_01 = mp.quad(lambda t: K_fn(t) * mp.exp(-t), [0, 1])
    I_1inf = mp.quad(lambda t: K_fn(t) * mp.exp(-t), [1, mp.inf])
    f_exact = mp.mpf(int(p_K)) - GAMMA * mp.mpf(int(q_K)) if (p_K.is_integer and q_K.is_integer) else float(p_K) - GAMMA*float(q_K)
    h_exact = DELTA * mp.mpf(int(q_K)) - mp.mpf(int(r_K)) if (r_K.is_integer and q_K.is_integer) else DELTA*float(q_K) - float(r_K)
    g_exact = E_VAL * f_exact - h_exact

    print(f"n={n}: deg(A)={A_poly.degree()}, deg(B)={B_poly.degree() if B_expr!=0 else -1}")
    print(f"      q_K={q_K} (==q_n? {q_K==qs[n]}), p_K={p_K} (==p_n? {p_K==ps[n]}), r_K={r_K} (==r_n? {r_K==rs[n]})")
    print(f"      p_A={p_A}, p_B={p_B} | r_A={r_A}, r_B={r_B}")
    print(f"      e*I^[0,1] = {mp.nstr(E_VAL*I_01, 14)} (err vs g_K: {mp.nstr(abs(E_VAL*I_01 - g_exact), 4)})")
    print(f"      e*I^[1,oo)= {mp.nstr(E_VAL*I_1inf, 14)} (err vs h_K: {mp.nstr(abs(E_VAL*I_1inf - h_exact), 4)})")
    if n <= 2:
        print(f"      A_{n}(x) = {A_expr}")
        print(f"      B_{n}(x) = {B_expr}")
