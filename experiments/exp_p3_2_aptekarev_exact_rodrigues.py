"""
exp_p3_2_aptekarev_exact_rodrigues.py
Verify Aptekarev's EXACT Rodrigues polynomial from Hessami Pilehrood (1010.1420 Eq. 5):
  Q_n(x) = (1 / n!^2) * (e^x / (1-x)) * d^n/dx^n [ x^n * d^n/dx^n ( x^n * (1-x)^(2n+1) * e^(-x) ) ]
and inspect:
1. Exact rational/integer coefficients of Q_n(x), q_n, p_n, r_n for n=0..6
2. Exact integral values:
   f_n = int_0^inf Q_n(x) e^(-x) ln(x) dx = p_n - gamma * q_n
   g_n = e * int_0^1 Q_n(x) e^(-x) ln(x) dx = e * p_n - (e*gamma + delta) * q_n + r_n
   h_n = e * int_1^inf Q_n(x) e^(-x) ln(x) dx = delta * q_n - r_n
3. Exact closed-form formulas for q_n, p_n, r_n AND u_n, v_n, w_n!
4. Elementary upper bounds on |f_n| and |g_n| via pure integration by parts!
5. Also test Rivoal's / Laguerre / simpler 1-derivative Rodrigues polynomials for (gamma, delta)!
"""
import sympy as sp
import mpmath as mp
from math import factorial, comb

mp.mp.dps = 60
GAMMA = mp.euler
E_VAL = mp.e
DELTA = mp.quad(lambda x: mp.exp(-x) / (1 + x), [0, mp.inf])

x = sp.Symbol('x')

def aptekarev_Q(n):
    """Exact Q_n(x) from Hessami Pilehrood 1010.1420 Eq. (5)."""
    inner = x**n * (1 - x)**(2*n + 1) * sp.exp(-x)
    d1 = sp.diff(inner, x, n)
    d2 = sp.diff(x**n * d1, x, n)
    expr = sp.simplify(d2 * sp.exp(x) / (factorial(n)**2 * (1 - x)))
    return sp.Poly(sp.expand(expr), x)

def harmonic_exact(k):
    return sum(sp.Rational(1, j) for j in range(1, k + 1))

def eval_exact_integrals(poly):
    """
    For P(x) = sum_k c_k x^k:
    1) int_0^inf x^k e^(-x) ln(x) dx = k! * (H_k - gamma)
       => f = p - gamma * q
       where q = sum c_k k!, p = sum c_k k! H_k
    2) int_0^1 x^k e^(-x) ln(x) dx:
       By integration by parts on e^(-x) = (-e^(-x))':
       Let J_k = int_0^1 x^k e^(-x) ln(x) dx.
       We know:
         int_0^inf x^k e^(-x) ln(x) dx = k! (H_k - gamma)
         int_1^inf x^k e^(-x) ln(x) dx = ?
       Let K_k = e * int_1^inf x^k e^(-x) ln(x) dx = int_0^inf (t+1)^k e^(-t) ln(t+1) dt!
       Wait: int_0^inf t^m e^(-t) ln(t+1) dt!
       Let I_m = int_0^inf t^m e^(-t) ln(t+1) dt:
         I_0 = int_0^inf e^(-t) ln(t+1) dt = int_0^inf e^(-t)/(t+1) dt = delta!
         For m >= 1: IBP with u = t^m ln(t+1), dv = e^(-t) dt:
           I_m = m I_{m-1} + int_0^inf t^m e^(-t)/(t+1) dt.
         And let M_m = int_0^inf t^m e^(-t)/(t+1) dt:
           M_0 = delta
           M_m + M_{m-1} = int_0^inf t^{m-1} e^(-t) dt = (m-1)!
           => M_m = (m-1)! - M_{m-1} = (-1)^m delta + sum_{j=0}^{m-1} (-1)^{m-1-j} j!
       So EVERY K_k is an EXACT integer linear combination of delta and 1!!
       Let's compute K_k = a_k * delta - b_k!
    """
    deg = poly.degree()
    # Compute M_m = coeff_delta * delta + const_term
    M_d = [sp.Integer(1)]
    M_c = [sp.Integer(0)]
    for m in range(1, deg + 1):
        M_d.append(-M_d[-1])
        M_c.append(sp.Integer(factorial(m - 1)) - M_c[-1])
    # Compute I_m = int_0^inf t^m e^(-t) ln(t+1) dt = I_d[m]*delta + I_c[m]
    I_d = [sp.Integer(1)]
    I_c = [sp.Integer(0)]
    for m in range(1, deg + 1):
        I_d.append(m * I_d[-1] + M_d[m])
        I_c.append(m * I_c[-1] + M_c[m])
    # K_k = int_0^inf (t+1)^k e^(-t) ln(t+1) dt = sum_{m=0}^k C(k,m) I_m
    K_d = []
    K_c = []
    for k in range(deg + 1):
        kd = sum(comb(k, m) * I_d[m] for m in range(k + 1))
        kc = sum(comb(k, m) * I_c[m] for m in range(k + 1))
        K_d.append(kd)
        K_c.append(kc)
    # Note: K_k = k! * delta - r_k! Let's verify K_d[k] == k!
    for k in range(deg + 1):
        assert K_d[k] == factorial(k), f"Mismatch at k={k}: {K_d[k]} != {factorial(k)}"
    # Now sum over poly coeffs:
    q = sp.Rational(0)
    p = sp.Rational(0)
    r = sp.Rational(0)
    for k in range(deg + 1):
        ck = poly.nth(k)
        q += ck * factorial(k)
        p += ck * factorial(k) * harmonic_exact(k)
        r -= ck * K_c[k]   # since h = e*int_1^inf = sum ck * (k!*delta + K_c[k]) = delta*q - r
    return q, p, r

print("=" * 95)
print("VERIFYING EXACT APTEKAREV RODRIGUES Q_n(x) AND INTEGRALS FOR n = 0..6")
print("=" * 95)
qs, ps, rs = [], [], []
for n in range(7):
    Q = aptekarev_Q(n)
    q, p, r = eval_exact_integrals(Q)
    qs.append(q); ps.append(p); rs.append(r)
    # Check against Hessami Pilehrood Eq. (7)
    q_hp = sum(comb(n, k)**2 * factorial(n + k) for k in range(n + 1))
    p_hp = sum(comb(n, k)**2 * factorial(n + k) * (harmonic_exact(n+k) + 2*harmonic_exact(n-k) - 2*harmonic_exact(k)) for k in range(n + 1))
    # Numerical check of g_n = e * int_0^1 Q_n(x) e^(-x) ln(x) dx
    Q_fn = sp.lambdify(x, Q.as_expr(), 'mpmath')
    g_num = E_VAL * mp.quad(lambda t: Q_fn(t) * mp.exp(-t) * mp.log(t), [0, 1])
    g_exact = E_VAL * mp.mpf(int(p)) - (E_VAL * GAMMA + DELTA) * mp.mpf(int(q)) + mp.mpf(int(r))
    f_exact = mp.mpf(int(p)) - GAMMA * mp.mpf(int(q))
    h_exact = DELTA * mp.mpf(int(q)) - mp.mpf(int(r))
    print(f"n={n}: q={q} (HP match={q==q_hp}), p={p} (HP match={p==p_hp}), r={r}")
    print(f"      g_num={mp.nstr(g_num, 15)}, g_err={mp.nstr(abs(g_num - g_exact), 4)}, f={mp.nstr(f_exact, 12)}, h={mp.nstr(h_exact, 12)}")

print("\n--- Checking 2x2 determinants / (n!)^2 = (u_n, v_n, w_n) ---")
for n in range(6):
    # Aptekarev Eq. (10): u_n*delta - v_n*gamma + w_n
    # h_n = delta*q_n - r_n, f_n = p_n - gamma*q_n
    # f_{n+1}*h_n - f_n*h_{n+1} = (p_{n+1}q_n - p_n q_{n+1})*delta - (r_{n+1}q_n - r_n q_{n+1})*gamma + (p_n r_{n+1} - p_{n+1} r_n)
    # Wait: check sign convention of Aptekarev's (u_n, v_n, w_n):
    # u = [-2, -2, 13, ...], v = [-1, -2, 15, ...], w = [0, 0, -1, ...]
    fac2 = factorial(n)**2
    du = (ps[n]*qs[n+1] - ps[n+1]*qs[n]) / fac2
    dv = (rs[n]*qs[n+1] - rs[n+1]*qs[n]) / fac2
    dw = (ps[n]*rs[n+1] - ps[n+1]*rs[n]) / fac2
    ln_val = mp.mpf(int(du))*DELTA - mp.mpf(int(dv))*GAMMA + mp.mpf(int(dw)) if (du.is_integer and dv.is_integer and dw.is_integer) else None
    print(f"n={n}: (p_n q_{{n+1}}-p_{{n+1}}q_n)/n!^2 = {du}, (r_n q_{{n+1}}-r_{{n+1}}q_n)/n!^2 = {dv}, (p_n r_{{n+1}}-p_{{n+1}}r_n)/n!^2 = {dw} | l_n = {mp.nstr(ln_val, 12) if ln_val is not None else 'N/A'}")

print("\n--- Checking EXACT elementary IBP formula for g_n = e * int_0^1 Q_n(x) e^(-x) ln(x) dx ---")
print("Look at Q_n(x) e^(-x) = (1/n!^2) * (1/(1-x)) * d^n/dx^n [ x^n * d^n/dx^n ( x^n (1-x)^(2n+1) e^(-x) ) ]")
print("Wait: ln(x)/(1-x) is SMOOTH at x=1 (limit -1) and has only ln(x) at x=0!")
print("Check d^n/dx^n [ ln(x)/(1-x) ] and d^n/dx^n [ x^n * d^n/dx^n (ln(x)/(1-x)) ]!")
for n in range(1, 5):
    # Integrate by parts n times:
    # int_0^1 (1/n!^2) * (ln(x)/(1-x)) * d^n/dx^n [ x^n * d^n/dx^n ( x^n (1-x)^(2n+1) e^(-x) ) ] dx
    # Boundary terms at x=0 and x=1 vanish because x^n * (...) has zero of order >= n at x=0 and >= n+1 at x=1!
    phi1 = sp.diff(sp.log(x) / (1 - x), x, n)
    phi2 = sp.diff(x**n * phi1, x, n)
    # So g_n = e / n!^2 * int_0^1 phi2(x) * x^n * (1-x)^(2n+1) * e^(-x) dx !!
    integrand = sp.simplify(phi2 * x**n * (1 - x)**(2*n + 1))
    # Check if integrand is a RATIONAL FUNCTION OF x (NO ln(x)!! Wait: ln(x)/(1-x) has derivatives WITH ln(x)!)
    # Let's check numerically!
    fn_int = sp.lambdify(x, integrand * sp.exp(-x), 'mpmath')
    g_ibp = E_VAL / (factorial(n)**2) * mp.quad(fn_int, [0, 1])
    g_exact = E_VAL * mp.mpf(int(ps[n])) - (E_VAL * GAMMA + DELTA) * mp.mpf(int(qs[n])) + mp.mpf(int(rs[n]))
    print(f"n={n}: g_IBP = {mp.nstr(g_ibp, 15)}, g_exact = {mp.nstr(g_exact, 15)}, diff = {mp.nstr(abs(g_ibp - g_exact), 4)}")
    # Wait: what is the sign of phi2 on (0,1)? Check at x = 0.2, 0.5, 0.8!
    vals = [float(sp.N(phi2.subs(x, v))) for v in [0.1, 0.3, 0.5, 0.7, 0.9]]
    print(f"      phi2(0.1..0.9) = {[f'{v:.3e}' for v in vals]}")
