"""
Experiment P3-1:
  Part 1: Stage-1 Frontier Checks for gamma alone:
    (1a) Borel-plane CDT Holonomy Bound obstruction test on Aptekarev & Rivoal series.
    (1b) Direction A: Explicit zero-Cramer Prime-Free Mahler polynomials A_d(u) via
         explicit Mellin-Barnes / hypergeometric / multiplicative-convolution filters.
  Part 2: Exact symbolic & elementary-bound anatomy of Aptekarev's Rodrigues polynomial Q_n(z)
          and our 1-derivative candidate P_n(x) for an elementary, zero-saddle-point,
          Lean-4-formalizable proof of (Irrational gamma \/ Irrational delta)!
"""
import sys, math
sys.stdout.reconfigure(encoding="utf-8")

from fractions import Fraction
from math import factorial, comb, gcd, lcm
import sympy as sp
import mpmath as mp

mp.mp.dps = 60
GAMMA = mp.euler
DELTA = mp.e * mp.e1(1)  # Euler-Gompertz constant = int_0^inf e^{-x}/(x+1) dx = e * E_1(1)

print("=" * 96)
print("PART 1: STAGE-1 FRONTIER CHECKS (DIRECTION B: BOREL-CDT & DIRECTION A: EXPLICIT MAHLER)")
print("=" * 96)

# Check DELTA identity
delta_int = mp.quad(lambda x: mp.exp(-x) / (x + 1), [0, mp.inf])
print(f"gamma = {mp.nstr(GAMMA, 25)}")
print(f"delta = {mp.nstr(DELTA, 25)} (quad err = {float(abs(DELTA - delta_int)):.2e})")

# 1b: Test Direction A explicit zero-Cramer A_d(u) families for Prime-Free Mahler:
# Recall I(A) = A(1)*gamma - sum_{k=1}^d a_k H_k, denom divides d_d = lcm(1..d).
# If A(u) = sum a_k u^k has sum a_k ln(k+1) = 0, then I(A) = int_0^1 A(u)*(1/(1-u) + 1/ln u) du!
# Can explicit multiplicative-convolution polynomials kill ALL ln(k+1)?
# Wait: for A(u) = prod_{p} (u^{p-1} - ...) -> no, product of polynomials corresponds to ADDITIVE
# convolution of exponents (u^a * u^b = u^{a+b}), NOT multiplicative!
# For Dirichlet/multiplicative convolution, u^{ab-1} doesn't factor as a polynomial product.
# What about explicit Mellin-Barnes / Beukers-type polynomials A_n(u) = (1-u)^a u^b or Legendre?
# Wait: what about A_n(u) built from explicit Mahler iteration truncation:
#   Recall M_A(0) = I(A), and for F(u) = sum_{k=0}^D f_k u^k with F(1)=0, C(u) = u F(u^2) - F(u)
#   has zero ln p! What if we pick A_d(u) = (1-u)^k * P_m(u) with explicit P_m(u) approximating
#   -(1-u)/ln(u) in Bernstein/Chebyshev/Jacobi basis (NOT square Cramer!)?
# Let's check exact d_d * |I(A)| for several explicit families:
def d_lcm(n):
    res = 1
    for k in range(1, n + 1):
        res = lcm(res, k)
    return res

def eval_I_A(coeffs):
    """coeffs = [a_0, a_1, ..., a_d] integers. Returns I(A) = A(1)*gamma - sum a_k H_k."""
    d = len(coeffs) - 1
    A1 = sum(coeffs)
    H = [mp.mpf(0)] * (d + 1)
    for k in range(1, d + 1):
        H[k] = H[k - 1] + mp.mpf(1) / k
    val = mp.mpf(A1) * GAMMA - sum(mp.mpf(coeffs[k]) * H[k] for k in range(1, d + 1))
    return val

print("\n--- 1b: Explicit zero-Cramer A_d(u) families (checking d_d * |I(A)|) ---")
# Family 1: Shifted Legendre L_d(u) = sum_{k=0}^d (-1)^{d-k} C(d,k) C(d+k,k) u^k
# Family 2: Binomial (u-1)^d (here A(1)=0 -> pure rational, skip)
# Family 3: Sondow-type u^m (1-u)^m -> A(1)=0, skip!
# Family 4: u^m * (2u-1)^{2m} -> A(1)=1!
# Family 5: Explicit Mahler-balanced: A(u) = sum_{j=0}^m (-1)^j C(m,j) (u^{2j+1} - 2 u^{j} ...)?
# Wait: for A(u) to have small I(A) = A(1)*gamma - sum a_k H_k, we know
#   A(1)*gamma - sum_{k=1}^d a_k H_k = int_0^1 (A(u) - A(1))/(1-u) du + A(1)*gamma
#   = int_0^1 A(u) (1/(1-u) + 1/ln u) du - sum_{k=0}^d a_k ln(k+1).
# Notice if A(u) = (2u - 1)^{2m} or shifted Chebyshev T_d(2u-1):
for name, gen in [
    ("Legendre L_d(u) [A(1)=1]", lambda d: [((-1)**(d-k)) * comb(d, k) * comb(d+k, k) for k in range(d+1)]),
    ("Chebyshev T_d(2u-1) [A(1)=1]", lambda d: [int(c) for c in sp.Poly(sp.chebyshevt(d, 2*sp.Symbol('u')-1), sp.Symbol('u')).all_coeffs()[::-1]]),
    ("Borwein (2u-1)^d [A(1)=1]", lambda d: [((-1)**(d-k)) * comb(d, k) * (2**k) for k in range(d+1)]),
]:
    vals = []
    for d in [6, 10, 14, 18]:
        cs = gen(d)
        I = abs(eval_I_A(cs))
        dd = d_lcm(d)
        vals.append(f"d={d}: log(d_d*|I|)={float(mp.log(dd * I)):+.2f}")
    print(f"  {name:32s} -> " + ", ".join(vals))

# Family 6: What about an EXPLICIT prime-log-killed polynomial A_d(u) constructed by
# taking a linear combination of Mahler atoms u^{k(m+1)-1} - u^m PLUS A(1)=1?
# Wait: A(u) = 1 + sum f_m (u^{2m+1} - u^m) has A(1) = 1, and sum a_k ln(k+1) = sum f_m ln 2 = F(1)*ln 2 = 0!
# OH!! WAIT A SECOND!! CHECK THAT!!
# If A(u) = 1 + u*F(u^2) - F(u) with F(1) = 0, then A(u) ITSELF has ZERO ln p (C(u) = A(u)!!),
# so I(A) = int_0^1 A(u) * (1/(1-u) + 1/ln u) du!
# Let's check what happens if we choose F(u) = (1-u) * (1 - 2u)^m (explicit, zero Cramer, small integer coeffs!)
print("\n--- 1c: Explicit SELF-MAHLER A(u) = 1 + u*F(u^2) - F(u) (ZERO ln p, ZERO Cramer!) ---")
u = sp.Symbol('u')
for fname, fgen in [
    ("F(u) = (1-u)^m", lambda m: (1 - u)**m),
    ("F(u) = -(1-u)*u^{m-1}", lambda m: -(1 - u) * u**(m - 1)),
    ("F(u) = (1-u)*(2u-1)^m", lambda m: (1 - u) * (2*u - 1)**m),
]:
    out = []
    for m in [4, 6, 8, 10]:
        F = sp.expand(fgen(m))
        A = sp.expand(1 + u * F.subs(u, u**2) - F)
        p = sp.Poly(A, u)
        d = p.degree()
        cs = [int(p.nth(k)) for k in range(d + 1)]
        # Verify sum a_k ln(k+1) == 0
        log_res = sum(cs[k] * mp.log(k + 1) for k in range(d + 1))
        I = abs(eval_I_A(cs))
        dd = d_lcm(d)
        out.append(f"m={m}(d={d}): logRes={float(abs(log_res)):.1e}, log(d_d*|I|)={float(mp.log(dd * I)):+.2f}")
    print(f"  {fname}:")
    for s in out:
        print("    " + s)

print("\n" + "=" * 96)
print("PART 2: ELEMENTARY ANATOMY OF APTEKAREV'S RODRIGUES POLYNOMIAL Q_n(z) & 1-DERIVATIVE P_n(z)")
print("=" * 96)

z = sp.Symbol('z')

# First check Aptekarev Eq. (6) on page 3 of 0902.1768:
#   w_k(x) = x^{alpha_k} (1 - x)^alpha e^{-beta x}, with alpha1=alpha2=0, alpha=1, beta=-1 (or +1? Let's test!)
#   Q_n(z) = 1/(n!)^2 * w_2^{-1} d^n/dz^n [ w_2 z^n w_1^{-1} d^n/dz^n (w_1 z^n (1-z)^{2n}) ]
# Wait: since w_1 = w_2 = w(z), w_2 w_1^{-1} = 1!!
# So Q_n(z) = 1/(n!)^2 * w(z)^{-1} d^n/dz^n [ z^n d^n/dz^n (w(z) z^n (1-z)^{2n}) ]!
# Check whether w(z) = e^{-z} (alpha=0, beta=1) or w(z) = (1-z)*e^{-z} or e^{+z} reproduces
# Aptekarev's EXACT q_n = (1, 3, 50, ...), p_n = (0, 2, 31, ...), r_n = (0, 1, 24, ...)!
def test_rodrigues(label, w_expr, sign_beta):
    print(f"\nTesting Rodrigues {label}: w(z) = {w_expr}")
    for n in range(4):
        inner = sp.diff(w_expr * z**n * (1 - z)**(2*n), z, n)
        outer = sp.diff(z**n * inner, z, n)
        Qn = sp.simplify(outer / (w_expr * (factorial(n)**2)))
        Qn_poly = sp.Poly(sp.expand(Qn), z)
        # Compute q_n = int_0^inf Q_n(x) e^{-x} dx and f_n = int_0^inf Q_n(x) ln(x) e^{-x} dx = p_n - gamma * q_n
        # Recall int_0^inf x^k e^{-x} dx = k!, int_0^inf x^k ln(x) e^{-x} dx = k! (H_k - gamma)
        deg = Qn_poly.degree()
        qn = Fraction(0)
        pn = Fraction(0)
        Hk = Fraction(0)
        for k in range(deg + 1):
            if k >= 1:
                Hk += Fraction(1, k)
            ck = sp.nsimplify(Qn_poly.nth(k))
            ck_f = Fraction(int(sp.fraction(ck)[0]), int(sp.fraction(ck)[1]))
            qn += ck_f * factorial(k)
            pn += ck_f * factorial(k) * Hk
        # Also compute g_n_int = e * int_0^1 Q_n(x) ln(x) e^{-x} dx numerically vs e*pn - (e*gamma+delta)*qn + rn!
        # Wait: exact symbolic for e * int_0^1 x^k e^{-x} ln(x) dx!
        # Let I_k = int_0^1 x^k e^{-x} ln(x) dx:
        #   I_0 = int_0^1 e^{-x} ln x dx = -gamma - delta/e  => e*I_0 = -(e*gamma + delta)
        #   Integration by parts: I_k = [-x^k e^{-x} ln x]_0^1 + int_0^1 (k x^{k-1} ln x + x^{k-1}) e^{-x} dx
        #                             = k * I_{k-1} + J_{k-1}, where J_m = int_0^1 x^m e^{-x} dx!
        #   And J_0 = 1 - 1/e, J_m = m*J_{m-1} - 1/e => e*J_m = e * m! - sum_{j=0}^m m!/j! (EXACT INTEGER coeff on e and 1!)
        # Wait: check e*I_k = A_k * e - B_k * (e*gamma + delta) + C_k!
        #   k=0: e*I_0 = 0*e - 1*(e*gamma+delta) + 0
        #   k=1: e*I_1 = 1*(e*I_0) + e*J_0 = -(e*gamma+delta) + (e - 1) = 1*e - 1*(e*gamma+delta) - 1
        #   Wait: check numerically!
        eI_e = [Fraction(0)] * (deg + 1)
        eI_gd = [Fraction(0)] * (deg + 1)
        eI_1 = [Fraction(0)] * (deg + 1)
        eJ_e = [Fraction(0)] * (deg + 1)
        eJ_1 = [Fraction(0)] * (deg + 1)
        eJ_e[0] = Fraction(1)
        eJ_1[0] = Fraction(-1)
        for m in range(1, deg + 1):
            eJ_e[m] = m * eJ_e[m - 1]
            eJ_1[m] = m * eJ_1[m - 1] - 1
        eI_gd[0] = Fraction(-1)
        for k in range(1, deg + 1):
            eI_e[k] = k * eI_e[k - 1] + eJ_e[k - 1]
            eI_gd[k] = k * eI_gd[k - 1]
            eI_1[k] = k * eI_1[k - 1] + eJ_1[k - 1]
        ge = Fraction(0)
        ggd = Fraction(0)
        g1 = Fraction(0)
        for k in range(deg + 1):
            ck = sp.nsimplify(Qn_poly.nth(k))
            ck_f = Fraction(int(sp.fraction(ck)[0]), int(sp.fraction(ck)[1]))
            ge += ck_f * eI_e[k]
            ggd += ck_f * eI_gd[k]
            g1 += ck_f * eI_1[k]
        print(f"  n={n}: Q_n={sp.expand(Qn)}")
        print(f"        q_n={qn}, p_n={pn} | e*int_0^1 Q_n e^-x ln x dx = ({ge})*e + ({ggd})*(e*g+d) + ({g1})")

# Test alpha=0, beta=1: w(z) = e^{-z}
test_rodrigues("A (w = e^{-z})", sp.exp(-z), 1)
# Test alpha=1, beta=1: w(z) = (1-z) e^{-z}
test_rodrigues("B (w = (1-z) e^{-z})", (1 - z) * sp.exp(-z), 1)
# Test alpha=0, beta=-1: w(z) = e^{+z}
test_rodrigues("C (w = e^{+z})", sp.exp(z), -1)
# Test alpha=1, beta=-1: w(z) = (1-z) e^{+z}
test_rodrigues("D (w = (1-z) e^{+z})", (1 - z) * sp.exp(z), -1)
