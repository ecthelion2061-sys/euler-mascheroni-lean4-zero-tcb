"""
exp_p3_5_pure_series_proof_check.py
Verify EVERY SINGLE PIECE of the ZERO-INTEGRAL, PURE-SERIES proof of
  Q-linear independence of {1, e^(-1), Ein(1)}  ==>  ¬(IsRational gamma ∧ IsRational delta)!!

Checks:
1. Exact algebraic partial fractions of R_n(m) = ((n+m)! n! / (2n+m+1)!)^2
2. Exact series formulas for:
     A(K) := sum_{m=0}^inf (-1)^m / (m! * (m + K))    in terms of e^(-1) and 1
     B(K) := sum_{m=0}^inf (-1)^m / (m! * (m + K)^2)  in terms of Ein(1), e^(-1), and 1
3. Exact assembly: S_n = sum_{m=0}^inf (-1)^m/m! * R_n(m) = Ein(1)*q_n - p_n - e^(-1)*r_n
   AND check WHY n! | r_n (does r_n have ANY D_n denominator, or does the 1/(j-k) cancel or ONLY need D_n?!)
   WAIT: CHECK WHAT HAPPENS IF BOTH p_n AND r_n ONLY HAD n!/D_n!!
   Wait: if BOTH p_n and r_n had D_n, then p_n*r_{n+1} would need D_n * D_{n+1} ~ e^{2n} > 4^n — SO WE DO WANT n! | r_n WITHOUT D_n!!
   Let's check HOW n! | r_n emerges directly in the pure-series proof!
4. Check Chebyshev C_6(n) bound: D_n <= K * (7/2)^n for ALL n!
"""
import sympy as sp
import mpmath as mp
from math import factorial, comb, gcd

mp.mp.dps = 50
E_INV = mp.exp(-1)
EIN1 = mp.nsum(lambda m: (-1)**(m - 1) / (m * mp.factorial(m)), [1, mp.inf])
GAMMA = mp.euler
DELTA = mp.quad(lambda t: mp.exp(-t) / (1 + t), [0, mp.inf])
print(f"Check gamma + delta/e == Ein(1): diff = {mp.nstr(abs((GAMMA + DELTA * E_INV) - EIN1), 4)}")

def H(k):
    return sum(sp.Rational(1, j) for j in range(1, k + 1))

# 1. Compute exact closed forms of:
#    A(K) = sum_{m=0}^inf (-1)^m / (m! * (m + K))
#    B(K) = sum_{m=0}^inf (-1)^m / (m! * (m + K)^2)
# Notice:
#   sum_{m=0}^inf (-1)^m / (m! * (m+K))
#   Let's integrate int_0^1 x^(K-1) e^(-x) dx:
#     = sum_{m=0}^inf (-1)^m / m! * int_0^1 x^(m+K-1) dx = A(K) !!
#   By IBP (or pure series shift!):
#     A(1) = 1 - e^(-1)
#     A(K+1) = K * A(K) - e^(-1)  (check! K*A(K) - A(K+1) = sum (-1)^m/m! * (K/(m+K) - 1/(m+K+1))?
#     WAIT: Check pure series identity for A(K+1) vs A(K)!!
#       A(K+1) - K*A(K) = sum_{m=0}^inf (-1)^m/m! * (1/(m+K+1) - K/(m+K))
#       Better: K/(m+K) = 1 - m/(m+K)!!
#       So K*A(K) = sum_{m=0}^inf (-1)^m/m! - sum_{m=1}^inf (-1)^m / ((m-1)!*(m+K))
#                 = e^(-1) + sum_{j=0}^inf (-1)^j / (j! * (j + K + 1)) = e^(-1) + A(K+1) !!
#     OH!! MY!! GOD!! ONE-LINE PURE SERIES IDENTITY (ZERO INTEGRALS!!):
#       A(K + 1) = K * A(K) - e^(-1)   for ALL K >= 1 !!
#   NOW DO THE EXACT SAME 1-LINE TRICK FOR B(K) = sum_{m=0}^inf (-1)^m / (m! * (m + K)^2) !!
#     Note: K / (m + K)^2 = 1/(m + K) - m/(m + K)^2 !!
#     Sum against (-1)^m / m!:
#       K * B(K) = A(K) - sum_{m=1}^inf (-1)^m / ((m-1)! * (m + K)^2)
#                = A(K) + sum_{j=0}^inf (-1)^j / (j! * (j + K + 1)^2)
#                = A(K) + B(K + 1) !!
#     OH!! MY!! GOD!! ANOTHER ONE-LINE PURE SERIES IDENTITY (ZERO INTEGRALS!!):
#       B(1)     = Ein(1)
#       B(K + 1) = K * B(K) - A(K)     for ALL K >= 1 !!

print("\n" + "=" * 95)
print("1. VERIFYING ONE-LINE PURE-SERIES RECURRENCES FOR A(K) AND B(K)")
print("=" * 95)
# Represent each as (coeff_Ein1, coeff_einv, const)
A_exact = {1: (sp.Integer(0), sp.Integer(-1), sp.Integer(1))}
B_exact = {1: (sp.Integer(1), sp.Integer(0), sp.Integer(0))}
for K in range(1, 15):
    # A(K+1) = K*A(K) - e^(-1)
    ae, ai, ac = A_exact[K]
    A_exact[K + 1] = (K * ae, K * ai - 1, K * ac)
    # B(K+1) = K*B(K) - A(K)
    be, bi, bc = B_exact[K]
    B_exact[K + 1] = (K * be - ae, K * bi - ai, K * bc - ac)

for K in range(1, 8):
    A_num = mp.nsum(lambda m: (-1)**m / (mp.factorial(m) * (m + K)), [0, mp.inf])
    B_num = mp.nsum(lambda m: (-1)**m / (mp.factorial(m) * (m + K)**2), [0, mp.inf])
    ae, ai, ac = A_exact[K]
    be, bi, bc = B_exact[K]
    A_val = int(ae)*EIN1 + int(ai)*E_INV + int(ac)
    B_val = int(be)*EIN1 + int(bi)*E_INV + int(bc)
    print(f"K={K}: A(K) = ({ai})*e^-1 + ({ac}) [err={mp.nstr(abs(A_num - A_val), 3)}] | "
          f"B(K) = ({be})*Ein1 + ({bi})*e^-1 + ({bc}) [err={mp.nstr(abs(B_num - B_val), 3)}]")

print("\n" + "=" * 95)
print("2. CHECKING CLOSED FORM OF A(K) AND B(K)!")
print("=" * 95)
# Look at A_exact[K]:
#   A(K) = (K-1)! * (1 - e^(-1) * sum_{j=0}^{K-1} 1/j!)  Wait: check!
for K in range(1, 8):
    ae, ai, ac = A_exact[K]
    be, bi, bc = B_exact[K]
    # Check: A(K) = (K-1)! - e^(-1) * sum_{j=0}^{K-1} (K-1)!/j!
    ai_form = -sum(factorial(K - 1) // factorial(j) for j in range(K))
    ac_form = factorial(K - 1)
    assert ai == ai_form and ac == ac_form
    # Check B(K):
    #   B(K) = (K-1)! * Ein(1) - (K-1)! * sum_{r=1}^{K-1} A(r) / r!  !!
    be_form = factorial(K - 1)
    bi_form = -sum((factorial(K - 1) // factorial(r)) * A_exact[r][1] for r in range(1, K))
    bc_form = -sum((factorial(K - 1) // factorial(r)) * A_exact[r][2] for r in range(1, K))
    assert be == be_form and bi == bi_form and bc == bc_form
    # Notice: bc_form = -(K-1)! * H_{K-1} !!
    assert bc == -factorial(K - 1) * H(K - 1)
    print(f"K={K}: B_Ein={be}, B_const={bc} (== -(K-1)!*H_{{K-1}}), B_einv={bi}")

print("\n" + "=" * 95)
print("3. CHECKING PARTIAL FRACTION ASSEMBLY OF S_n = Ein(1)*q_n - p_n - e^(-1)*r_n !!")
print("=" * 95)
for n in range(7):
    # R_n(m) = sum_{k=0}^n C(n,k)^2 / (m + n + 1 + k)^2
    #        + sum_{k=0}^n b_{n,k} / (m + n + 1 + k)
    # where b_{n,k} = 2 * sum_{j != k} (-1)^(j+k) C(n,j) C(n,k) / (j - k)
    # Wait: check sign! 1/((x+A)(x+B)) = (1/(B-A))*(1/(x+A) - 1/(x+B))
    # Here A = n+1+k, B = n+1+j => B - A = j - k!
    tot_ein = sp.Rational(0)
    tot_einv = sp.Rational(0)
    tot_c = sp.Rational(0)
    b_list = []
    for k in range(n + 1):
        K = n + 1 + k
        ak = sp.Integer(comb(n, k)**2)
        bk = 2 * sum(sp.Rational((-1)**(j + k) * comb(n, j) * comb(n, k), j - k)
                     for j in range(n + 1) if j != k)
        b_list.append(bk)
        be, bi, bc = B_exact[K]
        ae, ai, ac = A_exact[K]
        tot_ein += ak * be + bk * ae
        tot_einv += ak * bi + bk * ai
        tot_c += ak * bc + bk * ac
    # Wait: check b_{n,k} against 2 * C(n,k)^2 * (H_{n-k} - H_k)!!
    b_hp = [2 * comb(n, k)**2 * (H(n - k) - H(k)) for k in range(n + 1)]
    # Wait: check if b_list == b_hp!!
    print(f"n={n}: b_list == 2*C(n,k)^2*(H_{{n-k}}-H_k) ? {b_list == b_hp}")
    print(f"      S_n = ({tot_ein})*Ein1 + ({tot_einv})*e^-1 + ({tot_c})")
    print(f"      so q={tot_ein}, p={-tot_c}, r={-tot_einv}")
    print(f"      Check n! | r ? {(-tot_einv) % factorial(n) == 0}")
    # CRITICAL CHECK: Look at tot_einv = sum_k [ ak * B_einv(n+1+k) + bk * A_einv(n+1+k) ]!
    # Does EACH k-term have n! | (ak * B_einv + bk * A_einv)? NO, bk has denominator D_n!
    # Check what sum_k ak * B_einv(n+1+k) and sum_k bk * A_einv(n+1+k) are separately!
    part1 = sum(comb(n, k)**2 * B_exact[n + 1 + k][1] for k in range(n + 1))
    part2 = sum(b_list[k] * A_exact[n + 1 + k][1] for k in range(n + 1))
    print(f"      r_part1 (from B) = {part1}, r_part2 (from A) = {part2}  [mod n!: {part1 % factorial(n)}, {part2 % factorial(n) if part2.is_integer else 'FRAC'}]")

print("\n" + "=" * 95)
print("4. CHECKING CHEBYSHEV C_6(n) BOUND ON D_n = lcm(1..n) !!")
print("=" * 95)
def lcm_up_to(n):
    res = 1
    for k in range(1, n + 1):
        res = res * k // gcd(res, k)
    return res

max_ratio_35 = 0.0
max_ratio_3 = 0.0
for n in range(1, 201):
    Dn = lcm_up_to(n)
    D6 = lcm_up_to(n // 6)
    C6 = factorial(n) // (factorial(n // 2) * factorial(n // 3) * factorial(n // 6))
    assert (D6 * C6) % Dn == 0, f"Divisibility failed at n={n}!"
    r35 = float(Dn) / (3.5 ** n)
    r3 = float(Dn) / (3.0 ** n)
    if r35 > max_ratio_35: max_ratio_35 = r35
    if r3 > max_ratio_3: max_ratio_3 = r3
print(f"Verified D_n | D_{{floor(n/6)}} * C_6(n) for ALL n = 1..200!")
print(f"max D_n / (3.5)^n (n=1..200) = {max_ratio_35:.6f}")
print(f"max D_n / (3.0)^n (n=1..200) = {max_ratio_3:.6f}")
# Check threshold n0 where n^2 * 432^(n/6) * (3.5)^(n/6) <= (3.5)^n, i.e., n^2 <= (3.5^(5/6) / 432^(1/6))^n !
base = (3.5 ** (5/6)) / (432 ** (1/6))
print(f"Induction contraction base for R=3.5: {base:.6f} (> 1!)")
for n0 in range(1, 500):
    if n0**2 <= base**n0:
        print(f"For R=3.5, n^2 <= base^n holds for all n >= {n0}!")
        break
base36 = (3.6 ** (5/6)) / (432 ** (1/6))
for n0 in range(1, 500):
    if n0**2 <= base36**n0:
        print(f"For R=3.6, contraction base = {base36:.6f}, n^2 <= base^n holds for all n >= {n0}!")
        break
base375 = (3.75 ** (5/6)) / (432 ** (1/6))
for n0 in range(1, 500):
    if n0**2 <= base375**n0:
        print(f"For R=3.75 (15/4), contraction base = {base375:.6f}, n^2 <= base^n holds for all n >= {n0}!")
        break
