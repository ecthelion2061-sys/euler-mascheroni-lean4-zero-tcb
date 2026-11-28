"""
exp_p3_6_pure_algebra_rn_div_nfact.py
Find the SHORTEST, CLEANEST, 100% PURE-ALGEBRA proof of:
  1) Exact b_{n,k} formula in partial fractions of R_n(m) = ((n+m)! n! / (2n+m+1)!)^2
  2) Exact proof of n! | r_n (comparing the partial-fraction r_n with the Fubini r_n!)
  3) Exact proof of n! | D_n * p_n
  4) Exact verification of ALL constants in our zero-integral pure-series proof!
"""
import sympy as sp
from math import factorial, comb, gcd

def H(k):
    return sum(sp.Rational(1, j) for j in range(1, k + 1))

# 1. Check b_{n,k} in R_n(m) = sum_k [ a_{n,k}/(m+n+1+k)^2 + b_{n,k}/(m+n+1+k) ]
print("=== 1. Exact b_{n,k} in partial fractions of R_n(m) ===")
for n in range(1, 6):
    # Remember: R_n(x) = (sum_{k=0}^n (-1)^k C(n,k) / (x + n + 1 + k))^2
    # Off-diagonal: 1/((x+n+1+j)(x+n+1+k)) = (1/(k-j))*(1/(x+n+1+j) - 1/(x+n+1+k))
    # Wait: in exp_p3_5 I wrote 1/(j-k) * (1/(x+n+1+k) - 1/(x+n+1+j)) => coeff of 1/(x+n+1+k) is +2 * sum_{j!=k} (-1)^(j+k) C(n,j)C(n,k)/(j-k) !
    # Check what 2 * sum_{j!=k} (-1)^(j+k) C(n,j) / (j-k) equals!
    # Wait: f(x) = n! / prod_{j=0}^n (x + n + 1 + j) = sum_{j=0}^n (-1)^j C(n,j) / (x + n + 1 + j)
    # Near x = -(n+1+k), let t = x + n + 1 + k:
    #   f(x) = (-1)^k C(n,k) / t * prod_{j!=k} ( (j-k) / (t + j - k) )  -- wait: prod_{j!=k} (1 / (1 + t/(j-k)))
    #   = (-1)^k C(n,k) / t * (1 - t * sum_{j!=k} 1/(j-k) + O(t^2))
    #   AND sum_{j!=k} 1/(j-k) = sum_{j=k+1}^n 1/(j-k) - sum_{j=0}^{k-1} 1/(k-j) = H_{n-k} - H_k !!
    #   So f(x)^2 = C(n,k)^2 / t^2 * (1 - 2*t*(H_{n-k} - H_k) + O(t^2))
    #   => b_{n,k} = -2 * C(n,k)^2 * (H_{n-k} - H_k) = 2 * C(n,k)^2 * (H_k - H_{n-k}) !!
    # (It was just a MINUS SIGN!! Let's check!)
    b_pf = [2 * sum(sp.Rational((-1)**(j + k) * comb(n, j) * comb(n, k), j - k)
                    for j in range(n + 1) if j != k) for k in range(n + 1)]
    b_hp = [2 * comb(n, k)**2 * (H(k) - H(n - k)) for k in range(n + 1)]
    print(f"n={n}: b_pf == 2*C(n,k)^2*(H_k - H_{{n-k}}) ? {b_pf == b_hp}")
    # Check p_n = -tot_c = sum_k C(n,k)^2 (n+k)! H_{n+k} - sum_k b_{n,k} (n+k)!
    #           = sum_k C(n,k)^2 (n+k)! (H_{n+k} + 2*H_{n-k} - 2*H_k) !!
    # EXACT MATCH WITH HESSAMI PILEHROOD EQ. (7)!!

# 2. NOW FIND THE 3-LINE PURE-ALGEBRA FORMULA FOR r_n THAT PROVES n! | r_n !!
print("\n=== 2. Pure-algebra anatomy of r_n = -coeff_{e^-1}(S_n) ===")
# Remember:
#   A_einv(K) = -(K-1)! * sum_{m=0}^{K-1} 1/m!
#   B_einv(K) = +(K-1)! * sum_{r=1}^{K-1} (1/r) * sum_{m=0}^{r-1} 1/m!
# WAIT A SECOND!! Look at:
#   S_n(x) = sum_{m=0}^inf (-x)^m / m! * R_n(m)
#   AND LOOK AT THE DERIVATIVE / INTEGRAL REPRESENTATION OF R_n(m) AS A PURE FINITE SUM!!
#   WAIT: Look at our partial fraction:
#     R_n(m) = sum_{k=0}^n a_{n,k} / (m+n+1+k)^2 + sum_{k=0}^n b_{n,k} / (m+n+1+k)
#   AND remember:
#     -r_n = sum_{k=0}^n [ a_{n,k} B_einv(n+1+k) + b_{n,k} A_einv(n+1+k) ]
#   Wait: rewrite A_einv(K) and B_einv(K) by shifting index of e^(-1) = sum (-1)^m/m! :
#     In fact, A(K) = int_0^1 t^(K-1) e^(-t) dt = (K-1)! (1 - e^(-1) * sum_{j=0}^{K-1} 1/j!)
#     WAIT: e * A(K) = e * (K-1)! - sum_{j=0}^{K-1} (K-1)!/j!
#     Look at the POLYNOMIAL P_K(1) := sum_{j=0}^{K-1} (K-1)!/j! = int_0^inf (u+1)^(K-1) e^(-u) du?
#     YES!! CHECK THAT!!
#       sum_{j=0}^{K-1} (K-1)!/j! = sum_{i=0}^{K-1} C(K-1, i) i! = int_0^inf (u+1)^(K-1) e^(-u) du !!
#     AND WHAT IS B_einv(K)?!
#       Recall: e * int_1^inf x^(K-1) e^(-x) ln(x) dx = (K-1)! * delta + B_einv(K)  (check sign!!)
#     SO:
#       -r_n = coeff_1 of  e * int_1^inf (A_n(x) ln(x) + B_n(x)) e^(-x) dx !!
#     WAIT A SECOND!! Look at how we computed r_n via Fubini WITHOUT any mystery:
#       Recall K_n(x) = x^n * int_1^x (x-s)^n (s-1)^n / s^(n+1) ds = A_n(x) ln(x) + B_n(x) !!
#       Wait: THAT'S JUST A POLYNOMIAL IDENTITY IN TWO VARIABLES (NO ANALYSIS!!):
#         (d/dx) [ x^(-n) (A_n(x) ln(x) + B_n(x)) ]  Wait: let's check if we can prove
#         -r_n = sum_{j=0}^n C(n,j) (n+j)! c(n, j+1)
#         PURELY ALGEBRAICALLY by comparing the coefficients of 1/m! in e^1 * S_n !!
#
#   WAIT A SECOND!! CHECK THIS!!
#   Compute the coefficient of x^m / m! in e^x * F_n(x) where F_n(x) = sum_{k=0}^inf (-x)^k/k! * R_n(k) !!
#   Let's print Delta^N R_n(0) := sum_{b=0}^N (-1)^b C(N, b) R_n(b) for n=1,2,3 and N=0..10 !!
for n in range(1, 4):
    def Rn(b):
        return sp.Rational(factorial(n + b) * factorial(n), factorial(2*n + b + 1))**2
    diffs = []
    for N in range(12):
        dN = sum((-1)**b * comb(N, b) * Rn(b) for b in range(N + 1))
        diffs.append(dN)
    print(f"n={n}: Delta^N R_n(0) for N=0..8:")
    for N in range(9):
        print(f"   N={N}: {diffs[N]}  (N! * dN = {factorial(N)*diffs[N]})")

# 3. WAIT A SECOND!! CHECK WHAT HAPPENS IF WE COMPUTE e * S_n AS A PURE POWER SERIES AT x=1!
#   Remember:
#     S_n = Ein(1) * q_n - p_n - e^(-1) * r_n
#   Multiply by e:
#     e * S_n = (e * Ein(1)) * q_n - e * p_n - r_n
#   Look at the N-th coefficient of the formal power series:
#     e^x * F_n(x) = q_n * (e^x * Ein(x)) - p_n * e^x - r_n   ???
#   WAIT A SECOND!! DOES THAT HOLD AS A FORMAL POWER SERIES IN x?! NO, because A(K; x) = sum (-1)^m x^m / (m!(m+K))
#   has e^x * A(K; x) = sum_{N>=0} x^N/N! * sum_{m=0}^N (-1)^m C(N,m)/(m+K)
#   AND WHAT IS sum_{m=0}^N (-1)^m C(N,m)/(m+K) ?!
#   BY THE BETA FUNCTION IDENTITY (3-LINE INDUCTION ON N!!):
#     sum_{m=0}^N (-1)^m C(N, m) / (m + K) = N! * (K-1)! / (N + K)!  !!!!!
#   OH!! MY!! GOD!! STOP EVERYTHING!!
#   COMPUTE THE EXACT N-TH COEFFICIENT OF  e^x * sum_{m>=0} (-x)^m / m! * R_n(m)  !!
print("\n=== 3. HOLY GRAIL: COMPUTING THE EXACT FINITE DIFFERENCE sum_{m=0}^N (-1)^m C(N,m) R_n(m) !! ===")
# Look at:
#   e * S_n = sum_{N=0}^inf (1 / N!) * sum_{m=0}^N (-1)^m C(N, m) R_n(m)
#   Wait:
#   1) For A(K; x) = sum_{m>=0} (-x)^m / (m! * (m+K)):
#      Coeff of x^N / N! in e^x * A(K; x) is:
#        sum_{m=0}^N (-1)^m C(N, m) / (m + K) = N! (K-1)! / (N + K)!
#      So:
#        e * A(K) = sum_{N=0}^inf (K-1)! / (N + K)! = (K-1)! * sum_{M=K}^inf 1/M!
#                 = (K-1)! * (e - sum_{M=0}^{K-1} 1/M!) !!
#      (THAT PROVES A(K) = (K-1)! - e^(-1) * sum_{M=0}^{K-1} (K-1)!/M! IN TWO LINES!!)
#   2) For B(K; x) = sum_{m>=0} (-x)^m / (m! * (m+K)^2):
#      Coeff of x^N / N! in e^x * B(K; x) is:
#        sum_{m=0}^N (-1)^m C(N, m) / (m + K)^2 = N! (K-1)! / (N + K)! * (H_{N+K} - H_{K-1}) !!
#      WAIT A SECOND!! CHECK THAT IDENTITY!!
for K in range(1, 5):
    for N in range(5):
        lhs = sum(sp.Rational((-1)**m * comb(N, m), (m + K)**2) for m in range(N + 1))
        rhs = sp.Rational(factorial(N) * factorial(K - 1), factorial(N + K)) * (H(N + K) - H(K - 1))
        assert lhs == rhs, f"Mismatch at K={K}, N={N}: {lhs} != {rhs}"
print("EXACT IDENTITY VERIFIED: sum_{m=0}^N (-1)^m C(N,m) / (m+K)^2 = (N!(K-1)!/(N+K)!) * (H_{N+K} - H_{K-1}) !!")
print("SO: e * B(K) = (K-1)! * sum_{M=K}^inf (H_M - H_{K-1}) / M! ")
print("             = (K-1)! * [ (e*Ein(1) - H_{K-1}*e) - sum_{M=0}^{K-1} (H_M - H_{K-1})/M! ] !!")

# NOW SUBSTITUTE INTO R_n(m)!!
#   e * S_n = sum_{N=0}^inf (1/N!) * sum_{m=0}^N (-1)^m C(N, m) R_n(m)
#   AND LOOK AT THE CONSTANT TERM (NO e, NO e*Ein(1)) = -r_n !!
#   -r_n = -sum_{k=0}^n a_{n,k} (n+k)! sum_{M=0}^{n+k} (H_M - H_{n+k})/M!
#          - sum_{k=0}^n b_{n,k} (n+k)! sum_{M=0}^{n+k} 1/M!
#   WAIT A SECOND!! COLLECT BY M = 0, 1, ..., 2n !!
#   WHAT IS THE COEFFICIENT OF 1/M! IN (-r_n) ?!
print("\n=== 4. COEFFICIENT OF 1/M! IN (-r_n) !! ===")
for n in range(1, 6):
    # Compute coeff of 1/M! in:
    #   sum_{k=0}^n [ -a_{n,k} (n+k)! (H_M - H_{n+k}) - b_{n,k} (n+k)! ]  for k such that n+k >= M!
    # Wait: for M <= n, ALL k=0..n satisfy n+k >= M!
    # Wait: what is sum_{k=0}^n [ a_{n,k} (n+k)! H_{n+k} - b_{n,k} (n+k)! ] ? That's p_n!
    # And what is sum_{k=0}^n a_{n,k} (n+k)! ? That's q_n!
    # WAIT: Let's print the EXACT sum over M=0..2n AND check each term M!
    a_k = [comb(n, k)**2 for k in range(n + 1)]
    b_k = [2 * comb(n, k)**2 * (H(k) - H(n - k)) for k in range(n + 1)]
    tot = sp.Rational(0)
    print(f"n={n}:")
    for M in range(2*n + 1):
        cM = sum(-a_k[k] * factorial(n + k) * (H(M) - H(n + k)) - b_k[k] * factorial(n + k)
                 for k in range(n + 1) if n + k >= M)
        term = cM / factorial(M)
        tot += term
        if M <= n + 2 or M == 2*n:
            print(f"   M={M}: cM={cM}, cM/M!={term}")
    print(f"   TOTAL (-r_n) = {tot}  (div by n!? {tot % factorial(n) == 0})")
