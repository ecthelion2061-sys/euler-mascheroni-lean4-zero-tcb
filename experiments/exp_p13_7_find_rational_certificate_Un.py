"""
Phase 13.7 — Finding the Exact Rational Creative-Telescoping Certificate U_n(s) such that:
    P0(n)*W_n(s) + P1(n)*W_{n+1}(s) + P2(n)*W_{n+2}(s) + P3(n)*W_{n+3}(s) == s*U_n(s+1) + U_n(s)
with U_n(s) regular at s = 1 and U_n(1) = 0!

Recall: W_n(s) = (s)_n^2 / (1 - s)_{2n+1}.
Notice W_{n+j}(s) / W_n(s) is a simple rational function of (n, s), so
    LHS(s) = [polynomial in (n, s)] * (s)_n^2 / (1 - s)_{2n+7}!
And what should U_n(s) look like?
Look at the poles of s*U_n(s+1) + U_n(s):
  - U_n(s) can have poles at s = 2, 3, ..., 2n+7 -> denominator (2 - s)_{2n+6} = (1 - s)_{2n+7} / (1 - s)!
  - U_n(s+1) then has poles at s = 1, 2, ..., 2n+6 -> denominator (1 - s)_{2n+6}!
  - Notice s*U_n(s+1) + U_n(s) has denominator (1 - s)_{2n+7} — EXACT MATCH!!
  - And U_n(s) has numerator (s - 1) * (s)_{n}^2 * B(n, s) —Wait: (s)_{n}^2 vanishes at s = 0, -1, ..., -(n-1);
    at s+1, (s+1)_n^2 vanishes at s = -1, ..., -n, so s*(s+1)_n^2 = (s)_{n+1}*(s+1)_n vanishes at s = 0, -1, ..., -n!
  - Let's solve U_n(s) = A(n, s) * (s)_n^2 / (2 - s)_{2n+6} (or with (1-s) factor) directly!
"""
import sympy as sp

n, s = sp.symbols("n s")

P0 = -(n + 1)**2 * (2187*n**4 + 20304*n**3 + 69840*n**2 + 105168*n + 58246)
P1 = 3 * (39366*n**7 + 509814*n**6 + 2762424*n**5 + 8092143*n**4 + 13780932*n**3 + 13556393*n**2 + 7056316*n + 1469568)
P2 = -3 * (531441*n**8 + 8122518*n**7 + 53356239*n**6 + 196275096*n**5 + 440818803*n**4 + 616242474*n**3 + 520253571*n**2 + 240006540*n + 45477494)
P3 = 4 * (2*n + 5)**2 * (2187*n**4 + 11556*n**3 + 22050*n**2 + 17652*n + 4801)

# Write LHS / W_n(s) = Num(n, s) / prod_{j=1}^6 (2n + 1 + j - s)
# Specifically:
#   W_{n+1}/W_n = (s+n)^2 / ((2n+2-s)(2n+3-s))
#   W_{n+2}/W_n = (s+n)^2 (s+n+1)^2 / ((2n+2-s)(2n+3-s)(2n+4-s)(2n+5-s))
#   W_{n+3}/W_n = (s+n)^2 (s+n+1)^2 (s+n+2)^2 / prod_{j=2}^7 (2n+j-s)
D1 = (2*n + 2 - s) * (2*n + 3 - s)
D2 = (2*n + 4 - s) * (2*n + 5 - s)
D3 = (2*n + 6 - s) * (2*n + 7 - s)

# LHS = L_poly(n, s) * (s)_n^2 / (1 - s)_{2n+7}
L_poly = sp.expand(
    P0 * D1 * D2 * D3
    + P1 * (s + n)**2 * D2 * D3
    + P2 * (s + n)**2 * (s + n + 1)**2 * D3
    + P3 * (s + n)**2 * (s + n + 1)**2 * (s + n + 2)**2
)
print(f"deg_s(L_poly) = {sp.degree(L_poly, s)}, deg_n(L_poly) = {sp.degree(L_poly, n)}", flush=True)

# Now try ansatz: U_n(s) = (s - 1) * B(n, s) * (s)_n^2 / (1 - s)_{2n+7}
# Wait: then U_n(s) = -B(n, s) * (s)_n^2 / (2 - s)_{2n+6} (regular at s=1! And if (s-1) appears TWICE -> U_n(1)=0!)
# Let's check what s*U_n(s+1) + U_n(s) looks like if U_n(s) = B(n, s) * (s)_n^2 / (1 - s)_{2n+6}!
# Wait:
#   (s+1)_n / (s)_n = (s + n) / s
#   (1 - (s+1))_{2n+6} = (-s) * (1 - s)_{2n+5} -> NO! (1 - s - 1)_{2n+6} = (-s)(1-s)...(2n+5-s) = (-s) * (1-s)_{2n+5}!
#   SO if U_n(s) = B(n, s) * (s)_n^2 / (1 - s)_{2n+6}, then:
#     s * U_n(s+1) = s * B(n, s+1) * ((s+n)^2 / s^2) * (s)_n^2 / ((-s) * (1-s)_{2n+5})  <-- pole at s=0!
#   To cancel s^2 in denominator, we need U_n(s) to have (s)_n^2 / (2 - s)_{2n+5} or (s-1)^2!
#   WAIT: check U_n(s) = B(n, s) * (s-1)^2 * (s)_n^2 / (1 - s)_{2n+7}!!
#   Compute U_n(s+1):
#     (s)^2 * (s+1)_n^2 / (-s * (1-s)_{2n+6}) = -s * (s+n)^2 * (s)_n^2 / (s^2 * (1-s)_{2n+6}) <-- still 1/s!
#   WAIT: multiply by s: s * U_n(s+1) = -(s+n)^2 * B(n, s+1) * (s)_n^2 / (1 - s)_{2n+6}!!
#   OH!! NO POLE AT s = 0!!
#   CHECK THAT AGAIN!!
#     Let U_n(s) = B(n, s) * (s - 1)^2 * (s)_n^2 / (1 - s)_{2n+7}
#               = -B(n, s) * (s - 1) * (s)_n^2 / (2 - s)_{2n+6}  (ZERO at s = 1 AND regular at s = 1!!)
#     Then:
#       U_n(s+1) = B(n, s+1) * s^2 * ((s+n)^2 / s^2) * (s)_n^2 / ((-s) * (1 - s)_{2n+6})
#                = -B(n, s+1) * (s+n)^2 * (s)_n^2 / (s * (1 - s)_{2n+6})
#       s * U_n(s+1) = -B(n, s+1) * (s+n)^2 * (2n + 7 - s) * (s)_n^2 / (1 - s)_{2n+7}!!
#     AND:
#       U_n(s) = B(n, s) * (s - 1)^2 * (s)_n^2 / (1 - s)_{2n+7}!!
#   THEREFORE, s*U_n(s+1) + U_n(s) == LHS(s) IS EQUIVALENT TO THE SINGLE POLYNOMIAL EQUATION:
#     B(n, s) * (s - 1)^2 - B(n, s + 1) * (s + n)^2 * (2*n + 7 - s) == L_poly(n, s)!!
#   CHECK DEGREE IN s: if deg_s(B) = d, LHS has deg d + 3 (since (s+n)^2*(2n+7-s) has deg 3)!
#   And deg_s(L_poly) = 6 -> TRY deg_s(B) = 3, 4, 5!!

for deg_s in [3, 4, 5, 6]:
    # Solve for B(n, s) = sum_{j=0}^{deg_s} c_j(n) * s^j at symbolic n!
    cs = [sp.Symbol(f"c{j}") for j in range(deg_s + 1)]
    B_s = sum(cs[j] * s**j for j in range(deg_s + 1))
    B_s1 = sum(cs[j] * (s + 1)**j for j in range(deg_s + 1))
    eq_poly = sp.Poly(sp.expand(B_s * (s - 1)**2 - B_s1 * (s + n)**2 * (2*n + 7 - s) - L_poly), s)
    eqs = eq_poly.all_coeffs()
    sol = sp.solve(eqs, cs)
    if sol:
        print(f"\n*** JACKPOT!! EXACT RATIONAL CERTIFICATE B(n, s) FOUND AT deg_s = {deg_s}!! ***", flush=True)
        for j in range(deg_s + 1):
            print(f"  c_{j}(n) = {sp.factor(sol[cs[j]])}", flush=True)
        # Double-check the exact polynomial identity!
        B_sol = sum(sol[cs[j]] * s**j for j in range(deg_s + 1))
        B_sol1 = sum(sol[cs[j]] * (s + 1)**j for j in range(deg_s + 1))
        diff = sp.simplify(B_sol * (s - 1)**2 - B_sol1 * (s + n)**2 * (2*n + 7 - s) - L_poly)
        print(f"  Exact symbolic residual (must be 0): {diff}", flush=True)
        break
    else:
        print(f"  deg_s = {deg_s}: no solution", flush=True)
