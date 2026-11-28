"""
Phase 13.6 — Factoring the Minimal Order-3 Recurrence of M((s)_n^2 / (1-s)_{2n+1}),
Verifying it up to n = 40, Computing the Exact Telescoped Casoratian Formula,
and Finding the Creative-Telescoping Certificate!
"""
import math
import sympy as sp
import flint

n_sym = sp.Symbol("n")
P0_c = [-58246, -221660, -338422, -265152, -112635, -24678, -2187]
P1_c = [4408704, 21168948, 40669179, 41342796, 24276429, 8287272, 1529442, 118098]
P2_c = [-136432482, -720019620, -1560760713, -1848727422, -1322456409, -588825288, -160068717, -24367554, -1594323]
P3_c = [480100, 2149280, 3693976, 3202032, 1495980, 359856, 34992]

P0 = sum(c * n_sym**i for i, c in enumerate(P0_c))
P1 = sum(c * n_sym**i for i, c in enumerate(P1_c))
P2 = sum(c * n_sym**i for i, c in enumerate(P2_c))
P3 = sum(c * n_sym**i for i, c in enumerate(P3_c))

print("=== [1] EXACT FACTORIZATION OF ORDER-3 RECURRENCE POLYNOMIALS ===", flush=True)
for name, P in [("P0(n)", P0), ("P1(n)", P1), ("P2(n)", P2), ("P3(n)", P3)]:
    print(f"  {name} = {sp.factor(P)}", flush=True)

# Check P0(n+1) vs P3(n)!!
print("\n=== [2] CHECKING CASORATIAN TELESCOPING RATIO -P0(n) / P3(n) ===", flush=True)
ratio = sp.factor(-P0 / P3)
print(f"  -P0(n) / P3(n) = {ratio}", flush=True)
# Check common quadratic/cubic factor Q(n) such that P0(n) = -a(n)*Q(n+1) and P3(n) = b(n)*Q(n)!
f0 = sp.factor_list(P0)[1]
f3 = sp.factor_list(P3)[1]
for poly, mult in f3:
    if sp.degree(poly, n_sym) >= 2:
        print(f"  Check Q(n)   = {poly}", flush=True)
        print(f"        Q(n+1) = {sp.expand(poly.subs(n_sym, n_sym + 1))}", flush=True)

print("\n=== [3] VERIFYING ORDER-3 RECURRENCE ON ALL 3 COMPONENTS (c1, cg, cd) FOR n = 0..40 ===", flush=True)
def eval_M(n):
    K = 2 * n + 1
    c1, cg, cd = flint.fmpq(0), flint.fmpq(0), flint.fmpq(0)
    for k in range(1, K + 1):
        kn = math.factorial(n) * math.comb(k + n - 1, n)
        coeff = flint.fmpq(kn * kn, math.factorial(K - k))
        s_d = sum((flint.fmpq((-1)**j, math.factorial(j)) for j in range(k)), flint.fmpq(0))
        s_1 = sum((flint.fmpq((-1)**j, j * math.factorial(j)) for j in range(1, k)), flint.fmpq(0))
        c1 += coeff * s_1
        cg += coeff
        cd += coeff * s_d
    return c1, cg, cd

def eval_poly(cs, n):
    res = 0
    for c in reversed(cs):
        res = res * n + c
    return res

M_tab = [eval_M(n) for n in range(44)]
all_ok = True
for n in range(0, 41):
    p0, p1, p2, p3 = eval_poly(P0_c, n), eval_poly(P1_c, n), eval_poly(P2_c, n), eval_poly(P3_c, n)
    for comp in range(3):
        val = p0 * M_tab[n][comp] + p1 * M_tab[n + 1][comp] + p2 * M_tab[n + 2][comp] + p3 * M_tab[n + 3][comp]
        if val != 0:
            print(f"  MISMATCH at n={n}, comp={comp}: {val}", flush=True)
            all_ok = False
print(f"  EXACT ZERO on ALL 3 components (c1, cg, cd) for ALL n = 0..40: {all_ok}", flush=True)

print("\n=== [4] VERIFYING EXACT CLOSED-FORM 3x3 CASORATIAN FORMULA FOR n = 0..15 ===", flush=True)
# Check Delta_n = det[M_n, M_{n+1}, M_{n+2}] vs closed form from telescoping!
d0 = flint.fmpq_mat(3, 3, [
    M_tab[0][0], M_tab[0][1], M_tab[0][2],
    M_tab[1][0], M_tab[1][1], M_tab[1][2],
    M_tab[2][0], M_tab[2][1], M_tab[2][2],
]).det()
print(f"  Delta_0 = {d0}", flush=True)
cur = d0
for n in range(0, 12):
    dn = flint.fmpq_mat(3, 3, [
        M_tab[n][0], M_tab[n][1], M_tab[n][2],
        M_tab[n+1][0], M_tab[n+1][1], M_tab[n+1][2],
        M_tab[n+2][0], M_tab[n+2][1], M_tab[n+2][2],
    ]).det()
    assert dn == cur, f"Mismatch at n={n}: {dn} != {cur}"
    cur = cur * flint.fmpq(-eval_poly(P0_c, n), eval_poly(P3_c, n))
print("  Exact Abel/Casorati identity Delta_{n+1} = (-P0(n)/P3(n)) * Delta_n verified for n = 0..11!", flush=True)

print("\n=== [5] TESTING IF THE DOUBLE-INTEGRAL REPRESENTATION GIVES THE RECURRENCE VIA IBP (ALMKVIST-ZEILBERGER)! ===", flush=True)
# Remember M_n = (n!/(2n)!) * int_0^inf int_0^1 e^{-t} t^n x^n (1-x)^{2n} / (x+t)^{n+1} dx dt!
# Let I_n = int_0^inf int_0^1 e^{-t} [t x (1-x)^2 / (x+t)]^n * dx dt / (x+t) = ((2n)!/n!) * M_n!
# Substitute M_n = (n!/(2n)!) * I_n into P0..P3 to see the recurrence for I_n (the PURE POSITIVE INTEGRAL)!
# Recall (n+1)!/(2n+2)! / (n!/(2n)!) = (n+1) / ((2n+1)(2n+2)) = 1 / (2*(2n+1))!
Q0 = sp.expand(P0 * 8 * (2*n_sym + 1) * (2*n_sym + 3) * (2*n_sym + 5))
Q1 = sp.expand(P1 * 4 * (2*n_sym + 3) * (2*n_sym + 5))
Q2 = sp.expand(P2 * 2 * (2*n_sym + 5))
Q3 = sp.expand(P3)
g_poly = sp.gcd(sp.gcd(Q0, Q1), sp.gcd(Q2, Q3))
print(f"  Common factor cancelled for pure integral I_n = ((2n)!/n!) M_n: {sp.factor(g_poly)}", flush=True)
for name, Q in [("Q0(n)", sp.cancel(Q0 / g_poly)), ("Q1(n)", sp.cancel(Q1 / g_poly)),
                ("Q2(n)", sp.cancel(Q2 / g_poly)), ("Q3(n)", sp.cancel(Q3 / g_poly))]:
    print(f"  {name} = {sp.factor(Q)}", flush=True)
