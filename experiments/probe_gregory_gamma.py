"""
CRITICAL PROBE: The compact-support strictly-positive measure d nu(u) on [0, 1]
whose EXACT moments are:
    mu_n = int_0^1 u^n d nu(u) = gamma - sum_{k=1}^n |G_k| / k   (PURE Q + gamma, NO logs!)

Check:
1. Unshifted Hankel det_{0<=i,j<n} [X - S_{i+j}] (linear form A_n X - B_n > 0 at X=gamma!)
2. Shifted Hankel det_{0<=i,j<n} [X - S_{a+i+j}] for a = 0, n, 2n, 3n
3. Exact denominator factorization (prime-by-prime v_p) to see whether n! cancels like in |G_n|!
4. Also test generalized Gregory / Cauchy measures:
   - Ser / Catalan / Mascheroni variants: gamma = sum_{n=1}^inf |G_n|/n,
     and Blagouchine shifted series gamma = 1 - sum_{n=1}^inf |G_n|/(n(n+1))? Wait: check!
     Since 1/(n(n+1)) = 1/n - 1/(n+1), sum |G_n|/(n+1) = 1 - ln 2 -> no, that brings ln 2!
   - What about int_0^1 u^n d nu_p(u) for higher powers or modified weights?
"""
import math
from fractions import Fraction
import sympy as sp
import mpmath as mp

mp.mp.dps = 180
GAMMA = mp.euler


def bareiss_det_int(mat):
    n = len(mat)
    if n == 0:
        return 1
    A = [row[:] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap_row = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if swap_row is None:
                return 0
            A[k], A[swap_row] = A[swap_row], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, n):
                A[i][j] = (pivot * A[i][j] - aik * A[k][j]) // prev_pivot
            A[i][k] = 0
        prev_pivot = pivot
    return sign * A[n - 1][n - 1]


def det_rat_matrix(M_frac):
    n = len(M_frac)
    row_lcms = []
    int_mat = []
    for i in range(n):
        L = 1
        for x in M_frac[i]:
            L = math.lcm(L, x.denominator)
        row_lcms.append(L)
        int_mat.append([int(x * L) for x in M_frac[i]])
    d_int = bareiss_det_int(int_mat)
    denom = 1
    for L in row_lcms:
        denom *= L
    return Fraction(d_int, denom)


# Precompute |G_k| and S_m = sum_{k=1}^m |G_k| / k
NMAX = 120
G = [Fraction(0)] * (NMAX + 1)
G[0] = Fraction(1)
for n in range(1, NMAX + 1):
    s = Fraction(0)
    for k in range(n):
        s += G[k] * Fraction((-1) ** (n - k), n - k + 1)
    G[n] = -s
absG = [abs(x) for x in G]

S = [Fraction(0)] * (NMAX + 1)
for m in range(1, NMAX + 1):
    S[m] = S[m - 1] + absG[m] / m

print(f"Check S_40 vs gamma: error = {mp.nstr(abs(GAMMA - mp.mpf(S[40].numerator)/mp.mpf(S[40].denominator)), 6)}", flush=True)


def test_gregory_hankel(a_fn, label):
    print("\n" + "=" * 80, flush=True)
    print(f"GREGORY-GAMMA POSITIVE MEASURE HANKEL: {label}", flush=True)
    print("=" * 80, flush=True)
    for n in [2, 3, 4, 5, 6, 8, 10, 12, 14, 16]:
        a = a_fn(n)
        if a + 2 * n > NMAX:
            break
        # M(X)_{ij} = X - S[a + i + j]
        # Rank-1 in X -> det(M(X)) = d0 + (d1 - d0) * X = A_n * X - B_n
        M0 = [[-S[a + i + j] for j in range(n)] for i in range(n)]
        M1 = [[Fraction(1) - S[a + i + j] for j in range(n)] for i in range(n)]
        d0 = det_rat_matrix(M0)
        d1 = det_rat_matrix(M1)
        A_n = d1 - d0  # coeff of gamma
        B_n = -d0      # constant term so det = A_n * gamma - B_n
        # Clear denominator of (A_n, B_n)
        L = math.lcm(A_n.denominator, B_n.denominator)
        a_int = int(A_n * L)
        b_int = int(B_n * L)
        g = math.gcd(abs(a_int), abs(b_int))
        a_prim = a_int // g
        b_prim = b_int // g
        cont = Fraction(g, L)
        # Ensure positive sign at gamma
        val_prim = mp.mpf(a_prim) * GAMMA - mp.mpf(b_prim)
        if val_prim < 0:
            a_prim, b_prim = -a_prim, -b_prim
            val_prim = -val_prim
        val_det = val_prim * (mp.mpf(cont.numerator) / mp.mpf(cont.denominator))
        log_det = float(mp.log(val_det))
        log_inv_cont = float(mp.log(mp.mpf(cont.denominator)) - mp.log(mp.mpf(cont.numerator)))
        log_prim = float(mp.log(val_prim))
        log_a_prim = float(mp.log(abs(mp.mpf(a_prim)))) if a_prim != 0 else float("-inf")
        # Linear form irrationality measure delta = -1 - log|val_prim / a_prim| / log|a_prim|
        # Wait: |a_prim * gamma - b_prim| < 1  <=>  log_prim < 0 !!
        # Note: since deg = 1 in gamma, ANY log_prim < 0 (even -c*n, let alone -c*n^2!) proves gamma IRRATIONAL!
        print(f"n={n:2d} a={a:2d} | log(det)={log_det:9.3f} (/{n}^2={log_det/(n*n):+.4f}) | "
              f"log(1/cont)={log_inv_cont:9.3f} (/{n}^2={log_inv_cont/(n*n):+.4f}) | "
              f"log|a_p*g-b_p|={log_prim:9.3f} (/{n}^2={log_prim/(n*n):+.4f}) | "
              f"log|a_p|={log_a_prim:8.2f}", flush=True)


test_gregory_hankel(lambda n: 0, "a = 0")
test_gregory_hankel(lambda n: n, "a = n")
test_gregory_hankel(lambda n: 2 * n, "a = 2n")

# Also inspect prime factorization of content at n=8, a=0
print("\n=== Prime factorization of denominator of (A_n, B_n) at n=8, a=0 ===", flush=True)
n = 8
M0 = [[-S[i + j] for j in range(n)] for i in range(n)]
M1 = [[Fraction(1) - S[i + j] for j in range(n)] for i in range(n)]
d0 = det_rat_matrix(M0)
d1 = det_rat_matrix(M1)
A_n = d1 - d0
B_n = -d0
L = math.lcm(A_n.denominator, B_n.denominator)
a_int = int(A_n * L)
b_int = int(B_n * L)
g = math.gcd(abs(a_int), abs(b_int))
print("A_8 =", A_n)
print("content = g/L, factor(L/g) =", sp.factorint(L // g))
print("factor(g) =", sp.factorint(g))
print("factor(A_8.denominator) =", sp.factorint(A_n.denominator))
print("factor(A_8.numerator) =", sp.factorint(abs(A_n.numerator)))
