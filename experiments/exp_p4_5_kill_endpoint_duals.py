"""
Experiment P4-5: THE ULTIMATE MOMENT OF TRUTH — KILLING THE MARKOV-BERNSTEIN ENDPOINT DUALS
g(1) = g'(1) = ... = g^{(K-1)}(1) = 0 ON M_{d, alpha*d}^{(0)}!!

In P4-4c, we discovered why lambda_max of M_{d, alpha*d}^{(0)} was > 1/d_d:
  Dual #1 was literally 2*g(1) = A(1) - 2*A'(1) + 2*C'(1)  (Markov-Bernstein norm ~ 6.9*d)
  Dual #2 was literally g'(1)                               (Markov-Bernstein norm ~ 70*d^3)
  Dual #3 was literally g''(1)                              (Markov-Bernstein norm ~ d^5)

CRITICAL TEST:
  Impose K exact rational (cleared to integer!) linear constraints:
    g(1) = g'(1) = ... = g^{(K-1)}(1) = 0   (for K = 1, 2, 3, 4, 5)
  on M_{d, alpha*d}^{(0)}!
  NOTE: This subspace ALWAYS contains v_* = (u * (1-u)^{K+1}, 0) with I(v_*) = int_0^1 u(1-u)^K du > 0!
  NOW MEASURE:
    1) The EXACT last successive minimum d_d * lambda_max of the constrained lattice!
       (If d_d * lambda_max < 1/B, that RIGOROUSLY proves gamma != a/b for ALL b <= B!!)
    2) What is the NEW shortest dual vector w_1 of the constrained lattice?!
       Is it just g^{(K)}(1) (norm ~ D^{2K+1}), OR does a NEW hidden dual vector appear
       (e.g. from the u=0 singularity, or from A(1), or from continued fraction convergents of gamma)?!
"""

import math
from fractions import Fraction
import mpmath as mp
import flint

mp.mp.dps = 240


def lcm_upto(n: int) -> int:
    d = 1
    for k in range(1, n + 1):
        d = math.lcm(d, k)
    return d


def primes_up_to(n: int):
    sieve = [True] * (n + 1)
    if n >= 0:
        sieve[0] = False
    if n >= 1:
        sieve[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i, v in enumerate(sieve) if v]


def v_p(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def gregory_coeffs_for_inv_log(K_max: int):
    """
    Exact Taylor expansion of -t / log(1 - t) = sum_{r=0}^{K_max} c_r t^r!
    Note: log(1-t) = -t (1 + t/2 + t^2/3 + ...), so:
      (-t / log(1-t)) * (1 + t/2 + t^2/3 + ...) = 1
    Recurrence: c_0 = 1, c_r = -sum_{j=1}^r c_{r-j} / (j + 1).
    Then for u = 1 - t:
      A(1-t)/t + C(1-t)/log(1-t) = (A(1-t) - C(1-t)*(-t/log(1-t))) / t!
    The coefficient of t^k (k >= 0) in g(1-t) is the coefficient of t^{k+1} in:
      A(1-t) - C(1-t) * (-t / log(1-t))!!
    Check k = 0 (coeff of t^1):
      -A'(1) - (c_0*(-C'(1)) + c_1*C(1)) = -A'(1) + C'(1) + (1/2)*C(1)!
      Wait: c_1 = -1/2, so -( -C'(1) - (1/2)C(1) ) = C'(1) + (1/2)C(1) - A'(1)! EXACT MATCH!!
    """
    c = [Fraction(1)]
    for r in range(1, K_max + 2):
        c.append(-sum(c[r - j] * Fraction(1, j + 1) for j in range(1, r + 1)))
    return c


def endpoint_deriv_rows(a_idx, c_idx, K: int):
    """
    Build exact INTEGER rows enforcing g(1) = g'(1) = ... = g^{(K-1)}(1) = 0!
    For u = 1 - t:
      A(1-t) = sum_{ia, k in a_idx} a_k * sum_{j=0}^k (-1)^j C(k, j) t^j
      C(1-t) * (-t/log(1-t)) = sum_{im, m in c_idx} c_m * sum_{j=0}^m (-1)^j C(m, j) t^j * sum_{r>=0} g_r t^r
    So coeff of t^{p} (p = 1..K) in A(1-t) - C(1-t)*(-t/log(1-t)) is:
      for a_k: (-1)^p * C(k, p)
      for c_m: -sum_{r=0}^p g_r * (-1)^{p-r} * C(m, p-r)
    Clear denominators to get primitive integer rows!
    """
    g_c = gregory_coeffs_for_inv_log(K + 1)
    rows = []
    for p in range(1, K + 1):
        row_f = []
        for k in a_idx:
            val = Fraction((-1) ** p * math.comb(k, p)) if p <= k else Fraction(0)
            row_f.append(val)
        for m in c_idx:
            val = Fraction(0)
            for r in range(p + 1):
                if p - r <= m:
                    val -= g_c[r] * ((-1) ** (p - r) * math.comb(m, p - r))
            row_f.append(val)
        # Clear denominators
        L = 1
        for x in row_f:
            L = math.lcm(L, x.denominator)
        row_int = [int(x * L) for x in row_f]
        g = 0
        for x in row_int:
            g = math.gcd(g, abs(x))
        if g > 1:
            row_int = [x // g for x in row_int]
        rows.append(row_int)
    return rows


def build_constrained_lattice(d: int, D: int, K: int, zero_order: int = 1):
    a_idx = list(range(zero_order, d + 1))
    c_idx = list(range(zero_order, D + 1))
    na, nc = len(a_idx), len(c_idx)
    V = na + nc
    ps = primes_up_to(D + 1)
    rows = [[1] * na + [-1] * nc]
    for p in ps:
        row = [0] * na + [v_p(m + 1, p) for m in c_idx]
        if any(x != 0 for x in row):
            rows.append(row)
    rows.extend(endpoint_deriv_rows(a_idx, c_idx, K))

    L_T = flint.fmpz_mat(V, len(rows), [rows[j][i] for i in range(V) for j in range(len(rows))])
    H, U = L_T.hnf(transform=True)
    basis = [[int(U[i, j]) for j in range(V)] for i in range(V) if all(int(H[i, j]) == 0 for j in range(len(rows)))]
    return a_idx, c_idx, basis


def build_gram_L2_g(a_idx, c_idx, C_0):
    d = max(a_idx)
    D = max(c_idx)
    na, nc = len(a_idx), len(c_idx)
    V = na + nc
    G = mp.matrix(V, V)
    gamma_mp = mp.euler
    H = [mp.mpf(0)]
    for k in range(1, 2 * d + 3):
        H.append(H[-1] + mp.mpf(1) / k)
    B_k = [mp.mpf(0)] * (d + 1)
    for k in range(1, d + 1):
        B_k[k] = B_k[k - 1] - (gamma_mp - H[k - 1] + mp.log(k))
    P_kl = [[mp.mpf(0)] * (d + 1) for _ in range(d + 1)]
    for k in range(1, d + 1):
        for l in range(1, d + 1):
            P_kl[k][l] = P_kl[k - 1][l] + (H[k - 1 + l] - H[k - 1])
    D_m = [mp.mpf(0)] * (D + 1)
    for m in range(1, D + 1):
        D_m[m] = D_m[m - 1] + (m + 1) * mp.log(mp.mpf(m + 1) / m) - 1
    logfact = [mp.mpf(0)] * (d + D + 2)
    for n in range(1, d + D + 2):
        logfact[n] = logfact[n - 1] + mp.log(n)

    for ia, k in enumerate(a_idx):
        for ja, l in enumerate(a_idx):
            G[ia, ja] = P_kl[k][l] + B_k[k] + B_k[l] + C_0
    for ia, k in enumerate(a_idx):
        for jm, m in enumerate(c_idx):
            val = -(logfact[m + k] - logfact[m] - logfact[k]) + D_m[m]
            G[ia, na + jm] = val
            G[na + jm, ia] = val
    for im, m in enumerate(c_idx):
        for jn, n in enumerate(c_idx):
            G[na + im, na + jn] = (
                (m + n + 1) * mp.log(m + n + 1)
                - (m + 1) * mp.log(m + 1)
                - (n + 1) * mp.log(n + 1)
            )
    return G


def main():
    print("=" * 92)
    print("EXPERIMENT P4-5: KILLING ENDPOINT DERIVATIVE DUALS g(1)=...=g^{(K-1)}(1)=0 ON M_{d, alpha*d}")
    print("=" * 92)
    C_0 = mp.log(2 * mp.pi) - mp.mpf('1.5')

    tests = [
        (12, 4, 0), (12, 4, 1), (12, 4, 2), (12, 4, 3), (12, 4, 4),
        (16, 4, 0), (16, 4, 1), (16, 4, 2), (16, 4, 3), (16, 4, 4), (16, 4, 5),
        (16, 5, 3), (16, 5, 4), (16, 5, 5),
    ]

    for d, alpha, K in tests:
        D = alpha * d
        a_idx, c_idx, basis = build_constrained_lattice(d, D, K, zero_order=1)
        R0 = len(basis)
        na = len(a_idx)
        V = na + len(c_idx)
        G_full = build_gram_L2_g(a_idx, c_idx, C_0)
        B_mp = mp.matrix([[mp.mpf(basis[i][j]) for j in range(V)] for i in range(R0)])
        G_lat = B_mp * G_full * B_mp.T
        L_chol = mp.cholesky(G_lat)

        SCALE = 10 ** 65
        M_fmpz = flint.fmpz_mat(R0, R0, [int(mp.nint(L_chol[i, j] * SCALE)) for i in range(R0) for j in range(R0)])
        _, U_tr = M_fmpz.lll(transform=True)
        dd = lcm_upto(d)

        norms = []
        I_nonzero = False
        H_ex = [mp.mpf(0)]
        for k in range(1, d + 1):
            H_ex.append(H_ex[-1] + mp.mpf(1) / k)
        for i in range(R0):
            v = [sum(int(U_tr[i, j]) * basis[j][k] for j in range(R0)) for k in range(V)]
            v_mp = mp.matrix([mp.mpf(x) for x in v])
            nrm = float(mp.sqrt(max((v_mp.T * G_full * v_mp)[0, 0], mp.mpf(0))))
            norms.append(nrm)
            Iv = sum(v[:na]) * mp.euler - mp.fsum(v[ia] * H_ex[k] for ia, k in enumerate(a_idx))
            if abs(Iv) > mp.mpf('1e-100'):
                I_nonzero = True
        norms.sort()

        # Also check shortest dual norm!
        LinvT = (L_chol ** -1).T
        SCALE_D = 10 ** 45
        M_dual = flint.fmpz_mat(R0, R0, [int(mp.nint(LinvT[i, j] * SCALE_D)) for i in range(R0) for j in range(R0)])
        _, U_dual = M_dual.lll(transform=True)
        G_lat_inv = G_lat ** -1
        dn_list = []
        for i in range(min(3, R0)):
            u_mp = mp.matrix([mp.mpf(int(U_dual[i, j])) for j in range(R0)])
            dn_list.append(float(mp.sqrt(max((u_mp.T * G_lat_inv * u_mp)[0, 0], mp.mpf(0)))))
        dn_list.sort()

        # Crucial check: what is the MAXIMUM DENOMINATOR b_bound = floor(1 / (d_d * lambda_max))
        # RIGOROUSLY RULED OUT BY THIS SINGLE FINITE LATTICE?!
        prod_max = dd * norms[-1]
        b_ruled_out = int(1.0 / prod_max) if prod_max < 1.0 else 0
        print(
            f"d={d:2d}, D={D:2d}, K={K}: R0={R0:2d} | "
            f"log(d_d*lam_max)={math.log(prod_max):+8.3f} | "
            f"d_d*lam_max={prod_max:10.3e} | "
            f"b_RULED_OUT={b_ruled_out:8d} | "
            f"min_dual/d_d={dn_list[0]/dd:10.3e} | I!=0:{I_nonzero}"
        )


if __name__ == "__main__":
    main()
