"""
Experiment P4-6: KILLING BOTH ENDPOINTS (u = 0 to order Z0 AND u = 1 to order K)
ON THE UNBALANCED 1D LATTICE M_{d, alpha*d} — TESTING BANASZCZYK TRANSFERENCE
lambda_1(L^*) / (R0 * d_d) -> +infty!!

In P4-5, killing ONLY u = 1 (K=3,4) froze min_dual/d_d because u = 0 still had low-order
coefficients (c_1, a_1) of polynomial dual norm ~ D^5!
Now we kill BOTH:
  - u = 0: a_0 = ... = a_{Z0-1} = 0  AND  c_0 = ... = c_{Z0-1} = 0
  - u = 1: g(1) = g'(1) = ... = g^{(K-1)}(1) = 0
and measure at 320-digit precision:
  1) Exact primal LLL upper bound on d_d * lambda_max(L)
  2) Exact dual LLL estimate of lambda_1(L^*) / d_d
  3) Exact ratio lambda_1(L^*) / (R0 * d_d) (Banaszczyk bound: if > B, rules out ALL b <= B!)
  4) Exact inspection of WHAT the new shortest dual vector w_1 is (is it u=0, u=1,
     an interior functional, or a continued fraction convergent of gamma?!)
"""

import math
from fractions import Fraction
import mpmath as mp
import flint

mp.mp.dps = 320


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
    c = [Fraction(1)]
    for r in range(1, K_max + 2):
        c.append(-sum(c[r - j] * Fraction(1, j + 1) for j in range(1, r + 1)))
    return c


def endpoint_deriv_rows(a_idx, c_idx, K: int):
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


def build_constrained_lattice(d: int, D: int, Z0: int, K: int):
    a_idx = list(range(Z0, d + 1))
    c_idx = list(range(Z0, D + 1))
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
    print("=" * 100)
    print("EXPERIMENT P4-6: KILLING BOTH ENDPOINTS (Z0 at u=0, K at u=1) — BANASZCZYK & DUAL SPECTRUM")
    print("=" * 100)
    C_0 = mp.log(2 * mp.pi) - mp.mpf('1.5')

    tests = [
        # (d, alpha, Z0, K)
        (12, 4, 1, 3),
        (12, 4, 2, 3),
        (12, 4, 3, 3),
        (12, 4, 4, 4),
        (12, 4, 5, 4),
        (12, 4, 6, 4),
        (16, 4, 1, 3),
        (16, 4, 2, 4),
        (16, 4, 4, 4),
        (16, 4, 6, 4),
        (16, 4, 6, 5),
        (16, 4, 8, 5),
        (16, 5, 6, 5),
        (20, 4, 6, 5),
        (20, 4, 8, 6),
    ]

    for d, alpha, Z0, K in tests:
        D = alpha * d
        a_idx, c_idx, basis = build_constrained_lattice(d, D, Z0, K)
        R0 = len(basis)
        na = len(a_idx)
        V = na + len(c_idx)
        if R0 <= 2:
            print(f"d={d}, D={D}, Z0={Z0}, K={K}: R0={R0} too small")
            continue
        G_full = build_gram_L2_g(a_idx, c_idx, C_0)
        B_mp = mp.matrix([[mp.mpf(basis[i][j]) for j in range(V)] for i in range(R0)])
        G_lat = B_mp * G_full * B_mp.T
        L_chol = mp.cholesky(G_lat)

        # Compute exact covolume log(det(G_lat)^{1/2}) / R0!
        log_covol = sum(float(mp.log(L_chol[i, i])) for i in range(R0))
        dd = lcm_upto(d)
        log_dd = math.log(dd)

        # Primal LLL with high scale (adaptively chosen from min diag of L_chol)
        min_log = min(float(mp.log10(L_chol[i, i])) for i in range(R0))
        scale_exp = max(40, int(-min_log) + 50)
        SCALE = 10 ** scale_exp
        M_fmpz = flint.fmpz_mat(R0, R0, [int(mp.nint(L_chol[i, j] * SCALE)) for i in range(R0) for j in range(R0)])
        _, U_tr = M_fmpz.lll(transform=True)

        norms = []
        H_ex = [mp.mpf(0)]
        for k in range(1, d + 1):
            H_ex.append(H_ex[-1] + mp.mpf(1) / k)
        I_nz = 0
        for i in range(R0):
            v = [sum(int(U_tr[i, j]) * basis[j][k] for j in range(R0)) for k in range(V)]
            v_mp = mp.matrix([mp.mpf(x) for x in v])
            nrm = float(mp.sqrt(max((v_mp.T * G_full * v_mp)[0, 0], mp.mpf(0))))
            norms.append(nrm)
            Iv = sum(v[:na]) * mp.euler - mp.fsum(v[ia] * H_ex[k] for ia, k in enumerate(a_idx))
            if abs(Iv) > mp.mpf('1e-120'):
                I_nz += 1
        norms.sort()

        # Dual LLL on LinvT = (L_chol^{-1})^T with adaptive scale!
        LinvT = (L_chol ** -1).T
        min_log_d = min(float(mp.log10(abs(LinvT[i, i]))) for i in range(R0))
        scale_d_exp = max(40, int(-min_log_d) + 50)
        SCALE_D = 10 ** scale_d_exp
        M_dual = flint.fmpz_mat(R0, R0, [int(mp.nint(LinvT[i, j] * SCALE_D)) for i in range(R0) for j in range(R0)])
        _, U_dual = M_dual.lll(transform=True)
        G_lat_inv = G_lat ** -1
        dual_list = []
        for i in range(R0):
            u_int = [int(U_dual[i, j]) for j in range(R0)]
            u_mp = mp.matrix([mp.mpf(x) for x in u_int])
            dn = float(mp.sqrt(max((u_mp.T * G_lat_inv * u_mp)[0, 0], mp.mpf(0))))
            dual_list.append((dn, u_int))
        dual_list.sort(key=lambda x: x[0])

        prod_max = dd * norms[-1]
        b_primal = int(1.0 / prod_max) if prod_max < 1.0 else 0
        min_d_ratio = dual_list[0][0] / dd
        banaszczyk_b = min_d_ratio / R0

        # Check if Dual #1 is proportional to I_on_basis (gamma convergent!)
        I_on_basis = [
            sum(basis[i][:na]) * mp.euler - mp.fsum(basis[i][ia] * H_ex[k] for ia, k in enumerate(a_idx))
            for i in range(R0)
        ]
        u0 = dual_list[0][1]
        rats = [float(u0[i] / I_on_basis[i]) for i in range(R0) if abs(I_on_basis[i]) > mp.mpf('1e-5')]
        spread = (max(rats) - min(rats)) / max(abs(max(rats)), abs(min(rats)), 1e-12) if rats else -1.0

        print(
            f"d={d:2d},D={D:2d},Z0={Z0},K={K} (R0={R0:2d}) | "
            f"covol/R+ld={log_covol/R0 + log_dd:+6.2f} | "
            f"log(dd*lmax)={math.log(prod_max):+7.2f} | "
            f"b_prim={b_primal:10d} | "
            f"dual1/dd={min_d_ratio:10.3e} | "
            f"Banasz={banaszczyk_b:9.2e} | "
            f"w/I_spread={spread:.3e}"
        )


if __name__ == "__main__":
    main()
