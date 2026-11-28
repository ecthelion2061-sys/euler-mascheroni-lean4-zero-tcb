"""
Experiment P4-4b: 180-Digit High-Precision Inspection of the Shortest Dual Vectors w_1, w_2, w_3
of M_{d, alpha*d}^{(0)}!

WAIT A SECOND! In P4-4 (d=8, D=24), we saw:
  SHORTEST DUAL VECTORS ||w||_* / d_8 = [0.0496, 18.8864, 342.2319, 431.8013]!!
  AND 18.8864 is suspiciously close to 19 (convergent 11/19 of gamma)!!
  AND what is w_1 (norm 0.0496 * 840 = 41.7)?!

Let's bump precision to 180 digits, run d=8, 10, 12, 14, 16 with alpha=3, 4,
and IDENTIFY EVERY SHORT DUAL VECTOR w_1, w_2, w_3 EXPLICITLY by evaluating w_i
on test lattice vectors and comparing against:
  - endpoint derivatives a_1, c_1, a_2, c_2, A(1), A'(1), C'(1)
  - rational approximations p/q to gamma: q * d_d * (A(1) * (p/q) - sum a_k H_k)!!
"""

import math
from fractions import Fraction
import mpmath as mp
import flint

mp.mp.dps = 180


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


def build_lattice_basis_M0(d: int, D: int, zero_order: int = 1):
    """
    Z-basis for M_{d, D} with a_0=..=a_{zero_order-1}=0 and c_0=..=c_{zero_order-1}=0.
    Variables: a_{zero_order}..a_d, c_{zero_order}..c_D.
    """
    a_idx = list(range(zero_order, d + 1))
    c_idx = list(range(zero_order, D + 1))
    na = len(a_idx)
    nc = len(c_idx)
    V = na + nc
    ps = primes_up_to(D + 1)
    rows = []
    # A(1) - C(1) = 0
    rows.append([1] * na + [-1] * nc)
    # Prime log constraints: sum c_m v_p(m+1) = 0
    for p in ps:
        row = [0] * na + [v_p(m + 1, p) for m in c_idx]
        if any(x != 0 for x in row):
            rows.append(row)

    L_T = flint.fmpz_mat(V, len(rows), [rows[j][i] for i in range(V) for j in range(len(rows))])
    H, U = L_T.hnf(transform=True)
    basis = []
    for i in range(V):
        if all(int(H[i, j]) == 0 for j in range(len(rows))):
            basis.append([int(U[i, j]) for j in range(V)])
    return a_idx, c_idx, basis


def build_gram_L2_g(a_idx, c_idx):
    d = max(a_idx)
    D = max(c_idx)
    na = len(a_idx)
    nc = len(c_idx)
    V = na + nc
    G = mp.matrix(V, V)

    gamma_mp = mp.euler
    H = [mp.mpf(0)]
    for k in range(1, 2 * d + 3):
        H.append(H[-1] + mp.mpf(1) / k)

    def chi_sq(t):
        if t < mp.mpf('1e-18'):
            t2 = t * t
            return (mp.mpf('0.5') - t / 12 + t2 * t / 720) ** 2 * mp.exp(-t)
        return (1 / (1 - mp.exp(-t)) - 1 / t) ** 2 * mp.exp(-t)

    C_0 = mp.quad(chi_sq, [0, 1, 10, 40, mp.inf])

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


def identify_dual_functional(w_on_basis, basis, a_idx, c_idx, dd):
    """
    Given integer values w_on_basis[i] = w(basis[i]) for i=0..R0-1, check if w is:
      1) A linear combination of A(1) and d_d * sum a_k H_k (i.e. a rational approx p/q to gamma!!),
         specifically w(v) = P * A(1) - Q * (d_d * sum a_k H_k)  => p/q = P / (Q * d_d)!!
      2) Or a simple coordinate functional (like a_1, c_1, A(1), A'(1), etc.)!
    """
    R0 = len(basis)
    na = len(a_idx)
    d = max(a_idx)
    H_exact = [Fraction(0)]
    for k in range(1, d + 1):
        H_exact.append(H_exact[-1] + Fraction(1, k))

    # Build 2 columns on basis: col1 = A(1), col2 = d_d * sum a_k H_k (both EXACT integers!)
    col_A1 = [sum(basis[i][:na]) for i in range(R0)]
    col_H = [int(dd * sum(basis[i][ia] * H_exact[k] for ia, k in enumerate(a_idx))) for i in range(R0)]

    # Solve P * col_A1[i] - Q * col_H[i] == w_on_basis[i] on first 2 linearly independent rows!
    for i1 in range(R0):
        for i2 in range(i1 + 1, R0):
            det = col_A1[i1] * (-col_H[i2]) - (-col_H[i1]) * col_A1[i2]
            if det != 0:
                P = Fraction(w_on_basis[i1] * (-col_H[i2]) - (-col_H[i1]) * w_on_basis[i2], det)
                Q = Fraction(col_A1[i1] * w_on_basis[i2] - w_on_basis[i1] * col_A1[i2], det)
                if all(P * col_A1[i] - Q * col_H[i] == w_on_basis[i] for i in range(R0)):
                    # Exact match to gamma functional!
                    # w(v) = Q * d_d * ( (P / (Q*d_d)) * A(1) - sum a_k H_k )
                    if Q != 0:
                        r_approx = P / (Q * dd)
                        err = abs(float(mp.mpf(r_approx.numerator) / mp.mpf(r_approx.denominator) - mp.euler))
                        return f"EXACT GAMMA-APPROX FUNCTIONAL! Q={Q}, p/q={r_approx.numerator}/{r_approx.denominator} (err={err:.3e})"
                    else:
                        return f"EXACT A(1) FUNCTIONAL! {P} * A(1)"
                break
        else:
            continue
        break

    # Check if it's a pure coordinate a_k or c_m (or linear comb of low coords)
    for ia, k in enumerate(a_idx[:3]):
        col = [basis[i][ia] for i in range(R0)]
        for c in [-2, -1, 1, 2]:
            if all(w_on_basis[i] == c * col[i] for i in range(R0)):
                return f"PURE COORD {c}*a_{k}"
    for jm, m in enumerate(c_idx[:3]):
        col = [basis[i][na + jm] for i in range(R0)]
        for c in [-2, -1, 1, 2]:
            if all(w_on_basis[i] == c * col[i] for i in range(R0)):
                return f"PURE COORD {c}*c_{m}"

    # Check if w(v) = c1 * a_min + c2 * c_min
    c1_col = [basis[i][0] for i in range(R0)]
    c2_col = [basis[i][na] for i in range(R0)]
    for i1 in range(R0):
        for i2 in range(i1 + 1, R0):
            det = c1_col[i1] * c2_col[i2] - c2_col[i1] * c1_col[i2]
            if det != 0:
                u1 = Fraction(w_on_basis[i1] * c2_col[i2] - c2_col[i1] * w_on_basis[i2], det)
                u2 = Fraction(c1_col[i1] * w_on_basis[i2] - w_on_basis[i1] * c1_col[i2], det)
                if all(u1 * c1_col[i] + u2 * c2_col[i] == w_on_basis[i] for i in range(R0)):
                    return f"LOW-COORD COMB: ({u1})*a_{a_idx[0]} + ({u2})*c_{c_idx[0]}"
                break
        else:
            continue
        break

    return f"OTHER (first 6 vals on basis: {w_on_basis[:6]})"


def run_case(d, alpha, zero_order=1):
    D = alpha * d
    a_idx, c_idx, basis = build_lattice_basis_M0(d, D, zero_order=zero_order)
    R0 = len(basis)
    V = len(a_idx) + len(c_idx)
    G_full = build_gram_L2_g(a_idx, c_idx)
    B_mp = mp.matrix([[mp.mpf(basis[i][j]) for j in range(V)] for i in range(R0)])
    G_lat = B_mp * G_full * B_mp.T
    L_chol = mp.cholesky(G_lat)

    # Primal LLL
    SCALE = 10 ** 45
    M_fmpz = flint.fmpz_mat(R0, R0, [int(mp.nint(L_chol[i, j] * SCALE)) for i in range(R0) for j in range(R0)])
    _, U_tr = M_fmpz.lll(transform=True)

    dd = lcm_upto(d)
    norms = []
    for i in range(R0):
        v = [sum(int(U_tr[i, j]) * basis[j][k] for j in range(R0)) for k in range(V)]
        v_mp = mp.matrix([mp.mpf(x) for x in v])
        nrm = mp.sqrt(max((v_mp.T * G_full * v_mp)[0, 0], mp.mpf(0)))
        norms.append(float(nrm))
    norms.sort()

    # Dual LLL on LinvT = (L_chol^{-1})^T!
    LinvT = (L_chol ** -1).T
    SCALE_D = 10 ** 30
    M_dual = flint.fmpz_mat(R0, R0, [int(mp.nint(LinvT[i, j] * SCALE_D)) for i in range(R0) for j in range(R0)])
    _, U_dual = M_dual.lll(transform=True)
    G_lat_inv = G_lat ** -1

    dual_info = []
    for i in range(R0):
        u_int = [int(U_dual[i, j]) for j in range(R0)]
        u_mp = mp.matrix([mp.mpf(x) for x in u_int])
        dn = float(mp.sqrt(max((u_mp.T * G_lat_inv * u_mp)[0, 0], mp.mpf(0))))
        dual_info.append((dn, u_int))
    dual_info.sort(key=lambda x: x[0])

    print(f"\n=== d={d}, D={D} (alpha={alpha}), zero_order={zero_order}, R0={R0}, d_d={dd} (log={math.log(dd):.3f}) ===")
    print(f"  Primal max 4 log(d_d*||g||): {[round(math.log(dd*x), 3) for x in norms[-4:]]}")
    print(f"  ACTUAL d_d * lambda_max <= {dd * norms[-1]:.6e}")
    for rank_i in range(min(4, R0)):
        dn, u_int = dual_info[rank_i]
        ident = identify_dual_functional(u_int, basis, a_idx, c_idx, dd)
        print(f"  Dual #{rank_i+1}: ||w||_* = {dn:.4e} (||w||_*/d_d = {dn/dd:.5f}) --> {ident}")


def main():
    print("=" * 90)
    print("EXPERIMENT P4-4b: 180-DIGIT ANATOMY OF SHORTEST DUAL VECTORS OF M_{d, alpha*d}^{(0)}")
    print("=" * 90)
    for d, alpha, zo in [
        (8, 3, 1),
        (8, 4, 1),
        (10, 4, 1),
        (12, 4, 1),
        (14, 4, 1),
        (16, 4, 1),
        (12, 4, 2),  # What if we kill a_1=c_1=0 too?!
        (16, 4, 2),
    ]:
        run_case(d, alpha, zero_order=zo)


if __name__ == "__main__":
    main()
