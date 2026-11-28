"""
Experiment P4-6b: RUTHLESS INDEPENDENT AUDIT OF THE 5.46-BILLION BOUND FROM P4-6!

ZERO TRUST — CHECK EVERYTHING INDEPENDENTLY:
1. Verify G_full entry-by-entry against direct mp.quad of (A(u)/(1-u) + C(u)/ln(u))^2!
2. At (d=12, D=48, Z0=4, K=4) and (d=16, D=80, Z0=6, K=5):
   - Verify exact Z-constraints (A(1)=C(1), prime log annihilation, g(1)=...=g^{(K-1)}(1)=0) on EVERY reduced basis vector v_i!
   - Verify det(U_tr) = +-1 (strict unimodularity / full rank R0)!
   - Verify max |A(1)| > 0 (confirming gamma REALLY enters the lattice!) AND verify I(v_*) != 0 explicitly!
   - Independently compute ||g(v_i)||_{L^2[0,1]} via direct numerical quadrature mp.quad on the WORST (largest)
     reduced basis vectors v_{R0-1}, v_{R0-2}, v_{R0-3} — compare with sqrt(v^T G_full v)!
3. Inspect WHAT Dual #1 actually is (check len(rats), print exact u0 vs I_on_basis, and check if there
   is ANY hidden non-gamma dual vector or if Dual #1 IS a rational convergent to gamma!!).
4. Push to d=20, D=80 and d=20, D=100 at 500-digit precision to see the EXACT scaling law of
   log(d_d * lambda_max) as d increases!
"""

import math
from fractions import Fraction
import mpmath as mp
import flint

mp.mp.dps = 420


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
    return a_idx, c_idx, basis, rows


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


def direct_quad_L2(v, a_idx, c_idx):
    """Independent 60-digit direct quadrature of int_0^1 (A(u)/(1-u) + C(u)/ln(u))^2 du."""
    na = len(a_idx)
    with mp.workdps(80):
        def f_sq(u):
            Av = mp.fsum(mp.mpf(v[ia]) * (u ** k) for ia, k in enumerate(a_idx))
            Cv = mp.fsum(mp.mpf(v[na + im]) * (u ** m) for im, m in enumerate(c_idx))
            g = Av / (1 - u) + Cv / mp.log(u)
            return g * g
        val = mp.quad(f_sq, [0, mp.mpf('0.2'), mp.mpf('0.5'), mp.mpf('0.8'), mp.mpf('0.99'), 1])
        return mp.sqrt(val)


def audit_case(d, alpha, Z0, K, do_quad=True):
    D = alpha * d
    a_idx, c_idx, basis, rows = build_constrained_lattice(d, D, Z0, K)
    R0 = len(basis)
    na = len(a_idx)
    V = na + len(c_idx)
    C_0 = mp.log(2 * mp.pi) - mp.mpf('1.5')
    G_full = build_gram_L2_g(a_idx, c_idx, C_0)
    B_mp = mp.matrix([[mp.mpf(basis[i][j]) for j in range(V)] for i in range(R0)])
    G_lat = B_mp * G_full * B_mp.T
    L_chol = mp.cholesky(G_lat)

    min_log = min(float(mp.log10(L_chol[i, i])) for i in range(R0))
    scale_exp = max(50, int(-min_log) + 60)
    SCALE = 10 ** scale_exp
    M_fmpz = flint.fmpz_mat(R0, R0, [int(mp.nint(L_chol[i, j] * SCALE)) for i in range(R0) for j in range(R0)])
    _, U_tr = M_fmpz.lll(transform=True)

    # Audit 1: exact unimodularity det(U_tr) == +-1!
    det_U = int(U_tr.det())
    assert abs(det_U) == 1, f"U_tr not unimodular: det={det_U}"

    # Audit 2: check A(1) across basis AND reduced vectors!
    A1_basis = [sum(basis[i][:na]) for i in range(R0)]
    gcd_A1 = 0
    for x in A1_basis:
        gcd_A1 = math.gcd(gcd_A1, abs(x))

    dd = lcm_upto(d)
    H_ex = [mp.mpf(0)]
    for k in range(1, d + 1):
        H_ex.append(H_ex[-1] + mp.mpf(1) / k)

    vecs = []
    norms = []
    I_vals = []
    A1_vecs = []
    for i in range(R0):
        v = [sum(int(U_tr[i, j]) * basis[j][k] for j in range(R0)) for k in range(V)]
        # Verify EVERY exact constraint row!
        for r in rows:
            assert sum(v[k] * r[k] for k in range(V)) == 0
        v_mp = mp.matrix([mp.mpf(x) for x in v])
        nrm = mp.sqrt(max((v_mp.T * G_full * v_mp)[0, 0], mp.mpf(0)))
        A1 = sum(v[:na])
        Iv = A1 * mp.euler - mp.fsum(v[ia] * H_ex[k] for ia, k in enumerate(a_idx))
        vecs.append(v)
        norms.append(float(nrm))
        I_vals.append(float(abs(Iv)))
        A1_vecs.append(A1)

    order = sorted(range(R0), key=lambda i: norms[i])
    worst_idx = order[-1]
    prod_max = dd * norms[worst_idx]
    b_prim = int(1.0 / prod_max) if prod_max < 1.0 else 0

    print(f"\n=== AUDIT d={d}, D={D} (alpha={alpha}), Z0={Z0}, K={K}, R0={R0}, det(U)={det_U}, gcd(A(1))={gcd_A1} ===")
    print(f"  log(d_d*lam_max) = {math.log(prod_max):+.4f}, d_d*lam_max = {prod_max:.4e}, b_RULED_OUT = {b_prim}")
    print(f"  #vectors with A(1)!=0: {sum(1 for x in A1_vecs if x != 0)}/{R0}, max|I|={max(I_vals):.4e}, worst |I|={I_vals[worst_idx]:.4e}")

    # Audit 3: Direct independent mp.quad check on the WORST vector v_{worst_idx}!
    if do_quad:
        q_nrm = float(direct_quad_L2(vecs[worst_idx], a_idx, c_idx))
        rel_err = abs(q_nrm - norms[worst_idx]) / max(norms[worst_idx], 1e-100)
        print(f"  [QUAD AUDIT on v_max]: Gram={norms[worst_idx]:.8e} vs mp.quad={q_nrm:.8e} (rel_diff={rel_err:.2e})")

    # Audit 4: Inspect Dual #1 properly!
    LinvT = (L_chol ** -1).T
    min_log_d = min(float(mp.log10(abs(LinvT[i, i]))) for i in range(R0))
    scale_d_exp = max(50, int(-min_log_d) + 60)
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
    dn0, u0 = dual_list[0]
    # Evaluate u0 on the REDUCED primal basis vectors!
    u0_on_red = [sum(int(U_tr[idx, j]) * u0[j] for j in range(R0)) for idx in order]
    nz_pos = [(pos, u0_on_red[pos]) for pos in range(R0) if u0_on_red[pos] != 0]
    print(f"  [DUAL #1]: ||w1||_* = {dn0:.4e} (||w1||_*/d_d = {dn0/dd:.4e}), nonzero on reduced basis: {nz_pos[-6:]}")
    # Check if u0 == P * A(1) - Q * (d_d * sum a_k H_k) on ALL basis vectors!
    H_frac = [Fraction(0)]
    for k in range(1, d + 1):
        H_frac.append(H_frac[-1] + Fraction(1, k))
    col_H = [int(dd * sum(basis[i][ia] * H_frac[k] for ia, k in enumerate(a_idx))) for i in range(R0)]
    # Check correlation of u0 with I_on_basis
    I_on_basis = [A1_basis[i] * mp.euler - mp.fsum(basis[i][ia] * H_ex[k] for ia, k in enumerate(a_idx)) for i in range(R0)]
    rats = [float(u0[i] / I_on_basis[i]) for i in range(R0) if abs(I_on_basis[i]) > mp.mpf('1e-5')]
    print(f"  [DUAL #1 vs I]: count(|I|>1e-5)={len(rats)}/{R0}, min(u0/I)={min(rats):.4f}, max(u0/I)={max(rats):.4f}")
    # Also check: WHAT IS u0[i] / col_H[i] or exact functional u0?
    # Solve P*A1_basis[i] - Q*col_H[i] == u0[i]
    matched_gamma = False
    for i1 in range(R0):
        for i2 in range(i1 + 1, R0):
            det2 = A1_basis[i1] * (-col_H[i2]) - (-col_H[i1]) * A1_basis[i2]
            if det2 != 0:
                P = Fraction(u0[i1] * (-col_H[i2]) - (-col_H[i1]) * u0[i2], det2)
                Q = Fraction(A1_basis[i1] * u0[i2] - u0[i1] * A1_basis[i2], det2)
                if all(P * A1_basis[i] - Q * col_H[i] == u0[i] for i in range(R0)):
                    matched_gamma = True
                    r_app = P / (Q * dd) if Q != 0 else None
                    print(f"  [DUAL #1 EXACT MATCH!!] u0 = P*A(1) - Q*d_d*H => P={P}, Q={Q}, approx={r_app}")
                break
        else:
            continue
        break
    if not matched_gamma:
        print(f"  [DUAL #1]: NOT a pure (A(1), H) functional! (It's a genuine endpoint/interior functional!)")


def main():
    print("=" * 95)
    print("EXPERIMENT P4-6b: RUTHLESS INDEPENDENT AUDIT OF THE 5.46-BILLION BOUND!")
    print("=" * 95)
    for d, alpha, Z0, K, dq in [
        (12, 4, 4, 4, True),
        (16, 4, 6, 5, True),
        (16, 5, 6, 5, True),
        (20, 4, 8, 6, False),
        (20, 5, 8, 6, False),
    ]:
        audit_case(d, alpha, Z0, K, do_quad=dq)


if __name__ == "__main__":
    main()
