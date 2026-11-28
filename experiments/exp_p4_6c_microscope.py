"""
Experiment P4-6c: 10-second microscope on Dual #1 u0 and v_* = (u^{Z0}(1-u)^{K+1}, 0)
at d=12, D=48, Z0=4, K=4 and d=16, D=80, Z0=6, K=5!
"""

import math
from fractions import Fraction
import mpmath as mp
import flint
from exp_p4_6b_audit_5billion import build_constrained_lattice, build_gram_L2_g, lcm_upto

mp.mp.dps = 300


def inspect(d, alpha, Z0, K):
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

    # Check if v_* = (u^{Z0} (1-u)^{K+1}, 0) is in the lattice!
    v_star = [0] * V
    for j in range(K + 2):
        deg = Z0 + j
        assert deg <= d, f"Z0+K+1={Z0+K+1} > d={d}"
        v_star[a_idx.index(deg)] = ((-1) ** j) * math.comb(K + 1, j)
    for idx_r, r in enumerate(rows):
        s = sum(v_star[k] * r[k] for k in range(V))
        assert s == 0, f"v_star failed row {idx_r}: {s}"
    print(f"\n=== MICROSCOPE d={d}, D={D}, Z0={Z0}, K={K}, R0={R0} ===")
    print(f"  v_star = (u^{Z0}*(1-u)^{K+1}, 0) satisfies ALL {len(rows)} constraints: EXACT PASS!")

    # Express v_star in basis coords (solve B^T * c = v_star via exact rational or mpmath)
    # Since basis is a Z-basis of ker(rows), c MUST be exact integers!
    # Solve using least squares / flint exact!
    # Note: find R0 independent cols of B or solve B * B^T c = B * v_star!
    B_f = flint.fmpz_mat(R0, V, [basis[i][j] for i in range(R0) for j in range(V)])
    # Use mpmath to get c and verify exact integers!
    v_star_mp = mp.matrix([mp.mpf(x) for x in v_star])
    c_mp = mp.lu_solve(B_mp * B_mp.T, B_mp * v_star_mp)
    c_int = [int(mp.nint(c_mp[i])) for i in range(R0)]
    for k in range(V):
        assert sum(c_int[i] * basis[i][k] for i in range(R0)) == v_star[k]
    print(f"  v_star EXACTLY in Z-span of basis: YES! (max |c_i| = {max(abs(x) for x in c_int)})")

    # Compute exact I(v_star)
    dd = lcm_upto(d)
    H_frac = [Fraction(0)]
    for k in range(1, d + 1):
        H_frac.append(H_frac[-1] + Fraction(1, k))
    I_vstar = -sum(v_star[ia] * H_frac[k] for ia, k in enumerate(a_idx))
    I_beta = Fraction(math.factorial(Z0) * math.factorial(K), math.factorial(Z0 + K + 1))
    print(f"  I(v_star) = {I_vstar} (exact Beta({Z0+1},{K+1}) = {I_beta}, match={I_vstar == I_beta})")

    # Now run dual LLL and evaluate Dual #1 on basis AND on v_star!
    LinvT = (L_chol ** -1).T
    min_log_d = min(float(mp.log10(abs(LinvT[i, i]))) for i in range(R0))
    SCALE_D = 10 ** (max(50, int(-min_log_d) + 60))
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

    H_ex = [mp.mpf(0)]
    for k in range(1, d + 1):
        H_ex.append(H_ex[-1] + mp.mpf(1) / k)
    I_on_basis = [
        sum(basis[i][:na]) * mp.euler - mp.fsum(basis[i][ia] * H_ex[k] for ia, k in enumerate(a_idx))
        for i in range(R0)
    ]

    for rk in range(3):
        dn, u0 = dual_list[rk]
        u0_vstar = sum(c_int[i] * u0[i] for i in range(R0))
        print(f"  Dual #{rk+1}: ||w||_*={dn:.4e}, ||w||_*/d_d={dn/dd:.4e}, w(v_star)={u0_vstar}, w(v_star)/I(v_star)={float(u0_vstar / I_vstar):.6f}")
        if rk == 0:
            print("    First 6 basis vectors: (u0[i], I(basis[i]), u0[i]/I):")
            for i in range(6):
                print(f"      i={i}: u0={u0[i]:20d}, I={mp.nstr(I_on_basis[i], 14):>18s}, ratio={mp.nstr(u0[i]/I_on_basis[i], 16)}")
            # Check what the Riesz representer of Dual #1 IS on g(u):
            # Look at the 630*w(v_star) vs u0[i]/I!
            # Wait: what is the continued fraction convergent of gamma closest to w(v_star)/d_d?!
            # Also check if u0 is simply a MULTIPLE of g^{(K)}(1)!!
            row_K1 = endpoint_deriv_rows_single(a_idx, c_idx, K + 1)
            val_K1_vstar = sum(v_star[k] * row_K1[k] for k in range(V))
            val_K1_basis = [sum(basis[i][k] * row_K1[k] for k in range(V)) for i in range(R0)]
            ratios_K1 = [Fraction(u0[i], val_K1_basis[i]) for i in range(R0) if val_K1_basis[i] != 0]
            print(f"    CHECK if Dual #1 == const * g^{{({K})}}(1): unique ratios = {set(ratios_K1[:10])}")


def endpoint_deriv_rows_single(a_idx, c_idx, p):
    from exp_p4_6b_audit_5billion import gregory_coeffs_for_inv_log
    g_c = gregory_coeffs_for_inv_log(p + 1)
    row_f = []
    for k in a_idx:
        row_f.append(Fraction((-1) ** p * math.comb(k, p)) if p <= k else Fraction(0))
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
    return [x // g for x in row_int] if g > 1 else row_int


if __name__ == "__main__":
    inspect(12, 4, 4, 4)
    inspect(16, 5, 6, 5)
