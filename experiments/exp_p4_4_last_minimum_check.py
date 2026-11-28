"""
Experiment P4-4: CRITICAL TEST OF THE LAST SUCCESSIVE MINIMUM lambda_{R_0}(M_{d, alpha*d}^{(0)})!

Remember our 5-line theorem:
  Let M_{d, D}^{(0)} = { (A, C) in Z[u]_{<=d} x Z[u]_{<=D} :
                         A(0)=0, C(0)=0, A(1)=C(1), sum_{m=1}^D c_m v_p(m+1) = 0 for all p <= D+1 },
  with exact rank R_0.
  Equip M_{d, D}^{(0)} with the PURELY RATIONAL, gamma-FREE L^2 norm:
      ||g(A, C)||_{L^2[0,1]},   where g(u) = A(u)/(1-u) + C(u)/log(u).
  (Note: ||g||_{L^2}^2 is a positive-definite quadratic form on M_{d, D}^{(0)}!)

  THEOREM (5-line proof):
    If gamma = a/b in Q (b > 0), then b * d_d * I is a NONZERO integer-valued linear functional
    on M_{d, D}^{(0)} with dual norm <= b * d_d (since |I(A,C)| <= ||g(A,C)||_{L^2}), which FORCES
    the LAST successive minimum lambda_{R_0} to satisfy:
        d_d * lambda_{R_0}(M_{d, D}^{(0)}) >= 1 / b  for ALL d >= 2!

  CONVERSELY:
    If d_d * lambda_{R_0}(M_{d, D}^{(0)}) -> 0 as d -> infty, then gamma is IRRATIONAL!
    AND we can inspect the EXACT LLL-reduced spectrum (lambda_1, ..., lambda_{R_0}) AND
    the SHORTEST DUAL VECTOR w_1 in (M_{d, D}^{(0)})^* to see whether ANY gamma-free dual
    vector caps lambda_{R_0}, OR whether d_d * lambda_{R_0} genuinely plummets below 1/1000!!
"""

import math
import numpy as np
import mpmath as mp
import flint

mp.mp.dps = 60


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


def build_lattice_basis_M0(d: int, D: int):
    """
    Exact integer basis for M_{d, D}^{(0)}:
      Variables: a_1..a_d (d vars), c_1..c_D (D vars). Total V = d + D.
      Constraints:
        1) sum_{k=1}^d a_k - sum_{m=1}^D c_m = 0  (i.e. A(1) = C(1))
        2) for every prime p <= D + 1: sum_{m=1}^D c_m * v_p(m + 1) = 0
      Note: if p > (D+1)/2, then m+1 = p is the ONLY multiple of p <= D+1, so c_{p-1} = 0!
      We compute the EXACT Z-basis of ker(L) using python-flint HNF!
    """
    V = d + D
    ps = primes_up_to(D + 1)
    rows = []
    # Constraint 1: A(1) - C(1) = 0
    rows.append([1] * d + [-1] * D)
    # Constraint 2: prime log constraints
    for p in ps:
        row = [0] * d + [v_p(m + 1, p) for m in range(1, D + 1)]
        rows.append(row)

    # Use flint.fmpz_mat nullspace / HNF of L^T to get exact unimodular Z-basis of ker(L)!
    # If H, U = L^T.hnf(transform=True), then U * L^T = H, so the bottom zero rows of H
    # correspond to rows of U forming an EXACT Z-basis of ker(L)!
    L_T = flint.fmpz_mat(V, len(rows), [rows[j][i] for i in range(V) for j in range(len(rows))])
    H, U = L_T.hnf(transform=True)
    basis = []
    for i in range(V):
        if all(int(H[i, j]) == 0 for j in range(len(rows))):
            basis.append([int(U[i, j]) for j in range(V)])
    # Verify exact membership
    for b in basis:
        for r in rows:
            assert sum(b[k] * r[k] for k in range(V)) == 0
    return basis


def build_gram_L2_g(d: int, D: int):
    """
    Build the exact high-precision Gram matrix G for g(u) = A(u)/(1-u) + C(u)/ln(u)
    on basis variables a_1..a_d, c_1..c_D, subject to A(1) = C(1)!
    Wait: since A(1) = C(1), write:
      g(u) = (A(u) - A(1))/(1-u) + (C(u) - C(1))/ln(u) + A(1)*(1/(1-u) + 1/ln(u))
    Each piece is SMOOTH on [0, 1]!
    Let phi_k(u) = (u^k - 1)/(1 - u) = -(1 + u + ... + u^{k-1})  for k=1..d
    Let psi_m(u) = (u^m - 1)/ln(u)                                for m=1..D
    Let chi(u)   = 1/(1 - u) + 1/ln(u)
    Then for any (a_1..a_d, c_1..c_D) with sum a_k = sum c_m:
      g(u) = sum_{k=1}^d a_k * (phi_k(u) + chi(u)) + sum_{m=1}^D c_m * psi_m(u)!!
    CHECK: sum a_k (u^k - 1)/(1-u) + sum a_k (1/(1-u) + 1/ln u) + sum c_m (u^m - 1)/ln u
         = sum a_k u^k/(1-u) + (sum a_k - sum c_m)/ln u + sum c_m u^m/ln u = A(u)/(1-u) + C(u)/ln u!
    EXACT!! And we can compute ALL inner products to 50-digit accuracy using exact formulas
    + high-order Gauss-Legendre quadrature on u = e^{-t} (t in [0, infty))!
    Wait: under u = e^{-t} (du = e^{-t} dt):
      phi_k(e^{-t}) + chi(e^{-t}) = e^{-k t}/(1 - e^{-t}) - 1/t
      psi_m(e^{-t})               = (1 - e^{-m t})/t
    Even simpler: use mpmath Gauss-Legendre on [0, 1] with 200 nodes (smooth analytic on (0,1],
    mild 1/ln u at u=0 -> map u = s^4 or use u = exp(-t) with tanh-sinh / Gauss-Laguerre!).
    Actually let's compute the exact closed-form integrals of:
      - int_0^1 (u^k - 1)/(1-u) * (u^l - 1)/(1-u) du   (rational!)
      - int_0^1 psi_m(u) * psi_n(u) du = int_0^infty (1-e^{-mt})(1-e^{-nt}) e^{-t} / t^2 dt
        = (m+n+1)ln(m+n+1) - (m+1)ln(m+1) - (n+1)ln(n+1) !!  EXACT CLOSED FORM!
      - int_0^1 (u^k - 1)/(1-u) * (u^m - 1)/ln(u) du
        = -sum_{j=0}^{k-1} int_0^1 u^j (u^m - 1)/ln(u) du = -sum_{j=0}^{k-1} ln((m+j+1)/(j+1)) !! EXACT CLOSED FORM!
      - int_0^1 chi(u) * psi_m(u) du = int_0^infty (1/(1-e^{-t}) - 1/t) * (1 - e^{-mt})/t * e^{-t} dt
        Let's verify ALL formulas numerically to 45 digits!
    """
    # Exact closed form for ALL 3 blocks!
    # Wait: let's double check int_0^1 psi_m(u) * psi_n(u) du:
    #   int_0^infty (1 - e^{-mt})(1 - e^{-nt}) e^{-t} / t^2 dt
    #   Let F(a, b) = int_0^infty (e^{-t} - e^{-(a+1)t} - e^{-(b+1)t} + e^{-(a+b+1)t}) / t^2 dt
    #   Since int_0^infty (e^{-At} - e^{-Bt})/t dt = ln(B/A),
    #   integrating by parts: int_0^infty f(t)/t^2 dt = int_0^infty f'(t)/t dt
    #   f'(t) = -e^{-t} + (a+1)e^{-(a+1)t} + (b+1)e^{-(b+1)t} - (a+b+1)e^{-(a+b+1)t}
    #   Using Frullani: sum c_i = -1 + a+1 + b+1 - (a+b+1) = 0, so
    #   int_0^infty (sum c_i e^{-alpha_i t})/t dt = -sum c_i ln(alpha_i)
    #   = (a+b+1)ln(a+b+1) - (a+1)ln(a+1) - (b+1)ln(b+1)!! EXACT!!
    # Wait: what about int_0^1 chi(u) * phi_k(u) du and int_0^1 chi(u)^2 du and int_0^1 chi(u)*psi_m(u) du?
    # Notice: if we define f_k(u) = phi_k(u) + chi(u) and g_m(u) = psi_m(u), we ONLY need:
    #   1) C_0 = int_0^1 chi(u)^2 du
    #   2) B_k = int_0^1 chi(u) * phi_k(u) du = -sum_{j=0}^{k-1} int_0^1 u^j chi(u) du
    #      AND WE KNOW int_0^1 u^j chi(u) du = gamma - H_j + ln(j+1)!! EXACT!!
    #   3) D_m = int_0^1 chi(u) * psi_m(u) du = int_0^1 (1/(1-u) + 1/ln u) * (u^m - 1)/ln u du
    #      = int_0^1 (u^m - 1)/((1-u) ln u) du + int_0^1 (u^m - 1)/(ln u)^2 du
    #      Wait: int_0^1 chi(u) * psi_m(u) du can be split cleanly:
    #      chi(u)*psi_m(u) = -sum_{j=0}^{m-1} u^j / ln(u)  +  (u^m - 1)/(ln u)^2  (cancel 1/ln u singularity at u=1!)
    #      Better: use mpmath.quad on t = -ln(u) in [0, infty) ONLY for C_0 and D_m (1D integrals, instant!),
    #      wait: for D_m, can we get exact closed form in terms of log-gamma / zeta?
    #      Check! D_m - D_{m-1} = int_0^1 chi(u) * u^{m-1} * (u - 1) / ln u du ... let's just integrate
    #      with mpmath.quad ONCE for C_0 and each D_m (m=1..D) — takes < 1 second at 50 digits!
    V = d + D
    G = mp.matrix(V, V)

    # Precompute chi integrals via exact / fast quad
    gamma_mp = mp.euler
    H = [mp.mpf(0)]
    for k in range(1, 2 * d + 3):
        H.append(H[-1] + mp.mpf(1) / k)

    # C_0 = int_0^1 (1/(1-u) + 1/ln u)^2 du = int_0^infty (1/(1-e^{-t}) - 1/t)^2 e^{-t} dt
    def chi_sq(t):
        if t < mp.mpf('1e-12'):
            return (mp.mpf('0.5') - t / 12) ** 2 * mp.exp(-t)
        return (1 / (1 - mp.exp(-t)) - 1 / t) ** 2 * mp.exp(-t)

    C_0 = mp.quad(chi_sq, [0, 1, 10, mp.inf])

    # int_0^1 u^j chi(u) du = gamma - H_j + ln(j+1)
    # B_k = int_0^1 chi(u) * phi_k(u) du = -sum_{j=0}^{k-1} (gamma - H_j + ln(j+1))
    B_k = [mp.mpf(0)] * (d + 1)
    for k in range(1, d + 1):
        B_k[k] = B_k[k - 1] - (gamma_mp - H[k - 1] + mp.log(k))

    # P_{k,l} = int_0^1 phi_k(u) phi_l(u) du = sum_{i=0}^{k-1} sum_{j=0}^{l-1} 1/(i+j+1)
    # Fast prefix computation
    P_kl = [[mp.mpf(0)] * (d + 1) for _ in range(d + 1)]
    for k in range(1, d + 1):
        for l in range(1, d + 1):
            P_kl[k][l] = P_kl[k - 1][l] + (H[k - 1 + l] - H[k - 1])

    # D_m = int_0^1 chi(u) * psi_m(u) du = int_0^infty (1/(1-e^{-t}) - 1/t) * (1 - e^{-mt})/t * e^{-t} dt
    # Note exact recurrence! D_m - D_{m-1} = int_0^infty (1/(1-e^{-t}) - 1/t) * (1 - e^{-t}) e^{-m t} / t dt
    #   = int_0^infty (e^{-m t} - (1 - e^{-t}) e^{-m t} / t) / t dt
    #   Wait: even easier!
    #   int_0^infty (1/(1-e^{-t}) - 1/t) * (1 - e^{-mt}) e^{-t} / t dt:
    #   Compute diff delta_m = D_m - D_{m-1} = int_0^infty (e^{-mt}/t - (e^{-mt} - e^{-(m+1)t})/t^2) dt!
    #   Wait: THAT HAS AN EXACT CLOSED FORM!!
    #   int_0^infty (e^{-mt}/t - (e^{-mt} - e^{-(m+1)t})/t^2) dt:
    #   Wait: as t->0: (1 - mt)/t - (1 - (m+1/2)t)/t = +1/2! Finite!
    #   Compute by Frullani / regularization at s -> 0:
    #     int_0^infty t^{s-1} e^{-mt} dt = m^{-s} Gamma(s)
    #     - int_0^infty t^{s-2} (e^{-mt} - e^{-(m+1)t}) dt = -(m^{1-s} - (m+1)^{1-s}) Gamma(s-1)
    #     Expand at s -> 0 (Gamma(s) = 1/s - gamma, Gamma(s-1) = -1/s + gamma - 1):
    #     = (1/s - gamma)(1 - s ln m) + (1/s - gamma + 1)(m(1 - s ln m) - (m+1)(1 - s ln(m+1)))
    #     = (1/s - gamma - ln m) + (1/s - gamma + 1)(-1 - s(m ln m - (m+1) ln(m+1)))
    #     = -1 - ln m - m ln m + (m+1) ln(m+1) = (m+1) ln(m+1) - (m+1) ln(m) - 1 = (m+1) ln(1 + 1/m) - 1!!
    #   WHOA!! CHECK THAT AT m = 1: 2 ln 2 - 1 = 0.3862943611198906!
    D_m = [mp.mpf(0)] * (D + 1)
    for m in range(1, D + 1):
        D_m[m] = D_m[m - 1] + (m + 1) * mp.log(mp.mpf(m + 1) / m) - 1

    # Verify D_1 numerically against safe mp.quad!
    def d1_int(t):
        if t < mp.mpf('1e-12'):
            return (mp.mpf('0.5') - t * mp.mpf(2) / 3)
        return (1 / (1 - mp.exp(-t)) - 1 / t) * (1 - mp.exp(-t)) / t * mp.exp(-t)
    D1_quad = mp.quad(d1_int, [0, 1, 10, mp.inf])
    assert abs(D_m[1] - D1_quad) < mp.mpf('1e-30'), f"D_1 mismatch: {D_m[1]} vs {D1_quad}"

    # Fill G:
    # Block (a_k, a_l): P_{k,l} + B_k + B_l + C_0
    for k in range(1, d + 1):
        for l in range(1, d + 1):
            G[k - 1, l - 1] = P_kl[k][l] + B_k[k] + B_k[l] + C_0

    # Block (a_k, c_m): int (phi_k + chi) * psi_m = -sum_{j=0}^{k-1} ln((m+j+1)/(j+1)) + D_m
    # Precompute S_{k, m} = sum_{j=0}^{k-1} ln((m+j+1)/(j+1)) = ln((m+k)! / (m! k!))
    logfact = [mp.mpf(0)] * (d + D + 2)
    for n in range(1, d + D + 2):
        logfact[n] = logfact[n - 1] + mp.log(n)
    for k in range(1, d + 1):
        for m in range(1, D + 1):
            val = -(logfact[m + k] - logfact[m] - logfact[k]) + D_m[m]
            G[k - 1, d + m - 1] = val
            G[d + m - 1, k - 1] = val

    # Block (c_m, c_n): (m+n+1)ln(m+n+1) - (m+1)ln(m+1) - (n+1)ln(n+1)
    for m in range(1, D + 1):
        for n in range(1, D + 1):
            G[d + m - 1, d + n - 1] = (
                (m + n + 1) * mp.log(m + n + 1)
                - (m + 1) * mp.log(m + 1)
                - (n + 1) * mp.log(n + 1)
            )
    return G


def main():
    print("=" * 85)
    print("EXPERIMENT P4-4: CRITICAL TEST OF LAST SUCCESSIVE MINIMUM lambda_{R_0}(M_{d, alpha*d}^{(0)})")
    print("=" * 85)

    gamma_mp = mp.euler

    for d, alpha in [(8, 3), (8, 4), (10, 4), (12, 4), (14, 4), (16, 4), (12, 5), (16, 5), (20, 4)]:
        D = alpha * d
        basis = build_lattice_basis_M0(d, D)
        R0 = len(basis)
        V = d + D
        G_full = build_gram_L2_g(d, D)

        # Restrict Gram matrix to Z-basis B (R0 x V): G_lat = B * G_full * B^T
        B_mp = mp.matrix([[mp.mpf(basis[i][j]) for j in range(V)] for i in range(R0)])
        G_lat = B_mp * G_full * B_mp.T

        # Cholesky decomposition G_lat = L * L^T (high-precision mpmath)
        L_chol = mp.cholesky(G_lat)  # lower triangular, rows of L_chol are lattice vectors in R^{R0}!
        # Scale by 10^25 and run flint LLL!
        SCALE = 10 ** 22
        M_int_entries = []
        for i in range(R0):
            for j in range(R0):
                M_int_entries.append(int(mp.nint(L_chol[i, j] * SCALE)))
        M_fmpz = flint.fmpz_mat(R0, R0, M_int_entries)
        # LLL with unimodular transform!
        M_red, U_tr = M_fmpz.lll(transform=True)

        # Compute exact L^2 norms ||g(v_i)||_{L^2} AND exact |I(v_i)| for EVERY reduced basis vector v_i!
        dd = lcm_upto(d)
        H_frac_mp = [mp.mpf(0)]
        for k in range(1, d + 1):
            H_frac_mp.append(H_frac_mp[-1] + mp.mpf(1) / k)

        norms = []
        I_vals = []
        A1_vals = []
        for i in range(R0):
            # v_i in original coords = sum_j U_tr[i,j] * basis[j]
            v = [sum(int(U_tr[i, j]) * basis[j][k] for j in range(R0)) for k in range(V)]
            v_mp = mp.matrix([mp.mpf(x) for x in v])
            nrm2 = (v_mp.T * G_full * v_mp)[0, 0]
            nrm = mp.sqrt(max(nrm2, mp.mpf(0)))
            A1 = sum(v[:d])
            Iv = A1 * gamma_mp - mp.fsum(v[k] * H_frac_mp[k + 1] for k in range(d))
            norms.append(float(nrm))
            I_vals.append(float(abs(Iv)))
            A1_vals.append(A1)

        # Check ACTUAL max(norms) = upper bound on LAST successive minimum lambda_{R0}!!
        # Wait: sort norms ascending to see full profile (lambda_1, ..., lambda_{R0-3}, lambda_{R0-2}, lambda_{R0-1}, lambda_{R0})!
        idx_sorted = sorted(range(R0), key=lambda i: norms[i])
        sn = [norms[i] for i in idx_sorted]
        sI = [I_vals[i] for i in idx_sorted]
        n_below = sum(1 for x in sn if dd * x < 1.0)
        print(
            f"\nd={d:2d}, D={D:2d} (alpha={alpha}), R0={R0:2d}, log(d_d)={math.log(dd):.3f}: "
            f"count(d_d * ||g|| < 1) = {n_below}/{R0}"
        )
        print(
            f"  SMALLEST 3:  log(d_d*||g||) = {[round(math.log(dd*x), 3) for x in sn[:3]]}"
        )
        print(
            f"  LARGEST  5:  log(d_d*||g||) = {[round(math.log(dd*x), 3) for x in sn[-5:]]}"
        )
        print(
            f"  LARGEST  5:  log(d_d*|I|)   = {[round(math.log(dd*max(x, 1e-60)), 3) for x in sI[-5:]]}"
        )
        # Check rank of (A(1), d_d * sum a_k H_k) on the vectors with d_d*||g|| < 1!
        # Also compute the SHORTEST DUAL VECTOR of G_lat via LLL on L_chol^{-T}!
        LinvT = (L_chol ** -1).T
        # Compute Euclidean norm of dual basis rows after LLL
        M_dual_entries = [int(mp.nint(LinvT[i, j] * (10 ** 12))) for i in range(R0) for j in range(R0)]
        M_dual = flint.fmpz_mat(R0, R0, M_dual_entries)
        _, U_dual = M_dual.lll(transform=True)
        # Evaluate exact dual norm of shortest dual vector u = U_dual[0] in G_lat^{-1}!
        G_lat_inv = G_lat ** -1
        dual_nrms = []
        for i in range(min(5, R0)):
            u_mp = mp.matrix([mp.mpf(int(U_dual[i, j])) for j in range(R0)])
            dn2 = (u_mp.T * G_lat_inv * u_mp)[0, 0]
            dual_nrms.append(float(mp.sqrt(dn2)))
        dual_nrms.sort()
        print(
            f"  SHORTEST DUAL VECTORS ||w||_* / d_d: {[round(x / dd, 4) for x in dual_nrms[:4]]}"
        )


if __name__ == "__main__":
    main()
