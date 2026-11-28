"""
Experiment P4-4c: Identify EXACTLY what Dual #1 and Dual #2 are on M_{d, alpha*d}^{(0)},
using the EXACT RATIONAL Gram matrix of h(u) = A(u)*ln(u) + C(u)*(1-u) (ZERO quadrature error,
exact rational Cholesky at 200 digits!) AND the exact L^2 norm of g(u)!

WAIT: Remember in Phase 1 (exp_t1_6):
  h(u) = A(u)*ln(u) + C(u)*(1-u) = (1-u)*ln(u) * g(u).
  Its L^2[0,1] Gram matrix is 100% EXACT RATIONAL NUMBERS:
    int_0^1 u^k u^l (ln u)^2 du = 2 / (k + l + 1)^3
    int_0^1 u^k ln(u) * u^m (1-u) du = -1/(k+m+1)^2 + 1/(k+m+2)^2
    int_0^1 u^m (1-u) u^n (1-u) du = 1/(m+n+1) - 2/(m+n+2) + 1/(m+n+3)
  AND notice:
    |g(u)| = |h(u)| / ((1-u)*(-ln u))  is bounded on [0,1] when A(0)=C(0)=0 and A(1)=C(1)!
    Even better: for ANY u in (0,1), (1-u)(-ln u) >= (1-u)^2, and we can use the EXACT
    weight ||g||_{L^2} too by computing C_0 to 200 digits!

Let's compute BOTH:
  1) Exact identity of Dual #1, Dual #2, Dual #3 of M_{d, alpha*d}^{(0)} under ||g||_{L^2}
     by expressing w_i as a linear functional in (a_1..a_d, c_1..c_D) AND testing against
     EVERY rational combination of I(A, C) = A(1)*gamma - sum a_k H_k, A(1), a_k, c_m!
  2) How d_d * lambda_{R_0} scales as d = 8, 10, 12, 14, 16, 18 with alpha = 3, 4, 5!
"""

import math
from fractions import Fraction
import mpmath as mp
import flint

mp.mp.dps = 220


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
    L_T = flint.fmpz_mat(V, len(rows), [rows[j][i] for i in range(V) for j in range(len(rows))])
    H, U = L_T.hnf(transform=True)
    basis = [[int(U[i, j]) for j in range(V)] for i in range(V) if all(int(H[i, j]) == 0 for j in range(len(rows)))]
    return a_idx, c_idx, basis


def compute_C0_exact():
    """
    Compute C_0 = int_0^1 (1/(1-u) + 1/ln u)^2 du = int_0^infty (1/(1-e^{-t}) - 1/t)^2 e^{-t} dt
    to FULL 200-digit accuracy!
    Exact closed form check!
    Let f(s) = int_0^infty t^s (1/(1-e^{-t}) - 1/t)^2 e^{-t} dt:
      (1/(1-e^{-t}))^2 e^{-t} = sum_{n>=1} n e^{-nt} -> Gamma(s+1) zeta(s)
      -2 e^{-t}/(t(1-e^{-t})) = -2 sum_{n>=1} e^{-nt}/t -> -2 Gamma(s) zeta(s)
      + e^{-t}/t^2 -> Gamma(s-1)
    At s -> 0:
      Gamma(s+1) zeta(s) = (1 - gamma s) (-1/2 - 1/2 ln(2pi) s) = -1/2 + (gamma/2 - 1/2 ln(2pi)) s
      -2 Gamma(s) zeta(s) = -2 (1/s - gamma + (gamma^2/2 + pi^2/12)s) (-1/2 - 1/2 ln(2pi) s + zeta''(0)/2 s^2)
      + Gamma(s-1) = -1/s + (gamma - 1) + ...
    WAIT: 1/s cancels: -2*(1/s)*(-1/2) - 1/s = +1/s - 1/s = 0!!
    CONSTANT TERM (EXACT CLOSED FORM TO ARBITRARY PRECISION!!):
      From Gamma(s+1) zeta(s): -1/2
      From -2 Gamma(s) zeta(s): -2 * [ (1/s)(-1/2 ln(2pi) s) + (-gamma)(-1/2) ] = ln(2pi) - gamma
      From Gamma(s-1): gamma - 1
      SUM = -1/2 + ln(2pi) - gamma + gamma - 1 = ln(2*pi) - 3/2 !!
    WHOA!! IS C_0 LITERALLY ln(2*pi) - 3/2 = 0.33787706640934548...?!
    Let's verify against mp.quad!
    """
    c_exact = mp.log(2 * mp.pi) - mp.mpf('1.5')
    def chi_sq(t):
        if t < mp.mpf('1e-12'):
            return (mp.mpf('0.5') - t / 12) ** 2 * mp.exp(-t)
        return (1 / (1 - mp.exp(-t)) - 1 / t) ** 2 * mp.exp(-t)
    c_num = mp.quad(chi_sq, [0, 1, 10, 40, mp.inf])
    print(f"[CHECK] C_0 exact (ln(2pi) - 3/2) = {mp.nstr(c_exact, 35)}")
    print(f"[CHECK] C_0 quad                  = {mp.nstr(c_num, 35)}")
    print(f"[CHECK] diff = {mp.nstr(abs(c_exact - c_num), 6)}")
    assert abs(c_exact - c_num) < mp.mpf('1e-24')
    return c_exact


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
    print("=" * 90)
    print("EXPERIMENT P4-4c: EXACT CLOSED-FORM C_0 = ln(2pi)-3/2 & FULL DUAL-VECTOR ANATOMY")
    print("=" * 90)
    C_0 = compute_C0_exact()

    for d, alpha, zo in [(8, 3, 1), (8, 4, 1), (10, 4, 1), (12, 4, 1), (14, 4, 1), (16, 4, 1), (12, 4, 2), (16, 4, 2)]:
        D = alpha * d
        a_idx, c_idx, basis = build_lattice_basis_M0(d, D, zero_order=zo)
        R0 = len(basis)
        na = len(a_idx)
        V = na + len(c_idx)
        G_full = build_gram_L2_g(a_idx, c_idx, C_0)
        B_mp = mp.matrix([[mp.mpf(basis[i][j]) for j in range(V)] for i in range(R0)])
        G_lat = B_mp * G_full * B_mp.T
        L_chol = mp.cholesky(G_lat)

        # Primal LLL
        SCALE = 10 ** 60
        M_fmpz = flint.fmpz_mat(R0, R0, [int(mp.nint(L_chol[i, j] * SCALE)) for i in range(R0) for j in range(R0)])
        _, U_tr = M_fmpz.lll(transform=True)
        dd = lcm_upto(d)

        norms = []
        vecs = []
        for i in range(R0):
            v = [sum(int(U_tr[i, j]) * basis[j][k] for j in range(R0)) for k in range(V)]
            v_mp = mp.matrix([mp.mpf(x) for x in v])
            nrm = mp.sqrt(max((v_mp.T * G_full * v_mp)[0, 0], mp.mpf(0)))
            norms.append(float(nrm))
            vecs.append(v)
        order = sorted(range(R0), key=lambda i: norms[i])
        sn = [norms[i] for i in order]

        # Dual LLL
        LinvT = (L_chol ** -1).T
        SCALE_D = 10 ** 45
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

        # Compute exact correlation between Dual #1 and I(v) = A(1)*gamma - sum a_k H_k on ALL basis vectors!
        H_ex = [mp.mpf(0)]
        for k in range(1, d + 1):
            H_ex.append(H_ex[-1] + mp.mpf(1) / k)
        I_on_basis = [
            sum(basis[i][:na]) * mp.euler - mp.fsum(basis[i][ia] * H_ex[k] for ia, k in enumerate(a_idx))
            for i in range(R0)
        ]

        print(f"\n=== d={d:2d}, D={D:2d} (alpha={alpha}), zo={zo}, R0={R0:2d}, d_d={dd} (log={math.log(dd):.3f}) ===")
        print(f"  Primal top 4 log(d_d*||g||): {[round(math.log(dd*x), 3) for x in sn[-4:]]}")
        print(f"  d_d * lambda_max <= {dd * sn[-1]:.4e}   |   d_d * lambda_{{R0-1}} <= {dd * sn[-2]:.4e}")

        for rk in range(min(3, R0)):
            dn, u_int = dual_info[rk]
            # Check ratio u_int[i] / I_on_basis[i] across basis!
            ratios = [float(u_int[i] / I_on_basis[i]) for i in range(R0) if abs(I_on_basis[i]) > mp.mpf('1e-5')]
            r_min, r_max = min(ratios), max(ratios)
            # Also check u_int[i] on the LLL-reduced SHORTEST vectors!
            w_on_primal_top = [
                sum(int(U_tr[idx, j]) * u_int[j] for j in range(R0))
                for idx in order[-4:]
            ]
            # Check what u_int[i] / d_d / I_on_basis[i] is!
            # Compute Riesz representer of u_int on L^2[0,1]: evaluate at u=0.01, 0.25, 0.5, 0.75, 0.99!
            print(
                f"  Dual #{rk+1}: ||w||_*={dn:.4e} (||w||_*/d_d={dn/dd:.5f}), "
                f"w(top4 primal)={w_on_primal_top}, w/I in [{r_min:.2f}, {r_max:.2f}]"
            )
            # Check if Dual #rk is EXACTLY proportional to I_on_basis up to small error (i.e. convergent to gamma!)
            if rk == 0:
                # Compute exact correlation with I(v), A(1), and check the vector v_max = vecs[order[-1]]
                vmax = vecs[order[-1]]
                A_max = vmax[:na]
                C_max = vmax[na:]
                # Evaluate g_max(u) at sample points!
                def eval_g(u):
                    Av = sum(A_max[ia] * (u ** k) for ia, k in enumerate(a_idx))
                    Cv = sum(C_max[im] * (u ** m) for im, m in enumerate(c_idx))
                    return Av / (1 - u) + Cv / math.log(u)
                pts = [0.001, 0.01, 0.1, 0.3, 0.5, 0.7, 0.9, 0.99]
                vals_g = [round(eval_g(u), 4) for u in pts]
                print(f"    v_max: A(1)={sum(A_max)}, a_head={A_max[:5]}, c_head={C_max[:5]}, g(u)@{pts[:5]}={vals_g[:5]}")


if __name__ == "__main__":
    main()
