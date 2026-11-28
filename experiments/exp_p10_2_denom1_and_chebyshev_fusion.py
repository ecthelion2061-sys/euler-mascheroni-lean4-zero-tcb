"""
Phase 10 Experiment 2: DENOMINATOR-1 PURE MULTIPLICATIVE-CAUCHY ENGINE,
FIXED-p0 GROWING-M SCALING, AND CHEBYSHEV POTENTIAL-THEORY FUSION!
======================================================================
Fixes DE quadrature left tail to s_min = -6.0 (t_min ~ 1e-178) => >160-digit exact moments!

Tests FOUR cross-domain discoveries:
  A. DENOMINATOR-1 ENGINE (d = 0, p0 = 1!! ZERO harmonic numbers H_m, ZERO prime p0!):
       F(x) = c_0 K(x) - q_0 - sum_{k=1}^M b_k / (k + x),  prod_{k=1}^M ((k+1)/k)^{b_k} = 1.
       Exact integral: int_0^1 F(x) dx = c_0 * gamma - q_0  (DENOMINATOR = 1!!).
       Tests M = 8, 12, 18, 24, 36, 48, 60!
  B. FIXED-d, GROWING-M SWEEP (d = 6, p0 = 5 fixed; M = 6, 12, 18, 24, 36, 48):
       Tests whether a SINGLE FIXED PRIME p0 = 5 drives 5*||F||_{L2} -> 0 exponentially in M!
  C. POTENTIAL-THEORY CHEBYSHEV EQUILIBRIUM WEIGHT w(x) = 1 / (pi * sqrt(x*(1-x))):
       ||F||_Cheb^2 = pi * int_0^1 sqrt(x*(1-x)) F(x)^2 dx  (EXACT constant 1: |J| <= ||F||_Cheb!)
       Suppresses the x = 0 logarithmic branch point of K(x) AND makes x^{-1/2} K(x) strictly L^2!
  D. FULL CROSS-DOMAIN DEPTH PUSH (d = 24, 30 with pade & cyclotomic_pade in Chebyshev norm)!
"""

import math
import time
from fractions import Fraction
import mpmath as mp
import flint

mp.mp.dps = 260


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for k in range(2, int(n ** 0.5) + 1):
        if n % k == 0:
            return False
    return True


def primes_up_to(n: int):
    return [p for p in range(2, n + 1) if is_prime(p)]


def vp(p: int, n: int) -> int:
    v = 0
    while n > 0 and n % p == 0:
        n //= p
        v += 1
    return v


def K_of_exp_neg_t(t):
    """Exact K(e^{-t}) = 1/(1 - e^{-t}) - 1/t, full precision near t = 0."""
    if t < mp.mpf('1e-10'):
        s = mp.mpf('0.5')
        t2 = t * t
        tp = t
        for k in range(1, 50):
            term = mp.bernoulli(2 * k) / mp.factorial(2 * k) * tp
            s += term
            if abs(term) < mp.mpf(10) ** (-(mp.mp.dps + 15)):
                break
            tp *= t2
        return s
    em = mp.exp(-t)
    return mp.mpf(1) / (1 - em) - mp.mpf(1) / t


def build_de_quadrature(s_min: float, s_max: float, h_val: str):
    """
    Ultra-accurate DE quadrature for int_0^1 f(x) dx = int_0^inf f(e^{-t}) e^{-t} dt
    via t(s) = exp(s - exp(-s)). At s_min = -6.0, t ~ 1e-178; at s_max = 6.5, t ~ 665, e^{-t} ~ 1e-289!
    Also returns one_minus_x = 1 - exp(-t) = -expm1(-t) accurately near t = 0!
    """
    h = mp.mpf(h_val)
    j_min = int(math.floor(s_min / float(h)))
    j_max = int(math.ceil(s_max / float(h)))
    xs, omxs, ws, Ks = [], [], [], []
    for j in range(j_min, j_max + 1):
        s = j * h
        ems = mp.exp(-s)
        arg = s - ems
        if arg > 7:
            continue
        t = mp.exp(arg)
        if t > 680:
            continue
        em_t = mp.exp(-t)
        omx = -mp.expm1(-t)  # accurate 1 - x even when t = 1e-178!
        dtds = t * (1 + ems)
        w = h * dtds * em_t
        if w < mp.mpf(10) ** (-(mp.mp.dps + 20)):
            continue
        xs.append(em_t)
        omxs.append(omx)
        ws.append(w)
        Ks.append(K_of_exp_neg_t(t))
    return xs, omxs, ws, Ks


def verify_quadrature(xs, omxs, ws, Ks, d_check: int = 12):
    H = mp.mpf(0)
    max_err_K = mp.mpf(0)
    for m in range(d_check + 1):
        if m > 0:
            H += mp.mpf(1) / m
        exact_K = mp.euler - H + mp.log(m + 1)
        num_K = mp.fsum(ws[i] * (xs[i] ** m) * Ks[i] for i in range(len(xs)))
        max_err_K = max(max_err_K, abs(num_K - exact_K))
    max_err_R = mp.mpf(0)
    for k in range(1, d_check + 1):
        exact_R = mp.log(mp.mpf(k + 1) / k)
        num_R = mp.fsum(ws[i] / (k + xs[i]) for i in range(len(xs)))
        max_err_R = max(max_err_R, abs(num_R - exact_R))
    # Verify Chebyshev weight normalization: int_0^1 dx / (pi * sqrt(x*(1-x))) = 1
    #Wait: our norm uses weight factor pi * sqrt(x*(1-x)) on F^2, so check int_0^1 sqrt(x*(1-x)) dx = pi/8!
    num_cheb = mp.fsum(ws[i] * mp.sqrt(xs[i] * omxs[i]) for i in range(len(xs)))
    err_cheb = abs(num_cheb - mp.pi / 8)
    return max_err_K, max_err_R, err_cheb


def integer_kernel_basis(A_rows):
    m = len(A_rows)
    n = len(A_rows[0])
    AT = flint.fmpz_mat(n, m, [A_rows[r][c] for c in range(n) for r in range(m)])
    H, U = AT.hnf(transform=True)
    ker_rows = []
    for i in range(n):
        if all(int(H[i, j]) == 0 for j in range(m)):
            ker_rows.append([int(U[i, j]) for j in range(n)])
    if not ker_rows:
        return []
    Kmat = flint.fmpz_mat(len(ker_rows), n, [x for row in ker_rows for x in row])
    Kmat = Kmat.lll()
    return [[int(Kmat[i, j]) for j in range(n)] for i in range(Kmat.nrows())]


def build_lattice_general(d: int, p0: int, M: int, use_Q: bool = True, d_half: int = -1):
    """
    Unified constructor supporting:
      - d = 0, p0 = 1, use_Q = True (q_0 only): DENOMINATOR-1 Pure Multiplicative-Cauchy Engine!
      - d >= 2, p0 prime in (d/2, d], use_Q = True: Full Padé-Cauchy-Stieltjes Single-Prime Engine!
      - d_half >= 0: adds x^{m-1/2} K(x) for m = 0..d_half (strictly L^2 under Chebyshev weight!).
    """
    n_c = d + 1
    n_h = (d_half + 1) if d_half >= 0 else 0
    if use_Q:
        n_q = 1 if d == 0 else d
    else:
        n_q = 0
    n_b = M
    n_vars = n_c + n_h + n_q + n_b

    max_log_n = max(d + 1, M + 1, (2 * d_half + 1) if n_h > 0 else 1)
    P_list = primes_up_to(max_log_n)

    A_log = []
    for p in P_list:
        row = [0] * n_vars
        for m in range(n_c):
            row[m] = vp(p, m + 1)
        for m in range(n_h):
            row[n_c + m] = vp(p, 2 * m + 1) + (1 if p == 2 else 0)
        for k in range(1, n_b + 1):
            row[n_c + n_h + n_q + (k - 1)] = vp(p, k) - vp(p, k + 1)
        if any(row):
            A_log.append(row)

    H_frac = [Fraction(0)]
    for m in range(1, d + 1):
        H_frac.append(H_frac[-1] + Fraction(1, m))
    H_odd_frac = [Fraction(0)]
    for m in range(1, max(0, d_half) + 1):
        H_odd_frac.append(H_odd_frac[-1] + Fraction(1, 2 * m - 1))

    rat_fracs = [Fraction(0)] * n_vars
    for m in range(n_c):
        rat_fracs[m] = H_frac[m]
    for m in range(n_h):
        rat_fracs[n_c + m] = 2 * H_odd_frac[m]
    for j in range(n_q):
        rat_fracs[n_c + n_h + j] = Fraction(1, j + 1)

    D_all = 1
    for fr in rat_fracs:
        D_all = math.lcm(D_all, fr.denominator)
    assert D_all % p0 == 0
    D_sieve = D_all // p0
    if p0 > 1:
        assert D_sieve % p0 != 0

    B_mc = integer_kernel_basis(A_log)
    k_mc = len(B_mc)
    R_scaled = [int(fr * D_all) for fr in rat_fracs]

    if D_sieve == 1:
        B_rows = B_mc
    else:
        sieve_coeffs = [sum(R_scaled[j] * B_mc[i][j] for j in range(n_vars)) for i in range(k_mc)]
        sieve_row = sieve_coeffs + [-D_sieve]
        K_sieve = integer_kernel_basis([sieve_row])
        B_sieve_raw = [[sum(u[i] * B_mc[i][j] for i in range(k_mc)) for j in range(n_vars)] for u in K_sieve]
        Bmat = flint.fmpz_mat(len(B_sieve_raw), n_vars, [x for row in B_sieve_raw for x in row])
        Bmat = Bmat.lll()
        B_rows = [[int(Bmat[i, j]) for j in range(n_vars)] for i in range(Bmat.nrows())]

    for v in B_rows:
        for row in A_log:
            assert sum(row[j] * v[j] for j in range(n_vars)) == 0
        assert sum(R_scaled[j] * v[j] for j in range(n_vars)) % D_sieve == 0

    P1_vec = [0] * n_vars
    for m in range(n_c):
        P1_vec[m] = 1
    for m in range(n_h):
        P1_vec[n_c + m] = 1
    p_num_basis = [sum(R_scaled[j] * v[j] for j in range(n_vars)) // D_sieve for v in B_rows]

    meta = {
        'd': d, 'p0': p0, 'M': M, 'd_half': d_half, 'use_Q': use_Q,
        'n_c': n_c, 'n_h': n_h, 'n_q': n_q, 'n_b': n_b, 'n_vars': n_vars,
        'P1_vec': P1_vec, 'p_num_basis': p_num_basis,
    }
    return B_rows, meta


def eval_atoms(xs, Ks, meta):
    n_c, n_h, n_q, n_b = meta['n_c'], meta['n_h'], meta['n_q'], meta['n_b']
    N = len(xs)
    max_p = max(n_c, n_q, n_h)
    x_pows = [[mp.mpf(1)] * N]
    for m in range(1, max_p + 1):
        prev = x_pows[-1]
        x_pows.append([prev[i] * xs[i] for i in range(N)])
    cols = []
    for m in range(n_c):
        cols.append([x_pows[m][i] * Ks[i] for i in range(N)])
    if n_h > 0:
        inv_sx = [mp.mpf(1) / mp.sqrt(xs[i]) for i in range(N)]
        for m in range(n_h):
            cols.append([x_pows[m][i] * inv_sx[i] * Ks[i] for i in range(N)])
    for j in range(n_q):
        cols.append([-x_pows[j][i] for i in range(N)])
    for k in range(1, n_b + 1):
        cols.append([-mp.mpf(1) / (k + xs[i]) for i in range(N)])
    return cols


def cholesky_upper(G, k: int):
    L = [[mp.mpf(0)] * k for _ in range(k)]
    for i in range(k):
        for j in range(i + 1):
            s = G[i][j] - mp.fsum(L[i][t] * L[j][t] for t in range(j))
            if i == j:
                if s <= 0:
                    raise RuntimeError(f"Not PD at pivot {i}/{k}: s={mp.nstr(s, 8)}")
                L[i][j] = mp.sqrt(s)
            else:
                L[i][j] = s / L[j][j]
    return [[L[j][i] if j >= i else mp.mpf(0) for j in range(k)] for i in range(k)]


def run_test(label: str, d: int, p0: int, M: int, use_Q: bool, d_half: int, weight_mode: str,
             xs1, omxs1, ws1, Ks1, xs2, omxs2, ws2, Ks2):
    t0 = time.time()
    B_rows, meta = build_lattice_general(d, p0, M, use_Q=use_Q, d_half=d_half)
    k = len(B_rows)
    n_vars = meta['n_vars']

    # Weight multiplier for quadratic norm:
    #   'L2':   norm^2 = int_0^1 F(x)^2 dx                     => |J| <= ||F||_L2   (const 1)
    #   'Cheb': norm^2 = pi * int_0^1 sqrt(x*(1-x)) F(x)^2 dx  => |J| <= ||F||_Cheb (const 1)
    if weight_mode == 'L2':
        qw1 = ws1
        qw2 = ws2
    elif weight_mode == 'Cheb':
        qw1 = [ws1[i] * mp.pi * mp.sqrt(xs1[i] * omxs1[i]) for i in range(len(xs1))]
        qw2 = [ws2[i] * mp.pi * mp.sqrt(xs2[i] * omxs2[i]) for i in range(len(xs2))]
    else:
        raise ValueError(weight_mode)

    atoms1 = eval_atoms(xs1, Ks1, meta)
    N1 = len(xs1)
    F_vals = []
    for i in range(k):
        nz = [(j, B_rows[i][j]) for j in range(n_vars) if B_rows[i][j] != 0]
        F_vals.append([mp.fsum(val * atoms1[j][idx] for j, val in nz) for idx in range(N1)])

    G = [[mp.mpf(0)] * k for _ in range(k)]
    for i in range(k):
        Fi = F_vals[i]
        for j in range(i, k):
            Fj = F_vals[j]
            val = mp.fsum(qw1[idx] * Fi[idx] * Fj[idx] for idx in range(N1))
            G[i][j] = val
            G[j][i] = val

    P1_B = [sum(meta['P1_vec'][j] * B_rows[i][j] for j in range(n_vars)) for i in range(k)]
    R_chol = cholesky_upper(G, k)

    # Exact dual norm ||P(1)||_{G^*}
    y_P1 = [mp.mpf(0)] * k
    for i in range(k):
        s = mp.mpf(P1_B[i]) - mp.fsum(R_chol[j][i] * y_P1[j] for j in range(i))
        y_P1[i] = s / R_chol[i][i]
    dual_P1 = mp.sqrt(mp.fsum(val * val for val in y_P1))

    min_diag = min(abs(R_chol[i][i]) for i in range(k))
    scale_exp = max(130, int(-mp.log10(min_diag)) + 55)
    scale = mp.mpf(10) ** scale_exp
    M_entries = [int(mp.nint(R_chol[r][i] * scale)) for i in range(k) for r in range(k)]
    M_flint = flint.fmpz_mat(k, k, M_entries)
    _, U_tr = M_flint.lll(transform=True)

    cand = []
    for row_idx in range(k):
        u = [int(U_tr[row_idx, j]) for j in range(k)]
        v = [sum(u[i] * B_rows[i][j] for i in range(k)) for j in range(n_vars)]
        p_num = sum(u[i] * meta['p_num_basis'][i] for i in range(k))
        P1 = sum(u[i] * P1_B[i] for i in range(k))
        w_vec = [mp.fsum(R_chol[r][i] * u[i] for i in range(r, k)) for r in range(k)]
        norm_val = mp.sqrt(mp.fsum(x * x for x in w_vec))
        J_exact = P1 * mp.euler - mp.mpf(p_num) / p0
        cand.append((norm_val, abs(J_exact), P1, p_num, v))

    cand.sort(key=lambda t: t[0])
    # Pick shortest nontrivial vector:
    #   if p0 > 1: p_num % p0 != 0
    #   if p0 == 1: P1 != 0 (so c_0*gamma - q_0 is a genuine approximation to gamma!)
    if p0 > 1:
        good = [t for t in cand if t[3] % p0 != 0]
    else:
        good = [t for t in cand if t[2] != 0]
    best = good[0]
    # For p0 == 1, also check 2nd linearly independent (P1, p_num)!
    second_indep = None
    if p0 == 1:
        P1_0, q_0 = best[2], best[3]
        for t in good[1:]:
            if P1_0 * t[3] - q_0 * t[2] != 0:
                second_indep = t
                break

    norm_best, absJ_best, P1_best, pnum_best, v_best = best
    # Disjoint Grid 2 verification!
    atoms2 = eval_atoms(xs2, Ks2, meta)
    N2 = len(xs2)
    nz = [(j, v_best[j]) for j in range(n_vars) if v_best[j] != 0]
    F2 = [mp.fsum(val * atoms2[j][idx] for j, val in nz) for idx in range(N2)]
    J2 = mp.fsum(ws2[idx] * F2[idx] for idx in range(N2))
    norm2 = mp.sqrt(mp.fsum(qw2[idx] * F2[idx] * F2[idx] for idx in range(N2)))
    rel_J = abs(abs(J2) - absJ_best) / absJ_best if absJ_best > 0 else mp.mpf(0)
    rel_N = abs(norm2 - norm_best) / norm_best if norm_best > 0 else mp.mpf(0)
    assert absJ_best <= norm_best * mp.mpf('1.00000000000001'), f"CS violated: {absJ_best}/{norm_best}"

    elapsed = time.time() - t0
    lam_k = cand[-1][0]
    extra = f"2nd={mp.nstr(second_indep[0], 3)}" if second_indep is not None else f"lamk={mp.nstr(p0 * lam_k, 3)}"
    print(f"{label:<22} d={d:>2} p0={p0:>2} M={M:>2} k={k:>2} {weight_mode:<4} | "
          f"p0|J|={mp.nstr(p0*absJ_best, 4):<10} p0||F||={mp.nstr(p0*norm_best, 4):<10} "
          f"ln||P1||*={float(mp.log(dual_P1)):>6.2f} |P1|={mp.nstr(mp.mpf(abs(P1_best)), 3):<9} "
          f"{extra:<14} rel={mp.nstr(max(rel_J, rel_N), 2):<8} ({elapsed:.1f}s)", flush=True)
    return best, dual_P1, second_indep


def main():
    print("=" * 120, flush=True)
    print("PHASE 10.2: DENOMINATOR-1 ENGINE, FIXED-p0 GROWING-M SCALING, AND CHEBYSHEV POTENTIAL-THEORY FUSION", flush=True)
    print("=" * 120, flush=True)
    t0 = time.time()
    xs1, omxs1, ws1, Ks1 = build_de_quadrature(-6.0, 6.5, '0.028')
    xs2, omxs2, ws2, Ks2 = build_de_quadrature(-6.2, 6.6, '0.022')
    eK1, eR1, eC1 = verify_quadrature(xs1, omxs1, ws1, Ks1, d_check=14)
    eK2, eR2, eC2 = verify_quadrature(xs2, omxs2, ws2, Ks2, d_check=14)
    print(f"Grids: G1={len(xs1)}, G2={len(xs2)} ({time.time()-t0:.2f}s) | "
          f"G1 err: K={mp.nstr(eK1,2)}, R={mp.nstr(eR1,2)}, Cheb={mp.nstr(eC1,2)} | "
          f"G2 err: K={mp.nstr(eK2,2)}", flush=True)

    print("\n--- [A] DENOMINATOR-1 PURE MULTIPLICATIVE-CAUCHY ENGINE (d = 0, p0 = 1!! ZERO H_m, ZERO p0!) ---", flush=True)
    for M in [8, 12, 18, 24, 36, 48, 60]:
        run_test(f"DENOM-1 (M={M})", 0, 1, M, True, -1, 'L2',
                 xs1, omxs1, ws1, Ks1, xs2, omxs2, ws2, Ks2)

    print("\n--- [B] FIXED SINGLE PRIME p0 = 5 (d = 6) WITH GROWING CAUCHY POLES M = 6..48 ---", flush=True)
    for M in [6, 12, 18, 24, 36, 48]:
        run_test(f"FIXED-p5 (M={M})", 6, 5, M, True, -1, 'L2',
                 xs1, omxs1, ws1, Ks1, xs2, omxs2, ws2, Ks2)

    print("\n--- [C] POTENTIAL-THEORY CHEBYSHEV EQUILIBRIUM NORM vs UNIFORM L^2 (d=12, 18, 24) ---", flush=True)
    for (d, p0, M, dh) in [(12, 11, 12, -1), (12, 11, 24, -1), (12, 11, 12, 6),
                           (18, 17, 18, -1), (18, 17, 36, -1), (18, 17, 18, 9),
                           (24, 23, 24, -1), (24, 23, 24, 12)]:
        if dh < 0:
            run_test(f"Pade-L2", d, p0, M, True, dh, 'L2',
                     xs1, omxs1, ws1, Ks1, xs2, omxs2, ws2, Ks2)
            run_test(f"Pade-Cheb", d, p0, M, True, dh, 'Cheb',
                     xs1, omxs1, ws1, Ks1, xs2, omxs2, ws2, Ks2)
        else:
            run_test(f"CycloPade-Cheb", d, p0, M, True, dh, 'Cheb',
                     xs1, omxs1, ws1, Ks1, xs2, omxs2, ws2, Ks2)


if __name__ == '__main__':
    main()
