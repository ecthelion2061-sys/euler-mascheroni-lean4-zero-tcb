"""
Phase 10 Experiment 3: SIX-DOMAIN FUSION — THE FAREY–HYPERBOLIC PADÉ–STIELTJES–MLC ENGINE!
==========================================================================================
Key Cross-Domain Breakthrough:
  For ANY reduced positive integer pair (a, q) with gcd(a, q) = 1 and a + q <= L
  (the inversion-symmetric Farey set F_L, invariant under r <-> 1/r!):
      int_0^1 (q / (a + q*x)) dx = ln(a + q) - ln(a)
  1. ZERO RATIONAL DENOMINATOR ADDED!
  2. ONLY introduces primes p <= L (sublinear: pi(L) ~ L / ln L constraints)!
  3. QUADRATICALLY MANY POLES |F_L| = sum_{n=2}^L phi(n) ~ (3/pi^2) L^2!
  4. COVERS BOTH HALVES OF K(x)'s SPECTRAL MEASURE d mu(r) = dr / (pi^2 + (ln r)^2):
     r = a/q in (0, 1) (clustering at the logarithmic branch point x = 0!) AND r in [1, inf)!

Tests:
  [A] PURE DENOMINATOR-1 FAREY-STIELTJES ENGINE (d = 0, p0 = 1!! ZERO H_m, ZERO p0!):
        F(x) = c_0 * K(x) - q_0 - sum_{(a,q) in F_L} b_{a,q} * q / (a + q*x)
        int_0^1 F(x) dx = c_0 * gamma - q_0   (EXACT DENOMINATOR = 1!!)
      Sweeps L = 4, 6, 8, 10, 12, 14, 16 in BOTH uniform L^2([0,1]) and Chebyshev norm!
  [B] FULL 6-DOMAIN FUSION: Farey F_L + Pade (P, Q) + Single-Prime Sieve p0 + Chebyshev Norm!
      At FIXED tiny degree d = 6, p0 = 5 (L = 6, 8, 10, 12) and d = 12, p0 = 11 (L = 8, 10, 12)!
"""

import math
import time
from fractions import Fraction
import mpmath as mp
import flint

mp.mp.dps = 340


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


def farey_pairs(L: int):
    """All (a, q) with a >= 1, q >= 1, gcd(a, q) = 1, a + q <= L (sorted by r = a/q)."""
    pairs = []
    for s in range(2, L + 1):
        for a in range(1, s):
            q = s - a
            if math.gcd(a, q) == 1:
                pairs.append((a, q))
    pairs.sort(key=lambda pq: pq[0] / pq[1])
    return pairs


def K_of_exp_neg_t(t):
    if t < mp.mpf('1e-10'):
        s = mp.mpf('0.5')
        t2 = t * t
        tp = t
        for k in range(1, 60):
            term = mp.bernoulli(2 * k) / mp.factorial(2 * k) * tp
            s += term
            if abs(term) < mp.mpf(10) ** (-(mp.mp.dps + 15)):
                break
            tp *= t2
        return s
    em = mp.exp(-t)
    return mp.mpf(1) / (1 - em) - mp.mpf(1) / t


def build_de_quadrature(s_min: float, s_max: float, h_val: str):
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
        if t > 850:
            continue
        em_t = mp.exp(-t)
        omx = -mp.expm1(-t)
        dtds = t * (1 + ems)
        w = h * dtds * em_t
        if w < mp.mpf(10) ** (-(mp.mp.dps + 20)):
            continue
        xs.append(em_t)
        omxs.append(omx)
        ws.append(w)
        Ks.append(K_of_exp_neg_t(t))
    return xs, omxs, ws, Ks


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


def build_farey_lattice(d: int, p0: int, L: int):
    """
    Build exact Z-basis of the Farey-Pade-MLC Single-Prime Sieve lattice:
      F(x) = sum_{m=0}^d c_m x^m K(x) - sum_{j=0}^{n_q-1} q_j x^j - sum_{(a,q) in F_L} b_{a,q} * q/(a + q*x)
    where n_q = 1 if d == 0 else d.
    Exact log constraint:
      sum c_m v_p(m+1) - sum b_{a,q} (v_p(a+q) - v_p(a)) = 0  for all primes p <= max(d+1, L).
    Exact rational part:
      R_rat = sum_{m=1}^d c_m H_m + sum_{j=0}^{n_q-1} q_j/(j+1)   (b_{a,q} contributes ZERO!).
    """
    pairs = farey_pairs(L)
    n_c = d + 1
    n_q = 1 if d == 0 else d
    n_f = len(pairs)
    n_vars = n_c + n_q + n_f

    max_log = max(d + 1, L)
    P_list = primes_up_to(max_log)

    A_log = []
    for p in P_list:
        row = [0] * n_vars
        for m in range(n_c):
            row[m] = vp(p, m + 1)
        for idx, (a, q) in enumerate(pairs):
            row[n_c + n_q + idx] = vp(p, a) - vp(p, a + q)
        if any(row):
            A_log.append(row)

    H_frac = [Fraction(0)]
    for m in range(1, d + 1):
        H_frac.append(H_frac[-1] + Fraction(1, m))
    rat_fracs = [Fraction(0)] * n_vars
    for m in range(n_c):
        rat_fracs[m] = H_frac[m]
    for j in range(n_q):
        rat_fracs[n_c + j] = Fraction(1, j + 1)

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
        K_sieve = integer_kernel_basis([sieve_coeffs + [-D_sieve]])
        B_raw = [[sum(u[i] * B_mc[i][j] for i in range(k_mc)) for j in range(n_vars)] for u in K_sieve]
        Bmat = flint.fmpz_mat(len(B_raw), n_vars, [x for row in B_raw for x in row]).lll()
        B_rows = [[int(Bmat[i, j]) for j in range(n_vars)] for i in range(Bmat.nrows())]

    for v in B_rows:
        for row in A_log:
            assert sum(row[j] * v[j] for j in range(n_vars)) == 0
        assert sum(R_scaled[j] * v[j] for j in range(n_vars)) % D_sieve == 0

    P1_vec = [1 if j < n_c else 0 for j in range(n_vars)]
    p_num_basis = [sum(R_scaled[j] * v[j] for j in range(n_vars)) // D_sieve for v in B_rows]

    meta = {
        'd': d, 'p0': p0, 'L': L, 'pairs': pairs,
        'n_c': n_c, 'n_q': n_q, 'n_f': n_f, 'n_vars': n_vars,
        'P1_vec': P1_vec, 'p_num_basis': p_num_basis,
    }
    return B_rows, meta


def eval_farey_atoms(xs, Ks, meta):
    n_c, n_q, pairs = meta['n_c'], meta['n_q'], meta['pairs']
    N = len(xs)
    max_p = max(n_c, n_q)
    x_pows = [[mp.mpf(1)] * N]
    for m in range(1, max_p + 1):
        prev = x_pows[-1]
        x_pows.append([prev[i] * xs[i] for i in range(N)])
    cols = []
    for m in range(n_c):
        cols.append([x_pows[m][i] * Ks[i] for i in range(N)])
    for j in range(n_q):
        cols.append([-x_pows[j][i] for i in range(N)])
    for (a, q) in pairs:
        q_mp = mp.mpf(q)
        a_mp = mp.mpf(a)
        cols.append([-q_mp / (a_mp + q_mp * xs[i]) for i in range(N)])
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


def run_farey(label: str, d: int, p0: int, L: int, weight_mode: str,
              xs1, omxs1, ws1, Ks1, xs2, omxs2, ws2, Ks2):
    t0 = time.time()
    B_rows, meta = build_farey_lattice(d, p0, L)
    k = len(B_rows)
    n_vars = meta['n_vars']

    if weight_mode == 'L2':
        qw1, qw2 = ws1, ws2
    else:
        qw1 = [ws1[i] * mp.pi * mp.sqrt(xs1[i] * omxs1[i]) for i in range(len(xs1))]
        qw2 = [ws2[i] * mp.pi * mp.sqrt(xs2[i] * omxs2[i]) for i in range(len(xs2))]

    atoms1 = eval_farey_atoms(xs1, Ks1, meta)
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

    y_P1 = [mp.mpf(0)] * k
    for i in range(k):
        s = mp.mpf(P1_B[i]) - mp.fsum(R_chol[j][i] * y_P1[j] for j in range(i))
        y_P1[i] = s / R_chol[i][i]
    dual_P1 = mp.sqrt(mp.fsum(val * val for val in y_P1))

    min_diag = min(abs(R_chol[i][i]) for i in range(k))
    scale_exp = max(160, int(-mp.log10(min_diag)) + 60)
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
    good = [t for t in cand if (t[3] % p0 != 0 if p0 > 1 else t[2] != 0)]
    best = good[0]
    second_indep = None
    if p0 == 1:
        P1_0, q_0 = best[2], best[3]
        for t in good[1:]:
            if P1_0 * t[3] - q_0 * t[2] != 0:
                second_indep = t
                break

    norm_best, absJ_best, P1_best, pnum_best, v_best = best
    atoms2 = eval_farey_atoms(xs2, Ks2, meta)
    N2 = len(xs2)
    nz = [(j, v_best[j]) for j in range(n_vars) if v_best[j] != 0]
    F2 = [mp.fsum(val * atoms2[j][idx] for j, val in nz) for idx in range(N2)]
    J2 = mp.fsum(ws2[idx] * F2[idx] for idx in range(N2))
    norm2 = mp.sqrt(mp.fsum(qw2[idx] * F2[idx] * F2[idx] for idx in range(N2)))
    rel_J = abs(abs(J2) - absJ_best) / absJ_best if absJ_best > 0 else mp.mpf(0)
    rel_N = abs(norm2 - norm_best) / norm_best if norm_best > 0 else mp.mpf(0)
    assert absJ_best <= norm_best * mp.mpf('1.00000000000001')

    elapsed = time.time() - t0
    lam_k = cand[-1][0]
    extra = f"2nd={mp.nstr(second_indep[0], 3)}" if second_indep is not None else f"lamk={mp.nstr(p0*lam_k, 3)}"
    print(f"{label:<22} d={d:>2} p0={p0:>2} L={L:>2} |F|={meta['n_f']:>2} k={k:>2} {weight_mode:<4} | "
          f"p0|J|={mp.nstr(p0*absJ_best, 4):<10} p0||F||={mp.nstr(p0*norm_best, 4):<10} "
          f"ln||P1||*={float(mp.log(dual_P1)):>6.2f} |P1|={mp.nstr(mp.mpf(abs(P1_best)), 3):<9} "
          f"{extra:<14} rel={mp.nstr(max(rel_J, rel_N), 2):<8} ({elapsed:.1f}s)", flush=True)
    return best, meta, second_indep


def main():
    print("=" * 128, flush=True)
    print("PHASE 10.3: SIX-DOMAIN FUSION — THE FAREY-HYPERBOLIC PADE-STIELTJES-MLC ENGINE", flush=True)
    print("  Inversion-Symmetric Farey Poles q/(a+qx) (a+q <= L, ZERO DENOM!) + Chebyshev Measure + Single-Prime Sieve", flush=True)
    print("=" * 128, flush=True)
    t0 = time.time()
    xs1, omxs1, ws1, Ks1 = build_de_quadrature(-6.1, 6.7, '0.025')
    xs2, omxs2, ws2, Ks2 = build_de_quadrature(-6.3, 6.8, '0.020')
    # Verify exact Farey integral on (a,q) = (1,2), (2,3), (3,5)
    err_f = max(abs(mp.fsum(ws1[i] * q / (a + q * xs1[i]) for i in range(len(xs1))) - mp.log(mp.mpf(a + q) / a))
                for (a, q) in [(1, 2), (2, 3), (3, 5), (1, 11)])
    print(f"Grids: G1={len(xs1)}, G2={len(xs2)} ({time.time()-t0:.2f}s) | Farey moment max err: {mp.nstr(err_f, 3)}", flush=True)

    print("\n--- [A] PURE DENOMINATOR-1 FAREY-STIELTJES ENGINE (d = 0, p0 = 1!! ZERO H_m, ZERO p0!) ---", flush=True)
    cert_d0 = None
    for L in [4, 6, 8, 10, 12, 14]:
        best, meta, sec = run_farey(f"FAREY-DENOM1", 0, 1, L, 'L2',
                                    xs1, omxs1, ws1, Ks1, xs2, omxs2, ws2, Ks2)
        if L == 6:
            cert_d0 = (best, meta, sec)
        run_farey(f"FAREY-DENOM1", 0, 1, L, 'Cheb',
                  xs1, omxs1, ws1, Ks1, xs2, omxs2, ws2, Ks2)

    print("\n--- [B] FULL 6-DOMAIN FUSION: FAREY + PADE + SINGLE-PRIME + CHEBYSHEV (d=6, p0=5 & d=12, p0=11) ---", flush=True)
    for L in [6, 8, 10, 12]:
        run_farey(f"FAREY-PADE-p5", 6, 5, L, 'Cheb',
                  xs1, omxs1, ws1, Ks1, xs2, omxs2, ws2, Ks2)
    for L in [8, 10, 12]:
        run_farey(f"FAREY-PADE-p11", 12, 11, L, 'Cheb',
                  xs1, omxs1, ws1, Ks1, xs2, omxs2, ws2, Ks2)

    if cert_d0 is not None:
        best, meta, sec = cert_d0
        norm_b, absJ_b, P1_b, q_b, v_b = best
        print("\n--- EXACT DENOMINATOR-1 FAREY CERTIFICATE (d=0, p0=1, L=6, ONLY PRIMES {2,3,5}!) ---", flush=True)
        print(f"  c_0 = {v_b[0]}, q_0 = {v_b[1]}, integral = {P1_b}*gamma - {q_b}", flush=True)
        print(f"  Farey poles (a, q) -> b_{{a,q}}:", flush=True)
        for idx, (a, q) in enumerate(meta['pairs']):
            if v_b[2 + idx] != 0:
                print(f"    ({a},{q}) [pole -({a}/{q})]: b = {v_b[2 + idx]}", flush=True)
        print(f"  |J| = {mp.nstr(absJ_b, 12)}, ||F||_L2 = {mp.nstr(norm_b, 12)}", flush=True)
        if sec is not None:
            print(f"  2nd indep: c_0={sec[2]}, q_0={sec[3]}, |J2|={mp.nstr(sec[1], 8)}, ||F2||_L2={mp.nstr(sec[0], 8)}", flush=True)


if __name__ == '__main__':
    main()
