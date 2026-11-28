"""
Phase 10 Experiment 1: CROSS-DOMAIN FUSION — The Padé–Cauchy–Stieltjes–MLC Single-Prime Engine
==============================================================================================
Fuses FIVE mathematical domains simultaneously:
  1. Complex Analysis / Hermite–Padé Approximation:
       F(x) = P(x) * K(x) - Q(x) - sum_{k=1}^M b_k / (k + x)
       where K(x) = 1/(1-x) + 1/ln(x) is the non-holonomic Stieltjes kernel (ZERO delta coupling!).
  2. Multiplicative Number Theory (Generalized MLC Lattice L_MC(d, M)):
       prod_{m=0}^d (m+1)^{c_m} * prod_{k=1}^M (k/(k+1))^{b_k} = 1
       eliminates ALL ln(p) identically, while Cauchy poles b_k/(k+x) add ZERO rational denominator!
  3. p-adic / Modular Arithmetic (Single-Prime Full Sieve Lambda_{d,M}^{sieve(p0)}):
       For prime p0 in (d/2, d], annihilates ALL prime powers dividing d_d / p0 across BOTH
       P(x) (via H_m) AND Q(x) (via 1/(j+1)), collapsing the denominator from d_d ~ e^d down to
       ONE SINGLE PRIME p0 <= d, with exact congruence:
         p_num = p0 * (sum c_m H_m + sum q_j/(j+1)) == (sum_{m=p0}^d c_m) + q_{p0-1} (mod p0).
  4. Functional Analysis / Operator Theory:
       Ordinary L^2([0,1]) norm bounds |J(P,Q,b)| = |int_0^1 F(x) dx| <= ||F||_{L^2[0,1]}
       with EXACT CONSTANT 1 and 100% BLINDNESS TO GAMMA!
  5. Geometry of Numbers (LLL + Dual Transference):
       Compares ALL FOUR cross-domain engines head-to-head:
         - Mode 0: Pure P(x) K(x) in L^2[0,1] (baseline polynomial MLC-sieve)
         - Mode 1: P(x) K(x) - sum b_k/(k+x) (Cauchy-pole MLC-sieve, Q=0)
         - Mode 2: P(x) K(x) - Q(x) - sum b_k/(k+x) (FULL Padé–Cauchy–Stieltjes–MLC Fusion!)
         - Mode 3: Cyclotomic Half-Integer Gauss-Digamma x^{m-1/2} + Full Padé–Cauchy–Stieltjes Fusion!

Zero-Bug Verification Protocol:
  - Double-exponential (DE) quadrature under x = e^{-t} (where K(e^{-t}) = 1/(1-e^{-t}) - 1/t
    is smooth/analytic at t=0 and exponentially damped by e^{-t} dt!).
  - Independent check of ALL moments against exact formulas to >100 digits.
  - Independent verification of the best LLL vector on a SECOND disjoint DE grid!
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


def largest_prime_le(n: int) -> int:
    for p in range(n, 1, -1):
        if is_prime(p):
            return p
    raise ValueError("No prime")


def vp(p: int, n: int) -> int:
    v = 0
    while n > 0 and n % p == 0:
        n //= p
        v += 1
    return v


def lcm_up_to(n: int) -> int:
    L = 1
    for k in range(2, n + 1):
        L = math.lcm(L, k)
    return L


def K_of_exp_neg_t(t):
    """Exact K(e^{-t}) = 1/(1 - e^{-t}) - 1/t, numerically stable near t = 0."""
    if t < mp.mpf('1e-12'):
        # 1/(1 - e^{-t}) - 1/t = 1/2 + t/12 - t^3/720 + t^5/30240 - t^7/1209600
        # Use Bernoulli series for full precision when t is very small!
        # Even simpler: compute with extra guard digits or exact series:
        s = mp.mpf('0.5')
        t2 = t * t
        tp = t
        # B_2/2! t + B_4/4! t^3 + ... -> 1/(1-e^{-t}) = 1/t + 1/2 + sum_{k>=1} B_{2k}/(2k)! t^{2k-1}
        for k in range(1, 35):
            term = mp.bernoulli(2 * k) / mp.factorial(2 * k) * tp
            s += term
            if abs(term) < mp.mpf(10) ** (-(mp.mp.dps + 10)):
                break
            tp *= t2
        return s
    em = mp.exp(-t)
    return mp.mpf(1) / (1 - em) - mp.mpf(1) / t


def build_de_quadrature(n_neg: int, n_pos: int, h_val: str):
    """
    Double-exponential quadrature for int_0^1 f(x) dx = int_0^inf f(e^{-t}) e^{-t} dt
    using t(s) = exp(s - exp(-s)), dt/ds = t(s) * (1 + exp(-s)).
    Weight for x-integral is w_i = h * dt/ds * exp(-t).
    """
    h = mp.mpf(h_val)
    xs = []
    ws = []
    Ks = []
    for j in range(-n_neg, n_pos + 1):
        s = j * h
        ems = mp.exp(-s)
        arg = s - ems
        if arg > 12:
            # t > e^{12} ~ 1.6e5 => e^{-t} < 10^{-70000}, negligible
            continue
        t = mp.exp(arg)
        if t > 750:
            continue
        em_t = mp.exp(-t)
        dtds = t * (1 + ems)
        w = h * dtds * em_t
        if w < mp.mpf(10) ** (-(mp.mp.dps + 20)):
            continue
        xs.append(em_t)
        ws.append(w)
        Ks.append(K_of_exp_neg_t(t))
    return xs, ws, Ks


def verify_quadrature(xs, ws, Ks, d_check: int = 12):
    """Verify DE quadrature on x^m K(x), x^m, and 1/(k+x) to high precision."""
    H = mp.mpf(0)
    max_err_K = mp.mpf(0)
    max_err_R = mp.mpf(0)
    for m in range(d_check + 1):
        if m > 0:
            H += mp.mpf(1) / m
        exact_K = mp.euler - H + mp.log(m + 1)
        num_K = mp.fsum(ws[i] * (xs[i] ** m) * Ks[i] for i in range(len(xs)))
        err_K = abs(num_K - exact_K)
        if err_K > max_err_K:
            max_err_K = err_K
    for k in range(1, d_check + 1):
        exact_R = mp.log(mp.mpf(k + 1) / k)
        num_R = mp.fsum(ws[i] / (k + xs[i]) for i in range(len(xs)))
        err_R = abs(num_R - exact_R)
        if err_R > max_err_R:
            max_err_R = err_R
    # Also check half-integer moment int_0^1 x^{m-1/2} K(x) dx
    max_err_half = mp.mpf(0)
    H_odd = mp.mpf(0)
    for m in range(min(d_check, 8) + 1):
        if m > 0:
            H_odd += mp.mpf(1) / (2 * m - 1)
        exact_h = mp.euler + mp.log(2 * m + 1) + mp.log(2) - 2 * H_odd
        num_h = mp.fsum(ws[i] * (xs[i] ** (m - mp.mpf('0.5'))) * Ks[i] for i in range(len(xs)))
        err_h = abs(num_h - exact_h)
        if err_h > max_err_half:
            max_err_half = err_h
    return max_err_K, max_err_R, max_err_half


def integer_kernel_basis(A_rows):
    """
    Compute a unimodular Z-basis (as list of integer row vectors) of
    {v in Z^n : A * v = 0} using flint HNF + Euclidean LLL pre-reduction.
    """
    if not A_rows:
        raise ValueError("Empty constraint matrix")
    m = len(A_rows)
    n = len(A_rows[0])
    # Transpose A to n x m so left-unimodular U satisfies U * A^T = H
    AT = flint.fmpz_mat(n, m, [A_rows[r][c] for c in range(n) for r in range(m)])
    H, U = AT.hnf(transform=True)
    # Rows of H that are all zero correspond to rows of U in ker(A)!
    ker_rows = []
    for i in range(n):
        if all(int(H[i, j]) == 0 for j in range(m)):
            ker_rows.append([int(U[i, j]) for j in range(n)])
    if not ker_rows:
        return []
    Kmat = flint.fmpz_mat(len(ker_rows), n, [x for row in ker_rows for x in row])
    Kmat = Kmat.lll()
    return [[int(Kmat[i, j]) for j in range(n)] for i in range(Kmat.nrows())]


def build_lattice(d: int, p0: int, mode: str, M: int = 0, d_half: int = 0):
    """
    Construct the exact Single-Prime Sieved Lattice Basis B (rank k x n_vars)
    for:
      - mode == 'poly':  P(x) K(x), vars = [c_0..c_d]
      - mode == 'cauchy': P(x) K(x) - sum_{k=1}^M b_k/(k+x), vars = [c_0..c_d, b_1..b_M]
      - mode == 'pade':  P(x) K(x) - Q(x) - sum_{k=1}^M b_k/(k+x),
                         vars = [c_0..c_d, q_0..q_{d-1}, b_1..b_M]
      - mode == 'cyclotomic_pade':
                         P(x) K(x) + sum_{m=0}^{d_half} h_m x^{m-1/2} K(x) - Q(x) - sum_{k=1}^M b_k/(k+x)
                         vars = [c_0..c_d, h_0..h_{d_half}, q_0..q_{d-1}, b_1..b_M]

    Returns:
      B_rows: Z-basis of Lambda^{sieve(p0)} (k x n_vars)
      meta: dict with slice indices, exact harmonic coefficients, p_num_vec (exact integer vector
            giving p0 * rat_part(v) = dot(p_num_vec, v)), P1_vec (coeff of gamma), and tail_vec (mod p0).
    """
    n_c = d + 1
    n_h = (d_half + 1) if mode == 'cyclotomic_pade' else 0
    n_q = d if mode in ('pade', 'cyclotomic_pade') else 0
    n_b = M if mode in ('cauchy', 'pade', 'cyclotomic_pade') else 0
    n_vars = n_c + n_h + n_q + n_b

    # Max integer appearing inside ln(...)
    max_log_n = max(d + 1, M + 1, (2 * d_half + 1) if n_h > 0 else 1)
    P_list = primes_up_to(max_log_n)

    # 1. Exact multiplicative log-cancellation constraints A_log * v = 0
    #    - c_m contributes +ln(m+1)
    #    - h_m contributes +ln(2m+1) + ln(2)
    #    - q_j contributes 0
    #    - b_k contributes -(ln(k+1) - ln(k)) = ln(k) - ln(k+1)
    A_log = []
    for p in P_list:
        row = [0] * n_vars
        for m in range(n_c):
            row[m] = vp(p, m + 1)
        for m in range(n_h):
            val = vp(p, 2 * m + 1) + (1 if p == 2 else 0)
            row[n_c + m] = val
        for k in range(1, n_b + 1):
            row[n_c + n_h + n_q + (k - 1)] = vp(p, k) - vp(p, k + 1)
        if any(row):
            A_log.append(row)

    # 2. Exact rational harmonic part:
    #    int_0^1 F(x) dx = (sum c_m + sum h_m) * gamma - R_rat(v)
    #    where:
    #      R_rat(v) = sum_{m=1}^d c_m H_m + sum_{m=1}^{d_half} h_m * (2 * H_odd(m)) + sum_{j=0}^{d-1} q_j / (j+1)
    H_frac = [Fraction(0)]
    for m in range(1, d + 1):
        H_frac.append(H_frac[-1] + Fraction(1, m))
    H_odd_frac = [Fraction(0)]
    for m in range(1, d_half + 1):
        H_odd_frac.append(H_odd_frac[-1] + Fraction(1, 2 * m - 1))

    rat_fracs = [Fraction(0)] * n_vars
    for m in range(n_c):
        rat_fracs[m] = H_frac[m]
    for m in range(n_h):
        rat_fracs[n_c + m] = 2 * H_odd_frac[m]
    for j in range(n_q):
        rat_fracs[n_c + n_h + j] = Fraction(1, j + 1)
    # Note: b_k has rat_fracs = 0 (ZERO DENOMINATOR!!)

    # Compute common denominator D_all of rat_fracs
    D_all = 1
    for fr in rat_fracs:
        D_all = math.lcm(D_all, fr.denominator)
    assert D_all % p0 == 0, f"p0={p0} must divide D_all"
    # Note: if d_half > 0, check whether p0^2 | D_all?
    # For odd p0 in (d/2, d], 2*d_half - 1 < 2*p0 ensures v_{p0}(D_all) == 1!
    assert (D_all // p0) % p0 != 0, f"p0^2 divides D_all={D_all}! Reduce d_half."

    D_sieve = D_all // p0  # Annihilate ALL prime powers in D_sieve!

    # First get unimodular Z-basis of L_MC (satisfying A_log * v = 0)
    B_mc = integer_kernel_basis(A_log)
    k_mc = len(B_mc)

    # Integer vector R_scaled = D_all * rat_fracs
    R_scaled = [int(fr * D_all) for fr in rat_fracs]

    # Single-prime sieve condition on w in Z^{k_mc}:
    #   (R_scaled . (w * B_mc)) == 0 (mod D_sieve)
    # Equivalently, introduce slack integer t:
    #   sum_i w_i * (R_scaled . B_mc[i]) - D_sieve * t = 0
    sieve_coeffs = [sum(R_scaled[j] * B_mc[i][j] for j in range(n_vars)) for i in range(k_mc)]
    sieve_row = sieve_coeffs + [-D_sieve]
    K_sieve = integer_kernel_basis([sieve_row])

    # Project off the slack coordinate t and compose with B_mc
    B_sieve_raw = []
    for u in K_sieve:
        v = [sum(u[i] * B_mc[i][j] for i in range(k_mc)) for j in range(n_vars)]
        B_sieve_raw.append(v)

    # Verify exact rank and single-prime divisibility, then Euclidean LLL pre-reduce
    Bmat = flint.fmpz_mat(len(B_sieve_raw), n_vars, [x for row in B_sieve_raw for x in row])
    Bmat = Bmat.lll()
    B_rows = [[int(Bmat[i, j]) for j in range(n_vars)] for i in range(Bmat.nrows())]

    # Verify EVERY basis vector satisfies A_log * v = 0 and D_sieve | (R_scaled . v)!
    for v in B_rows:
        for row in A_log:
            assert sum(row[j] * v[j] for j in range(n_vars)) == 0
        rs = sum(R_scaled[j] * v[j] for j in range(n_vars))
        assert rs % D_sieve == 0

    # Gamma coefficient vector P1_vec
    P1_vec = [0] * n_vars
    for m in range(n_c):
        P1_vec[m] = 1
    for m in range(n_h):
        P1_vec[n_c + m] = 1

    # Tail congruence vector (mod p0):
    # p_num = (R_scaled . v) / D_sieve
    # Check exact formula for p_num(v) for each basis vector
    p_num_basis = [sum(R_scaled[j] * v[j] for j in range(n_vars)) // D_sieve for v in B_rows]

    meta = {
        'd': d, 'p0': p0, 'mode': mode, 'M': M, 'd_half': d_half,
        'n_c': n_c, 'n_h': n_h, 'n_q': n_q, 'n_b': n_b, 'n_vars': n_vars,
        'D_all': D_all, 'D_sieve': D_sieve,
        'R_scaled': R_scaled, 'P1_vec': P1_vec,
        'p_num_basis': p_num_basis, 'rat_fracs': rat_fracs,
    }
    return B_rows, meta


def eval_basis_on_grid(xs, Ks, meta):
    """Evaluate the n_vars atomic functions phi_j(x) at all quadrature nodes."""
    n_c, n_h, n_q, n_b = meta['n_c'], meta['n_h'], meta['n_q'], meta['n_b']
    N_nodes = len(xs)
    # Precompute powers x^m
    x_pows = [[mp.mpf(1)] * N_nodes]
    max_p = max(n_c, n_q, n_h)
    for m in range(1, max_p + 1):
        prev = x_pows[-1]
        x_pows.append([prev[i] * xs[i] for i in range(N_nodes)])

    cols = []
    # c_m: x^m * K(x)
    for m in range(n_c):
        cols.append([x_pows[m][i] * Ks[i] for i in range(N_nodes)])
    # h_m: x^{m - 1/2} * K(x)
    if n_h > 0:
        inv_sqrt_x = [mp.mpf(1) / mp.sqrt(xs[i]) for i in range(N_nodes)]
        for m in range(n_h):
            cols.append([x_pows[m][i] * inv_sqrt_x[i] * Ks[i] for i in range(N_nodes)])
    # q_j: -x^j
    for j in range(n_q):
        cols.append([-x_pows[j][i] for i in range(N_nodes)])
    # b_k: -1/(k + x)
    for k in range(1, n_b + 1):
        cols.append([-mp.mpf(1) / (k + xs[i]) for i in range(N_nodes)])
    return cols


def cholesky_upper(G, k: int):
    """Exact high-precision upper-triangular Cholesky R with R^T R = G."""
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
    # Return upper R = L^T
    return [[L[j][i] if j >= i else mp.mpf(0) for j in range(k)] for i in range(k)]


def run_engine(d: int, p0: int, mode: str, M: int, d_half: int,
               xs1, ws1, Ks1, xs2, ws2, Ks2):
    t0 = time.time()
    B_rows, meta = build_lattice(d, p0, mode, M=M, d_half=d_half)
    k = len(B_rows)
    n_vars = meta['n_vars']

    # Build L^2([0,1]) Gram matrix directly on the lattice basis B_rows
    # First evaluate atomic functions on Grid 1
    atom_cols = eval_basis_on_grid(xs1, Ks1, meta)
    N1 = len(xs1)
    # Build basis function values F_i(x_node) = sum_j B_rows[i][j] * atom_cols[j][node]
    F_vals = []
    for i in range(k):
        row = B_rows[i]
        nz = [(j, row[j]) for j in range(n_vars) if row[j] != 0]
        F_vals.append([mp.fsum(val * atom_cols[j][idx] for j, val in nz) for idx in range(N1)])

    # Gram matrix G[i][j] = int_0^1 F_i(x) F_j(x) dx
    G = [[mp.mpf(0)] * k for _ in range(k)]
    for i in range(k):
        Fi = F_vals[i]
        for j in range(i, k):
            Fj = F_vals[j]
            val = mp.fsum(ws1[idx] * Fi[idx] * Fj[idx] for idx in range(N1))
            G[i][j] = val
            G[j][i] = val

    # Compute exact dual norm of P(1) in (Lambda otimes R, G)!
    # ||P(1)||_{G^*} = sqrt( P1_B^T * G^{-1} * P1_B )
    P1_B = [sum(meta['P1_vec'][j] * B_rows[i][j] for j in range(n_vars)) for i in range(k)]
    R_chol = cholesky_upper(G, k)
    # Solve R_chol^T y = P1_B (forward substitution)
    y_P1 = [mp.mpf(0)] * k
    for i in range(k):
        s = mp.mpf(P1_B[i]) - mp.fsum(R_chol[j][i] * y_P1[j] for j in range(i))
        y_P1[i] = s / R_chol[i][i]
    dual_norm_P1 = mp.sqrt(mp.fsum(val * val for val in y_P1))
    beta_eff = float(mp.log(dual_norm_P1) / d) if dual_norm_P1 > 0 else 0.0

    # Also compute Minkowski geometric mean det(G)^{1/(2k)}
    log_det_half = mp.fsum(mp.log(R_chol[i][i]) for i in range(k))
    mink_root = mp.exp(log_det_half / k)

    # Scale R_chol by 10^scale_pow and LLL reduce with C-speed flint!
    # Wait: R_chol has columns corresponding to basis vectors (G = R^T R),
    # so row i of M_lll is column i of R_chol!
    # Check dynamic range of R_chol:
    max_diag = max(abs(R_chol[i][i]) for i in range(k))
    min_diag = min(abs(R_chol[i][i]) for i in range(k))
    # Choose scale so smallest entries retain plenty of precision
    scale_exp = max(120, int(-mp.log10(min_diag)) + 50)
    scale = mp.mpf(10) ** scale_exp
    M_entries = []
    for i in range(k):
        for r in range(k):
            # row i, col r = R_chol[r][i]
            M_entries.append(int(mp.nint(R_chol[r][i] * scale)))
    M_flint = flint.fmpz_mat(k, k, M_entries)
    M_red, U_tr = M_flint.lll(transform=True)

    # Extract all k reduced vectors and find shortest NON-DIVISIBLE (p0 nmid p_num) vector!
    # Also compute exact L^2 norm via G and exact integral J = P(1)*gamma - p_num/p0!
    best_idx = None
    best_norm = None
    norms_all = []
    for row_idx in range(k):
        u = [int(U_tr[row_idx, j]) for j in range(k)]
        # Exact coefficient vector v = u * B_rows
        v = [sum(u[i] * B_rows[i][j] for i in range(k)) for j in range(n_vars)]
        p_num = sum(u[i] * meta['p_num_basis'][i] for i in range(k))
        P1 = sum(u[i] * P1_B[i] for i in range(k))
        # Exact quadratic norm via R_chol * u:
        # w = R_chol * u => ||w||^2 = u^T G u
        w_vec = [mp.fsum(R_chol[r][i] * u[i] for i in range(r, k)) for r in range(k)]
        l2_norm = mp.sqrt(mp.fsum(x * x for x in w_vec))
        J_exact = P1 * mp.euler - mp.mpf(p_num) / p0
        norms_all.append((l2_norm, abs(J_exact), P1, p_num, v, u))
        if p_num % p0 != 0:
            if best_norm is None or l2_norm < best_norm:
                best_norm = l2_norm
                best_idx = row_idx

    norms_sorted = sorted(norms_all, key=lambda t: t[0])
    lam_1 = norms_sorted[0][0]
    lam_k = norms_sorted[-1][0]

    # Independent disjoint-grid verification of the best non-divisible vector!
    l2_best, absJ_best, P1_best, pnum_best, v_best, _ = norms_all[best_idx]
    atom_cols2 = eval_basis_on_grid(xs2, Ks2, meta)
    N2 = len(xs2)
    nz_best = [(j, v_best[j]) for j in range(n_vars) if v_best[j] != 0]
    F2 = [mp.fsum(val * atom_cols2[j][idx] for j, val in nz_best) for idx in range(N2)]
    J_grid2 = mp.fsum(ws2[idx] * F2[idx] for idx in range(N2))
    l2_grid2 = mp.sqrt(mp.fsum(ws2[idx] * F2[idx] * F2[idx] for idx in range(N2)))
    rel_err_J = abs(abs(J_grid2) - absJ_best) / absJ_best if absJ_best > 0 else mp.mpf(0)
    rel_err_L2 = abs(l2_grid2 - l2_best) / l2_best if l2_best > 0 else mp.mpf(0)

    # Check Cauchy-Schwarz inequality strictly!
    cs_ratio = absJ_best / l2_best
    assert cs_ratio <= mp.mpf('1.0000000000000001'), f"Cauchy-Schwarz violated: {cs_ratio}"

    elapsed = time.time() - t0
    return {
        'd': d, 'p0': p0, 'mode': mode, 'M': M, 'd_half': d_half, 'k': k, 'n_vars': n_vars,
        'p0_absJ': p0 * absJ_best,
        'p0_L2': p0 * l2_best,
        'p0_lam1': p0 * lam_1,
        'p0_lamk': p0 * lam_k,
        'slope_L2': float(mp.log(p0 * l2_best) / d),
        'slope_J': float(mp.log(p0 * absJ_best) / d),
        'beta_P1': beta_eff,
        'log_mink': float(mp.log(p0 * mink_root) / d),
        'P1': P1_best,
        'p_num': pnum_best,
        'rel_err_J': rel_err_J,
        'rel_err_L2': rel_err_L2,
        'cs_ratio': float(cs_ratio),
        'v_best': v_best,
        'elapsed': elapsed,
    }


def main():
    print("=" * 100, flush=True)
    print("PHASE 10.1: CROSS-DOMAIN FUSION — PADÉ–CAUCHY–STIELTJES–MLC SINGLE-PRIME ENGINE", flush=True)
    print("  100% BLIND TO GAMMA | EXACT CONSTANT 1 CAUCHY-SCHWARZ IN L^2([0,1]) | DISJOINT-GRID AUDIT", flush=True)
    print("=" * 100, flush=True)

    t0 = time.time()
    xs1, ws1, Ks1 = build_de_quadrature(n_neg=160, n_pos=360, h_val='0.025')
    xs2, ws2, Ks2 = build_de_quadrature(n_neg=200, n_pos=450, h_val='0.02')
    print(f"Built DE grids: Grid1={len(xs1)} nodes, Grid2={len(xs2)} nodes ({time.time()-t0:.2f}s)", flush=True)

    eK1, eR1, eH1 = verify_quadrature(xs1, ws1, Ks1, d_check=16)
    eK2, eR2, eH2 = verify_quadrature(xs2, ws2, Ks2, d_check=16)
    print(f"Grid1 moment max err: K={mp.nstr(eK1,3)}, R={mp.nstr(eR1,3)}, Half={mp.nstr(eH1,3)}", flush=True)
    print(f"Grid2 moment max err: K={mp.nstr(eK2,3)}, R={mp.nstr(eR2,3)}, Half={mp.nstr(eH2,3)}", flush=True)
    print("", flush=True)

    # Head-to-head comparison at d = 6, 12, 18, 24, 30
    header = (f"{'Mode':<18} {'d':>2} {'p0':>2} {'M':>2} {'dh':>2} {'k':>3} | "
              f"{'p0*|J|':>11} {'p0*||F||_L2':>11} {'ln/d':>7} {'beta_P1':>7} | "
              f"{'p0*lam_k':>11} {'|P(1)|':>10} {'rel2':>8} {'t(s)':>5}")
    print(header, flush=True)
    print("-" * len(header), flush=True)

    configs = [
        # d = 6 (p0 = 5)
        (6, 5, 'poly', 0, 0),
        (6, 5, 'cauchy', 6, 0),
        (6, 5, 'pade', 6, 0),
        (6, 5, 'pade', 12, 0),
        (6, 5, 'cyclotomic_pade', 6, 3),
        # d = 12 (p0 = 11)
        (12, 11, 'poly', 0, 0),
        (12, 11, 'cauchy', 12, 0),
        (12, 11, 'pade', 12, 0),
        (12, 11, 'pade', 24, 0),
        (12, 11, 'cyclotomic_pade', 12, 6),
        # d = 18 (p0 = 17)
        (18, 17, 'poly', 0, 0),
        (18, 17, 'cauchy', 18, 0),
        (18, 17, 'pade', 18, 0),
        (18, 17, 'pade', 36, 0),
        (18, 17, 'cyclotomic_pade', 18, 9),
        # d = 24 (p0 = 23)
        (24, 23, 'poly', 0, 0),
        (24, 23, 'cauchy', 24, 0),
        (24, 23, 'pade', 24, 0),
        (24, 23, 'cyclotomic_pade', 24, 12),
    ]

    cert_saved = None
    for (d, p0, mode, M, dh) in configs:
        res = run_engine(d, p0, mode, M, dh, xs1, ws1, Ks1, xs2, ws2, Ks2)
        if d == 6 and mode == 'pade' and M == 6:
            cert_saved = res
        print(f"{mode:<18} {d:>2} {p0:>2} {M:>2} {dh:>2} {res['k']:>3} | "
              f"{mp.nstr(res['p0_absJ'],4):>11} {mp.nstr(res['p0_L2'],4):>11} "
              f"{res['slope_L2']:>7.3f} {res['beta_P1']:>7.3f} | "
              f"{mp.nstr(res['p0_lamk'],4):>11} {mp.nstr(mp.mpf(abs(res['P1'])),3):>10} "
              f"{mp.nstr(res['rel_err_L2'],2):>8} {res['elapsed']:>5.1f}", flush=True)

    if cert_saved is not None:
        print("\n--- EXACT DEGREE-6 PADÉ–CAUCHY–STIELTJES–MLC CERTIFICATE (d=6, p0=5, M=6) ---", flush=True)
        v = cert_saved['v_best']
        c = v[:7]
        q = v[7:13]
        b = v[13:19]
        print(f"  c (P, deg 6): {c}", flush=True)
        print(f"  q (Q, deg 5): {q}", flush=True)
        print(f"  b (Cauchy 1..6): {b}", flush=True)
        print(f"  P(1) = {cert_saved['P1']}, p_num = {cert_saved['p_num']} (mod 5 = {cert_saved['p_num'] % 5})", flush=True)
        print(f"  5 * |J| = {mp.nstr(cert_saved['p0_absJ'], 12)}, 5 * ||F||_L2 = {mp.nstr(cert_saved['p0_L2'], 12)}", flush=True)


if __name__ == '__main__':
    main()
