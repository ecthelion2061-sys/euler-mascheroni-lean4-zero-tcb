"""
Experiment P4-1: Deep Exact-Rational & p-adic Dissection of Kalisch-Kaminer (arXiv:2610.13919, Oct 2026)
Meijer-G Conservative Matrix Field (CMF) for Euler's Constant gamma.

Goals:
1. Build the EXACT Meijer-G CMF M_r (Section 6 of arXiv:2610.13919) for arbitrary rank r >= 3
   (r = 3, 4, 5), verifying the conservation law M_{e_i}(p) M_{e_j}(p+e_i) = M_{e_j}(p) M_{e_i}(p+e_j)
   and the exact rank-3 showcase matrix M_{0,t}(n) on p. 19-20!
2. Identify ALL entries of the origin state vector S_r(0) for r = 3, 4, 5 via 80-digit mpmath + PSLQ
   (to see whether S_r(0) hides delta, zeta(2), zeta(3), or is pure gamma!).
3. Test an extensive grid of trajectories t in T_r (r = 3, 4, 5), including unbalanced b vectors,
   negative a vectors, and z != 1, computing EXACT reduced fractions p_n / q_n = P_n / Q_n with gcd=1.
4. Compute:
   (a) TRUE irrationality exponent delta_true(n) = -1 - log|P_n/Q_n - gamma| / log|Q_n|
       (AFTER dividing out ALL common prime factors gcd(p_n, q_n)!);
   (b) Prime-by-prime p-adic cancellation Phi_n = gcd(raw_p_n, raw_q_n), and v_p(Q_n) vs v_p(n!);
   (c) Dwork / Apery-style supercongruence probe modulo p, p^2, p^3 on Q_n and P_n!
"""

import math
from fractions import Fraction
import sympy as sp
import mpmath as mp

mp.mp.dps = 80


def build_meijer_cmf_symbolic(r: int):
    """
    Build the exact symbolic CMF basis matrices for G^{r, r-1}_{r-1, r}(a_1..a_{r-1}; b_1..b_r | z)
    from Section 6 (p. 13-14) of arXiv:2610.13919.
    Parameters: p_cnt = n_cnt = r-1, m_cnt = q_cnt = r.
    Differential equation:
      [ (-1)^(p-m-n) z prod_{j=1}^{r-1} (theta - a_j + 1) - prod_{j=1}^{r} (theta - b_j) ] G = 0
    Here p - m - n = (r-1) - r - (r-1) = -r, so (-1)^(-r) = (-1)^r.
    Wait: check Example 3 (r=3, p. 14):
      (-theta^3 + (b1+b2+b3 - z) theta^2 + ...) F = 0
    Indeed for r=3: (-1)^3 z (theta-a1+1)(theta-a2+1) - (theta-b1)(theta-b2)(theta-b3) = 0
      = -theta^3 + (b1+b2+b3 - z) theta^2 + ((a1+a2-2)z - (b1b2+b1b3+b2b3)) theta + (-(a1-1)(a2-1)z + b1b2b3) = 0!
    Exact match with p. 14!
    """
    theta = sp.Symbol('theta')
    z = sp.Symbol('z')
    a_syms = sp.symbols(f'a1:{r}')      # a1 .. a_{r-1}
    b_syms = sp.symbols(f'b1:{r+1}')    # b1 .. b_r

    poly_a = sp.Integer(1)
    for aj in a_syms:
        poly_a *= (theta - aj + 1)
    poly_b = sp.Integer(1)
    for bj in b_syms:
        poly_b *= (theta - bj)

    diff_poly = sp.Poly(sp.expand(((-1) ** r) * z * poly_a - poly_b), theta)
    # t_i = coeff of theta^i; leading coeff t_r = -1
    t_coeffs = [diff_poly.nth(i) for i in range(r + 1)]
    assert t_coeffs[r] == -1, f"Expected t_r = -1, got {t_coeffs[r]}"

    # M_theta has 1s on subdiagonal and -t_i / t_r = t_i on last column!
    M_theta = sp.zeros(r, r)
    for i in range(r - 1):
        M_theta[i + 1, i] = 1
    for i in range(r):
        M_theta[i, r - 1] = sp.expand(-t_coeffs[i] / t_coeffs[r])  # = t_coeffs[i]

    # Basis matrices (p. 14):
    # For 1 <= i <= n = r-1: M_{-e_i}(p; z) = M_theta(p; z) - (a_i - 1) I
    # For 1 <= j <= m = r:   M_{+e_{p+j}}(p; z) = -(M_theta(p; z) - b_j I)
    I_r = sp.eye(r)
    M_neg_a = [M_theta - (a_syms[i] - 1) * I_r for i in range(r - 1)]
    M_pos_b = [-(M_theta - b_syms[j] * I_r) for j in range(r)]
    return a_syms, b_syms, z, M_theta, M_neg_a, M_pos_b


def eval_M_neg_a_exact(r, a_vals, b_vals, z_val, idx):
    """Fast exact Fraction evaluation of M_{-e_{idx+1}}(a_vals, b_vals; z_val)."""
    # Compute t_0..t_{r-1} directly as Fraction coefficients of (-1)^r z prod(x - a_j + 1) - prod(x - b_j)
    # Poly represented as list c[0..deg]
    pa = [Fraction(1)]
    for aj in a_vals:
        c0 = Fraction(1) - Fraction(aj)
        new_pa = [Fraction(0)] * (len(pa) + 1)
        for k, v in enumerate(pa):
            new_pa[k] += v * c0
            new_pa[k + 1] += v
        pa = new_pa
    pb = [Fraction(1)]
    for bj in b_vals:
        c0 = -Fraction(bj)
        new_pb = [Fraction(0)] * (len(pb) + 1)
        for k, v in enumerate(pb):
            new_pb[k] += v * c0
            new_pb[k + 1] += v
        pb = new_pb

    sign = Fraction((-1) ** r) * Fraction(z_val)
    t = [sign * (pa[k] if k < len(pa) else Fraction(0)) - pb[k] for k in range(r)]

    # M_theta - (a_idx - 1) I
    shift = -(Fraction(a_vals[idx]) - 1)
    M = [[Fraction(0) for _ in range(r)] for _ in range(r)]
    for i in range(r):
        M[i][i] += shift
    for i in range(r - 1):
        M[i + 1][i] += Fraction(1)
    for i in range(r):
        M[i][r - 1] += t[i]
    return M


def eval_M_pos_b_exact(r, a_vals, b_vals, z_val, idx):
    """Fast exact Fraction evaluation of M_{+e_{r-1+idx+1}}(a_vals, b_vals; z_val) = -(M_theta - b_idx I)."""
    pa = [Fraction(1)]
    for aj in a_vals:
        c0 = Fraction(1) - Fraction(aj)
        new_pa = [Fraction(0)] * (len(pa) + 1)
        for k, v in enumerate(pa):
            new_pa[k] += v * c0
            new_pa[k + 1] += v
        pa = new_pa
    pb = [Fraction(1)]
    for bj in b_vals:
        c0 = -Fraction(bj)
        new_pb = [Fraction(0)] * (len(pb) + 1)
        for k, v in enumerate(pb):
            new_pb[k] += v * c0
            new_pb[k + 1] += v
        pb = new_pb

    sign = Fraction((-1) ** r) * Fraction(z_val)
    t = [sign * (pa[k] if k < len(pa) else Fraction(0)) - pb[k] for k in range(r)]

    M = [[Fraction(0) for _ in range(r)] for _ in range(r)]
    for i in range(r):
        M[i][i] += Fraction(b_vals[idx])
    for i in range(r - 1):
        M[i + 1][i] -= Fraction(1)
    for i in range(r):
        M[i][r - 1] -= t[i]
    return M


def mat_mul(A, B):
    r = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(r)) for j in range(r)] for i in range(r)]


def mat_inv_T(M):
    """Compute M^{-T} exactly over Fraction via Gauss-Jordan."""
    r = len(M)
    # Invert M^T directly
    A = [[M[j][i] for j in range(r)] + [Fraction(1 if i == j else 0) for j in range(r)] for i in range(r)]
    for col in range(r):
        piv = None
        for row in range(col, r):
            if A[row][col] != 0:
                piv = row
                break
        if piv is None:
            raise ValueError("Singular trajectory matrix!")
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for row in range(r):
            if row != col and A[row][col] != 0:
                f = A[row][col]
                A[row] = [A[row][k] - f * A[col][k] for k in range(2 * r)]
    return [row[r:] for row in A]


def trajectory_matrix_exact(r, s_vec, t_vec, n, z_val=1):
    """Compute M_{s, t}(n) for s, t in Z^{2r-1}, a_i <= 0, b_j >= 0."""
    p = [s_vec[k] + n * t_vec[k] for k in range(2 * r - 1)]
    M = [[Fraction(1 if i == j else 0) for j in range(r)] for i in range(r)]
    # First walk a-directions (negative shifts)
    for i in range(r - 1):
        step = t_vec[i]
        if step < 0:
            for _ in range(-step):
                Mstep = eval_M_neg_a_exact(r, p[:r - 1], p[r - 1:], z_val, i)
                M = mat_mul(M, Mstep)
                p[i] -= 1
        elif step > 0:
            for _ in range(step):
                p[i] += 1
                Mstep = eval_M_neg_a_exact(r, p[:r - 1], p[r - 1:], z_val, i)
                # M_{+e_i}(p_old) = M_{-e_i}(p_old + e_i)^{-1}
                Mstep_inv = mat_inv_T([[Mstep[b][a] for b in range(r)] for a in range(r)])
                M = mat_mul(M, Mstep_inv)
    # Next walk b-directions (positive shifts)
    for j in range(r):
        step = t_vec[r - 1 + j]
        if step > 0:
            for _ in range(step):
                Mstep = eval_M_pos_b_exact(r, p[:r - 1], p[r - 1:], z_val, j)
                M = mat_mul(M, Mstep)
                p[r - 1 + j] += 1
        elif step < 0:
            for _ in range(-step):
                p[r - 1 + j] -= 1
                Mstep = eval_M_pos_b_exact(r, p[:r - 1], p[r - 1:], z_val, j)
                Mstep_inv = mat_inv_T([[Mstep[b][a] for b in range(r)] for a in range(r)])
                M = mat_mul(M, Mstep_inv)
    return M


def init_p_q_vectors(r):
    """Definition 19 of arXiv:2610.13919."""
    p_vec = [Fraction(0)] * r
    q_vec = [Fraction(0)] * r
    for k in range(r - 2):
        p_vec[k] = Fraction(math.comb(r - 3, k))
    p_vec[r - 2] = Fraction((-1) ** (r - 1))
    p_vec[r - 1] = Fraction(0)
    for k in range(r - 1):
        q_vec[k] = Fraction(math.comb(r - 2, k))
    q_vec[r - 1] = Fraction((-1) ** (r - 1))
    return p_vec, q_vec


def v_p(n: int, p: int) -> int:
    if n == 0:
        return 999999
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def primes_up_to(limit: int):
    sieve = [True] * (limit + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, limit + 1, i):
                sieve[j] = False
    return [i for i, v in enumerate(sieve) if v]


def main():
    print("=" * 80)
    print("EXPERIMENT P4-1: EXACT DISSECTION OF KALISCH-KAMINER (arXiv:2610.13919)")
    print("=" * 80)

    # 1. Verify exact rank-3 showcase matrix M_{0, (0,0;1,1,1)}(n) against page 19-20!
    n_sym = sp.Symbol('n')
    a_syms, b_syms, z_sym, _, M_neg_a, M_pos_b = build_meijer_cmf_symbolic(3)
    # Test conservation law at a generic point
    p0 = [0, -1, 1, 2, 3]
    M_a0 = eval_M_neg_a_exact(3, p0[:2], p0[2:], 1, 0)
    M_b0_after_a0 = eval_M_pos_b_exact(3, [-1, -1], p0[2:], 1, 0)
    M_b0 = eval_M_pos_b_exact(3, p0[:2], p0[2:], 1, 0)
    M_a0_after_b0 = eval_M_neg_a_exact(3, p0[:2], [2, 2, 3], 1, 0)
    assert mat_mul(M_a0, M_b0_after_a0) == mat_mul(M_b0, M_a0_after_b0), "Conservation failed!"
    print("[CHECK 1] Rank-3 CMF conservation law M_{-e1}(p) M_{e3}(p-e1) = M_{e3}(p) M_{-e1}(p+e3): EXACT PASS")

    # Verify M_{0, (0,0;1,1,1)}(n) for n=0,1,2 against formula on p. 19
    for nv in [0, 1, 2, 3]:
        M_got = trajectory_matrix_exact(3, [0, 0, 0, 0, 0], [0, 0, 1, 1, 1], nv, 1)
        M_ref = [
            [Fraction(1), Fraction(nv ** 3), Fraction((nv - 1) * (3 * nv + 3) * (nv ** 2 + nv + 1))],
            [Fraction(2), Fraction(1 - 3 * nv ** 2), Fraction(-(nv + 1) * (8 * nv ** 2 + nv + 5))],
            [Fraction(1), Fraction(3 * nv + 2), Fraction(6 * nv * (nv + 1))],
        ]
        assert M_got == M_ref, f"Mismatch at n={nv}: {M_got} vs {M_ref}"
    print("[CHECK 2] Showcase trajectory matrix M_{0,(0,0;1,1,1)}(n) matches p.19-20 EXACTLY for n=0..3!")

    # 2. Identify ALL entries of S_r(0) for r = 3, 4, 5 via high-precision dual limit + PSLQ!
    print("\n" + "=" * 80)
    print("SECTION 2: ANATOMY OF ORIGIN STATE VECTOR S_r(0) VIA PSLQ (IS delta PRESENT?)")
    print("=" * 80)
    gamma_mp = mp.euler
    e_inv_mp = mp.exp(-1)
    ein1_mp = mp.quad(lambda t: (1 - mp.exp(-t)) / t, [0, 1])
    delta_mp = (ein1_mp - gamma_mp) * mp.e  # Gompertz constant!
    zeta2_mp = mp.zeta(2)
    zeta3_mp = mp.zeta(3)
    ln2_mp = mp.log(2)
    pi2_mp = mp.pi ** 2

    for r in [3, 4, 5]:
        t_diag = [0] * (r - 1) + [1] * r
        s0 = [0] * (2 * r - 1)
        # Iterate dual system M^{-T} to n = 60 (fast in mpmath)
        vec = [mp.mpf(0)] * r
        vec[-1] = mp.mpf(1)
        # Wait: Phi_M(n)^{-T} v = M(0)^{-T} M(1)^{-T} ... M(n-1)^{-T} v
        # So multiply from RIGHT: start at n_max-1 down to 0!
        N_lim = 70 if r == 3 else (55 if r == 4 else 45)
        for nv in range(N_lim - 1, -1, -1):
            M_nv = trajectory_matrix_exact(r, s0, t_diag, nv, 1)
            MinvT = mat_inv_T(M_nv)
            # multiply MinvT * vec
            new_vec = [mp.fsum(mp.mpf(MinvT[i][j].numerator) / mp.mpf(MinvT[i][j].denominator) * vec[j] for j in range(r)) for i in range(r)]
            # normalize by max abs to avoid overflow
            mx = max(abs(x) for x in new_vec)
            vec = [x / mx for x in new_vec]
        p_vec, q_vec = init_p_q_vectors(r)
        q_dot = mp.fsum(mp.mpf(q_vec[i].numerator) * vec[i] for i in range(r))
        S_est = [x / q_dot for x in vec]  # normalized so q_r^T S_r(0) = 1!
        p_dot = mp.fsum(mp.mpf(p_vec[i].numerator) * S_est[i] for i in range(r))
        err_g = abs(p_dot - gamma_mp)
        print(f"\nRank r = {r} (N={N_lim}), |p_r^T S - gamma| = {mp.nstr(err_g, 6)}:")
        basis_names = ["1", "gamma", "e^{-1}", "delta", "e^{-1}*delta", "zeta(2)", "gamma^2", "zeta(3)"]
        basis_vals = [mp.mpf(1), gamma_mp, e_inv_mp, delta_mp, e_inv_mp * delta_mp, zeta2_mp, gamma_mp ** 2, zeta3_mp]
        for k in range(r):
            rel = mp.pslq([S_est[k]] + basis_vals, tol=mp.mpf('1e-22'), maxcoeff=1000)
            rel_str = "NONE"
            if rel and rel[0] != 0:
                terms = []
                for idx_b, c in enumerate(rel[1:]):
                    if c != 0:
                        terms.append(f"({-c}/{rel[0]})*{basis_names[idx_b]}")
                rel_str = " + ".join(terms)
            print(f"  S_{r}(0)[{k}] = {mp.nstr(S_est[k], 25)}  --> PSLQ: {rel_str}")

    # 3. Exhaustive exact-rational + p-adic scan across trajectories in r = 3, 4, 5!
    print("\n" + "=" * 80)
    print("SECTION 3: EXACT REDUCED DENOMINATORS, TRUE IRRATIONALITY EXPONENT, & p-ADIC CANCELLATION")
    print("=" * 80)

    trajectories = [
        # (r, t_vec, z_val, N_max, label)
        (3, [0, 0, 1, 1, 1], 1, 35, "r=3 t=(0,0;1,1,1) [Rivoal gauge]"),
        (3, [-1, 0, 1, 1, 1], 1, 30, "r=3 t=(-1,0;1,1,1)"),
        (3, [-1, -1, 1, 1, 1], 1, 28, "r=3 t=(-1,-1;1,1,1)"),
        (3, [-2, -1, 1, 1, 1], 1, 25, "r=3 t=(-2,-1;1,1,1)"),
        (3, [0, 0, 1, 1, 2], 1, 30, "r=3 t=(0,0;1,1,2) [unbalanced b]"),
        (3, [-1, -1, 1, 1, 2], 1, 25, "r=3 t=(-1,-1;1,1,2)"),
        (3, [0, 0, 1, 1, 1], 2, 28, "r=3 t=(0,0;1,1,1) z=2 [gamma+ln2]"),
        (4, [0, 0, 0, 1, 1, 1, 1], 1, 26, "r=4 t=(0,0,0;1,1,1,1)"),
        (4, [-1, 0, 0, 1, 1, 1, 1], 1, 22, "r=4 t=(-1,0,0;1,1,1,1)"),
        (4, [0, 0, 0, 1, 1, 1, 2], 1, 22, "r=4 t=(0,0,0;1,1,1,2)"),
        (4, [0, 0, 0, 1, 1, 2, 2], 1, 22, "r=4 t=(0,0,0;1,1,2,2)"),
        (5, [0, 0, 0, 0, 1, 1, 1, 1, 1], 1, 20, "r=5 t=(0,0,0,0;1,1,1,1,1)"),
    ]

    for r, t_vec, z_val, N_max, label in trajectories:
        s0 = [0] * (2 * r - 1)
        p_vec, q_vec = init_p_q_vectors(r)
        target = gamma_mp + mp.log(z_val)
        # Forward product of M(n)^{-T}: Phi(n+1)^{-T} = Phi(n)^{-T} * M(n)^{-T}
        # Note: p^T Phi(n)^{-T} v and q^T Phi(n)^{-T} v!
        # Maintain row vectors row_p = p^T Phi(n)^{-T} and row_q = q^T Phi(n)^{-T} as exact Fractions!
        row_p = list(p_vec)
        row_q = list(q_vec)
        # Also test all basis seed vectors v = e_0 .. e_{r-1}, pick last generic e_{r-1}
        print(f"\n--- {label} ---")
        last_deltas = []
        seq_Q = []
        seq_P = []
        for n in range(1, N_max + 1):
            M_prev = trajectory_matrix_exact(r, s0, t_vec, n - 1, z_val)
            MinvT = mat_inv_T(M_prev)
            row_p = [sum(row_p[k] * MinvT[k][j] for k in range(r)) for j in range(r)]
            row_q = [sum(row_q[k] * MinvT[k][j] for k in range(r)) for j in range(r)]
            # Evaluate at v = e_{r-1} (or e_0 if zero)
            pv = row_p[-1]
            qv = row_q[-1]
            if qv == 0:
                continue
            ratio = pv / qv  # EXACT reduced Fraction!
            P_red = ratio.numerator
            Q_red = ratio.denominator
            seq_P.append((n, P_red))
            seq_Q.append((n, Q_red))

            # Compare raw common denominator of (pv, qv) vs reduced Q_red!
            # Clear fraction denominators: pv = A/D1, qv = B/D2 => common integer form is (A*lcm/D1, B*lcm/D2)
            L_den = math.lcm(pv.denominator, qv.denominator)
            raw_P = pv.numerator * (L_den // pv.denominator)
            raw_Q = qv.numerator * (L_den // qv.denominator)
            g_cancel = math.gcd(abs(raw_P), abs(raw_Q))

            err = abs(mp.mpf(P_red) / mp.mpf(Q_red) - target)
            if err > 0 and Q_red > 1:
                delta_true = float(-1 - mp.log(err) / mp.log(mp.mpf(Q_red)))
                log_Q_over_nlogn = float(mp.log(mp.mpf(Q_red)) / (n * math.log(max(n, 2))))
                log_err = float(mp.log(err))
                log_cancel = math.log(g_cancel) if g_cancel > 1 else 0.0
                last_deltas.append((n, delta_true, log_Q_over_nlogn, log_err, log_cancel, Q_red))

        # Print checkpoints
        for item in last_deltas[-5:]:
            n, d_tr, q_rate, l_err, l_can, Q_r = item
            print(
                f"  n={n:2d}: log|err|={l_err:9.3f}, log(Q_red)/(n ln n)={q_rate:6.3f}, "
                f"log(gcd_cancel)={l_can:8.3f}, delta_true={d_tr:+.5f}"
            )

        # Quick p-adic valuation profile of final Q_red vs lcm(1..n) and n!
        if last_deltas:
            n_fin, _, _, _, _, Q_fin = last_deltas[-1]
            nfact = math.factorial(n_fin)
            dn = 1
            for k in range(1, n_fin + 1):
                dn = math.lcm(dn, k)
            ps = [2, 3, 5, 7, 11, 13, 17, 19]
            vp_str = " ".join(f"p={p}:{v_p(Q_fin, p)}/{v_p(nfact, p)}" for p in ps if p <= n_fin)
            print(f"  v_p(Q_red)/v_p(n!) at n={n_fin}: {vp_str}")
            # Check primes dividing Q_fin that are > n_fin (large non-factorial primes!)
            rem = Q_fin
            for p in primes_up_to(2 * n_fin):
                while rem % p == 0:
                    rem //= p
            big_ratio = float(mp.log(mp.mpf(rem)) / mp.log(mp.mpf(Q_fin))) if rem > 1 else 0.0
            print(f"  Fraction of log(Q_red) from primes > 2n: {big_ratio:.4f} (smooth part = {1-big_ratio:.4f})")

    # 4. Supercongruence test on showcase r=3 t=(0,0;1,1,1): check p-adic congruences on normalized seq!
    print("\n" + "=" * 80)
    print("SECTION 4: DWORK / APERY SUPERCONGRUENCE TEST ON CMF r=3 t=(0,0;1,1,1)")
    print("=" * 80)
    # Using the exact normalized recurrence (n+1)^4 M_{0,t}(n)^{-T} from p.20:
    # Let's track integer vector (p_int(n), q_int(n)) from Φ_{(n+1)^4 M^{-T}}(n)
    row_p = [1, 1, 0]
    row_q = [1, 1, 1]
    p_seq = [row_p[2]]
    q_seq = [row_q[2]]
    for n in range(40):
        # (n+1)^4 M^{-T} exact integer matrix from p.20
        A = [
            [6 * n * n + 13 * n + 10, -8 * n - 5, 3],
            [3 * n ** 3 + 3 * n * n - 3 * n - 6, -3 * n * n + 3 * n + 3, n - 2],
            [n ** 4 - 2 * n ** 3 - 6 * n * n - 3 * n + 3, 6 * n * n + 2 * n - 1, 1 - 2 * n],
        ]
        row_p = [sum(row_p[k] * A[k][j] for k in range(3)) for j in range(3)]
        row_q = [sum(row_q[k] * A[k][j] for k in range(3)) for j in range(3)]
        p_seq.append(row_p[2])
        q_seq.append(row_q[2])
    # Check v_p(q_{mp} / (mp)!^? ) and v_p(p_{p-1} * q_0 - ...) and v_p(q_{p} - ...)
    for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
        if p < len(q_seq):
            # Look at reduced fraction p_seq[p]/q_seq[p] and p_seq[p-1]/q_seq[p-1]
            qp = q_seq[p]
            qpm1 = q_seq[p - 1]
            pp = p_seq[p]
            ppm1 = p_seq[p - 1]
            # Check v_p of Wronskian/Casoratian p_n q_{n-1} - p_{n-1} q_n!
            cas = pp * qpm1 - ppm1 * qp
            print(
                f"  p={p:2d}: v_p(q_p)={v_p(qp,p)}, v_p(q_{{p-1}})={v_p(qpm1,p)}, "
                f"v_p(p_p)={v_p(pp,p)}, v_p(Cas(p,p-1))={v_p(cas,p)}"
            )


if __name__ == "__main__":
    main()
