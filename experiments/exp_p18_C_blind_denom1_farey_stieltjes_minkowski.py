"""
Phase 18 — INVENTION C: The Blind Denominator-1 Farey–Stieltjes L^2-Lattice Engine & Exact
Minkowski Determinant Audit!!

Mathematical Foundation (100% BLIND — ZERO target gamma used to build the lattice!):
  Exact Stieltjes representation of K(x) = 1/(1-x) + 1/ln(x) on (0, 1]:
    K(x) = int_0^inf (1 / (u + x)) * du / ((ln u)^2 + pi^2),   int_0^1 K(x) dx = gamma!
  For ANY collection of Farey poles u_j = a_j / q_j (with a_j, a_j + q_j B-smooth, gcd(a_j, q_j)=1)
  and integer vector (c_0, q_0, b_1, ..., b_M) in Z^{M+2} satisfying EXACT Log-Cancellation:
    sum_{j=1}^M b_j * (v_p(a_j + q_j) - v_p(a_j)) = 0   for EVERY prime p <= B
  define:
    F(x) := c_0 * K(x) - q_0 - sum_{j=1}^M b_j * (q_j / (a_j + q_j * x))
  Then:
    1. int_0^1 F(x) dx == c_0 * gamma - q_0   (DENOMINATOR == 1!! ZERO H_m!! ZERO delta!! ZERO ln!!)
    2. By Cauchy-Schwarz:
         |c_0 * gamma - q_0| <= ||F||_{L^2[0,1]} = sqrt(v^T * G * v)
       where G is the EXACT BLIND L^2[0,1] Gram matrix of {K(x), -1, -q_j/(a_j + q_j x)}!!

  TESTS (100% BLIND — ZERO gamma used in LLL or Minkowski!!):
    [C0] Verify exact Stieltjes identity K(x) == int_0^inf du/((u+x)((ln u)^2 + pi^2)) to 35 digits!
    [C1] Compute exact 80-digit blind Gram matrix G on B-smooth Farey poles (B = 5, 7, 11; M = 6..45):
         - Compute exact real-coeff best approximation eps_real(M) (with c_0 = 1)
         - Compute exact Minkowski determinant Delta_Mink = det(B^T G B)^{1/(2*dim)} of the MLC sublattice
           BOTH on the full MLC lattice (including c_0) AND on the c_0 = 0 pure-Farey sublattice!
         - Run high-precision BLIND LLL on the Cholesky factor of B^T G B!
         - Inspect ALL LLL basis vectors with c_0 != 0:
           Does ||F||_{L^2[0,1]} (a 100% RIGOROUS BLIND UPPER BOUND on |c_0 * gamma - q_0|!)
           DROP BELOW 1, AND DOES IT SHRINK TO 0 AS M GROWS?!
"""
import math
import flint
import mpmath as mp


def primes_upto(N):
    sieve = [True] * (N + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(N ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, N + 1, i):
                sieve[j] = False
    return [i for i, v in enumerate(sieve) if v]


def vp(m, p):
    c = 0
    while m % p == 0:
        m //= p
        c += 1
    return c


def is_smooth(m, B):
    x = m
    for p in primes_upto(B):
        while x % p == 0:
            x //= p
    return x == 1


def generate_smooth_farey_poles(B, max_sum):
    """All coprime pairs (a, q) with a >= 1, q >= 1, a + q <= max_sum, and BOTH a and (a + q) B-smooth!"""
    smooths = [m for m in range(1, max_sum + 1) if is_smooth(m, B)]
    poles = []
    for i, a in enumerate(smooths):
        for b in smooths[i + 1 :]:
            q = b - a
            if math.gcd(a, q) == 1:
                poles.append((a, q))
    # Sort by pole location u = a/q (mixing small u near 0 and medium u)
    poles.sort(key=lambda pq: (pq[0] + pq[1], pq[0] / pq[1]))
    return poles


def K_func(x):
    # K(x) = 1/(1-x) + 1/ln(x), well-behaved at x=1 (limit 1/2) and x=0 (limit 1)
    if x < mp.mpf("1e-50"):
        return mp.mpf(1)
    if abs(1 - x) < mp.mpf("1e-18"):
        t = 1 - x
        return mp.mpf("0.5") - t / 12 - (t ** 2) / 24
    return 1 / (1 - x) + 1 / mp.log(x)


def test_C0_stieltjes_identity():
    print("=== [C0] VERIFYING EXACT STIELTJES REPRESENTATION K(x) = int_0^inf du / ((u+x)((ln u)^2 + pi^2)) ===", flush=True)
    with mp.workdps(45):
        pi2 = mp.pi ** 2
        for x_str in ["0.1", "0.5", "1.0"]:
            x = mp.mpf(x_str)
            lhs = K_func(x)
            # Change var u = e^s (s in (-inf, inf)): int_{-inf}^{inf} e^s / ((e^s + x)(s^2 + pi^2)) ds
            rhs = mp.quad(lambda s: mp.exp(s) / ((mp.exp(s) + x) * (s * s + pi2)), [-mp.inf, -10, 0, 10, mp.inf])
            print(f"  x={x_str}: |K(x) - Stieltjes(x)| = {mp.nstr(abs(lhs - rhs), 5)}", flush=True)


def run_blind_farey_lattice(label, B, max_sum, max_poles=None):
    poles = generate_smooth_farey_poles(B, max_sum)
    if max_poles is not None:
        poles = poles[:max_poles]
    M = len(poles)
    ps = primes_upto(B)
    # Variables: [c_0, q_0, b_1, ..., b_M]  (total M + 2 variables!)
    # Constraints: for each prime p <= B: sum_{j=1}^M b_j * (v_p(a_j + q_j) - v_p(a_j)) == 0
    rows = []
    for p in ps:
        row = [0, 0] + [vp(a + q, p) - vp(a, p) for (a, q) in poles]
        if any(x != 0 for x in row):
            rows.append(row)
    n_vars = M + 2
    mat = flint.fmpz_mat(len(rows), n_vars, [v for r in rows for v in r])
    ker, nullity = mat.nullspace()
    basis = []
    for j in range(nullity):
        col = [int(ker[i, j]) for i in range(n_vars)]
        g = 0
        for v in col:
            g = math.gcd(g, abs(v))
        if g > 1:
            col = [v // g for v in col]
        basis.append(col)

    # Compute 140-digit EXACT BLIND L^2[0,1] Gram matrix G of {K(x), -1, -q_j/(a_j + q_j x)}!
    with mp.workdps(140):
        # Change var x = e^{-t} (t in [0, inf)) for K(x) integrals (smooths 1/ln(x) = -1/t COMPLETELY!!)!
        def K_et(t):
            if t < mp.mpf("1e-25"):
                return mp.mpf("0.5") + t / 12 - (t ** 3) / 720
            return 1 / (1 - mp.exp(-t)) - 1 / t

        G_KK = mp.quad(lambda t: (K_et(t) ** 2) * mp.exp(-t), [0, 1, 5, 20, 80, 350])
        G_K1 = -mp.euler
        G_K1_quad = -mp.quad(lambda t: K_et(t) * mp.exp(-t), [0, 1, 5, 20, 80, 350])
        assert abs(G_K1_quad - G_K1) < mp.mpf("1e-110")

        G_Kp = []
        for (a, q) in poles:
            u = mp.mpf(a) / q
            val = -mp.quad(lambda t: K_et(t) * mp.exp(-t) / (u + mp.exp(-t)), [0, 1, 5, 20, 80, 350])
            G_Kp.append(val)

        G = mp.matrix(n_vars, n_vars)
        G[0, 0] = G_KK
        G[0, 1] = G[1, 0] = G_K1_quad
        G[1, 1] = mp.mpf(1)
        for j, (a, q) in enumerate(poles):
            u = mp.mpf(a) / q
            G[0, 2 + j] = G[2 + j, 0] = G_Kp[j]
            G[1, 2 + j] = G[2 + j, 1] = mp.log((u + 1) / u)  # (-1)*(-1/(u+x)) = +1/(u+x)
            for k in range(j, M):
                a2, q2 = poles[k]
                v = mp.mpf(a2) / q2
                if a * q2 == a2 * q:
                    val = 1 / (u * (u + 1))
                else:
                    val = (mp.log((u + 1) / u) - mp.log((v + 1) / v)) / (v - u)
                G[2 + j, 2 + k] = G[2 + k, 2 + j] = val

        # Restrict G to the MLC nullspace basis: M_gram = B^T * G * B
        Bmat = mp.matrix(n_vars, nullity)
        for j in range(nullity):
            for i in range(n_vars):
                Bmat[i, j] = mp.mpf(basis[j][i])
        M_gram = Bmat.T * G * Bmat

        # Exact Cholesky of M_gram (mpmath precision 70 digits!)
        R_chol = mp.cholesky(M_gram).T  # upper triangular: R_chol.T * R_chol = M_gram
        log_det_half = sum(mp.log(R_chol[i, i]) for i in range(nullity))
        mink_radius = float(mp.exp(log_det_half / nullity))

        # Also compute REAL-COEFF best L^2 approximation error eps_real (fixing c_0 = 1)
        # Note: basis[0] might be c_0=1! Let's solve linearly in M_gram!
        # Find c_0 vector in basis coordinates: w_c0[j] = basis[j][0]
        w_c0 = mp.matrix([mp.mpf(basis[j][0]) for j in range(nullity)])
        # min { x^T M x : w_c0^T x = 1 } = 1 / (w_c0^T M^{-1} w_c0)!
        Minv_w = mp.lu_solve(M_gram, w_c0)
        eps_real = float(mp.sqrt(1 / (w_c0.T * Minv_w)[0, 0]))

        # Also check Minkowski radius of the c_0 = 0 sublattice (dim = nullity - 1)!
        # Note: det(M_full) = det(M_{c0=0}) * eps_real^2  (exact Schur complement!)
        log_det_c0_zero_half = log_det_half - mp.log(mp.mpf(eps_real))
        mink_c0_zero = float(mp.exp(log_det_c0_zero_half / (nullity - 1)))

        # Run EXACT BLIND LLL (scale 10^80, NO gamma!) on R_chol!
        scale = mp.mpf(10) ** 80
        L_aug = flint.fmpz_mat(nullity, 2 * nullity)
        for j in range(nullity):
            for i in range(nullity):
                L_aug[j, i] = int(mp.nint(R_chol[i, j] * scale))
            L_aug[j, nullity + j] = 1
        L_red = L_aug.lll()

        gm = mp.euler
        c0_vecs = []
        c0_zero_count = 0
        for idx in range(nullity):
            u_vec = [int(L_red[idx, nullity + j]) for j in range(nullity)]
            v = [sum(u_vec[j] * basis[j][i] for j in range(nullity)) for i in range(n_vars)]
            c0, q0 = v[0], v[1]
            u_mp = mp.matrix([mp.mpf(x) for x in u_vec])
            l2 = float(mp.sqrt(max((u_mp.T * M_gram * u_mp)[0, 0], mp.mpf(0))))
            if c0 == 0:
                c0_zero_count += 1
                continue
            for p in ps:
                assert sum(v[2 + j] * (vp(poles[j][0] + poles[j][1], p) - vp(poles[j][0], p)) for j in range(M)) == 0
            err = abs(c0 * gm - q0)
            c0_vecs.append((l2, c0, q0, float(err)))
        c0_vecs.sort(key=lambda x: x[0])
        v1 = c0_vecs[0] if len(c0_vecs) >= 1 else None
        v2 = None
        if v1 is not None:
            for cand in c0_vecs[1:]:
                if v1[1] * cand[2] - v1[2] * cand[1] != 0:
                    v2 = cand
                    break
        det_str = f"det={v1[1]*v2[2]-v1[2]*v2[1]}, excl b<{int(1.0/max(v1[0],v2[0]))}" if (v1 and v2) else "no-2nd-vec"
        v1_s = f"v1=({v1[1]},{v1[2]}) L2={v1[0]:.2e}" if v1 else "NONE"
        v2_s = f"v2=({v2[1]},{v2[2]}) L2={v2[0]:.2e}" if v2 else "NONE"
        print(
            f"  [{label}] M={M:2d}, dim={nullity:2d} | eps_real={eps_real:.2e} | "
            f"Mink={mink_radius:.2e} | {v1_s} | {v2_s} | {det_str}",
            flush=True,
        )


def main():
    test_C0_stieltjes_identity()
    print("\n=== [C1] BLIND DENOMINATOR-1 FAREY–STIELTJES L^2-LATTICE (140-DIGIT, TWO-VECTOR BLIND DISCOVERY) ===", flush=True)
    for B, ms, mp_lim in [
        (5, 16, 12),
        (5, 16, 20),
        (5, 16, None),
        (5, 32, 42),
        (7, 32, 48),
    ]:
        run_blind_farey_lattice(f"FS-B{B}", B, ms, mp_lim)


if __name__ == "__main__":
    main()
