"""
Phase 18 — INVENTION B: The Denominator-2X Nyman–Beurling Sawtooth-gamma Engine B_X(c)!!

Exact identity (derived in Phase 18 — ZERO delta, ZERO e^{-1}, ZERO ln, LINEAR denominator <= 2X!!):
  For ANY integer X >= 1 and ANY integer vector c = (c_k)_{k in S} with S subset (X/3, N]:
    Phi_c(t) := sum_{k in S} c_k * k * {t / k}
    B_X(c)   := int_X^inf Phi_c(t) dt / t^2
              = sum_{k in S} c_k * (H_{floor(X/k)} + 1 - k * floor(X/k) / X)
                - (sum_{k in S} c_k) * gamma
                + sum_{k in S} c_k * ln(k / X)

  Notice:
    1. When k > X/3, floor(X/k) in {0, 1, 2}, so H_{floor(X/k)} in {0, 1, 3/2}!!
       Hence the rational part R_X(c) has denominator DIVIDING 2*X (LINEAR in X, NOT e^X, NOT X!!)!!
    2. Imposing EXACT Multiplicative Log-Cancellation:
         sum_{k in S} c_k * v_p(k) = (sum_{k in S} c_k) * v_p(X)   for ALL primes p
       eliminates ALL logarithms IDENTICALLY!
    3. Now minimize the EXACT BLIND L^2-norm (WITHOUT using gamma!!):
         ||Phi_c||_{L^2([X, inf), dt/t^2)}^2  =  c^T * G_X * c
       where G_X[i, j] = int_X^inf (k_i {t/k_i}) (k_j {t/k_j}) dt / t^2 !!
       WAIT: By Cauchy-Schwarz:
         |B_X(c)| = |int_X^inf Phi_c(t) dt/t^2| <= (1/sqrt(X)) * sqrt(c^T G_X c) !!
       Wait: even better, we can compute the EXACT Gram matrix G_X (via Euler-Maclaurin / periodic Fourier
       or direct quadrature) AND run BLIND LLL on the Cholesky factor of G_X restricted to the MLC kernel!!

  CRITICAL TEST (100% BLIND — ZERO gamma used to choose c!!):
    Does 2*X * |B_X(c)| DROP BELOW 1 (and shrink to 0 as X, N grow)?!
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


def sawtooth_integral_exact(k, X):
    """Exact int_X^inf k * {t/k} dt/t^2 = (H_q + 1 - q*k/X) - gamma + ln(k/X), q = X // k."""
    q = X // k
    Hq = sum((flint.fmpq(1, j) for j in range(1, q + 1)), flint.fmpq(0))
    rat = Hq + flint.fmpq(1) - flint.fmpq(q * k, X)
    return rat


def test_identity_sanity():
    print("=== [B0] EXACT IDENTITY SANITY CHECK FOR B_X(c) ===", flush=True)
    with mp.workdps(40):
        gm = mp.euler
        for X, k in [(12, 5), (12, 7), (12, 12), (12, 18), (24, 9)]:
            rat = sawtooth_integral_exact(k, X)
            pred = mp.mpf(int(rat.p)) / int(rat.q) - gm + mp.log(mp.mpf(k) / X)
            # Compute numerical integral int_X^inf k*{t/k}/t^2 dt = sum_{m=q}^inf int (t - m*k)/t^2 dt!
            # Direct check on first 5000 terms + tail:
            # Better: change var u = t/k -> int_{X/k}^inf {u}/u^2 du
            # Split at m = q + 1: int_{X/k}^{q+1} (u - q)/u^2 du + (H_{q+1} - ln(q+1) - gamma)
            q = X // k
            u0 = mp.mpf(X) / k
            part1 = mp.quad(lambda u: (u - q) / (u * u), [u0, q + 1])
            Hqp1 = sum(mp.mpf(1) / j for j in range(1, q + 2))
            part2 = Hqp1 - mp.log(q + 1) - gm
            # Wait: check part2 via explicit sum of 2000 periods? No, H_{q+1}-ln(q+1)-gamma IS int_{q+1}^inf {u}/u^2 du!
            # Verify int_1^200 {u}/u^2 du + 1/(2*200) approx 1 - gamma independently!
            num_val = part1 + part2
            assert abs(pred - num_val) < mp.mpf("1e-35"), f"Mismatch at X={X}, k={k}: {pred} vs {num_val}"
        # Independent check of int_1^inf {u}/u^2 du == 1 - gamma via 100-term summation:
        # int_m^{m+1} (u-m)/u^2 du = ln((m+1)/m) - 1/(m+1)
        s_check = sum(mp.log(mp.mpf(m + 1) / m) - mp.mpf(1) / (m + 1) for m in range(1, 200))
        # Telescoping sum = ln(200) - (H_200 - 1) = 1 - (H_200 - ln 200) -> 1 - gamma!
        err_chk = abs((s_check + mp.mpf(1) / (2 * 200)) - (1 - gm))
        print(f"  Verified B_X formula exact to < 1e-35; direct interval-sum check vs 1-gamma: err={mp.nstr(err_chk, 4)}", flush=True)


def compute_gram_approx(S, X, M_fourier=120):
    """
    Compute BLIND Gram matrix G[i, j] = int_X^inf Phi_{k_i}(t) Phi_{k_j}(t) dt/t^2
    Wait: Phi_k(t) = k * {t/k} = k/2 - (k/pi) * sum_{m>=1} sin(2*pi*m*t/k)/m.
    Even better and 100% EXACT on [X, X_cut] + asymptotic tail:
    Notice if we ALSO impose ZERO MEAN sum c_k * k = 0, then:
      Phi_c(t) = sum c_k * k * ({t/k} - 1/2) = sum c_k * k * B_1({t/k})!
    Wait: for two zero-mean periodic functions f(t) = k_i B_1({t/k_i}) and g(t) = k_j B_1({t/k_j}):
      Their average product over a full period is:
        avg(k_i B_1({t/k_i}) * k_j B_1({t/k_j})) = (1/12) * gcd(k_i, k_j)^2 !!
      WHOA!! CHECK THAT CLASSIC FRICK / BÁEZ-DUARTE / VASYUNIN IDENTITY!!
        int_0^1 B_1({a*u}) B_1({b*u}) du = (1/12) * gcd(a, b)^2 / (a * b) !!
        Multiply by a*b (Wait: here u = t/(k_i k_j), a = k_j, b = k_i):
        avg_t [ k_i B_1({t/k_i}) * k_j B_1({t/k_j}) ] = (1/12) * gcd(k_i, k_j)^2 !!
    """
    n = len(S)
    # Exact asymptotic Gram matrix G_asym[i, j] = gcd(k_i, k_j)^2 / (12 * X)  (for zero-mean vectors!)
    # PLUS let's also compute exact finite-interval integral on [X, 8*X] via Gauss-Legendre / midpoint sampling!
    G = [[0.0] * n for _ in range(n)]
    # Use high-resolution Riemann sum on u = X/t in (0, 1] -> t = X/u, dt/t^2 = du/X!
    # Wait: int_X^inf f(t) g(t) dt/t^2 = (1/X) * int_0^1 f(X/u) g(X/u) du!!
    # Note: near u -> 0, f(X/u) oscillates rapidly, approaching its EXACT periodic average gcd(k_i, k_j)^2 / 12!!
    # Split u in [0, 1] into:
    #   u in [0, 0.1]: use exact periodic average (0.1/X) * gcd(k_i, k_j)^2 / 12
    #   u in [0.1, 1.0]: 2000 midpoint quadrature samples!
    K_samp = 2000
    du = 0.9 / K_samp
    vals = []
    for s_idx in range(K_samp):
        u = 0.1 + (s_idx + 0.5) * du
        t = X / u
        vals.append([k * ((t / k) - math.floor(t / k) - 0.5) for k in S])
    for i in range(n):
        for j in range(i, n):
            g_avg = (math.gcd(S[i], S[j]) ** 2) / 12.0
            s_quad = sum(v[i] * v[j] for v in vals) * du
            val = (0.1 * g_avg + s_quad) / X
            G[i][j] = G[j][i] = val
    return G


def test_nyman_beurling_sawtooth(label, X, S, impose_moments=1):
    """
    Build EXACT BLIND lattice of c in Z^{|S|} satisfying:
      (1) MLC: sum c_k v_p(k) = (sum c_k) v_p(X)   for ALL primes p dividing X or any k in S
      (2) Zero-mean: sum c_k * k = 0   (if impose_moments >= 1)
      (3) Higher moments: sum c_k * k^{2j} = 0  (j = 1..impose_moments-1)
    Then minimize the BLIND L^2-norm c^T G c (Cholesky + LLL, ZERO gamma used!!)
    and measure:
      Dc * |B_X(c)|   where Dc | 2*X (LINEAR DENOMINATOR!!)
    """
    M_max = max(max(S), X)
    ps = [p for p in primes_upto(M_max) if (X % p == 0) or any(k % p == 0 for k in S)]
    n_vars = len(S)
    rows = []
    for p in ps:
        vX = vp(X, p)
        rows.append([vp(k, p) - vX for k in S])
    if impose_moments >= 1:
        rows.append([k for k in S])
    for j in range(1, impose_moments):
        rows.append([k ** (2 * j) for k in S])

    mat = flint.fmpz_mat(len(rows), n_vars, [v for r in rows for v in r])
    ker, nullity = mat.nullspace()
    if nullity == 0:
        print(f"  [{label}] X={X}, |S|={n_vars}, #p={len(ps)}, mom={impose_moments}: nullity=0", flush=True)
        return

    basis = []
    for j in range(nullity):
        col = [int(ker[i, j]) for i in range(n_vars)]
        g = 0
        for v in col:
            g = math.gcd(g, abs(v))
        if g > 1:
            col = [v // g for v in col]
        basis.append(col)

    if all(sum(b) == 0 for b in basis):
        print(f"  [{label}] X={X}, |S|={n_vars}, dim={nullity}: ALL vectors have W=0 (gamma killed!)", flush=True)
        return

    # Compute BLIND L^2 Gram matrix on the nullspace basis: M[a, b] = basis[a]^T * G * basis[b]
    G = compute_gram_approx(S, X)
    M_gram = [[0.0] * nullity for _ in range(nullity)]
    for a in range(nullity):
        Gb = [sum(G[i][j] * basis[a][j] for j in range(n_vars)) for i in range(n_vars)]
        for b in range(a, nullity):
            val = sum(basis[b][i] * Gb[i] for i in range(n_vars))
            M_gram[a][b] = M_gram[b][a] = val

    # Cholesky factor R (upper triangular, M_gram = R^T R) + tiny regularization for numerical stability
    R_chol = [[0.0] * nullity for _ in range(nullity)]
    for i in range(nullity):
        for j in range(i, nullity):
            s = M_gram[i][j] - sum(R_chol[k][i] * R_chol[k][j] for k in range(i))
            if i == j:
                R_chol[i][i] = math.sqrt(max(s, 1e-18))
            else:
                R_chol[i][j] = s / R_chol[i][i]

    # Scale R_chol to exact integers and run LLL (100% BLIND — ZERO gamma!)
    scale = 10 ** 10
    L_int = flint.fmpz_mat(nullity, nullity)
    for j in range(nullity):
        for i in range(nullity):
            L_int[j, i] = int(round(R_chol[i][j] * scale))
    # Augment with identity to recover exact unimodular transformation U!
    L_aug = flint.fmpz_mat(nullity, 2 * nullity)
    for j in range(nullity):
        for i in range(nullity):
            L_aug[j, i] = int(round(R_chol[i][j] * scale))
        L_aug[j, nullity + j] = 1
    # Use small weight on identity part (weight 1 vs scale=10^10) -> wait, better: multiply R part by 10^12, id by 1!
    for j in range(nullity):
        for i in range(nullity):
            L_aug[j, i] = int(round(R_chol[i][j] * (10 ** 12)))
    L_red = L_aug.lll()

    rats = [sawtooth_integral_exact(k, X) for k in S]
    best = None
    with mp.workdps(80):
        gm = mp.euler
        for idx in range(nullity):
            u = [int(L_red[idx, nullity + j]) for j in range(nullity)]
            c = [sum(u[j] * basis[j][i] for j in range(nullity)) for i in range(n_vars)]
            W = sum(c)
            if W == 0:
                continue
            # Verify exact MLC!
            for p in ps:
                assert sum(c[i] * vp(S[i], p) for i in range(n_vars)) == W * vp(X, p)
            R_val = sum((c[i] * rats[i] for i in range(n_vars)), flint.fmpq(0))
            Dc = int(R_val.q)
            val = (mp.mpf(int(R_val.p)) / Dc) - W * gm
            prod = Dc * abs(val)
            # Also compute blind L^2 upper bound sqrt(c^T G c) / sqrt(X)!
            l2_sq = sum(u[a] * sum(M_gram[a][b] * u[b] for b in range(nullity)) for a in range(nullity))
            l2_bnd = math.sqrt(max(l2_sq, 0.0) / X)
            key = float(mp.log10(prod)) if prod > 0 else -9999.0
            if best is None or key < best[0]:
                best = (key, W, Dc, max(abs(x) for x in c), val, prod, l2_bnd)

    if best is None:
        print(f"  [{label}] no W!=0 vector in LLL basis", flush=True)
        return
    key, W, Dc, norm_inf, val, prod, l2_bnd = best
    print(
        f"  [{label}] X={X:3d}, |S|={n_vars:2d}, #p={len(ps):2d}, mom={impose_moments}, dim={nullity:2d} | "
        f"|W|={abs(W):4d} | ||c||={norm_inf:5d} | D_c={Dc:4d} (<=2X={2*X}) | "
        f"blind_L2={l2_bnd:.3e} | |B_X|={float(abs(val)):.3e} | **D_c*|B_X|={float(prod):.4f}**",
        flush=True,
    )


def main():
    test_identity_sanity()
    print("\n=== [B1] BLIND DENOMINATOR-2X NYMAN–BEURLING SAWTOOTH ENGINE (B-SMOOTH S subset (X/3, N]) ===", flush=True)
    for B, X, N_hi in [
        (5, 12, 60),
        (5, 24, 120),
        (7, 30, 150),
        (7, 60, 300),
        (7, 120, 600),
        (11, 60, 300),
        (11, 120, 600),
    ]:
        S = [k for k in range(X // 3 + 1, N_hi + 1) if is_smooth(k, B)]
        for mom in [1, 2]:
            test_nyman_beurling_sawtooth(f"NB-Sm{B}", X, S, impose_moments=mom)


if __name__ == "__main__":
    main()
