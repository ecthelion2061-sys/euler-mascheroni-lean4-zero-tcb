"""
Phase 18 — INVENTION A: The Narrow-Window Multiplicative-Log-Cancelling Euler–Maclaurin Engine (MLC-EM)
AND Single-Prime / Zero-Denominator Sieved MLC-EM!

Mathematical construction (100% BLIND — NEVER uses the numerical value of gamma!!):
  For integers m in a narrow window [M1, M2] (so H_m - ln m - gamma = 1/(2m) - sum_{j>=1} B_{2j}/(2j m^{2j})):
  Seek an integer vector c = (c_m)_{m in S} (S subset [M1, M2]) satisfying:
    (1) EXACT Log-Cancellation (MLC):  sum_{m in S} c_m * v_p(m) = 0  for EVERY prime p dividing any m in S
        (equivalently sum c_m ln m = 0 IDENTICALLY!)
    (2) NONZERO gamma coefficient:     W := sum_{m in S} c_m != 0
    (3) Euler-Maclaurin Annihilation:  sum_{m in S} c_m * m^{-1} = 0,
                                       sum_{m in S} c_m * m^{-2j} = 0  for j = 1, ..., r!
    (4) OPTIONAL Harmonic Sieve:       denominator(sum_{m in S} c_m * H_m) collapsed from d_{M2} ~ e^{M2}
                                       to 1 (or single prime p0)!
  Then:
    L(c) := sum_{m in S} c_m * (H_m - ln m - gamma) = R(c) - W * gamma
  where R(c) = sum c_m H_m in Q has denominator D_c | d_{M2}, and |L(c)| is controlled by the
  (r+1)-th Bernoulli term O(|B_{2r+2}| / M1^{2r+2} * ||c||_1) !!

  CRITICAL TEST (100% BLIND — ZERO gamma used to build c!!):
    Measure BOTH:
      - Raw product:      D_c * |R(c) - W * gamma|   (MUST BE < 1 AND -> 0 for irrationality!)
      - Reduced denominator D_c vs d_{M2}, and ||c||_inf, |W|, |L(c)|!
    Test BOTH:
      [A1] Full window [M1, M2] with exact FLINT nullspace + LLL short vector (ZERO gamma!)
      [A2] B-smooth window S = {m in [M1, M2] : P^+(m) <= B} (tiny prime rank pi(B), huge kernel!)
      [A3] Full harmonic-denominator-sieved MLC-EM (forcing denom(sum c_m H_m) = 1 or small!)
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


def is_smooth(m, B):
    x = m
    for p in primes_upto(B):
        while x % p == 0:
            x //= p
    return x == 1


def vp(m, p):
    c = 0
    while m % p == 0:
        m //= p
        c += 1
    return c


def harmonic_fmpq(m):
    s = flint.fmpq(0)
    for k in range(1, m + 1):
        s += flint.fmpq(1, k)
    return s


def test_mlc_em_window(label, S, r_moments, sieve_denom=False):
    """
    Build EXACT integer basis of the subspace of Z^{|S|} satisfying:
      - sum c_m v_p(m) = 0  for all primes p dividing elements of S
      - sum c_m m^{-1} = 0  (if r_moments >= 0)
      - sum c_m m^{-2j} = 0 for j = 1..r_moments
      - optionally: denom(sum c_m H_m) == 1 (exact Z-lattice sublattice!)
    Then run LLL on the BLIND lattice basis (WITHOUT gamma!) to get the shortest vector
    with W = sum c_m != 0, and evaluate D_c * |sum c_m H_m - W * gamma|!
    """
    M_max = max(S)
    ps = [p for p in primes_upto(M_max) if any(m % p == 0 for m in S)]
    n_vars = len(S)

    # Build exact rational constraint matrix A * c = 0
    rows = []
    # (1) MLC log constraints: one row per prime p in ps
    for p in ps:
        rows.append([flint.fmpq(vp(m, p)) for m in S])
    # (2) Euler-Maclaurin moment constraints: m^{-1} and m^{-2}, m^{-4}, ..., m^{-2*r_moments}
    if r_moments >= 0:
        rows.append([flint.fmpq(1, m) for m in S])
    for j in range(1, r_moments + 1):
        rows.append([flint.fmpq(1, m ** (2 * j)) for m in S])

    # Clear denominators per row to build exact fmpz_mat
    zrows = []
    for row in rows:
        lcm_r = 1
        for x in row:
            lcm_r = math.lcm(lcm_r, int(x.q))
        zrows.append([int((x * lcm_r).p) for x in row])

    mat = flint.fmpz_mat(len(zrows), n_vars, [v for r in zrows for v in r])
    ker, nullity = mat.nullspace()
    if nullity == 0:
        print(f"  [{label}] |S|={n_vars}, #primes={len(ps)}, r={r_moments}: nullity = 0 (overconstrained)", flush=True)
        return

    # Extract integer basis vectors (columns of ker, reduced by gcd)
    basis = []
    for j in range(nullity):
        col = [int(ker[i, j]) for i in range(n_vars)]
        g = 0
        for v in col:
            g = math.gcd(g, abs(v))
        if g > 1:
            col = [v // g for v in col]
        basis.append(col)

    # Optional: enforce denom(sum c_m H_m) == 1 by intersecting with Z-lattice!
    H_vals = [harmonic_fmpq(m) for m in S]
    if sieve_denom:
        # Compute R(b_j) = sum_i b_j[i] * H(S[i]) for each basis vector
        R_basis = [sum((b[i] * H_vals[i] for i in range(n_vars)), flint.fmpq(0)) for b in basis]
        D_all = 1
        for r in R_basis:
            D_all = math.lcm(D_all, int(r.q))
        # Need sum_j x_j * (D_all * R_basis[j]) == 0 (mod D_all)!
        # Equivalent to lattice of (x_1..x_k, y) with sum x_j * num_j - D_all * y = 0!
        # Let's build the exact HNF/kernel of [num_1, ..., num_k, -D_all]!
        nums = [int((r * D_all).p) for r in R_basis]
        smat = flint.fmpz_mat(1, nullity + 1, nums + [-D_all])
        sker, snull = smat.nullspace()
        new_basis = []
        for j in range(snull):
            vec = [0] * n_vars
            for t in range(nullity):
                coeff = int(sker[t, j])
                for i in range(n_vars):
                    vec[i] += coeff * basis[t][i]
            if any(v != 0 for v in vec):
                new_basis.append(vec)
        basis = new_basis
        nullity = len(basis)
        if nullity == 0:
            print(f"  [{label}] sieved nullity = 0", flush=True)
            return

    # Check if ANY basis vector has W = sum c_m != 0!
    Ws = [sum(b) for b in basis]
    if all(w == 0 for w in Ws):
        print(f"  [{label}] |S|={n_vars}, nullity={nullity}: ALL vectors have W = sum c_m == 0 (gamma killed!)", flush=True)
        return

    # Run LLL on basis (weighted by 1/m^{2*r_moments+2} or plain L2 norm — COMPLETELY BLIND, ZERO gamma!)
    # Use plain LLL on basis rows!
    Bmat = flint.fmpz_mat(nullity, n_vars, [v for row in basis for v in row])
    B_lll = Bmat.lll()

    # Evaluate ALL LLL-reduced basis vectors with W != 0!
    best = None
    with mp.workdps(100):
        gm = mp.euler
        for idx in range(nullity):
            c = [int(B_lll[idx, i]) for i in range(n_vars)]
            W = sum(c)
            if W == 0:
                continue
            # Double-check exact MLC: sum c_m v_p(m) == 0!
            for p in ps:
                assert sum(c[i] * vp(S[i], p) for i in range(n_vars)) == 0
            R = sum((c[i] * H_vals[i] for i in range(n_vars)), flint.fmpq(0))
            Dc = int(R.q)
            val = (mp.mpf(int(R.p)) / Dc) - W * gm
            prod = Dc * abs(val)
            norm_inf = max(abs(x) for x in c)
            key = float(mp.log10(prod)) if prod > 0 else -9999.0
            if best is None or key < best[0]:
                best = (key, W, Dc, norm_inf, val, prod)

    if best is None:
        print(f"  [{label}] no W != 0 vector found in LLL basis", flush=True)
        return
    key, W, Dc, norm_inf, val, prod = best
    print(
        f"  [{label}] |S|={n_vars:2d}, #p={len(ps):2d}, r={r_moments:2d}, dim={nullity:2d} | "
        f"|W|={abs(W):.2e} | ||c||={norm_inf:.2e} | log10(D_c)={math.log10(Dc):5.2f} | "
        f"log10|L|={float(mp.log10(abs(val))):+7.2f} | **log10(D_c*|L|)={key:+7.2f}**",
        flush=True,
    )


def main():
    print("=== [A1] FULL WINDOW [M1, M2] BLIND MLC-EM (ZERO gamma USED!) ===", flush=True)
    for M1, M2, rs in [
        (4, 16, [0, 1, 2]),
        (8, 24, [0, 1, 2, 3]),
        (12, 36, [0, 1, 2, 3, 4, 5]),
        (16, 48, [1, 2, 3, 4, 5, 6, 7]),
    ]:
        S = list(range(M1, M2 + 1))
        for r in rs:
            test_mlc_em_window(f"Win[{M1},{M2}]", S, r, sieve_denom=False)

    print("\n=== [A2] B-SMOOTH WINDOW S = {m in [M1, M2] : P^+(m) <= B} BLIND MLC-EM ===", flush=True)
    for B, M1, M2, rs in [
        (7, 10, 100, [0, 1, 2, 3, 4, 5, 6]),
        (11, 20, 200, [2, 4, 6, 8, 10]),
        (13, 40, 400, [4, 8, 12, 16]),
    ]:
        S = [m for m in range(M1, M2 + 1) if is_smooth(m, B)]
        for r in rs:
            test_mlc_em_window(f"Sm{B}[{M1},{M2}]", S, r, sieve_denom=False)

    print("\n=== [A3] DENOMINATOR-1 HARMONIC-SIEVED BLIND MLC-EM (D_c == 1 FORCED!!) ===", flush=True)
    for M1, M2, rs in [
        (4, 18, [0, 1]),
        (8, 30, [0, 1, 2, 3]),
        (12, 42, [0, 1, 2, 3, 4]),
    ]:
        S = list(range(M1, M2 + 1))
        for r in rs:
            test_mlc_em_window(f"Sieve[{M1},{M2}]", S, r, sieve_denom=True)


if __name__ == "__main__":
    main()
