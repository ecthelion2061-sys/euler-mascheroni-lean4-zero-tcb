"""
Phase 11.3 — Testing TWO BRAND-NEW 2026 Determinant Constructions for gamma + Diagnostic of Lw_{z*psi(z+1)}:

[1] Diagnostic of Lw_{z*psi(z+1)}[R, Q]: why was beta < 0? What rational number is -c_0/c_1 converging to?
[2] BRAND-NEW: Mellin-Andreief Multiplicative Gram Determinant for gamma:
      M_{a,b} = int_0^1 x^{ab-1} (1/(1-x) + 1/ln(x)) dx = gamma - H_{ab-1} + ln(a) + ln(b)
      For ANY Dirichlet polynomials f_i(s) = sum_a c^{(i)}_a a^{s-1} with f_i'(1) = 0,
      and g_j(s) = sum_b d^{(j)}_b b^{s-1} with g_j'(1) = 0:
        G_{i,j}(gamma) = f_i(1)*g_j(1)*gamma - sum_{a,b} c^{(i)}_a d^{(j)}_b H_{ab-1}
      ZERO ln, ZERO delta, ZERO zeta(2)!
      By Andreief on Re(s) = 1/2:
        det G(gamma) = (1/n!) int det[f_i(s_k)] det[g_j(s_k)] prod (pi*zeta(s_k)/sin(pi*s_k)) ds_k/(2pi i)
[3] BRAND-NEW: Binet-Fauzan Smooth-Pole Determinant for gamma:
      B(t^e) = (-1)^e B_{2e+2} / (2e+2),   B(1/(t+j^2)) = gamma - H_{j-1} - 1/(2j) + ln(j)
      Using smooth poles S (only primes <= B) and projecting out ln(p) via MLC row/col combinations,
      OR testing the EXACT Binet Hankel determinant with j=1 ONLY vs smooth S!
[4] BRAND-NEW: Stieltjes-Hankel on MLC subspace of K(x) = 1/(1-x) + 1/ln(x)!
"""
import math
import flint
import mpmath as mp

mp.mp.dps = 200

MAX_H = 5000
H_CACHE = [flint.fmpq(0)] * (MAX_H + 1)
for _k in range(1, MAX_H + 1):
    H_CACHE[_k] = H_CACHE[_k - 1] + flint.fmpq(1, _k)


def det_affine_poly(A_list, B_list, max_deg):
    n = len(A_list)
    ys = []
    for k in range(max_deg + 1):
        M = flint.fmpq_mat(n, n, [A_list[i][j] + k * B_list[i][j] for i in range(n) for j in range(n)])
        ys.append(M.det())
    diffs = list(ys)
    newton_coeffs = [diffs[0]]
    for m in range(1, max_deg + 1):
        diffs = [diffs[j + 1] - diffs[j] for j in range(len(diffs) - 1)]
        newton_coeffs.append(diffs[0] / flint.fmpz(math.factorial(m)))
    poly = [flint.fmpq(0)] * (max_deg + 1)
    basis = [flint.fmpq(1)]
    for m in range(max_deg + 1):
        cm = newton_coeffs[m]
        for j, bj in enumerate(basis):
            poly[j] += cm * bj
        new_basis = [flint.fmpq(0)] * (len(basis) + 1)
        for j, bj in enumerate(basis):
            new_basis[j] -= m * bj
            new_basis[j + 1] += bj
        basis = new_basis
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def poly_den_and_content(poly):
    den = 1
    for c in poly:
        den = math.lcm(den, int(c.q))
    g = 0
    for c in poly:
        num_scaled = int(c.p) * (den // int(c.q))
        g = math.gcd(g, abs(num_scaled))
    return den, g


def eval_poly_mp(poly, x_mp):
    val = mp.mpf(0)
    for c in reversed(poly):
        val = val * x_mp + mp.mpf(int(c.p)) / mp.mpf(int(c.q))
    return val


def report(name, poly, scale):
    deg = len(poly) - 1
    den, g = poly_den_and_content(poly)
    if g == 0:
        print(f"  {name:38s} | ZERO POLYNOMIAL!", flush=True)
        return None
    log_den = math.log(den)
    log_norm = math.log(den) - math.log(g)
    val = eval_poly_mp(poly, mp.euler)
    if val == 0:
        print(f"  {name:38s} | P(gamma) == 0!", flush=True)
        return None
    log_abs = float(mp.log(abs(val)))
    D = -log_abs / (scale * scale)
    Lam_raw = log_den / (scale * scale)
    Lam_prim = log_norm / (scale * scale)
    gap = D - Lam_prim
    log_prim_val = log_norm + log_abs
    extra = ""
    if deg == 1:
        c0 = int(poly[0].p) * (den // int(poly[0].q)) // g
        c1 = int(poly[1].p) * (den // int(poly[1].q)) // g
        if c1 != 0:
            approx = mp.mpf(-c0) / mp.mpf(c1)
            err = abs(approx - mp.euler)
            log_q = math.log(abs(c1))
            beta = -float(mp.log(err)) / log_q if (log_q > 0 and err > 0) else 0.0
            extra = f" | -c0/c1={mp.nstr(approx, 10)} err={mp.nstr(err, 4)} log|q|={log_q:6.2f} beta={beta:+.4f}"
    print(f"  {name:38s} | n={scale:2d} d={deg:2d} | D={D:7.4f} Lraw={Lam_raw:7.4f} Lprm={Lam_prim:7.4f} | D-L={gap:+8.4f} | log|Pp|={log_prim_val:+8.2f}{extra}", flush=True)
    return D, Lam_prim, gap, log_prim_val


def test_1_diagnostic_loewner():
    print("=== [1] DIAGNOSTIC: WHAT DOES Lw_{z*psi(z+1)}[R, Q] CONVERGE TO?! ===", flush=True)
    for n in [2, 3, 4, 6, 8, 12, 16]:
        R = list(range(n))
        Q = list(range(n, 2 * n))
        A = [[(Q[j] * H_CACHE[Q[j]] - R[i] * H_CACHE[R[i]]) / (Q[j] - R[i]) for j in range(n)] for i in range(n)]
        B = [[flint.fmpq(-1) for j in range(n)] for i in range(n)]
        poly = det_affine_poly(A, B, 1)
        report(f"Lw(z*psi) [0,n)x[n,2n) n={n}", poly, n)
    print(flush=True)


def test_2_mellin_andreief_gram():
    print("=== [2] BRAND-NEW: MELLIN-ANDREIEF MULTIPLICATIVE GRAM DETERMINANT ===", flush=True)
    print("  M_{a,b} = gamma - H_{ab-1} + ln(a) + ln(b);  rows/cols satisfy sum c_a ln(a) = 0!", flush=True)

    def build_mellin_gram(row_polys, col_polys):
        """
        row_polys: list of dicts {a: coeff_int} with sum c_a ln(a) = 0.
        col_polys: list of dicts {b: coeff_int} with sum d_b ln(b) = 0.
        """
        n = len(row_polys)
        A = [[flint.fmpq(0)] * n for _ in range(n)]
        B = [[flint.fmpq(0)] * n for _ in range(n)]
        for i, fp in enumerate(row_polys):
            sf = sum(fp.values())
            for j, gp in enumerate(col_polys):
                sg = sum(gp.values())
                B[i][j] = flint.fmpq(sf * sg)
                s = flint.fmpq(0)
                for a, ca in fp.items():
                    for b, db in gp.items():
                        s -= flint.fmpq(ca * db) * H_CACHE[a * b - 1]
                A[i][j] = s
        return A, B

    # Check MLC condition helper
    def check_mlc(d):
        s = sum(c * math.log(a) for a, c in d.items())
        assert abs(s) < 1e-12, f"Not MLC! {d} -> {s}"

    # (a) Symmetric basis: f_0 = {1: 1}, f_k(s) = (2^{s-1} - 1)^2 * k^{s-1} for k = 1..m
    print("  -- (a) Symmetric: f_0=1, f_k=(2^{s-1}-1)^2 * k^{s-1} (k=1..m) --", flush=True)
    for m in [2, 3, 4, 5, 6, 8, 10, 12]:
        basis = [{1: 1}]
        for k in range(1, m + 1):
            d = {k: 1, 2 * k: -2, 4 * k: 1}
            check_mlc(d)
            basis.append(d)
        A, B = build_mellin_gram(basis, basis)
        poly = det_affine_poly(A, B, 1)
        report(f"Mellin-2sq sym m={m}", poly, m + 1)

    # (b) Asymmetric: rows f_0=1, f_k=(2^{s-1}-1)^2 * k^{s-1}, cols g_0=1, g_k=(2^{s-1}-1)(3^{s-1}-1)*k^{s-1}
    print("  -- (b) Mixed (2-1)^2 vs (2-1)(3-1): f_k=(2-1)^2*k, g_k=(2-1)(3-1)*k --", flush=True)
    for m in [2, 3, 4, 5, 6, 8]:
        rows = [{1: 1}]
        cols = [{1: 1}]
        for k in range(1, m + 1):
            dr = {k: 1, 2 * k: -2, 4 * k: 1}
            dc = {k: 1, 2 * k: -1, 3 * k: -1, 6 * k: 1}
            check_mlc(dr)
            check_mlc(dc)
            rows.append(dr)
            cols.append(dc)
        A, B = build_mellin_gram(rows, cols)
        poly = det_affine_poly(A, B, 1)
        report(f"Mellin-2sq-23 m={m}", poly, m + 1)

    # (c) Pure 2-smooth & 3-smooth multiplicative basis: (a^{s-1}-1)(b^{s-1}-1) with SMALLEST max index!
    # Wait: what is the SMALLEST-support complete basis of {f(1)=0, f'(1)=0} on {1, ..., M}?
    # For a in {1..M}, a = prod p^e: the space of functions on {1..M} with sum c_a = 0 and sum c_a ln(a) = 0
    # has dimension M - 1 - pi(M)!
    # Let's build an EXACT integer basis of {sum c_a = 0, sum c_a v_p(a) = 0} on {1..M}!
    print("  -- (c) COMPLETE MLC-ZERO-SUM SUBSPACE on {1..M} (ALL double-zero Dirichlet polys up to M!) --", flush=True)
    def primes_up_to(M):
        ps = []
        for x in range(2, M + 1):
            if all(x % p != 0 for p in ps):
                ps.append(x)
        return ps

    def mlc_zero_basis(M):
        """Integer nullspace basis of [sum c_a = 0, sum c_a v_p(a) = 0 for all p <= M] for a in 1..M."""
        ps = primes_up_to(M)
        # Keep only composites + smooth numbers (primes > M/2 cannot appear in any MLC relation!)
        # Actually let's include all a in 1..M, find exact rational nullspace via sympy or flint!
        rows = [[1] * M]
        for p in ps:
            row = []
            for a in range(1, M + 1):
                v = 0
                t = a
                while t % p == 0:
                    v += 1
                    t //= p
                row.append(v)
            rows.append(row)
        mat = flint.fmpz_mat(len(rows), M, [x for r in rows for x in r])
        null_mat, nullity = mat.nullspace()
        # Extract columns 0..nullity-1 of null_mat
        basis = []
        for col in range(nullity):
            d = {}
            for row in range(M):
                v = int(null_mat[row, col])
                if v != 0:
                    d[row + 1] = v
            check_mlc(d)
            assert sum(d.values()) == 0
            basis.append(d)
        return basis

    for M in [6, 8, 10, 12, 16, 20, 24, 30]:
        b0 = mlc_zero_basis(M)
        if not b0:
            continue
        full = [{1: 1}] + b0
        A, B = build_mellin_gram(full, full)
        poly = det_affine_poly(A, B, 1)
        report(f"FullMLC M={M:2d} dim={len(full):2d}", poly, len(full))
    print(flush=True)


def test_3_binet_fauzan_gamma():
    print("=== [3] BRAND-NEW: BINET-FAUZAN HANKEL DETERMINANT FOR GAMMA ===", flush=True)
    print("  B(t^e) = (-1)^e B_{2e+2}/(2e+2),  B(1/(t+j^2)) = gamma - H_{j-1} - 1/(2j) + ln(j)", flush=True)
    # First check: SINGLE POLE AT j=1 ONLY (where ln(1) = 0!!):
    # Wait: if we only allow simple pole at t = -1 (j=1), then W(t) = 1/(t+1)!
    # What is det[ B(t^{i+j} / (t + 1)) ]_{0 <= i, j < n}?!
    # Every entry is B(t^{i+j}/(t+1)) = (-1)^{i+j} B(1/(t+1)) + B((t^{i+j} - (-1)^{i+j})/(t+1))!
    # Wait: since 1/(t+1) is a SINGLE simple pole, the gamma-part has rank 1!
    # Let's compute this EXACTLY using Bernoulli numbers!
    # Precompute Bernoulli numbers B_0, B_2, B_4, ... using flint.fmpq.bernoulli or recurrence!
    max_e = 60
    # Compute B_{2m} via exact recurrence: sum_{k=0}^{n} C(n+1, k) B_k = 0
    B_num = [flint.fmpq(0)] * (2 * max_e + 4)
    B_num[0] = flint.fmpq(1)
    B_num[1] = flint.fmpq(-1, 2)
    for m in range(2, 2 * max_e + 3):
        if m % 2 == 1:
            B_num[m] = flint.fmpq(0)
        else:
            s = flint.fmpq(0)
            for k in range(m):
                s += flint.fmpq(math.comb(m + 1, k)) * B_num[k]
            B_num[m] = -s / (m + 1)

    def B_mom(e):
        return ((-1)**e) * B_num[2 * e + 2] / (2 * e + 2)

    # Verify B_mom(0) = B_2 / 2 = 1/12, int_0^inf 2y/(e^{2pi y}-1) dy = 2 * 1/(2pi)^2 * pi^2/6 = 1/12!
    assert B_mom(0) == flint.fmpq(1, 12)
    assert B_mom(1) == flint.fmpq(1, 120)  # -B_4/4 = -(-1/30)/4 = 1/120!

    # Compute B(t^k / (t + j^2)) = (-j^2)^k * B(1/(t+j^2)) + sum_{e=0}^{k-1} (-j^2)^{k-1-e} * B_mom(e)
    def B_rat_monomial(k, j):
        """Return (rat_part, gamma_coeff, log_j_coeff) for B(t^k / (t + j^2))."""
        sign_pow = (-j * j)**k
        poly_part = flint.fmpq(0)
        for e in range(k):
            poly_part += ((-j * j)**(k - 1 - e)) * B_mom(e)
        # B(1/(t+j^2)) = gamma - H_{j-1} - 1/(2j) + ln(j)
        rat_pole = -H_CACHE[j - 1] - flint.fmpq(1, 2 * j)
        return poly_part + sign_pow * rat_pole, flint.fmpq(sign_pow), flint.fmpq(sign_pow)

    # Test 3a: Single pole at j=1 (ZERO ln!!): M_{i,j} = B(t^{i+j} / (t+1))
    print("  -- (a) Binet-Fauzan single pole j=1 (ln(1)=0!): H_{i,j} = B(t^{i+j}/(t+1)) --", flush=True)
    for n in [2, 3, 4, 6, 8, 10, 12, 16]:
        A = [[flint.fmpq(0)] * n for _ in range(n)]
        B = [[flint.fmpq(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                r, g, _ = B_rat_monomial(i + j, 1)
                A[i][j] = r
                B[i][j] = g
        poly = det_affine_poly(A, B, 1)
        report(f"Binet-j1 Hankel n={n}", poly, n)

    # Test 3b: Wait — WHAT ABOUT B(t^{a + i + j} / (t+1)) with shift a = n or a = 2n?!
    # By Andreief: int_{(0,inf)^n} Delta(y^2)^2 prod (y_k^{2a} / (y_k^2 + 1)) * 2y_k/(e^{2pi y_k}-1) dy_k!
    # Wait: y^{2a} GROWS! To make it SMALL we need MORE poles in the denominator!
    # Let's check B(1/(t+1)) with weight 1/(t+1) AND check what happens when we add MLC pole combinations!
    # Wait: for poles at j in {1, 2, 4, 8} (ONLY ln(2) appears!):
    # Look at W(t) = (t + 1) ... wait:
    # Let S = {1, 2, 4, 8, 16} or S = {1, 2, 3, 4, 6, 8, 9, 12}!
    # If a rational function R(t) = P(t) / prod_{j in S} (t + j^2) has partial fractions sum c_j / (t + j^2),
    # then B(R) is ln-FREE iff sum_{j in S} c_j v_p(j) = 0 for all p | S!
    # Can we build a LINEAR FORM B(R) first (size 1x1) and a GRAM MATRIX B(f_i(t) g_j(t))?!
    # Wait: if we take a 2-pole Binet matrix with j in {1, 2, 4} (ONLY ONE logarithm: ln(2)!):
    # What is det[ B(t^{i+j} / ((t+1)(t+4)(t+16))) ]? That has polynomial in (gamma, ln 2)!
    # Wait: what if we take a SINGLE pole j=1 WITH numerator (t + 4)^k? No, (t+4)^k is a polynomial so it stays in span(1, t, ...)!
    # Let's test B(t^{a+i+j} / (t+1)) for a = 1, 2, 4 just to see how the Bernoulli denominators scale!
    print("  -- (b) Shifted Binet-j1: H_{i,j} = B(t^{a+i+j}/(t+1)) --", flush=True)
    for a in [1, 2, 4]:
        for n in [4, 6, 8, 10]:
            A = [[flint.fmpq(0)] * n for _ in range(n)]
            B = [[flint.fmpq(0)] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    r, g, _ = B_rat_monomial(a + i + j, 1)
                    A[i][j] = r
                    B[i][j] = g
            poly = det_affine_poly(A, B, 1)
            report(f"Binet-j1 a={a} n={n}", poly, n)

    # Test 3c: WHAT ABOUT BINET WITH TWO POLES j=1 AND j=2, CANCELING ln(2) AT EVERY ENTRY BY SUBTRACTING
    # A SECOND KERNEL (OPENAI 005 STYLE)?!
    # Wait: B(1/(t+4)) = gamma - 1 - 1/4 + ln(2) = gamma - 5/4 + ln(2).
    # What has ONLY ln(2) + rational?!
    # Remember: 1/(t + 4) has ln(2), and 1/(t + 16) has 2*ln(2)!
    # So 2/(t+4) - 1/(t+16) = (t + 28) / ((t+4)(t+16)) has ZERO ln(2) AND +1*gamma!!
    # WAIT A SECOND!! CHECK THAT!!
    # B( 2/(t+4) - 1/(t+16) ) = 2*(gamma - 5/4 + ln 2) - (gamma - 11/6 - 1/8 + 2 ln 2)
    #                         = gamma - 5/2 + 47/24 = gamma - 13/24  (ZERO ln 2!!)!
    #Wait: for t^k * (2/(t+4) - 1/(t+16)), the residue at -4 is 2*(-4)^k and at -16 is -(-16)^k,
    # so the ln(2) coeff is 2*(-4)^k - 2*(-16)^k != 0 when k >= 1!
    # Because (-4)^k != (-16)^k!
    # THAT'S WHY ONLY POLYNOMIAL MULTIPLICATION BY 1 (NOT t^k) PRESERVES RESIDUE RATIOS AT DIFFERENT POLES!
    # UNLESS we take RATIONAL FUNCTIONS OF u = (t+4)(t+16)... wait: what if u(t) takes the SAME VALUE at t = -4 and t = -16?!
    # STOP EVERYTHING!! OH!! MY!! GOD!!
    # READ WHAT I JUST WROTE!!
    # LET u(t) = (t + 4)(t + 16) = t^2 + 20t + 64!!
    # AT BOTH t = -4 AND t = -16, u(t) = 0!!
    # THEREFORE, FOR EVERY INTEGER k >= 0:
    #   [u(t) + c]^k takes the EXACT SAME VALUE c^k at BOTH t = -4 AND t = -16!!
    # WAIT A SECOND!! CHECK THE RESIDUES OF:
    #   W(t) * u(t)^k   where W(t) = 2/(t+4) - 1/(t+16) and u(t) = (t + 10)^2!!
    # AT t = -4:  u(-4)  = (-4 + 10)^2  = 36!!
    # AT t = -16: u(-16) = (-16 + 10)^2 = 36!!
    # THEY ARE IDENTICALLY EQUAL FOR EVERY SINGLE POWER k = 0, 1, 2, 3, ...!!
    # THEREFORE, FOR EVERY SINGLE i, j >= 0:
    #   B( W(t) * ((t + 10)^2)^{i+j} ) HAS ZERO ln(2) IDENTICALLY FOR ALL (i, j)!!
    print("  -- (c) BREAKTHROUGH! SYMMETRIC-PULLBACK BINET-FAUZAN HANKEL (u(t) = (t+10)^2!! ZERO ln(2) FOR ALL i,j!) --", flush=True)
    # Verify and compute!
    # W(t) = 2/(t+4) - 1/(t+16), u(t) = (t + 10)^2 - 36 = (t+4)(t+16)!
    # Wait: if u(t) = (t+4)(t+16), then W(t) * u(t)^k for k >= 1 has NO POLES AT ALL (it's a pure polynomial)!
    # That's why we MUST use u(t) = (t + 10)^2 (which equals 36 != 0 at BOTH t=-4 and t=-16!)!
    # Wait: even better, for ANY k >= 0, u(t)^k = (t+10)^{2k} gives residue at t=-4 equal to 2 * 36^k,
    # and at t=-16 equal to -1 * 36^k!
    # So the ln(2) coeff is (2*1 - 1*2) * 36^k = 0 FOR ALL k >= 0!!
    # AND the gamma coeff is (2 - 1) * 36^k = 36^k != 0 FOR ALL k >= 0!!
    # Let's ALSO test W(t) = 1/(t+1) + a*(2/(t+4) - 1/(t+16)) or general pullback u(t) = t^2 + 20t!
    # Wait: for u(t) = (t+10)^2 = t^2 + 20t + 100, let's compute B( (2/(t+4) - 1/(t+16)) * (t+10)^{2k} )!
    def B_eval_poly_over_pole(poly_coeffs, j):
        """Evaluate B(P(t) / (t + j^2)) returning (rat, gamma_c, log_j_c)."""
        rt, gt, lt = flint.fmpq(0), flint.fmpq(0), flint.fmpq(0)
        for deg_k, ck in enumerate(poly_coeffs):
            if ck == 0:
                continue
            r, g, l = B_rat_monomial(deg_k, j)
            rt += ck * r
            gt += ck * g
            lt += ck * l
        return rt, gt, lt

    def poly_pow_t_plus_c(c_val, power):
        # (t + c)^power
        return [flint.fmpq(math.comb(power, k) * (c_val**(power - k))) for k in range(power + 1)]

    # Test with u(t) = (t+10)^2, W(t) = 2/(t+4) - 1/(t+16)
    for n in [2, 3, 4, 6, 8]:
        A = [[flint.fmpq(0)] * n for _ in range(n)]
        B = [[flint.fmpq(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                pcoeffs = poly_pow_t_plus_c(10, 2 * (i + j))
                r2, g2, l2 = B_eval_poly_over_pole(pcoeffs, 2)
                r4, g4, l4 = B_eval_poly_over_pole(pcoeffs, 4)
                # 2/(t+4) - 1/(t+16): ln(4) = 2*ln(2), so total ln(2) coeff = 2*l2 - 2*l4
                assert 2 * l2 - 2 * l4 == 0, f"ln(2) did not cancel! {2*l2 - 2*l4}"
                A[i][j] = 2 * r2 - r4
                B[i][j] = 2 * g2 - g4
        poly = det_affine_poly(A, B, 1)
        report(f"PullbackBinet(2,4) n={n}", poly, n)

    # WAIT A SECOND!! WHAT ABOUT A HIGHER-DEGREE PULLBACK u(t) SO WE GET DEGREE > 1 IN GAMMA?!
    # Take TWO pairs of poles: e.g., pair 1: (t+1) with u(-1) = v1; pair 2: (t+4),(t+16) with u(-4)=u(-16)=v2 != v1!
    # WITH u(t) = (t + 10)^2:
    #   u(-1)  = 9^2 = 81!!
    #   u(-4)  = 6^2 = 36!!
    #   u(-16) = (-6)^2 = 36!!
    # SO W(t) = 1/(t+1) + (2/(t+4) - 1/(t+16)) HAS:
    #   gamma-coeff for u(t)^{i+j} = 81^{i+j} + 36^{i+j}  --> RANK 2 IN GAMMA!!
    # AND MORE GENERALLY, WITH MULTIPLE PAIRS (a_m, b_m) SYMMETRIC ABOUT CENTER -c:
    #   a_m^2 + b_m^2 = 2c  --> u(t) = (t + c)^2 takes EQUAL values at -a_m^2 and -b_m^2!!
    # WAIT A SECOND!! Can we have MANY pairs (j_1, j_2) with j_1^2 + j_2^2 = 2c AND j_2 = 2*j_1? No, 5 j_1^2 = 2c gives 1 pair.
    # WHAT ABOUT GENERAL DEGREE-d PULLBACKS OR MULTIPLE INDEPENDENT WEIGHTS?!
    # First test the RANK-2 Binet Pullback W(t) = 1/(t+1) + (2/(t+4) - 1/(t+16)) with u(t) = (t+10)^2!!
    print("  -- (d) RANK-2 SYMMETRIC-PULLBACK BINET: W(t) = 1/(t+1) + 2/(t+4) - 1/(t+16), u=(t+10)^2 --", flush=True)
    for n in [3, 4, 5, 6, 8]:
        A = [[flint.fmpq(0)] * n for _ in range(n)]
        B = [[flint.fmpq(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                pcoeffs = poly_pow_t_plus_c(10, 2 * (i + j))
                r1, g1, l1 = B_eval_poly_over_pole(pcoeffs, 1)
                r2, g2, l2 = B_eval_poly_over_pole(pcoeffs, 2)
                r4, g4, l4 = B_eval_poly_over_pole(pcoeffs, 4)
                assert 2 * l2 - 2 * l4 == 0
                A[i][j] = r1 + 2 * r2 - r4
                B[i][j] = g1 + 2 * g2 - g4
        poly = det_affine_poly(A, B, 2)
        report(f"Rank2-Binet(1,2,4) n={n}", poly, n)


if __name__ == "__main__":
    test_1_diagnostic_loewner()
    test_2_mellin_andreief_gram()
    test_3_binet_fauzan_gamma()
