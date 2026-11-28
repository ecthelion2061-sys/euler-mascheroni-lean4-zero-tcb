"""
Phase 11.2 — BREAKTHROUGH TEST: Pole-Annihilated Digamma Loewner Determinants for gamma!

For ANY integer-valued polynomial P(z) of degree d, define F(z) = P(z) * psi(z + 1).
For ALL disjoint node sets R, Q in Z_{>= 0} (R cap Q = empty, |R| = |Q| = n):
    Lw_F[a, b] = (F(b) - F(a)) / (b - a)
               = -((P(b) - P(a)) / (b - a)) * gamma  +  (P(b)*H_b - P(a)*H_a) / (b - a)
Properties:
  (1) ZERO ln, ZERO zeta(2), ZERO Euler-Gompertz delta! Pure Q + Q*gamma!
  (2) deg_gamma(det Lw_F[R, Q]) <= min(deg P, n)!
  (3) Choosing P(z) = C(z + m, m)^k ANNIHILATES the first m poles of psi(z+1) at z = -1, -2, ..., -m!
      So F(z) is holomorphic on Re(z) > -(m+1) AND integer-valued at all integers z!

We test this across (n, m, k) and node geometries (interleaved, separated, shifted, gapped),
measuring exact D = -log|P(gamma)| / n^2, Lam_raw = log(den) / n^2, Lam_prim = log(den/gcd) / n^2,
and the critical gap eta = D - Lam_prim!
"""
import math
import flint
import mpmath as mp

mp.mp.dps = 250


def harmonic_fmpq(n):
    s = flint.fmpq(0)
    for k in range(1, n + 1):
        s += flint.fmpq(1, k)
    return s


H_CACHE = [harmonic_fmpq(n) for n in range(600)]


def det_affine_poly(A_list, B_list, max_deg):
    """Exact det(A + x*B) in Q[x] via FLINT fmpq_mat + Newton interpolation."""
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


def build_poly_psi_loewner(R, Q, P_fn, deg_P):
    """Build A, B for Lw_{P(z)*psi(z+1)}[R, Q] = A + x * B (evaluated at x = gamma)."""
    n = len(R)
    PR = [flint.fmpq(P_fn(a)) for a in R]
    PQ = [flint.fmpq(P_fn(b)) for b in Q]
    A = [[flint.fmpq(0)] * n for _ in range(n)]
    B = [[flint.fmpq(0)] * n for _ in range(n)]
    for i, a in enumerate(R):
        for j, b in enumerate(Q):
            diff = b - a
            B[i][j] = -(PQ[j] - PR[i]) / diff
            A[i][j] = (PQ[j] * H_CACHE[b] - PR[i] * H_CACHE[a]) / diff
    return A, B, min(deg_P, n)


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
        # primitive linear form: c0 + c1 * gamma
        c0 = int(poly[0].p) * (den // int(poly[0].q)) // g
        c1 = int(poly[1].p) * (den // int(poly[1].q)) // g
        log_q = math.log(abs(c1)) if c1 != 0 else 0.0
        # |c1 * gamma + c0| = exp(log_prim_val) => |gamma - (-c0/c1)| = exp(log_prim_val - log_q)
        beta = (log_q - log_prim_val) / log_q if log_q > 0 else 0.0
        extra = f" | log|q|={log_q:6.2f} beta={beta:.4f}"
    print(f"  {name:38s} | n={scale:2d} d={deg:2d} | D={D:7.4f} Lraw={Lam_raw:7.4f} Lprm={Lam_prim:7.4f} | D-L={gap:+8.4f} | log|Pp|={log_prim_val:+8.2f}{extra}", flush=True)
    return D, Lam_prim, gap, log_prim_val


def test_1_inspect_m1():
    print("=== [1] INSPECTING m=1: P(z)=z, Lw_{z*psi(z+1)}[R, Q] ===", flush=True)
    for n in [4, 6, 8, 12, 16, 20, 24]:
        R = list(range(n))
        Q = list(range(n, 2 * n))
        A, B, d = build_poly_psi_loewner(R, Q, lambda z: z, 1)
        poly = det_affine_poly(A, B, d)
        report(f"P=z Sep [0,n)x[n,2n) n={n}", poly, n)
    print(flush=True)


def test_2_pole_annihilated_Czm():
    print("=== [2] POLE-ANNIHILATED P(z) = C(z + m, m) (annihilates poles z = -1..-m!) ===", flush=True)
    print("  -- (a) Separated R=[0,n), Q=[n,2n) at n=12, sweeping m --", flush=True)
    n = 12
    R = list(range(n))
    Q = list(range(n, 2 * n))
    for m in [1, 2, 3, 4, 6, 8, 10, 12, 15, 18, 22]:
        A, B, d = build_poly_psi_loewner(R, Q, lambda z, m=m: math.comb(z + m, m), m)
        poly = det_affine_poly(A, B, d)
        report(f"C(z+{m},{m}) Sep n=12", poly, n)

    print("  -- (b) Interleaved R={0,2,..}, Q={1,3,..} at n=12, sweeping m --", flush=True)
    R = [2 * k for k in range(n)]
    Q = [2 * k + 1 for k in range(n)]
    for m in [1, 2, 3, 4, 6, 8, 10, 12, 15, 18]:
        A, B, d = build_poly_psi_loewner(R, Q, lambda z, m=m: math.comb(z + m, m), m)
        poly = det_affine_poly(A, B, d)
        report(f"C(z+{m},{m}) Int n=12", poly, n)

    print("  -- (c) Scaling n with m = round(alpha * n) (alpha = 0.25, 0.5, 1.0, 1.5) --", flush=True)
    for alpha, lbl in [(0.25, "m=n/4"), (0.5, "m=n/2"), (1.0, "m=n"), (1.5, "m=3n/2")]:
        for n in [8, 12, 16, 20]:
            m = int(round(alpha * n))
            R = list(range(n))
            Q = list(range(n, 2 * n))
            A, B, d = build_poly_psi_loewner(R, Q, lambda z, m=m: math.comb(z + m, m), m)
            poly = det_affine_poly(A, B, d)
            report(f"C(z+m,m) {lbl} Sep n={n}", poly, n)
    print(flush=True)


def test_3_higher_powers_and_shifted():
    print("=== [3] HIGHER POWERS P(z) = C(z+m, m)^k AND SHIFTED / DOUBLE-POLE / SIGNED POLYNOMIALS ===", flush=True)
    n = 12
    R = list(range(n))
    Q = list(range(n, 2 * n))
    print("  -- (a) P(z) = C(z+m, m)^2 (annihilates AND vanishes at z=-1..-m) --", flush=True)
    for m in [1, 2, 3, 4, 5, 6, 8, 10]:
        A, B, d = build_poly_psi_loewner(R, Q, lambda z, m=m: math.comb(z + m, m)**2, 2 * m)
        poly = det_affine_poly(A, B, d)
        report(f"C(z+{m},{m})^2 Sep n=12", poly, n)

    print("  -- (b) P(z) = C(z+m, m)^3 --", flush=True)
    for m in [1, 2, 3, 4, 6]:
        A, B, d = build_poly_psi_loewner(R, Q, lambda z, m=m: math.comb(z + m, m)**3, 3 * m)
        poly = det_affine_poly(A, B, d)
        report(f"C(z+{m},{m})^3 Sep n=12", poly, n)

    print("  -- (c) P(z) = z^m (monomials, NO pole annihilation at -1..-m, control test!) --", flush=True)
    for m in [1, 2, 4, 6, 8, 10, 12]:
        A, B, d = build_poly_psi_loewner(R, Q, lambda z, m=m: z**m, m)
        poly = det_affine_poly(A, B, d)
        report(f"z^{m} Sep n=12", poly, n)

    print("  -- (d) Shifted nodes R=[s, s+n), Q=[s+n, s+2n) with P(z)=C(z+m,m) --", flush=True)
    for s in [0, 4, 8, 12]:
        Rs = list(range(s, s + n))
        Qs = list(range(s + n, s + 2 * n))
        for m in [1, 4, 8, 12]:
            A, B, d = build_poly_psi_loewner(Rs, Qs, lambda z, m=m: math.comb(z + m, m), m)
            poly = det_affine_poly(A, B, d)
            report(f"C(z+{m},{m}) Shift s={s} n=12", poly, n)
    print(flush=True)


def test_4_weighted_partial_overlap_and_asymmetric():
    print("=== [4] MIXED/OVERLAPPING/ASYMMETRIC NODE SETS WITH P(z) = C(z+m, m) ===", flush=True)
    print("  -- What if R and Q are NOT consecutive, e.g. R=[0,n) and Q=[n+g, 2n+g)? --", flush=True)
    n = 12
    for g in [0, 2, 4, 8]:
        R = list(range(n))
        Q = list(range(n + g, 2 * n + g))
        for m in [1, 4, 8, 12]:
            A, B, d = build_poly_psi_loewner(R, Q, lambda z, m=m: math.comb(z + m, m), m)
            poly = det_affine_poly(A, B, d)
            report(f"C(z+{m},{m}) Gap g={g} n=12", poly, n)

    print("  -- What about P(z) = C(z+m1, m1) * C(2n - 1 - z, m2) (zeros on BOTH sides!)? --", flush=True)
    # Wait: zeros at R or Q make some entries lose H_a or H_b! Let's test!
    R = list(range(n))
    Q = list(range(n, 2 * n))
    for m1, m2 in [(4, 4), (6, 6), (8, 4), (4, 8), (6, 3)]:
        A, B, d = build_poly_psi_loewner(
            R, Q,
            lambda z, m1=m1, m2=m2: math.comb(z + m1, m1) * math.comb(2 * n + m2 - 1 - z, m2),
            m1 + m2,
        )
        poly = det_affine_poly(A, B, d)
        report(f"TwoSide m1={m1},m2={m2} n=12", poly, n)

    print("  -- What about P(z) = C(z+m, m) with SPARSE/ARITHMETIC-PROGRESSION nodes? --", flush=True)
    # e.g. R = {0, 2, ..., 2n-2}, Q = {2n, 2n+2, ..., 4n-2} (stride 2!)
    R2 = [2 * k for k in range(n)]
    Q2 = [2 * n + 2 * k for k in range(n)]
    for m in [1, 4, 8, 12]:
        A, B, d = build_poly_psi_loewner(R2, Q2, lambda z, m=m: math.comb(z + m, m), m)
        poly = det_affine_poly(A, B, d)
        report(f"Stride2-Sep C(z+{m},{m}) n=12", poly, n)
    print(flush=True)


def test_5_special_polynomial_families():
    print("=== [5] SPECIAL INTEGER-VALUED POLYNOMIALS P(z) (Legendre/Chebyshev/Central-Binomial) ===", flush=True)
    n = 12
    R = list(range(n))
    Q = list(range(n, 2 * n))

    # (a) Legendre-shifted: sum_{k=0}^m C(m,k) C(m+k,k) (-1)^k? No, for z -> C(z+m, m) * C(z, m)
    for m in [2, 4, 6, 8]:
        A, B, d = build_poly_psi_loewner(
            R, Q,
            lambda z, m=m: math.comb(z + m, m) * math.comb(z, m),
            2 * m,
        )
        poly = det_affine_poly(A, B, d)
        report(f"C(z+{m},{m})*C(z,{m}) n=12", poly, n)

    # (b) Alternating shifted rising factorial: P(z) = sum_{k=0}^m C(m,k)^2 C(z+k, k) (Apery-like!)
    def apery_poly(z, m):
        return sum(math.comb(m, k)**2 * math.comb(z + k, k) for k in range(m + 1))

    for m in [2, 4, 6, 8, 10, 12]:
        A, B, d = build_poly_psi_loewner(R, Q, lambda z, m=m: apery_poly(z, m), m)
        poly = det_affine_poly(A, B, d)
        report(f"AperyPoly m={m} n=12", poly, n)

    # (c) Wait: WHAT ABOUT A NON-SYMMETRIC BILINEAR INTEGRAL / TWO-SIDED LÖWNER?
    # i.e. M[a, b] = (P(b)*psi(b+1) - Q_poly(a)*psi(a+1)) / (b - a) -> ONLY cancels poles when P=Q_poly!
    # Wait: WHAT ABOUT MULTIPLE SHIFTS P_1(z) psi(z+1) + P_2(z) psi(z+2)??
    # Note psi(z+2) = psi(z+1) + 1/(z+1), so any integer shift psi(z+k) is JUST psi(z+1) + rational!
    # Wait: WHAT ABOUT adding a RATIONAL function R_0(z) with poles at -1, -2, ..., -m to cancel residues?!
    # No, P(z) already annihilates poles at -1..-m!
    # WAIT A SECOND! What about adding a rational function with poles at NEGATIVE INTEGERS -(m+1)..-(2m)??
    # No, that would have poles at -(m+1) with fixed residue, which changes the residue of P(z)*psi(z+1) at -(m+1)!
    # WAIT A SECOND!! CHECK THAT!!
    # The residue of psi(z+1) at z = -k is -1!
    # The residue of C(z+m, m) * psi(z+1) at z = -(m+1) is (-1)^{m+1} * (-1) = (-1)^m!
    # We CAN'T subtract a rational function with pole at -(m+1) WITHOUT changing F(k) by a rational number!
    # WAIT: Adding ANY rational function r(z) with poles at z = -(m+1), -(m+2), ... ONLY adds rational numbers to F(a)!!
    # HOLD ON!! DOES SUBTRACTING r(z) = sum_{j=m+1}^{m+K} Res_{-j}(F)/(z+j) CANCEL MORE POLES WITHOUT CHANGING THE DEGREE OF P?!
    # YES!! OH MY GOD!!
    print("  -- (d) POLE-SUBTRACTED F(z) = C(z+m,m)*psi(z+1) - sum_{j=m+1}^{m+K} Res_{-j}/(z+j) --", flush=True)
    # Wait: Res_{z=-j}(C(z+m, m) * psi(z+1)) = - C(-j+m, m) = - (-1)^m C(j-1, m) for j >= m+1!
    # Check: at z = -j, C(z+m, m) = (-j+m)(-j+m-1)...(-j+1)/m! = (-1)^m (j-1)(j-2)...(j-m)/m! = (-1)^m C(j-1, m)!
    # Residue of psi(z+1) at z = -j (j >= 1) is -1!
    # So Res_{z=-j} F(z) = -(-1)^m C(j-1, m) = (-1)^{m+1} C(j-1, m)!
    # Let's verify numerically at z = -(m+1) + eps, and test K = 1, 2, 4, 8, 12!!
    for m, K in [(1, 2), (1, 4), (1, 8), (1, 12), (2, 4), (2, 8), (4, 4), (4, 8), (6, 6), (8, 8)]:
        def build_sub(R, Q, m=m, K=K):
            n = len(R)
            # F(z) = C(z+m, m)*(-gamma + H_z) - sum_{j=m+1}^{m+K} ((-1)^{m+1} C(j-1, m)) / (z + j)
            def rat_part(z):
                val = flint.fmpq(math.comb(z + m, m)) * H_CACHE[z]
                for j in range(m + 1, m + K + 1):
                    res = ((-1)**(m + 1)) * math.comb(j - 1, m)
                    val -= flint.fmpq(res, z + j)
                return val

            PR = [flint.fmpq(math.comb(a + m, m)) for a in R]
            PQ = [flint.fmpq(math.comb(b + m, m)) for b in Q]
            RR = [rat_part(a) for a in R]
            RQ = [rat_part(b) for b in Q]
            A = [[(RQ[j] - RR[i]) / (Q[j] - R[i]) for j in range(n)] for i in range(n)]
            B = [[-(PQ[j] - PR[i]) / (Q[j] - R[i]) for j in range(n)] for i in range(n)]
            return A, B, min(m, n)

        A, B, d = build_sub(R, Q)
        poly = det_affine_poly(A, B, d)
        report(f"PoleSub m={m},K={K} Sep n=12", poly, n)


if __name__ == "__main__":
    test_1_inspect_m1()
    test_2_pole_annihilated_Czm()
    test_3_higher_powers_and_shifted()
    test_4_weighted_partial_overlap_and_asymmetric()
    test_5_special_polynomial_families()
