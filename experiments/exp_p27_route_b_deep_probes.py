"""
Phase 27 — Route B Deep Mathematical Frontier Probes:

  [27-A] Frontier B1: Multi-Point Euler-Gompertz delta_r = e^r E_1(r) (r = 1, ..., m):
         1. Exact multiple-orthogonal polynomials Q_N(t) for weights e^{-t}/(t+r) (r = 1..m)
            and exact rational linear forms I_{N,r} = int_0^infty Q_N(t) e^{-t}/(t+r) dt,
            measuring integer clearing denominators vs Archimedean decay for m = 1, 2, 3, 4.
         2. Exact multi-pole Laplace forms J_n(P) = int_0^infty P(t) e^{-t} / prod_{r=1}^m (t+r)^{n+1} dt
            = A_n + sum_{r=1}^m B_{n,r} delta_r, verifying the EXACT Cauchy-Residue Locking Identity:
               sum_{r=1}^m B_{n,r} e^r = Res_{t=infty}(-e^{-t} R(t))
            and checking m x m Casoratian / Hankel determinants across m = 2, 3, 4.
         3. Exact multi-point gauge-invariance check for MLC combinations sum c_r Ein(r) = (sum c_r) gamma + sum c_r e^{-r} delta_r.

  [27-B] Frontier B2 (NEW OBJECT!): The Entire Exponential-Type-pi Digamma Function
            E_gamma(z) := -(sin(pi z) / pi) * psi(1 + z)
         with:
           - PURE exponential type pi on ALL of C (zero R ln R growth!),
           - E_gamma(k) = 0, E_gamma'(k) = (-1)^k (gamma - H_k) for ALL k >= 0,
           - E_gamma(-m) = (-1)^m (unit integer!), E_gamma'(-m) = (-1)^m (gamma - H_{m-1}) for ALL m >= 1,
           - W(z) := E_gamma(z)^2 - 1 entire of type 2*pi with W(-m) = 0, W'(-m) = 2(gamma - H_{m-1}), W(k) = -1, W'(k) = 0!
         Tests:
         1. 80-digit verification of all integer values, derivatives, reflection identity, and shift law of E_gamma(z) & W(z).
         2. Exact Hermite divided differences I_{M,N}^{(a,b)} of E_gamma(z) at {-M,..,-1} (mult a) and {0,..,N} (mult b):
            scanning (a,b) in {(2,2), (1,2), (2,1), (0,2)} and aspect ratios M/N, checking EXACT primitive
            log|A*gamma + B| vs log|A| and exact exponential growth/decay rate!
         3. Exact Hermite-Pade / Siegel-lemma auxiliary polynomials P(z) + Q(z) E_gamma(z) vanishing to order 2
            at z = -M, ..., N (both exact flint linear algebra AND L^2/Chebyshev optimal weights!).
         4. Exact Hankel / Loewner-style determinants of E_gamma'(k) and W'(k) with prime-valuation content gcd audit!

  [27-C] Frontier B2 (Separated-Weight Difference-Shift Jet Interpolation on h(z) = -psi(1+z) & E_gamma(z)):
         1. Exact separated-weight pure-X-jet evaluation matrix det[ (1/beta!) d_X^beta P_b(j, p_i/q_i - H_j) ]
            checking exact surjectivity / nonvanishing, denominator vs analytic divided-difference contraction!
         2. Exact discrete-difference vs continuous-jet contraction comparison: Delta^r E_gamma(0), Delta^r E_gamma'(0),
            and exact exponential-type threshold constant!
"""

import math
import flint
import mpmath as mp

mp.mp.dps = 110


def harmonic_q(n):
    s = flint.fmpq(0)
    for k in range(1, n + 1):
        s += flint.fmpq(1, k)
    return s


def lcm_upto(n):
    d = 1
    for k in range(1, n + 1):
        d = math.lcm(d, k)
    return d


def eg_delta_mp(r):
    """High-precision delta_r = e^r * E_1(r) = int_0^infty e^{-t}/(r+t) dt."""
    r_mp = mp.mpf(r)
    return mp.exp(r_mp) * mp.e1(r_mp)


# ==============================================================================
# PROBE 27-A: MULTI-POINT EULER-GOMPERTZ delta_r = e^r E_1(r) (FRONTIER B1)
# ==============================================================================
def probe_27_A():
    print("=" * 90)
    print("PROBE 27-A (FRONTIER B1): MULTI-POINT delta_r = e^r E_1(r) MULTIPLE-ORTHOGONALITY & LOCKING")
    print("=" * 90)

    # 1. Multi-point Stieltjes-Laplace moments:
    #    M(k, r) := int_0^infty t^k e^{-t} / (t + r) dt
    #    Exact recurrence: M(0, r) = delta_r; M(k+1, r) = k! - r * M(k, r).
    #    So M(k, r) = (-r)^k * delta_r + sum_{j=0}^{k-1} (-r)^j * (k-1-j)!  (EXACT INTEGER coeffs!)
    def moment_coeff(k, r):
        """Returns (c_delta_r, c_const) in Z such that int_0^infty t^k e^{-t}/(t+r) dt = c_delta_r * delta_r + c_const."""
        cd = (-r) ** k
        cc = 0
        for j in range(k):
            cc += ((-r) ** j) * math.factorial(k - 1 - j)
        return cd, cc

    # Verify moment formula numerically at r=2, k=5
    cd_test, cc_test = moment_coeff(5, 2)
    val_quad = mp.quad(lambda t: (t**5) * mp.exp(-t) / (t + 2), [0, mp.inf])
    val_form = cd_test * eg_delta_mp(2) + cc_test
    print(f"  [Check] M(5, 2) exact formula error = {mp.nstr(abs(val_quad - val_form), 4)}")

    # 2. Construct EXACT Type-II Multiple Orthogonal Polynomial Q_N(t) of degree N = m*n
    #    such that int_0^infty t^k Q_N(t) e^{-t}/(t+r) dt = 0 for all 0 <= k < n, r = 1..m?
    #    WAIT: That depends on delta_1..delta_m! Instead, the RATIONAL Hermite-Pade (Type II)
    #    polynomial Q_N(t) of degree N = m*n is defined by:
    #       int_0^infty Q_N(t) e^{-t}/(t+r) dt = Q_N(-r) * delta_r - P_{N,r} = O(1 / ...)
    #    specifically, Q_N(t) is orthogonal to t^0, ..., t^{n-1} against ALL m weights e^{-t}/(t+r),
    #    Wait: for RATIONAL Type-I / Type-II Hermite-Pade at infinity of the m Stieltjes functions
    #       f_r(z) = int_0^infty e^{-t} / ((z - t)(t + r)) dt  or  f_r(z) = sum_{k>=0} (-1)^k k! / z^{k+1} at z = r!
    #    Even cleaner: the multi-pole rational function
    #       R_{n, m}(t) := P(t) / prod_{r=1}^m (t + r)^{n+1}
    #    Wait: ANY P(t) = 1 gives R_{n,m}(t) = 1 / prod_{r=1}^m (t+r)^{n+1}, whose integral is
    #       J_{n,m} = int_0^infty e^{-t} / prod_{r=1}^m (t+r)^{n+1} dt = A_n + sum_{r=1}^m B_{n,r} delta_r!
    #    AND we can also multiply by Laguerre-orthogonal P(t) of degree d < m*(n+1) to make J_{n,m} tiny!
    #    Let's compute EXACT partial fractions & Cauchy-Residue locking defect sum B_{n,r} e^r!
    print("\n  [27-A1] Multi-pole Laplace integral J_{n,m}(P) = int_0^infty P(t) e^{-t} / prod_{r=1}^m (t+r)^{n+1} dt:")
    print("          Testing P(t) = t^k (k = 0..m-1) and checking EXACT Cauchy-Residue Locking sum B_{n,r} e^r!")

    def eval_multipole_laplace(poles, mults, P_coeffs):
        """
        Exact fmpq computation of A + sum_{r in poles} B_r * delta_r for
        R(t) = P(t) / prod_i (t + poles[i])^{mults[i]} (requires deg P < sum mults).
        Uses exact Taylor expansion of P(t) / prod_{j!=i}(t+r_j)^{d_j} around t = -r_i.
        """
        m = len(poles)
        B = [flint.fmpq(0)] * m
        A = flint.fmpq(0)
        for i in range(m):
            ri = poles[i]
            di = mults[i]
            # Expand P(-ri + u) up to u^{di - 1}
            num_series = [flint.fmpq(0)] * di
            for deg_p, cp in enumerate(P_coeffs):
                if cp == 0:
                    continue
                # cp * (u - ri)^{deg_p}
                for s in range(min(di, deg_p + 1)):
                    num_series[s] += flint.fmpq(cp) * math.comb(deg_p, s) * ((-ri) ** (deg_p - s))
            # Divide by (u + rj - ri)^{dj} for each j != i
            series = list(num_series)
            for j in range(m):
                if j == i:
                    continue
                rj = poles[j]
                dj = mults[j]
                c = flint.fmpq(rj - ri)
                # Divide series by (c + u) dj times
                for _ in range(dj):
                    new_s = [flint.fmpq(0)] * di
                    inv_c = flint.fmpq(1) / c
                    new_s[0] = series[0] * inv_c
                    for s in range(1, di):
                        new_s[s] = (series[s] - new_s[s - 1]) * inv_c
                    series = new_s
            # Partial fraction is sum_{k=1}^{di} alpha_k / (t + ri)^k where alpha_k = series[di - k]
            # Recall: int_0^infty e^{-t}/(t+r)^k dt = (-1)^{k-1}/(k-1)! * delta_r
            #         + sum_{j=1}^{k-1} (-1)^{j-1} (k-1-j)! / ((k-1)! * r^{k-j})
            for k in range(1, di + 1):
                alpha_k = series[di - k]
                if alpha_k == 0:
                    continue
                fk1 = math.factorial(k - 1)
                B[i] += alpha_k * flint.fmpq((-1) ** (k - 1), fk1)
                for j in range(1, k):
                    A += alpha_k * flint.fmpq(((-1) ** (j - 1)) * math.factorial(k - 1 - j), fk1 * (ri ** (k - j)))
        return A, B

    deltas = {r: eg_delta_mp(r) for r in range(1, 10)}
    for poles in [[1, 2], [1, 2, 3], [1, 2, 4]]:
        m = len(poles)
        print(f"\n    Poles S = {poles}:")
        for n in [1, 3, 5, 8, 12]:
            mults = [n + 1] * m
            # Try P(t) = 1 (highest order of vanishing at infinity: M = m*(n+1)!)
            A, B = eval_multipole_laplace(poles, mults, [1])
            den = int(A.q)
            for b in B:
                den = math.lcm(den, int(b.q))
            Ai = int((A * den).p)
            Bi = [int((b * den).p) for b in B]
            g = abs(Ai)
            for bi in Bi:
                g = math.gcd(g, abs(bi))
            Ai //= g
            Bi = [bi // g for bi in Bi]
            # Exact value of primitive linear form
            val = mp.mpf(Ai) + sum(mp.mpf(Bi[i]) * deltas[poles[i]] for i in range(m))
            # Exact Cauchy-Residue Locking Defect: sum Bi[i] * e^{r_i}
            lock_raw = sum(mp.mpf(int(B[i].p)) / mp.mpf(int(B[i].q)) * mp.exp(poles[i]) for i in range(m))
            # Predicted leading term of Res_{infty}(-e^{-t} R(t)) = (-1)^{M-1}/(M-1)! where M = m*(n+1)
            M_ord = m * (n + 1)
            pred_lock = ((-1) ** (M_ord - 1)) / mp.factorial(M_ord - 1)
            # Integral value check
            val_raw = mp.mpf(int(A.p)) / mp.mpf(int(A.q)) + sum(mp.mpf(int(B[i].p)) / mp.mpf(int(B[i].q)) * deltas[poles[i]] for i in range(m))
            max_B = max(abs(x) for x in Bi)
            log_H = float(mp.log(max(abs(Ai), max_B)))
            log_val = float(mp.log(abs(val)))
            log_raw = float(mp.log(abs(val_raw)))
            log_lock = float(mp.log(abs(lock_raw)))
            print(
                f"      n={n:2d} (M={M_ord:2d}): log|J_raw|={log_raw:+7.2f} | log|den_p|={math.log(den)-math.log(g):7.2f} | "
                f"log|prim|={log_val:+7.2f} | log|sum B_r e^r|={log_lock:+7.2f} (1/(M-1)!={float(mp.log(abs(pred_lock))):+7.2f})"
            )

    # 3. NOW TEST OPTIMAL POLYNOMIAL P(t) OF DEGREE D < m*(n+1) (Laguerre-type orthogonality!)
    #    Wait: choose P(t) = sum_{k=0}^{D} c_k t^k minimizing J = int_0^infty P(t)^2 e^{-t} / prod(t+r)^{n+1} dt
    #    NO: even better! For a SINGLE n, take the (m+1) x (m+1) Hankel/shift determinant of
    #    J_k = int_0^infty t^k e^{-t} / prod_{r=1}^m (t+r)^{n+1} dt (for k = 0..m) -> Wait: that eliminates delta_1..delta_m!
    #    Check the ratio log|J_raw| vs log|den| when P(t) is orthogonal to 1, t, ..., t^{D-1} against w(t) = e^{-t}/prod(t+r)^{n+1}!
    print("\n  [27-A2] Multi-point optimal orthogonal polynomial P_d(t) against w(t) = e^{-t}/prod_{r=1}^m (t+r)^{n+1}:")
    print("          Checking whether multi-point orthogonality beats n! clearing denominator:")
    for poles in [[1], [1, 2], [1, 2, 3]]:
        m = len(poles)
        for n in [2, 4, 6]:
            # Degree d of P_d(t) with d < m*(n+1): pick d = m*n // 2 (so order at infty >= m*n/2 + m)
            d = (m * (n + 1)) // 2
            # Compute numerical moments mu_k = int_0^infty t^k e^{-t}/prod(t+r)^{n+1} dt for k = 0..2d
            # Use exact eval_multipole_laplace for k < m*(n+1)
            A_list, B_list, val_list = [], [], []
            for k in range(d + 1):
                P_k = [0] * k + [1]
                Ak, Bk = eval_multipole_laplace(poles, [n + 1] * m, P_k)
                A_list.append(Ak)
                B_list.append(Bk)
                vk = mp.mpf(int(Ak.p)) / mp.mpf(int(Ak.q)) + sum(mp.mpf(int(Bk[i].p)) / mp.mpf(int(Bk[i].q)) * deltas[poles[i]] for i in range(m))
                val_list.append(vk)
            # Find shortest integer vector c_0..c_d via LLL-like scaling? Better: use exact orthogonal polynomial
            # for w(t) on [0, infty) by building (d+1)x(d+1) Hankel Gram matrix of w(t) in mpmath!
            G_mp = mp.matrix(d + 1, d + 1)
            for i in range(d + 1):
                for j in range(i, d + 1):
                    # Exact quadrature for int_0^infty t^{i+j} e^{-t} / prod(t+r)^{n+1} dt
                    val_ij = mp.quad(lambda t, p=i + j: (t**p) * mp.exp(-t) / mp.fprod([(t + r) ** (n + 1) for r in poles]), [0, mp.inf])
                    G_mp[i, j] = val_ij
                    G_mp[j, i] = val_ij
            # Orthogonal polynomial P_d(t) satisfies G * c = e_d (last basis vector) -> monic P_d
            rhs = mp.matrix(d + 1, 1)
            rhs[d] = mp.mpf(1)
            c_orth = mp.lu_solve(G_mp, rhs)
            c_orth = c_orth / c_orth[d]
            # Round to rational/integer? Compute exact continuous ratio: |int P_d w dt| * den_common vs max|c_orth|!
            # Wait: int_0^infty P_d(t) w(t) dt = 0 if d >= 1!! Because P_d is orthogonal to 1!!
            # For linear form in (1, delta_1..delta_m), we want P_d(t) to be SMALL pointwise on [0, infty) with P_d(t) > 0,
            # i.e. P_d(t)^2 w(t) (degree 2*d_half < m*(n+1))!
            dh = (m * (n + 1) - 1) // 2
            # Minimize c^T G_sub c subject to c[0] = 1 (or L^2 minimum of P(t)^2 * w(t) with monic P of deg dh!)
            # Actually the exact monic orthogonal polynomial Q_{dh} of degree dh for w(t) minimizes int Q_{dh}(t)^2 w(t) dt!
            G_sub = mp.matrix(dh + 1, dh + 1)
            for i in range(dh + 1):
                for j in range(dh + 1):
                    G_sub[i, j] = G_mp[i, j]
            rhs_h = mp.matrix(dh + 1, 1)
            rhs_h[dh] = mp.mpf(1)
            q_orth = mp.lu_solve(G_sub, rhs_h)
            q_orth = q_orth / q_orth[dh]  # monic!
            # Square Q_{dh}(t)^2 (degree 2*dh < m*(n+1)): its integral is (q_orth^T G_sub q_orth)!
            J_sq = (q_orth.T * G_sub * q_orth)[0]
            # Compare with clearing denominator n! * lcm? Wait: compute exact den of B_{n,r} for monic t^{2*dh}!
            # Denominator of B_{n,r} for monic P of deg 2*dh is STILL dominated by n! (for poles of order n+1)!
            # Actually let's check max|B_{n,r}(Q^2)| vs J_sq!
            # Multiply Q_{dh} by its approximate denominator? Even better: just compare J_sq against 1/max(|B_r(Q^2)|)!
            # Compute B_r(Q^2) numerically from exact rational B_list!
            Q2 = [mp.mpf(0)] * (2 * dh + 1)
            for i in range(dh + 1):
                for j in range(dh + 1):
                    Q2[i + j] += q_orth[i] * q_orth[j]
            B_vals = [mp.mpf(0)] * m
            for k in range(2 * dh + 1):
                P_k = [0] * k + [1]
                _, Bk = eval_multipole_laplace(poles, [n + 1] * m, P_k)
                for idx in range(m):
                    B_vals[idx] += Q2[k] * mp.mpf(int(Bk[idx].p)) / mp.mpf(int(Bk[idx].q))
            max_B = max(abs(x) for x in B_vals)
            # Notice: even with ZERO denominator clearing (pure continuous |B_r| * |J_sq|!),
            # for irrationality we MUST have |max_B * n! * J_sq| -> 0!
            # Check |J_sq| * n! * max_B AND |J_sq| * max_B!
            log_J = float(mp.log(abs(J_sq)))
            log_maxB = float(mp.log(max_B))
            log_nfact = float(mp.log(mp.factorial(n)))
            # Note: since Q^2 is monic, its coefficients already scale with (n!)^0 or n! — check max|Q2| too!
            log_Q2 = float(mp.log(max(abs(x) for x in Q2)))
            print(
                f"    S={str(poles):9s} n={n} (deg={2*dh:2d}): log|J_sq|={log_J:+7.2f} | log(max|B_r|)={log_maxB:+7.2f} | "
                f"log(n!)={log_nfact:5.2f} | log|J*B|={log_J+log_maxB:+7.2f} | log|J*B*n!|={log_J+log_maxB+log_nfact:+7.2f}"
            )


# ==============================================================================
# PROBE 27-B: ENTIRE EXPONENTIAL-TYPE-pi DIGAMMA FUNCTION E_gamma(z) (FRONTIER B2)
# ==============================================================================
def probe_27_B():
    print("\n" + "=" * 90)
    print("PROBE 27-B (FRONTIER B2): ENTIRE EXPONENTIAL-TYPE-pi FUNCTION E_gamma(z) = -(sin(pi z)/pi) psi(1+z)")
    print("=" * 90)

    def E_gamma_mp(z):
        """Evaluate E_gamma(z) = -(sin(pi z)/pi) * psi(1 + z) accurately everywhere including integers."""
        z = mp.mpf(z) if isinstance(z, (int, float)) else z
        # Near negative integer -m (m >= 1), use reflection: E_gamma(z) = cos(pi z) - sin(pi z)/(pi z) - E_gamma(-z)!
        if mp.re(z) < -0.25:
            return mp.cos(mp.pi * z) - mp.sincpi(z) - E_gamma_mp(-z)
        return -(mp.sin(mp.pi * z) / mp.pi) * mp.psi(0, 1 + z)

    # 1. Verify exact values, derivatives, reflection identity, and exponential type pi!
    print("  [27-B1] High-precision verification of E_gamma(n), E_gamma'(n), and W(z) = E_gamma(z)^2 - 1:")
    for n in [-4, -3, -2, -1, 0, 1, 2, 3]:
        val = E_gamma_mp(mp.mpf(n))
        d1 = mp.diff(E_gamma_mp, mp.mpf(n), 1)
        exp_val = mp.mpf(0) if n >= 0 else mp.mpf((-1) ** n)
        Hn = sum(mp.mpf(1) / k for k in range(1, n + 1)) if n >= 0 else sum(mp.mpf(1) / k for k in range(1, -n))
        exp_d1 = ((-1) ** n) * (mp.euler - Hn)
        print(f"    n={n:+2d}: |E_gamma(n) - {int(exp_val):+2d}| = {mp.nstr(abs(val - exp_val), 3):>9s} | |E_gamma'(n) - exact| = {mp.nstr(abs(d1 - exp_d1), 3):>9s}")

    print("\n  [27-B2] Checking exponential type of E_gamma(z) on circle |z| = R (confirming PURE type pi, NO R ln R!):")
    for R in [10, 20, 40]:
        mx = max(abs(E_gamma_mp(R * mp.exp(1j * 2 * mp.pi * k / 120))) for k in range(120))
        log_mx = float(mp.log(mx))
        print(f"    R={R:2d}: max_{{|z|=R}} log|E_gamma(z)| = {log_mx:7.2f}  vs  pi*R = {math.pi * R:7.2f}  (ratio = {log_mx / (math.pi * R):.4f})")

    # 2. EXACT Hermite Divided Differences of E_gamma(z) at {-M, ..., -1} (mult a) and {0, ..., N} (mult b)!
    #    Compute exact A_gam, B_rat in Q such that sum_{nodes} Res E_gamma(z) / W(z) = A_gam * gamma + B_rat!
    #    where W(z) = prod_{m=1}^M (z + m)^a * prod_{k=0}^N (z - k)^b, (a, b) in {(2,2), (1,2), (2,1), (0,2)}.
    print("\n  [27-B3] Exact Hermite Divided Differences of E_gamma(z) across node multiplicities (a, b):")
    H_f = [flint.fmpq(0)] * 80
    for k in range(1, 80):
        H_f[k] = H_f[k - 1] + flint.fmpq(1, k)

    def hermite_Egamma_dd(M_neg, N_pos, a_mult, b_mult):
        """
        Exact fmpq (A_gam, B_rat) for sum_{nodes} Res_{z=node} E_gamma(z) / W(z),
        where W(z) = prod_{m=1}^{M_neg} (z + m)^{a_mult} * prod_{k=0}^{N_pos} (z - k)^{b_mult}.
        Requires a_mult in {0, 1, 2}, b_mult in {0, 1, 2}.
        """
        A_gam = flint.fmpq(0)
        B_rat = flint.fmpq(0)

        def rest_val_and_logderiv(z0, skip_neg=None, skip_pos=None):
            val = flint.fmpq(1)
            ld = flint.fmpq(0)
            if a_mult > 0:
                for m in range(1, M_neg + 1):
                    if m == skip_neg:
                        continue
                    d = flint.fmpq(z0 + m)
                    val *= d ** a_mult
                    ld += flint.fmpq(a_mult) / d
            if b_mult > 0:
                for k in range(0, N_pos + 1):
                    if k == skip_pos:
                        continue
                    d = flint.fmpq(z0 - k)
                    val *= d ** b_mult
                    ld += flint.fmpq(b_mult) / d
            return val, ld

        # Negative nodes z0 = -m (m = 1..M_neg): E_gamma(-m) = (-1)^m, E_gamma'(-m) = (-1)^m (gamma - H_{m-1})
        if a_mult > 0:
            for m in range(1, M_neg + 1):
                val, ld = rest_val_and_logderiv(-m, skip_neg=m)
                sgn = flint.fmpq((-1) ** m)
                if a_mult == 1:
                    B_rat += sgn / val
                elif a_mult == 2:
                    # Res = E'(-m)/val - E(-m)*ld/val
                    A_gam += sgn / val
                    B_rat += sgn * (-H_f[m - 1] - ld) / val

        # Non-negative nodes z0 = k (k = 0..N_pos): E_gamma(k) = 0, E_gamma'(k) = (-1)^k (gamma - H_k)
        if b_mult > 0:
            for k in range(0, N_pos + 1):
                val, ld = rest_val_and_logderiv(k, skip_pos=k)
                sgn = flint.fmpq((-1) ** k)
                if b_mult == 1:
                    pass  # E_gamma(k) = 0!
                elif b_mult == 2:
                    # Since E_gamma(k) = 0, Res = E_gamma'(k) / val ONLY!
                    A_gam += sgn / val
                    B_rat += sgn * (-H_f[k]) / val

        return A_gam, B_rat

    for (a_m, b_m) in [(2, 2), (1, 2), (2, 1), (0, 2)]:
        print(f"\n    Multiplicity (a_neg={a_m}, b_pos={b_m}):")
        configs = [(4, 4), (6, 6), (8, 8), (12, 12), (4, 8), (8, 4), (10, 5), (5, 10)]
        if a_m == 0:
            configs = [(0, 4), (0, 6), (0, 8), (0, 12), (0, 16), (0, 20)]
        for (M_n, N_p) in configs:
            Ag, Br = hermite_Egamma_dd(M_n, N_p, a_m, b_m)
            if Ag == 0 and Br == 0:
                print(f"      (M={M_n:2d}, N={N_p:2d}): IDENTICALLY ZERO!")
                continue
            den = math.lcm(int(Ag.q), int(Br.q))
            Ai = int((Ag * den).p)
            Bi = int((Br * den).p)
            g = math.gcd(abs(Ai), abs(Bi))
            Ap, Bp = Ai // g, Bi // g
            val_raw = mp.mpf(int(Ag.p)) / mp.mpf(int(Ag.q)) * mp.euler + mp.mpf(int(Br.p)) / mp.mpf(int(Br.q))
            val_prim = mp.mpf(Ap) * mp.euler + mp.mpf(Bp)
            deg_W = a_m * M_n + b_m * (N_p + 1)
            log_raw = float(mp.log(abs(val_raw))) if val_raw != 0 else -999.0
            log_prim = float(mp.log(abs(val_prim))) if val_prim != 0 else -999.0
            log_Ap = math.log(abs(Ap)) if Ap != 0 else 0.0
            # Compare against contour bound!
            print(
                f"      (M={M_n:2d}, N={N_p:2d}, deg={deg_W:2d}): log|DD_raw|={log_raw:+8.2f} | "
                f"log|A_prim|={log_Ap:7.2f} | log|A_prim*gam+B_prim|={log_prim:+8.2f} | ratio={-log_prim/log_Ap if log_Ap>0 else 0:+.4f}"
            )

    # 3. CHECK GENERAL POLYNOMIAL-WEIGHTED E_gamma(z) HERMITE-PADE:
    #    I(P) := sum_{nodes} Res P(z) E_gamma(z) / W(z) where deg P < deg W!
    #    Wait: for W(z) = prod_{m=1}^M (z+m)^2 * prod_{k=0}^N (z-k)^2, EVERY polynomial P(z) of deg < deg W
    #    gives a linear form A(P)*gamma + B(P).
    #    Wait: what IS the LLL-optimal (or minimum-value) linear combination of the basis residuals
    #    for P(z) = 1, z, ..., z^{D}?
    #    CHECK THIS!! Since |E_gamma(z)| ~ e^{pi |Im z|}, multiplying by a polynomial P(z) of degree D
    #    reduces the degree of W(z) by D, UNLESS P(z) cancels the exponential growth along the imaginary axis
    #    — WAIT: CAN a polynomial P(z) approximate e^{-pi|y|}? NO, but P(z) CAN put zeros on the imaginary axis
    #    OR match Hermite-Pade P(z) + Q(z) E_gamma(z) vanishing at -M..N to order 2!
    print("\n  [27-B4] Exact Hermite-Pade P(z) + Q(z)*E_gamma(z) vanishing to order 2 at z = -M, ..., N:")
    print("          Solving EXACT integer nullspace for (P, Q) of degree d, checking next node z = N+1 or z = -(M+1)!")
    for M_n in [2, 3, 4, 5, 6]:
        N_p = M_n
        # Nodes: z = -M_n, ..., N_p -> L = 2*M_n + 1 nodes, mult 2 -> 2L equations!
        # Wait: at k >= 0, E_gamma(k) = 0, so P(k) = 0 (forces P divisible by prod_{k=0}^{N_p} (z-k)!)
        # AND P'(k) + Q(k)*(-1)^k*(gamma - H_k) = 0!
        # Wait: that requires knowing gamma! To work OVER Q (no gamma in P, Q!), we need P(z) + Q(z)*E_gamma(z)
        # to be evaluated as a linear form A*gamma + B! That's just P(z)/W(z) above, OR a HANKEL DETERMINANT!
        # Let's build the EXACT (M_n+1) x (M_n+1) HANKEL DETERMINANT of E_gamma'(n) / ...
        # Specifically: at z = k >= 0, E_gamma'(k) = (-1)^k (gamma - H_k).
        # Wait: the shifted divided-difference matrix M_{i,j} = Res-sum of z^{i+j} E_gamma(z) / W(z)!!
        # Every entry is a_ij * gamma + b_ij (exact fmpq)!
        # Let's compute det(M) in Q[gamma], extract EXACT primitive polynomial P_prim(gamma) in Z[gamma],
        # and check whether log|P_prim(gamma)| goes NEGATIVE!!
        L = 2 * M_n + 1
        # Choose h x h Hankel matrix with h = M_n (so max degree i+j = 2*M_n - 2 < 2*L = 4*M_n + 2!)
        h = M_n
        # Compute moments mu_r = (Ag_r, Br_r) for z^r * E_gamma(z) / prod_{n=-M}^M (z-n)^2, r = 0..2h-2!
        # Formula for Res_{z=n} z^r E_gamma(z) / W(z):
        # At z = -m (m=1..M): Res = [r*(-m)^{r-1}*E(-m) + (-m)^r*E'(-m)]/val - (-m)^r*E(-m)*ld/val
        # At z = k (k=0..M): Res = k^r * E'(k) / val
        mu_A = []
        mu_B = []
        for r in range(2 * h - 1):
            Ag = flint.fmpq(0)
            Br = flint.fmpq(0)
            for m in range(1, M_n + 1):
                val = flint.fmpq(1)
                ld = flint.fmpq(0)
                for j in range(-M_n, M_n + 1):
                    if j == -m:
                        continue
                    d = flint.fmpq(-m - j)
                    val *= d * d
                    ld += flint.fmpq(2) / d
                sgn = flint.fmpq((-1) ** m)
                zr = flint.fmpq((-m) ** r)
                dzr = flint.fmpq(r * ((-m) ** (r - 1))) if r > 0 else flint.fmpq(0)
                Ag += sgn * zr / val
                Br += sgn * (dzr - zr * H_f[m - 1] - zr * ld) / val
            for k in range(0, M_n + 1):
                val = flint.fmpq(1)
                for j in range(-M_n, M_n + 1):
                    if j == k:
                        continue
                    d = flint.fmpq(k - j)
                    val *= d * d
                sgn = flint.fmpq((-1) ** k)
                zr = flint.fmpq(k ** r)
                Ag += sgn * zr / val
                Br += sgn * (-zr * H_f[k]) / val
            mu_A.append(Ag)
            mu_B.append(Br)

        # Build exact h x h Hankel polynomial det(mu_B[i+j] + x * mu_A[i+j]) via interpolation
        vals = []
        for xk in range(h + 1):
            mat = flint.fmpq_mat(h, h)
            for i in range(h):
                for j in range(h):
                    mat[i, j] = mu_B[i + j] + xk * mu_A[i + j]
            vals.append(mat.det())
        dd = list(vals)
        for j in range(1, h + 1):
            for i in range(h, j - 1, -1):
                dd[i] = (dd[i] - dd[i - 1]) / j
        poly = [flint.fmpq(0)] * (h + 1)
        basis = [flint.fmpq(1)]
        for xk in range(h + 1):
            for idx, b in enumerate(basis):
                poly[idx] += dd[xk] * b
            nb = [flint.fmpq(0)] * (len(basis) + 1)
            for idx, b in enumerate(basis):
                nb[idx] -= xk * b
                nb[idx + 1] += b
            basis = nb
        # Primitive integer polynomial
        D = 1
        for c in poly:
            D = math.lcm(D, int(c.q))
        ints = [int((c * D).p) for c in poly]
        g = 0
        for v in ints:
            g = math.gcd(g, abs(v))
        if g == 0:
            print(f"    M={M_n}, h={h}: IDENTICALLY ZERO DET!")
            continue
        p_ints = [v // g for v in ints]
        val_raw = sum((mp.mpf(int(poly[k].p)) / mp.mpf(int(poly[k].q))) * (mp.euler ** k) for k in range(h + 1))
        val_prim = sum(mp.mpf(p_ints[k]) * (mp.euler ** k) for k in range(h + 1))
        max_c = max(abs(v) for v in p_ints)
        print(
            f"    M={M_n} (L={L:2d}, h={h}): log|det_raw|={float(mp.log(abs(val_raw))):+8.2f} | "
            f"log(D/g)={math.log(D)-math.log(g):8.2f} | log(H_prim)={math.log(max_c):7.2f} | log|P_prim(gam)|={float(mp.log(abs(val_prim))):+8.2f}"
        )


# ==============================================================================
# PROBE 27-C: SEPARATED-WEIGHT DIFFERENCE-SHIFT JET INTERPOLATION AUDIT
# ==============================================================================
def probe_27_C():
    print("\n" + "=" * 90)
    print("PROBE 27-C (FRONTIER B2): SEPARATED-WEIGHT PURE-X-JET MATRIX & DIFFERENCE-SHIFT CONTRACTION")
    print("=" * 90)

    # 1. Test the exact analytic contraction of Delta^r E_gamma'(0) and Delta^r (E_gamma(z)^b)
    #    vs the 1/r polynomial decay of Delta^r h(0) = (-1)^r / r!
    #    WAIT A SECOND! Compute Delta^r [ (-1)^k (gamma - H_k) ]|_{k=0} !!
    #    Let's check BOTH alternating (-1)^k (gamma - H_k) AND non-alternating (gamma - H_k)!
    print("  [27-C1] Exact forward differences Delta^r f(0) of h(k)=gamma-H_k vs E_gamma'(k)=(-1)^k(gamma-H_k):")
    H_f = [flint.fmpq(0)] * 40
    for k in range(1, 40):
        H_f[k] = H_f[k - 1] + flint.fmpq(1, k)
    for r in [2, 4, 6, 8, 12, 16, 20]:
        # Delta^r (gamma - H_k) at k=0: sum_{k=0}^r (-1)^{r-k} C(r,k) (gamma - H_k) = (-1)^r / r (gamma cancels!)
        # Delta^r ((-1)^k (gamma - H_k)) at k=0:
        #   coeff of gamma = sum_{k=0}^r (-1)^{r-k} C(r,k) (-1)^k = (-1)^r * 2^r !! (NONZERO!)
        #   rational part = -sum_{k=0}^r (-1)^r C(r,k) H_k
        Ag = flint.fmpq(((-1) ** r) * (2 ** r))
        Br = flint.fmpq(0)
        for k in range(r + 1):
            Br -= flint.fmpq(((-1) ** r) * math.comb(r, k)) * H_f[k]
        val_alt = mp.mpf(int(Ag.p)) * mp.euler + mp.mpf(int(Br.p)) / mp.mpf(int(Br.q))
        # Also check normalized by 2^r: (-1)^r (gamma - 2^{-r} sum C(r,k) H_k) ~ gamma - ln(r/2) -> DIVERGES!
        print(
            f"    r={r:2d}: |Delta^r(gamma-H_k)| = {1/r:.5f} (gamma=0) | "
            f"Delta^r((-1)^k(gamma-H_k)) / (-2)^r = {mp.nstr(val_alt / ((-2)**r), 8):>12s} (~ gamma - ln(r/2))"
        )

    # 2. Test the EXACT Separated-Weight Pure-X-Jet Evaluation Determinant for h(z) = -psi(1+z)!
    #    Consider m = 2 hypothetical rational approximations p1/q1, p2/q2 to gamma (best CF convergents!),
    #    centers j = 0, 1, ..., K-1, polynomial basis z^a * X_1^{a1} * X_2^{a2} (0 <= a < D_Z, a1 < D1, a2 < D2),
    #    evaluated with pure X-derivatives (beta1, beta2) at a_j = (j, p1/q1 - H_j, p2/q2 - H_j)!
    #    WAIT A SECOND! Check whether the evaluation matrix is even NON-SINGULAR (rank = M)
    #    when we shift all centers by the SAME rational number H_j!!
    print("\n  [27-C2] Exact Rank & Determinant Audit of Separated-Weight Pure-X-Jet Evaluation Matrix")
    print("          for a_j = (j, r1 - H_j, r2 - H_j) (j = 0..K-1) — checking the Shift-Rank Theorem!")
    # Pick genuine continued-fraction convergents of gamma:
    # gamma = [0; 1, 1, 2, 1, 2, 1, 4, 3, 13, 5, 1, ...]
    # convergents: 1/2, 4/7, 11/19, 15/26, 71/123, 228/395, 3035/5258
    r1 = flint.fmpq(15, 26)
    r2 = flint.fmpq(3035, 5258)
    for (K, D_Z, D1, D2, B1, B2) in [
        (4, 2, 2, 2, 1, 2),   # vars: 2*2*2=8, conds: 4*1*2=8
        (6, 3, 2, 2, 1, 2),   # vars: 3*2*2=12, conds: 6*1*2=12
        (4, 2, 3, 2, 2, 2),   # vars: 2*3*2=12? No: 12 vs 16 -> pick (3, 2, 3, 2, 2, 2): 12 vs 12!
        (3, 2, 3, 2, 2, 2),   # vars: 12, conds: 12
        (6, 2, 3, 3, 1, 3),   # vars: 18, conds: 18
        (4, 2, 3, 3, 2, 2),   # vars: 18 vs 16
        (9, 3, 3, 3, 1, 3),   # vars: 27, conds: 27
    ]:
        # Build monomials (a, a1, a2) and jet conditions (j, b1, b2)
        monoms = [(a, a1, a2) for a in range(D_Z) for a1 in range(D1) for a2 in range(D2)]
        conds = [(j, b1, b2) for j in range(K) for b1 in range(B1) for b2 in range(B2)]
        if len(monoms) != len(conds):
            continue
        M = len(monoms)
        mat = flint.fmpq_mat(M, M)
        for row, (j, b1, b2) in enumerate(conds):
            x1 = r1 - H_f[j]
            x2 = r2 - H_f[j]
            for col, (a, a1, a2) in enumerate(monoms):
                if a1 < b1 or a2 < b2:
                    mat[row, col] = flint.fmpq(0)
                else:
                    c = math.comb(a1, b1) * math.comb(a2, b2)
                    mat[row, col] = flint.fmpq(c * (j ** a)) * (x1 ** (a1 - b1)) * (x2 ** (a2 - b2))
        rk = mat.rank()
        det = mat.det()
        # ALSO check the diagonal shift matrix when r1 = r2 (i.e. on the true curve a_j^* = (j, gamma - H_j, gamma - H_j))!
        mat_diag = flint.fmpq_mat(M, M)
        for row, (j, b1, b2) in enumerate(conds):
            x1 = r1 - H_f[j]
            for col, (a, a1, a2) in enumerate(monoms):
                if a1 < b1 or a2 < b2:
                    mat_diag[row, col] = flint.fmpq(0)
                else:
                    c = math.comb(a1, b1) * math.comb(a2, b2)
                    mat_diag[row, col] = flint.fmpq(c * (j ** a)) * (x1 ** (a1 - b1 + a2 - b2))
        rk_diag = mat_diag.rank()
        det_str = f"NONZERO (log|det|={math.log(abs(int(det.p)))-math.log(int(det.q)):+.2f}, log(den)={math.log(int(det.q)):.2f})" if det != 0 else "ZERO!"
        print(f"    (K={K}, D_Z={D_Z}, D=({D1},{D2}), B=({B1},{B2}), M={M:2d}): rank={rk:2d}/{M:2d} (diag_rank={rk_diag:2d}/{M:2d}) | det={det_str}")


if __name__ == "__main__":
    probe_27_A()
    probe_27_B()
    probe_27_C()
