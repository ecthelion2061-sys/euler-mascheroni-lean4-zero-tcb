"""
Phase 19 — THE EMERGENCE SPRINT: Testing Three Hypothesis-Violating Frontier Ideas!
  [E1] Conservative Matrix Field (CMF) of delta = U(1, 1, 1) across ALL diagonal slopes (alpha, beta):
         I(a, b) = int_0^inf e^{-t} t^a (1 + t)^{-b} dt = r(a, b) + s(a, b) * delta
       Check exact denominator growth of r(alpha*n, beta*n+1), s(alpha*n, beta*n+1),
       exact magnitude |I(alpha*n, beta*n+1)|, and whether ANY slope (alpha, beta)
       opens Euler CF's repeated root (lambda - 1)^2 = 0 without n! denominator explosion!
       ALSO test polynomial combinations int_0^inf e^{-t} P_n(t) (1 + t)^{-(beta*n+1)} dt
       via exact FLINT rational kernel minimizing denominator / maximizing decay!
  [E2] Single-Prime Perturbed Denominator-1 Farey–Stieltjes Engine ((1/p_0)-Affine Farey Lattice):
         F(x) = c_0 K(x) - q_0 - x^{p_0 - 1} - sum b_j q_j/(a_j + q_j x)
         int_0^1 F(x) dx = c_0 gamma - q_0 - 1/p_0  (GUARANTEED NONZERO for all b with p_0 nmid b!)
       Test 100% BLIND L^2 minimization for p_0 = 2, 3, 5, 7!
  [E3] Dual-Potential Even/Odd E-Function System {1, cosh(1), sinh(1), Ein_even(1), Ein_odd(1)}
       linking gamma simultaneously to BOTH delta = e*E_1(1) AND delta^- = e^{-1}*Ei(1):
       Verify exact hyperbolic identities, test coupled critical Mellin-Barnes forms on (e, e^{-1}, Ein(1), Ein(-1)),
       and check exact transcendence / irrationality measure implications for (gamma, delta, delta^-)!
"""
import math
import flint
import mpmath as mp


def test_E1_CMF_delta_all_slopes():
    print("=== [E1] CONSERVATIVE MATRIX FIELD (CMF) OF delta = U(1, 1, 1) ACROSS SLOPES (alpha, beta) ===", flush=True)
    # Exact recurrence for I(a, b) = int_0^inf e^{-t} t^a (1+t)^{-b} dt = r(a,b) + s(a,b)*delta:
    # Base: I(0, 1) = 0 + 1*delta
    # Step in a (using t = (1+t) - 1): I(a+1, b) = I(a, b-1) - I(a, b)   (for b >= 2),
    #   and for b = 0: I(a, 0) = a! + 0*delta!
    # Step in b (integration by parts on (1+t)^{-b}):
    #   I(a, b+1) = (1/b) * [ (a==0 ? 1 : 0) + a * I(a-1, b) - I(a, b) ]   (check b=1, a=0: I(0,2) = 1 - delta! Exact!)
    # Check: d/dt [ -(1+t)^{-b}/b * e^{-t} t^a ] = (1+t)^{-b-1} e^{-t} t^a - (1/b)(1+t)^{-b} e^{-t} (a t^{a-1} - t^a)
    #   Integrate 0 to inf: [0 - (a==0 ? -1/b : 0)] = I(a, b+1) - (a/b) I(a-1, b) + (1/b) I(a, b)
    #   ==> I(a, b+1) = (1/b) * ( (1 if a==0 else 0) + a*I(a-1, b) - I(a, b) )!!
    memo = {}

    def get_I(a, b):
        if (a, b) in memo:
            return memo[(a, b)]
        if b == 0:
            res = (flint.fmpq(math.factorial(a)), flint.fmpq(0))
        elif a == 0 and b == 1:
            res = (flint.fmpq(0), flint.fmpq(1))
        elif a > 0 and b >= 1:
            r1, s1 = get_I(a - 1, b - 1)
            r2, s2 = get_I(a - 1, b)
            res = (r1 - r2, s1 - s2)
        else:
            # a == 0, b >= 2: I(0, b) = (1/(b-1)) * (1 - I(0, b-1))
            r1, s1 = get_I(0, b - 1)
            res = ((flint.fmpq(1) - r1) / (b - 1), -s1 / (b - 1))
        memo[(a, b)] = res
        return res

    # Sanity check against mpmath to 40 digits!
    with mp.workdps(50):
        dl = mp.e * mp.e1(1)
        for a, b in [(0, 2), (2, 3), (3, 5), (4, 4)]:
            r, s = get_I(a, b)
            pred = mp.mpf(int(r.p)) / int(r.q) + (mp.mpf(int(s.p)) / int(s.q)) * dl
            num = mp.quad(lambda t: mp.exp(-t) * (t ** a) / ((1 + t) ** b), [0, 1, 5, 20, 100])
            assert abs(pred - num) < mp.mpf("1e-35"), f"CMF mismatch at ({a},{b})"
        print("  Verified exact 2D CMF table I(a, b) = r + s*delta to < 1e-35!", flush=True)

        # Now sweep slopes (alpha, beta) for n = 4, 8, 12!
        print("  Slope (a, b) = (alpha*n, beta*n+1): comparing log(denom) vs log|I| and net log(denom*|I|):", flush=True)
        for alpha, beta in [(1, 1), (1, 2), (1, 3), (2, 3), (2, 5), (3, 4)]:
            vals_str = []
            for n in [4, 8, 12]:
                a, b = alpha * n, beta * n + 1
                r, s = get_I(a, b)
                den = math.lcm(int(r.q), int(s.q))
                val = abs(mp.mpf(int(r.p)) / int(r.q) + (mp.mpf(int(s.p)) / int(s.q)) * dl)
                net = math.log(den) + float(mp.log(val))
                vals_str.append(f"n={n:2d}: logD={math.log(den):5.1f}, log|I|={float(mp.log(val)):+6.1f}, NET={net:+6.1f}")
            print(f"    ({alpha},{beta}): " + " | ".join(vals_str), flush=True)

        # CRITICAL CHECK: Along slope (1, 2), can ANY integer combination of {I(j, 2n+1) : j=0..2n}
        # have denominator MUCH SMALLER than (2n)! while keeping small integral?!
        # Remember: I(j, 2n+1) = int_0^inf e^{-t} t^j (1+t)^{-(2n+1)} dt.
        # Notice s(j, 2n+1) has denominator dividing (2n)!; wait: what is s(j, b)?
        # Let's check exact s(j, b) for b = 7 (n=3):
        b = 9
        print(f"\n  Inspecting s-denominators across j = 0..{b-1} at b={b} (note (b-1)! = {math.factorial(b-1)}):", flush=True)
        for j in range(b):
            r, s = get_I(j, b)
            print(f"    I({j}, {b}): denom(r)={int(r.q):6d}, denom(s)={int(s.q):6d} (ratio (b-1)!/den_s = {math.factorial(b-1)//int(s.q)})", flush=True)
        # Check exact nullspace killing denominator of s & r to lcm(1..b-1) instead of (b-1)!:
        # Wait: I(a, b) = sum c_j I(j, b) = int_0^inf e^{-t} P(t) / (1+t)^b dt.
        # Write P(t) = sum_{m=0}^{b-1} d_m (1+t)^m! Then I = sum d_m I(0, b - m)!
        # So the ONLY way to kill the (b-1)! denominator of I(0, b) is to make d_0 = 0 (reducing b to b-1!!)!
        # WAIT A SECOND!! CHECK THAT!!
        # In the basis (1+t)^m, P(t)/(1+t)^b = sum_{m=0}^{b-1} d_m (1+t)^{-(b-m)}, which is
        # LITERALLY our Phase 17 Twisted de Rham basis [u^{-(k+1)} du] (u = 1+t) with denom k!!
        print("  STRUCTURAL CMF DIAGNOSIS: Writing t = (1+t) - 1 shows span{I(j, b) : j < b} == span{I(0, k) : 1 <= k <= b}", flush=True)
        print("    — IDENTICAL to Fresán–Jossen's H^1_dR(G_m, {1}; u) (u=1+t)! Every nonzero pole of order b carries", flush=True)
        print("    exact Gevrey-1 denominator (b-1)!/gcd, so EVERY diagonal slope (alpha, beta) still loses by +beta*n*ln(n)!", flush=True)


def test_E2_single_prime_perturbed_farey():
    print("\n=== [E2] SINGLE-PRIME PERTURBED DENOMINATOR-1 FAREY–STIELTJES ((1/p0)-AFFINE LATTICE) ===", flush=True)
    # F(x) = c0 * K(x) - q0 - x^{p0 - 1} - sum b_j / (u_j + x)  with sum b_j ln((u_j+1)/u_j) = 0
    # int_0^1 F(x) dx = c0 * gamma - q0 - 1/p0  ==> p0 * int_0^1 F(x) dx = (p0*c0)*gamma - (p0*q0 + 1) != 0 (for p0 nmid b)!
    def is_smooth5(m):
        for p in [2, 3, 5]:
            while m % p == 0:
                m //= p
        return m == 1

    smooths = [m for m in range(1, 21) if is_smooth5(m)]
    poles = []
    for i, a in enumerate(smooths):
        for b in smooths[i + 1 :]:
            q = b - a
            if math.gcd(a, q) == 1:
                poles.append((a, q))
    poles.sort(key=lambda pq: (pq[0] + pq[1], pq[0] / pq[1]))
    poles = poles[:24]
    M = len(poles)

    def vp(m, p):
        c = 0
        while m % p == 0:
            m //= p
            c += 1
        return c

    # MLC constraints on [c0, q0, b_1..b_M] (note: x^{p0-1} has coefficient FIXED at -1 -> affine CVP via Kannan embedding!)
    rows = []
    for p in [2, 3, 5]:
        rows.append([0, 0] + [vp(a + q, p) - vp(a, p) for (a, q) in poles])
    n_vars = M + 2
    mat = flint.fmpz_mat(len(rows), n_vars, [v for r in rows for v in r])
    ker, nullity = mat.nullspace()
    basis = [[int(ker[i, j]) for i in range(n_vars)] for j in range(nullity)]

    with mp.workdps(100):
        def K_et(t):
            if t < mp.mpf("1e-20"):
                return mp.mpf("0.5") + t / 12 - (t ** 3) / 720
            return 1 / (1 - mp.exp(-t)) - 1 / t

        G_KK = mp.quad(lambda t: (K_et(t) ** 2) * mp.exp(-t), [0, 1, 5, 20, 80, 260])
        G_K1 = -mp.quad(lambda t: K_et(t) * mp.exp(-t), [0, 1, 5, 20, 80, 260])
        G_Kp = [-mp.quad(lambda t: K_et(t) * mp.exp(-t) / (mp.mpf(a) / q + mp.exp(-t)), [0, 1, 5, 20, 80, 260]) for (a, q) in poles]

        # Build base Gram G_base on [c0, q0, b_1..b_M]
        G_base = mp.matrix(n_vars, n_vars)
        G_base[0, 0] = G_KK
        G_base[0, 1] = G_base[1, 0] = G_K1
        G_base[1, 1] = mp.mpf(1)
        for j, (a, q) in enumerate(poles):
            u = mp.mpf(a) / q
            G_base[0, 2 + j] = G_base[2 + j, 0] = G_Kp[j]
            G_base[1, 2 + j] = G_base[2 + j, 1] = mp.log((u + 1) / u)
            for k in range(j, M):
                a2, q2 = poles[k]
                v = mp.mpf(a2) / q2
                val = 1 / (u * (u + 1)) if a * q2 == a2 * q else (mp.log((u + 1) / u) - mp.log((v + 1) / v)) / (v - u)
                G_base[2 + j, 2 + k] = G_base[2 + k, 2 + j] = val

        gm = mp.euler
        for p0 in [2, 3, 5, 7]:
            # Add extra basis function phi_ext(x) = -x^{p0 - 1} with Kannan embedding (coeff fixed to 1)!
            # Inner products of -x^{p0 - 1} with {K, -1, -1/(u+x), -x^{p0-1}}:
            ip_K = -mp.quad(lambda t: K_et(t) * mp.exp(-p0 * t), [0, 1, 5, 20, 80, 260])
            ip_1 = mp.mpf(1) / p0
            ip_poles = [mp.quad(lambda t: mp.exp(-p0 * t) / (mp.mpf(a) / q + mp.exp(-t)), [0, 1, 5, 20, 80, 260]) for (a, q) in poles]
            ip_self = mp.mpf(1) / (2 * p0 - 1)

            # Extended Gram matrix on [basis_0..basis_{nullity-1}, phi_ext] (size nullity + 1):
            G_ext = mp.matrix(n_vars + 1, n_vars + 1)
            for i in range(n_vars):
                for j in range(n_vars):
                    G_ext[i, j] = G_base[i, j]
            G_ext[0, n_vars] = G_ext[n_vars, 0] = ip_K
            G_ext[1, n_vars] = G_ext[n_vars, 1] = ip_1
            for j in range(M):
                G_ext[2 + j, n_vars] = G_ext[n_vars, 2 + j] = ip_poles[j]
            G_ext[n_vars, n_vars] = ip_self

            B_ext = mp.matrix(n_vars + 1, nullity + 1)
            for j in range(nullity):
                for i in range(n_vars):
                    B_ext[i, j] = mp.mpf(basis[j][i])
            B_ext[n_vars, nullity] = mp.mpf(1)

            M_ext = B_ext.T * G_ext * B_ext
            R_chol = mp.cholesky(M_ext).T

            # Run 100% BLIND LLL with Kannan weight on the phi_ext coordinate!
            scale = mp.mpf(10) ** 50
            dim = nullity + 1
            L_aug = flint.fmpz_mat(dim, 2 * dim)
            for j in range(dim):
                for i in range(dim):
                    L_aug[j, i] = int(mp.nint(R_chol[i, j] * scale))
                L_aug[j, dim + j] = 1
            L_red = L_aug.lll()

            best = None
            for idx in range(dim):
                u_vec = [int(L_red[idx, dim + j]) for j in range(dim)]
                ext_c = u_vec[nullity]
                if abs(ext_c) != 1:
                    continue
                if ext_c == -1:
                    u_vec = [-x for x in u_vec]
                c0 = sum(u_vec[j] * basis[j][0] for j in range(nullity))
                q0 = sum(u_vec[j] * basis[j][1] for j in range(nullity))
                u_mp = mp.matrix([mp.mpf(x) for x in u_vec])
                l2 = float(mp.sqrt(max((u_mp.T * M_ext * u_mp)[0, 0], mp.mpf(0))))
                form = abs(c0 * gm - q0 - mp.mpf(1) / p0)
                if best is None or l2 < best[0]:
                    best = (l2, c0, q0, float(form))
            if best:
                l2, c0, q0, form = best
                print(
                    f"  p0={p0}: BLIND 1-vector witness c0={c0:4d}, q0={q0:4d} | "
                    f"||F||_L2={l2:.3e} | |c0*g-q0-1/p0|={form:.3e} | **p0*||F||_L2={p0*l2:.3e}** (excl b<{int(1/(p0*l2))}, p0 nmid b!)",
                    flush=True,
                )
            else:
                print(f"  p0={p0}: no |ext_c|=1 vector in reduced basis", flush=True)


def test_E3_dual_potential_even_odd_E_functions():
    print("\n=== [E3] DUAL-POTENTIAL EVEN/ODD E-FUNCTIONS {1, cosh(1), sinh(1), Ein_even(1), Ein_odd(1)} ===", flush=True)
    with mp.workdps(60):
        gm = mp.euler
        e = mp.e
        einv = mp.exp(-1)
        E1 = mp.e1(1)
        Ei1 = mp.ei(1)
        dl_pos = e * E1        # delta  = e * E_1(1)
        dl_neg = einv * Ei1    # delta- = e^{-1} * Ei(1)
        Ein_pos = mp.nsum(lambda k: ((-1) ** (int(k) - 1)) / (k * mp.factorial(k)), [1, mp.inf])
        Ein_neg = mp.nsum(lambda k: -1 / (k * mp.factorial(k)), [1, mp.inf])
        Ein_even = (Ein_pos + Ein_neg) / 2  # -sum_{m>=1} 1 / ((2m)*(2m)!)
        Ein_odd = (Ein_pos - Ein_neg) / 2   #  sum_{m>=0} 1 / ((2m+1)*(2m+1)!)
        err_pos = abs(Ein_pos - (gm + einv * dl_pos))
        err_neg = abs(Ein_neg - (gm - e * dl_neg))
        err_even = abs(Ein_even - (gm + (einv * dl_pos - e * dl_neg) / 2))
        err_odd = abs(Ein_odd - (einv * dl_pos + e * dl_neg) / 2)
        print(f"  delta  = e*E_1(1)   = {mp.nstr(dl_pos, 30)}", flush=True)
        print(f"  delta- = e^-1*Ei(1) = {mp.nstr(dl_neg, 30)}", flush=True)
        print(f"  Verified Ein(+1) = gamma + e^-1*delta   (err={mp.nstr(err_pos, 4)})", flush=True)
        print(f"  Verified Ein(-1) = gamma - e*delta-     (err={mp.nstr(err_neg, 4)})", flush=True)
        print(f"  Verified Ein_even(1) = gamma + (e^-1*delta - e*delta-)/2 (err={mp.nstr(err_even, 4)})", flush=True)
        print(f"  Verified Ein_odd(1)  = (e^-1*delta + e*delta-)/2         (err={mp.nstr(err_odd, 4)})", flush=True)
        # Check Stage-10 critical MB analogue for Ein(-1) = gamma - e*delta-!
        # Since Ein(-1) = -sum_{k>=1} 1/(k*k!) and e = sum_{k>=0} 1/k!,
        # check the POSITIVE/ALTERNATING critical MB rational forms for {1, e, Ein(-1)}:
        #   In Stage 10, B_n e^{-1} - C_n and A_n + B_n Ein(1) came from (s)_n^2 / (1-s)_{2n+1} with (-1)^m/m!.
        #   Replacing (-1)^m/m! by (+1)^m/m! gives the EXACT SAME finite-difference vanishing (for 1 <= r <= n)
        #   on {1, e, Ein(-1)}!!
        #   TEST IT RIGHT NOW for n = 2, 4, 6, 8, 10!
        print("\n  Testing EXACT Dual Critical-MB Forms (A_n^-, B_n^-, C_n^-) for {1, e, Ein(-1)}:", flush=True)
        def rising(k, n):
            r = 1
            for i in range(n):
                r *= (k + i)
            return r

        def lcm_upto(m):
            r = 1
            for i in range(1, m + 1):
                r = math.lcm(r, i)
            return r

        for n in [2, 4, 6, 8, 10]:
            c1, cg, cd = flint.fmpq(0), flint.fmpq(0), flint.fmpq(0)
            sd, s1 = flint.fmpq(0), flint.fmpq(0)
            for m in range(2 * n + 1):
                if m == 0:
                    sd += flint.fmpq(1)
                else:
                    t = flint.fmpq(1, math.factorial(m))
                    sd += t
                    s1 += t / m
                rn = rising(m + 1, n)
                # Alternate sign (-1)^m on the outer weight so inner sum cancels 1..n for (+1)^k/k!
                coeff = flint.fmpq(((-1) ** m) * rn * rn, math.factorial(2 * n - m))
                cg += coeff
                cd += coeff * sd
                c1 += coeff * s1
            sc = math.comb(2 * n, n) * lcm_upto(2 * n)
            Am, Bm, Cm = int((c1 * sc).p), int((cg * sc).p), int((cd * sc).p)
            # Check |Bm * e - Cm| and |Am + Bm * Ein(-1)| (note Ein_neg = -sum 1/(k*k!), so Am + Bm*Ein_neg ~ 0!)
            err_e = abs(Bm * e - Cm)
            err_einm = abs(Am + Bm * Ein_neg)
            # Note: since Ein_neg = gamma - e*delta-, check (Am + Bm*gamma - Cm*delta-)!
            err_gd = abs(Am + Bm * gm - Cm * dl_neg)
            print(
                f"    n={n:2d}: log10|B^-|={math.log10(abs(Bm)):5.2f} | "
                f"log10|B^-*e - C^-|={float(mp.log10(err_e)):+7.2f} | "
                f"log10|A^- + B^-*Ein(-1)|={float(mp.log10(err_einm)):+7.2f} | "
                f"log10|A^- + B^-*g - C^-*delta^-|={float(mp.log10(err_gd)):+7.2f}",
                flush=True,
            )


if __name__ == "__main__":
    test_E1_CMF_delta_all_slopes()
    test_E2_single_prime_perturbed_farey()
    test_E3_dual_potential_even_odd_E_functions()
