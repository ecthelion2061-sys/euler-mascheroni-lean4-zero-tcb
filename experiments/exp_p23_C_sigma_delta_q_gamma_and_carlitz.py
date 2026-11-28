"""
Phase 23 — Probe C:
  [C1] q-Deformed Euler Constant gamma_q^{pure} = (1-q)*L(q) + ln(1-q) = sum_{n>=1} (d(n)-d(n-1)-1/n) q^n
       - Exact limit verification: gamma_q^{pure} -> gamma as q -> 1^-
       - Exact [N/N] diagonal Pade approximants over Q(q) in flint.fmpq for:
           (i)  Erdos-Borwein L(q) = sum q^k / (1-q^k)  [benchmark: Borwein 1991 proves L(1/m) irrational!]
           (ii) gamma_q^{pure} = (1-q)*L(q) + ln(1-q)
           (iii) Pure-rational-series variant gamma_q^{alt} = sum_{k>=1} q^k (1/[k]_q - 1/k) (same as gamma_q^{pure})
                 and second-order corrected gamma_q^{(2)} = (1-q)*L(q) + (1 + (1-q)/2)*ln(1-q)
       - Evaluate at q = 1/m (m = 2, 3, 4, 5, 10) AND q = 1 - 1/M (M = 2, 3, 5, 10):
         measure EXACT reduced denominator Q_N, error |P_N/Q_N - val|, and irrationality exponent
         mu_eff(N) = -log|P_N/Q_N - val| / log(Q_N)  (needs > 1 for irrationality!)
       - Track the EXACT phase transition of mu_eff(q) as q -> 1^-!
       - Also test Borwein's explicit q-linear form (Hankel / q-Pade) for (1, L(q), ln(1-q)) simultaneously!

  [C2] Function-Field F_q[T] Carlitz-Euler Constant & Frobenius-Motive Mechanism:
       - Exact F_q[T] polynomial and F_q((1/T)) Laurent series arithmetic for q = 2, 3
       - Verify Carlitz identity: sum_{deg(a)=d, monic} 1/a = (-1)^d / L_d exactly!
       - Compute gamma_geo = sum_{d>=0} (-1)^d / L_d = log_C(1), e_C(1) = sum 1/D_k,
         and Carlitz-Gompertz delta_C = sum_{k>=0} (-1)^k * D_k / ... (formal)
       - Compute exact continued fraction partial quotients (deg a_i) in F_q[T] of:
           (i)  gamma_geo = log_C(1)
           (ii) e_C(1)
           (iii) gamma_geo / e_C(1)
         and check exact Frobenius-difference relations & Liouville/irrationality exponent in F_q((1/T))!
"""
import math
import flint
import mpmath as mp


def divisor_count(n):
    c = 0
    r = int(math.isqrt(n))
    for d in range(1, r + 1):
        if n % d == 0:
            c += 1 if d * d == n else 2
    return c


def pade_diagonal_exact(coeffs, N):
    """
    Compute exact [N/N] Pade approximant P(q)/Q(q) of f(q) = sum_{n=0}^{2N} coeffs[n] q^n
    over Q using flint.fmpz_mat nullspace!
    Returns (P_coeffs, Q_coeffs) as lists of exact Python ints (primitive).
    """
    # Q(q) = sum_{j=0}^N b_j q^j satisfies sum_{j=0}^N b_j c_{k-j} = 0 for k = N+1, ..., 2N
    # (N equations in N+1 unknowns b_0, ..., b_N)
    mat_q = flint.fmpq_mat(N, N + 1)
    for idx, k in enumerate(range(N + 1, 2 * N + 1)):
        for j in range(N + 1):
            mat_q[idx, j] = coeffs[k - j]
    # Clear row denominators to fmpz_mat
    zmat = flint.fmpz_mat(N, N + 1)
    for i in range(N):
        d = 1
        for j in range(N + 1):
            d = math.lcm(d, int(mat_q[i, j].q))
        for j in range(N + 1):
            zmat[i, j] = int((mat_q[i, j] * d).p)
    basis, nullity = zmat.nullspace()
    # Pick last/first nonzero column
    b_int = [int(basis[j, 0]) for j in range(N + 1)]
    # Make primitive
    g = 0
    for v in b_int:
        g = math.gcd(g, abs(v))
    b_int = [v // g for v in b_int]
    # Compute P(q) = (Q(q) * f(q)) mod q^{N+1}
    a_rat = []
    for k in range(N + 1):
        acc = flint.fmpq(0)
        for j in range(k + 1):
            acc += b_int[j] * coeffs[k - j]
        a_rat.append(acc)
    # Clear denominator of P(q) and scale Q(q) by same lcm so both P, Q in Z[q]
    D = 1
    for x in a_rat:
        D = math.lcm(D, int(x.q))
    P_int = [int((x * D).p) for x in a_rat]
    Q_int = [v * D for v in b_int]
    g2 = 0
    for v in P_int + Q_int:
        g2 = math.gcd(g2, abs(v))
    P_int = [v // g2 for v in P_int]
    Q_int = [v // g2 for v in Q_int]
    return P_int, Q_int


def eval_poly_q_exact(poly_int, q_num, q_den):
    """Evaluate sum c_k (q_num/q_den)^k as exact flint.fmpq."""
    q = flint.fmpq(q_num, q_den)
    acc = flint.fmpq(0)
    for c in reversed(poly_int):
        acc = acc * q + c
    return acc


def eval_L_mp(q_mp, terms=2000):
    acc = mp.mpf(0)
    qk = q_mp
    for k in range(1, terms + 1):
        term = qk / (1 - qk)
        acc += term
        if abs(term) < mp.mpf('1e-180'):
            break
        qk *= q_mp
    return acc


def section_C1_q_euler_transition():
    print("=========================================================================", flush=True)
    print("[C1] q-DEFORMED EULER CONSTANT gamma_q^{pure} & PHASE TRANSITION AS q -> 1^-", flush=True)
    print("=========================================================================", flush=True)

    with mp.workdps(180):
        gm = mp.euler
        print("  Verifying convergence gamma_q^{pure} = (1-q)L(q) + ln(1-q) -> gamma:", flush=True)
        for q_num, q_den in [(1, 2), (2, 3), (4, 5), (9, 10), (99, 100), (999, 1000)]:
            qv = mp.mpf(q_num) / mp.mpf(q_den)
            Lq = eval_L_mp(qv, terms=20000)
            gq = (1 - qv) * Lq + mp.log(1 - qv)
            print(f"    q={q_num:3d}/{q_den:<4d}: gamma_q={mp.nstr(gq, 18)} | gamma_q - gamma = {mp.nstr(gq - gm, 6)}", flush=True)

    # Precompute power series coefficients up to degree 2*N_MAX
    N_MAX = 22
    c_L = [flint.fmpq(0)] + [flint.fmpq(divisor_count(n)) for n in range(1, 2 * N_MAX + 1)]
    c_g = [flint.fmpq(0)]
    for n in range(1, 2 * N_MAX + 1):
        dn = divisor_count(n)
        dn1 = divisor_count(n - 1) if n > 1 else 0
        c_g.append(flint.fmpq(dn - dn1) - flint.fmpq(1, n))

    # Also test exact q-harmonic without (1-q) factor? No, gamma_q^{pure} = (1-q)L(q) + ln(1-q).
    # What about the Borwein-type series without ln(1-q) vs WITH ln(1-q)?
    # Check [N/N] Pade approximants for L(q) and gamma_q^{pure} at q = 1/10, 1/5, 1/3, 1/2, 2/3, 4/5!
    print("\n  [C1.1] Exact [N/N] Diagonal Pade Irrationality Exponent mu_eff = -log|P/Q - val| / log(Q):", flush=True)
    print("         (Need mu_eff > 1 strictly for irrationality! Benchmark: Borwein 1991 on L(1/m))", flush=True)

    with mp.workdps(220):
        for name, coeffs, is_L in [("L(q) [Borwein benchmark]", c_L, True), ("gamma_q^{pure} = (1-q)L(q)+ln(1-q)", c_g, False)]:
            print(f"\n    === Series: {name} ===", flush=True)
            # Precompute Pade [N/N] for N = 6, 10, 14, 18, 22
            pades = {}
            for N in [6, 10, 14, 18, 22]:
                pades[N] = pade_diagonal_exact(coeffs, N)
            for (qn, qd) in [(1, 10), (1, 5), (1, 3), (1, 2), (2, 3), (4, 5)]:
                qv = mp.mpf(qn) / mp.mpf(qd)
                Lq = eval_L_mp(qv, terms=5000)
                target = Lq if is_L else ((1 - qv) * Lq + mp.log(1 - qv))
                row_str = f"    q={qn}/{qd}: "
                for N in [6, 10, 14, 18, 22]:
                    P_int, Q_int = pades[N]
                    Pv = eval_poly_q_exact(P_int, qn, qd)
                    Qv = eval_poly_q_exact(Q_int, qn, qd)
                    r = Pv / Qv
                    p_red = int(r.p)
                    q_red = int(r.q)
                    err = abs(mp.mpf(p_red) / mp.mpf(q_red) - target)
                    if err == 0 or q_red <= 1:
                        mu = 0.0
                    else:
                        mu = float(-mp.log(err) / mp.log(q_red))
                    row_str += f"N={N:2d}:mu={mu:.3f} (lgQ={math.log(q_red):5.1f}) | "
                print(row_str, flush=True)

    # [C1.2] WAIT A SECOND! Look at WHY L(1/m) is proved irrational by Borwein (1991, 1992):
    # Borwein did NOT use [N/N] Pade of sum d(n) q^n directly!
    # Borwein used the EXPLICIT q-Pochhammer linear form:
    #   I_n(q) = sum_{k=1}^inf c_{n,k}(q) / (1 - q^k)  with (q; q)_n denominator cancellation!!
    # Let's test Borwein's EXPLICIT q-Pochhammer functional on L(q) vs gamma_q^{pure}!!
    # Recall Borwein (1992, Proc. Camb. Phil. Soc. 111, "On the irrationality of sum q^n/(1-q^n)"):
    #   sum_{k=1}^inf q^{m k} / ((1 - q^k) (1 - q^{k+1}) ... (1 - q^{k+n}))  -> telescopes into L(q) + Q(q)!
    # Wait: if we multiply by (1-q) and add ln(1-q), does ln(1-q) have ANY q-Pochhammer cancellation?
    # Let's check exact [N/N] Pade of ln(1-q) alone AND simultaneous Hermite-Pade of (1, L(q), ln(1-q)) at q=1/10!
    print("\n  [C1.2] Testing if gamma_q^{pure} at q = 1/m (m=2,3,5,10,100) EVER crosses mu > 1 via [N/N] Pade:", flush=True)
    with mp.workdps(220):
        P22, Q22 = pade_diagonal_exact(c_g, 22)
        PL22, QL22 = pade_diagonal_exact(c_L, 22)
        for m in [2, 3, 5, 10, 50, 100, 1000]:
            qv = mp.mpf(1) / mp.mpf(m)
            Lq = eval_L_mp(qv, terms=1000)
            target_g = (1 - qv) * Lq + mp.log(1 - qv)
            r_g = eval_poly_q_exact(P22, 1, m) / eval_poly_q_exact(Q22, 1, m)
            r_L = eval_poly_q_exact(PL22, 1, m) / eval_poly_q_exact(QL22, 1, m)
            err_g = abs(mp.mpf(int(r_g.p)) / mp.mpf(int(r_g.q)) - target_g)
            err_L = abs(mp.mpf(int(r_L.p)) / mp.mpf(int(r_L.q)) - Lq)
            mu_g = float(-mp.log(err_g) / mp.log(int(r_g.q)))
            mu_L = float(-mp.log(err_L) / mp.log(int(r_L.q)))
            print(
                f"    q=1/{m:<4d}: [22/22] L(q): mu={mu_L:.4f} (logQ={math.log(int(r_L.q)):6.1f}, log|err|={float(mp.log(err_L)):+7.1f}) | "
                f"gamma_q: mu={mu_g:.4f} (logQ={math.log(int(r_g.q)):6.1f}, log|err|={float(mp.log(err_g)):+7.1f})",
                flush=True,
            )


def section_C2_carlitz_euler_function_field():
    print("\n=========================================================================", flush=True)
    print("[C2] FUNCTION-FIELD F_q[T] CARLITZ-EULER CONSTANT & FROBENIUS MECHANISM", flush=True)
    print("=========================================================================", flush=True)

    # Exact polynomial arithmetic over F_p[T] (p = 2, 3) represented as tuple/list of ints mod p (low-to-high)
    def poly_trim(a, p):
        a = [x % p for x in a]
        while a and a[-1] == 0:
            a.pop()
        return a

    def poly_add(a, b, p):
        n = max(len(a), len(b))
        res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
        return poly_trim(res, p)

    def poly_sub(a, b, p):
        n = max(len(a), len(b))
        res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
        return poly_trim(res, p)

    def poly_mul(a, b, p):
        if not a or not b:
            return []
        res = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    res[i + j] = (res[i + j] + x * y) % p
        return poly_trim(res, p)

    def poly_divmod(a, b, p):
        a = list(a)
        b = poly_trim(b, p)
        assert b, "div by zero"
        db = len(b) - 1
        inv_lc = pow(b[-1], p - 2, p)
        if len(a) < len(b):
            return [], poly_trim(a, p)
        q = [0] * (len(a) - len(b) + 1)
        for i in range(len(a) - 1, db - 1, -1):
            if i < len(a) and a[i] != 0:
                c = (a[i] * inv_lc) % p
                q[i - db] = c
                for j in range(db + 1):
                    a[i - db + j] = (a[i - db + j] - c * b[j]) % p
        return poly_trim(q, p), poly_trim(a, p)

    def poly_gcd(a, b, p):
        a = poly_trim(a, p)
        b = poly_trim(b, p)
        while b:
            _, r = poly_divmod(a, b, p)
            a, b = b, r
        if a:
            inv_lc = pow(a[-1], p - 2, p)
            a = [(x * inv_lc) % p for x in a]
        return a

    def bracket(i, p):
        # [i] = T^{p^i} - T
        deg = p ** i
        res = [0] * (deg + 1)
        res[deg] = 1
        res[1] = (-1) % p
        return res

    def carlitz_L(d, p):
        # L_d = [d][d-1]...[1], L_0 = 1
        res = [1]
        for i in range(1, d + 1):
            res = poly_mul(res, bracket(i, p), p)
        return res

    def carlitz_D(d, p):
        # D_d = [d] * [d-1]^p * ... * [1]^{p^{d-1}} = prod_{j=0}^{d-1} (T^{p^d} - T^{p^j})
        res = [1]
        for j in range(d):
            deg = p ** d
            term = [0] * (deg + 1)
            term[deg] = 1
            term[p ** j] = (-1) % p
            res = poly_mul(res, term, p)
        return res

    # [C2.1] Verify Carlitz's miraculous identity: sum_{deg(a)=d, monic} 1/a = (-1)^d / L_d!
    for p in [2, 3]:
        print(f"\n  [C2.1] Verifying Carlitz harmonic identity in F_{p}[T]:", flush=True)
        for d in range(0, 4 if p == 2 else 3):
            # Sum 1/a over all p^d monic polynomials of degree d
            num = []
            den = [1]
            # Enumerate all monic polys of degree d
            for mask in range(p ** d):
                coeffs = []
                tmp = mask
                for _ in range(d):
                    coeffs.append(tmp % p)
                    tmp //= p
                coeffs.append(1)  # monic!
                # num/den + 1/coeffs = (num*coeffs + den) / (den*coeffs)
                num = poly_add(poly_mul(num, coeffs, p), den, p)
                den = poly_mul(den, coeffs, p)
                g = poly_gcd(num, den, p)
                num, _ = poly_divmod(num, g, p)
                den, _ = poly_divmod(den, g, p)
            Ld = carlitz_L(d, p)
            sign_expected = [((-1) ** d) % p]
            # Normalize den to monic
            inv_lc = pow(den[-1], p - 2, p)
            num = [(x * inv_lc) % p for x in num]
            den = [(x * inv_lc) % p for x in den]
            match = (num == sign_expected and den == Ld)
            print(f"    F_{p}[T], d={d}: deg(sum_den)={len(den)-1}, deg(L_d)={len(Ld)-1}, EXACT MATCH (-1)^d/L_d = {match}", flush=True)

    # [C2.2] Compute exact continued fraction of gamma_geo = sum_{d=0}^K (-1)^d / L_d AND e_C(1) = sum_{k=0}^K 1/D_k
    # in F_p(T) (truncated at huge valuation!) and compare irrationality exponent mu_eff = deg(err)/deg(Q)!
    # In F_p((1/T)), the analogue of Liouville's exponent for a_n in F_p[T] is:
    #   |gamma - P_n/Q_n| = q^{-(2 deg Q_n + deg a_{n+1})}!
    # So mu_CF(n) = 2 + deg(a_{n+1}) / deg(Q_n)!!
    for p in [2, 3]:
        print(f"\n  [C2.2] Exact F_{p}[T] Continued Fraction & Irrationality Exponent of gamma_geo = log_C(1) vs e_C(1):", flush=True)
        K_max = 6 if p == 2 else 4
        # Build exact rational truncation of gamma_geo = sum_{d=0}^{K_max} (-1)^d / L_d
        # Notice L_0 | L_1 | ... | L_K! So common denom is literally L_{K_max}!
        L_list = [carlitz_L(d, p) for d in range(K_max + 1)]
        L_top = L_list[-1]
        num_g = []
        for d in range(K_max + 1):
            quot, rem = poly_divmod(L_top, L_list[d], p)
            assert not rem
            if d % 2 == 1 and p > 2:
                quot = [(-x) % p for x in quot]
            num_g = poly_add(num_g, quot, p)
        # Same for e_C(1) = sum_{k=0}^{K_max} 1/D_k (D_0 | D_1 | ... | D_K!)
        D_list = [carlitz_D(k, p) for k in range(K_max + 1)]
        D_top = D_list[-1]
        num_e = []
        for k in range(K_max + 1):
            quot, rem = poly_divmod(D_top, D_list[k], p)
            assert not rem
            num_e = poly_add(num_e, quot, p)

        def cf_degs(num, den, max_steps=12):
            a, b = num, den
            degs = []
            q_degs = []
            Q_prev, Q_cur = [], [1]
            for _ in range(max_steps):
                if not b:
                    break
                q_poly, r_poly = poly_divmod(a, b, p)
                degs.append(len(q_poly) - 1 if q_poly else -1)
                Q_next = poly_add(poly_mul(q_poly, Q_cur, p), Q_prev, p)
                q_degs.append(len(Q_cur) - 1)
                Q_prev, Q_cur = Q_cur, Q_next
                a, b = b, r_poly
            return degs, q_degs

        dg, qg = cf_degs(num_g, L_top, max_steps=10)
        de, qe = cf_degs(num_e, D_top, max_steps=10)
        # Also compute exact mu_eff directly from the partial sums S_K = P_K / L_K!
        # Wait: |gamma_geo - S_K| = |(-1)^{K+1} / L_{K+1}| = q^{-deg(L_{K+1})}, while deg(L_K) = sum_{i=1}^K (p^i)
        # So mu_partial_sum(K) = deg(L_{K+1}) / deg(L_K) -> p!! (> 1 trivially!!)
        print(f"    gamma_geo = log_C(1) [K={K_max}, deg(L_K)={len(L_top)-1}]:", flush=True)
        print(f"      CF partial quotient degrees: {dg[:8]}", flush=True)
        print(f"      Convergent denom degrees   : {qg[:8]}", flush=True)
        for k in range(1, K_max):
            dLk = len(L_list[k]) - 1
            dLk1 = len(L_list[k + 1]) - 1
            print(f"      Partial sum k={k}: deg(L_k)={dLk:3d}, deg(L_{{k+1}})={dLk1:3d} => mu = deg(L_{{k+1}})/deg(L_k) = {dLk1/dLk:.4f} (lim -> p={p}!!)", flush=True)
        print(f"    e_C(1) [K={K_max}, deg(D_K)={len(D_top)-1}]:", flush=True)
        print(f"      CF partial quotient degrees: {de[:8]}", flush=True)
        for k in range(1, K_max):
            dDk = len(D_list[k]) - 1
            dDk1 = len(D_list[k + 1]) - 1
            print(f"      Partial sum k={k}: deg(D_k)={dDk:3d}, deg(D_{{k+1}})={dDk1:3d} => mu = deg(D_{{k+1}})/deg(D_k) = {dDk1/dDk:.4f} (lim -> p={p}!!)", flush=True)


if __name__ == "__main__":
    section_C1_q_euler_transition()
    section_C2_carlitz_euler_function_field()
