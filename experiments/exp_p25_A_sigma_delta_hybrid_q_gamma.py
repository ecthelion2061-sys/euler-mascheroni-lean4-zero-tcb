"""
Phase 25 — Probe A (Track I: Hybrid sigma-delta Construction for q-Euler Constant):
  Testing whether asymmetric / Borwein-coupled sigma-delta constructions can overcome
  the c*N^2 Padé height explosion for {1, L(q), ln(1-q)} and prove unconditional
  irrationality of the pure q-Euler constant:
      gamma_q^{pure} = (1 - q) * L(q) + ln(1 - q)  --->  gamma  as q -> 1^-.

  [A1] Exact Borwein (1992) q-Pochhammer Linear Forms for L(1/m):
       B_n(q) = sum_{k=n+1}^inf q^{n*k} * (q^{k-n}; q)_n / (q^k; q)_{n+1}
       Verify exact decomposition B_n(q) = A_n(q) * L(q) + C_n(q), exact reduced denom,
       and track BOTH q = 1/m (m = 2, 3, 5, 10) AND q = 1 - 1/M -> 1^-!
  [A2] Asymmetric Hermite-Pade (deg_A, deg_B, deg_C) for A(q) + B(q)*L(q) + C(q)*ln(1-q) = O(q^{ord})
       Testing whether matching L(q)'s q-scaling (small deg_B) against ln(1-q)'s differential
       scaling (large deg_C) breaks the N^2 height wall!
  [A3] Borwein-Factored Hybrid Denominator:
       Fix B(q) = (q; q)_r (or Borwein's q-Pochhammer factor), solve for A(q), C(q) cancelling
       both L(q) and ln(1-q), and measure exact Nesterenko exponent tau = -log|F| / log(H)!
  [A4] Exact LLL / Minkowski Simultaneous Diophantine Benchmark on (1, L(1/m), ln(1-1/m)):
       Check if there is any hidden linear dependence or near-relation among {1, L(1/m), ln(1-1/m)}
       for m = 2, 3, 5, 10 (50-digit check)!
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


def eval_L_mp(q_mp, terms=5000):
    acc = mp.mpf(0)
    qk = q_mp
    for k in range(1, terms + 1):
        t = qk / (1 - qk)
        acc += t
        if abs(t) < mp.mpf('1e-220'):
            break
        qk *= q_mp
    return acc


def fmpq_nullspace_prim(mat_q):
    m = mat_q.nrows()
    n = mat_q.ncols()
    zmat = flint.fmpz_mat(m, n)
    for i in range(m):
        d = 1
        for j in range(n):
            d = math.lcm(d, int(mat_q[i, j].q))
        for j in range(n):
            zmat[i, j] = int((mat_q[i, j] * d).p)
    basis, nullity = zmat.nullspace()
    vec = [int(basis[j, 0]) for j in range(n)]
    g = 0
    for v in vec:
        g = math.gcd(g, abs(v))
    return [v // g for v in vec], nullity


def eval_poly_q(poly_int, qn, qd):
    q = flint.fmpq(qn, qd)
    acc = flint.fmpq(0)
    for c in reversed(poly_int):
        acc = acc * q + c
    return acc


def section_A1_borwein_exact():
    print("=========================================================================", flush=True)
    print("[A1] EXACT BORWEIN (1992) q-POCHHAMMER LINEAR FORMS FOR L(q) = sum q^k/(1-q^k)", flush=True)
    print("=========================================================================", flush=True)

    # Recall Borwein (1992) exact sum (with alpha = 1..n, or standard symmetric):
    #   I_n(q) = sum_{k=1}^inf q^{n*k} * prod_{r=1}^n (1 - q^{k-r}) / prod_{j=0}^n (1 - q^{k+j})
    # Note: for k = 1..n, numerator vanishes, so sum starts at k = n+1 -> O(q^{n(n+1)})!
    # Partial fraction decomposition in X = q^k:
    #   P(X) / Q(X) where P(X) = X^n * prod_{r=1}^n (1 - q^{-r} X)  [deg 2n]
    #                 and Q(X) = prod_{j=0}^n (1 - q^j X)            [deg n+1]
    # Wait: deg P = 2n >= deg Q = n+1! We can divide P(X) by Q(X) in Q(q)[X] to get
    #   P(X)/Q(X) = poly(X) + sum_{j=0}^n c_j / (1 - q^j X)
    # Wait: poly(X) has X^0, ..., X^{n-1} — NO, X^n divides P(X), wait: for k >= 1,
    # sum_{k=1}^inf X^m = q^m / (1 - q^m) (pure rational!), ONLY X^0 would diverge!
    # Check constant term of P(X)/Q(X): at X = 0, P(0) = 0, so P(X)/Q(X) = X * (P_1(X)/Q(X))!
    # Write X^{n-1} * prod_{r=1}^n (1 - q^{-r} X) / prod_{j=0}^n (1 - q^j X)
    #   = R(X) + sum_{j=0}^n c_j / (1 - q^j X)   [here deg R = n - 2],
    # then multiply back by X:
    #   P(X)/Q(X) = X * R(X) + sum_{j=0}^n c_j * X / (1 - q^j X)!!
    # And for each j = 0..n:
    #   sum_{k=1}^inf q^k / (1 - q^{k+j}) = q^{-j} * (L(q) - sum_{s=1}^j q^s / (1 - q^s))!
    # And c_j = [ X^{n-1} * prod_{r=1}^n (1 - q^{-r} X) / prod_{i!=j} (1 - q^i X) ]_{X = q^{-j}}
    #         = q^{-j(n-1)} * prod_{r=1}^n (1 - q^{-(r+j)}) / prod_{i!=j} (1 - q^{i-j})!
    # Let's compute this EXACTLY at rational q = qn/qd using flint.fmpq and verify against mpmath!

    def borwein_exact_at_q(n, qn, qd):
        q = flint.fmpq(qn, qd)
        # Compute c_j for j = 0..n
        c = []
        for j in range(n + 1):
            X = q ** (-j)
            num = (X ** (n - 1))
            for r in range(1, n + 1):
                num *= (1 - (q ** (-r)) * X)
            den = flint.fmpq(1)
            for i in range(n + 1):
                if i != j:
                    den *= (1 - (q ** i) * X)
            c.append(num / den)
        # Check polynomial part X * R(X) = P(X)/Q(X) - sum c_j X / (1 - q^j X)
        # Expand P(X) = sum_{a=n}^{2n} p_a X^a, Q(X) = sum_{b=0}^{n+1} q_b X^b
        # Even simpler: R(X) has deg n-2, compute its coeffs by matching Taylor expansion of P/Q at X = inf!
        # Actually by polynomial division of P_1(X) = P(X)/X by Q(X) in flint.fmpq_poly!
        # Build P_1(X) = X^{n-1} * prod_{r=1}^n (1 - q^{-r} X)
        P1 = flint.fmpq_poly([flint.fmpq(0)] * (n - 1) + [flint.fmpq(1)])
        for r in range(1, n + 1):
            P1 *= flint.fmpq_poly([flint.fmpq(1), -(q ** (-r))])
        Qpoly = flint.fmpq_poly([flint.fmpq(1)])
        for j in range(n + 1):
            Qpoly *= flint.fmpq_poly([flint.fmpq(1), -(q ** j)])
        Rpoly, _ = divmod(P1, Qpoly)
        # Now sum_{k=1}^inf (X * R(X)) = sum_{m=0}^{deg R} R_m * sum_{k=1}^inf q^{(m+1)k}
        #                              = sum_{m=0}^{deg R} R_m * q^{m+1} / (1 - q^{m+1})
        c_L_coeff = flint.fmpq(0)
        c_rat = flint.fmpq(0)
        for m in range(len(Rpoly)):
            rm = Rpoly[m]
            if rm != 0:
                qm1 = q ** (m + 1)
                c_rat += rm * qm1 / (1 - qm1)
        for j in range(n + 1):
            qj_inv = q ** (-j)
            c_L_coeff += c[j] * qj_inv
            # subtract sum_{s=1}^j q^s / (1 - q^s)
            part = flint.fmpq(0)
            for s in range(1, j + 1):
                qs = q ** s
                part += qs / (1 - qs)
            c_rat -= c[j] * qj_inv * part
        return c_L_coeff, c_rat

    with mp.workdps(220):
        # Verify at q = 1/2, n = 4 against direct series sum!
        q_mp = mp.mpf(1) / 2
        cL, cr = borwein_exact_at_q(4, 1, 2)
        Lq = eval_L_mp(q_mp)
        ex_val = mp.mpf(int(cL.p)) / int(cL.q) * Lq + mp.mpf(int(cr.p)) / int(cr.q)
        num_sum = mp.mpf(0)
        for k in range(5, 250):
            num = q_mp ** (4 * k)
            for r in range(1, 5):
                num *= (1 - q_mp ** (k - r))
            den = mp.mpf(1)
            for j in range(5):
                den *= (1 - q_mp ** (k + j))
            num_sum += num / den
        print(f"  Verify Borwein exact decomposition (n=4, q=1/2): err = {mp.nstr(abs(ex_val - num_sum), 4)}", flush=True)

        for (qn, qd) in [(1, 2), (1, 3), (1, 5), (1, 10), (2, 3), (4, 5)]:
            qv = mp.mpf(qn) / mp.mpf(qd)
            Lq = eval_L_mp(qv, terms=10000)
            print(f"\n  --- Borwein B_n(q) at q = {qn}/{qd} ---", flush=True)
            for n in [2, 4, 6, 8, 10, 12]:
                cL, cr = borwein_exact_at_q(n, qn, qd)
                # Rational approximation to L(q) is -cr / cL!
                if cL == 0:
                    print(f"    n={n:2d}: cL == 0!", flush=True)
                    continue
                approx = -cr / cL
                p_red = int(approx.p)
                q_red = int(approx.q)
                err = abs(mp.mpf(p_red) / mp.mpf(q_red) - Lq)
                log_Q = math.log(q_red)
                log_err = float(mp.log(err))
                mu = -log_err / log_Q
                print(
                    f"    n={n:2d}: log(Q_red)={log_Q:8.2f} ({log_Q/(n*n):.3f} n^2) | "
                    f"log|err|={log_err:+9.2f} ({log_err/(n*n):+.3f} n^2) | mu={mu:.4f}",
                    flush=True,
                )


def section_A2_asymmetric_hermite_pade():
    print("\n=========================================================================", flush=True)
    print("[A2] ASYMMETRIC TYPE I HERMITE-PADE A(q) + B(q)*L(q) + C(q)*ln(1-q) = O(q^ord)", flush=True)
    print("     Testing deg_B != deg_C to match sigma (q-diff) vs delta (diff) scaling!", flush=True)
    print("=========================================================================", flush=True)

    MAX_D = 80
    c_L = [flint.fmpq(0)] + [flint.fmpq(divisor_count(n)) for n in range(1, MAX_D + 1)]
    c_ln = [flint.fmpq(0)] + [flint.fmpq(-1, n) for n in range(1, MAX_D + 1)]

    # Test asymmetric triples (degA, degB, degC) with degA = max(degB, degC)
    # Unknowns: (degB + 1) + (degC + 1) = degB + degC + 2
    # Equations: [q^k](B*L + C*ln) = 0 for k = degA + 1 .. degA + degB + degC + 1  (degB + degC + 1 eqs)
    # Total vanishing order: ord = degA + degB + degC + 2!
    configs = [
        # (degB, degC) -> degA = max(degB, degC)
        (2, 6), (2, 10), (2, 14), (2, 18), (2, 22),
        (3, 9), (3, 15), (3, 21),
        (4, 12), (4, 16), (4, 20),
        (10, 2), (14, 2), (18, 2),
        (12, 4), (16, 4),
    ]
    with mp.workdps(250):
        Lq_10 = eval_L_mp(mp.mpf(1) / 10)
        ln_10 = mp.log(mp.mpf(9) / 10)
        Lq_1e3 = eval_L_mp(mp.mpf(1) / 1000)
        ln_1e3 = mp.log(mp.mpf(999) / 1000)
        Lq_1e6 = eval_L_mp(mp.mpf(1) / 1000000)
        ln_1e6 = mp.log(mp.mpf(999999) / 1000000)

        for (dB, dC) in configs:
            dA = max(dB, dC)
            n_eq = dB + dC + 1
            n_unk = dB + dC + 2
            ord_van = dA + dB + dC + 2
            mat = flint.fmpq_mat(n_eq, n_unk)
            for idx in range(n_eq):
                k = dA + 1 + idx
                for j in range(dB + 1):
                    mat[idx, j] = c_L[k - j]
                for j in range(dC + 1):
                    mat[idx, dB + 1 + j] = c_ln[k - j]
            vec, nullity = fmpq_nullspace_prim(mat)
            B_int = vec[:dB + 1]
            C_int = vec[dB + 1:]
            A_rat = []
            for k in range(dA + 1):
                acc = flint.fmpq(0)
                for j in range(min(k, dB) + 1):
                    acc += B_int[j] * c_L[k - j]
                for j in range(min(k, dC) + 1):
                    acc += C_int[j] * c_ln[k - j]
                A_rat.append(-acc)
            Dp = 1
            for x in A_rat:
                Dp = math.lcm(Dp, int(x.q))
            A_i = [int((x * Dp).p) for x in A_rat]
            B_i = [v * Dp for v in B_int]
            C_i = [v * Dp for v in C_int]
            g = 0
            for v in A_i + B_i + C_i:
                g = math.gcd(g, abs(v))
            A_i = [v // g for v in A_i]
            B_i = [v // g for v in B_i]
            C_i = [v // g for v in C_i]
            max_c = max(abs(v) for v in A_i + B_i + C_i)
            out = []
            for (m, Lqv, lnv) in [(10, Lq_10, ln_10), (1000, Lq_1e3, ln_1e3), (1000000, Lq_1e6, ln_1e6)]:
                Av = eval_poly_q(A_i, 1, m)
                Bv = eval_poly_q(B_i, 1, m)
                Cv = eval_poly_q(C_i, 1, m)
                Dc = math.lcm(int(Av.q), int(Bv.q), int(Cv.q))
                Ai, Bi, Ci = int((Av * Dc).p), int((Bv * Dc).p), int((Cv * Dc).p)
                g3 = math.gcd(abs(Ai), math.gcd(abs(Bi), abs(Ci)))
                Ai //= g3; Bi //= g3; Ci //= g3
                val = abs(mp.mpf(Ai) + mp.mpf(Bi) * Lqv + mp.mpf(Ci) * lnv)
                H = max(abs(Ai), abs(Bi), abs(Ci))
                tau = float(-mp.log(val) / mp.log(H))
                out.append(f"m={m:<7d}:logH={float(mp.log(H)):5.1f},tau={tau:+.3f}")
            print(f"  (dB={dB:2d},dC={dC:2d},ord={ord_van:2d},lgMaxC={math.log(max_c):5.1f}): " + " | ".join(out), flush=True)


def section_A3_borwein_factored_hybrid():
    print("\n=========================================================================", flush=True)
    print("[A3] BORWEIN-FACTORED HYBRID: B(q) = (q; q)_r * B_0(q) + C(q)*ln(1-q) + A(q)", flush=True)
    print("     (Checking if pre-multiplying L(q) by (q; q)_r kills q-pole height explosion!)", flush=True)
    print("=========================================================================", flush=True)

    MAX_D = 80
    c_L = [flint.fmpq(0)] + [flint.fmpq(divisor_count(n)) for n in range(1, MAX_D + 1)]
    c_ln = [flint.fmpq(0)] + [flint.fmpq(-1, n) for n in range(1, MAX_D + 1)]

    # Build power series of (q; q)_r * L(q) = prod_{j=1}^r (1 - q^j) * L(q)
    # Wait: (q; q)_r has degree r(r+1)/2!
    # Look at what (q; q)_r * L(q) is: it clears the first r poles of L(q),
    #   (q; q)_r * sum_{k=1}^inf q^k/(1-q^k) = poly + (q; q)_r * sum_{k=r+1}^inf q^k/(1-q^k)!
    # Wait: for r = 1..5, compute Type I Hermite-Pade of {1, (q;q)_r * L(q), ln(1-q)}!
    with mp.workdps(250):
        Lq_1000 = eval_L_mp(mp.mpf(1) / 1000)
        ln_1000 = mp.log(mp.mpf(999) / 1000)
        for r in [1, 2, 3, 4]:
            # Compute poly P_r(q) = prod_{j=1}^r (1 - q^j)
            Pr = [1]
            for j in range(1, r + 1):
                nxt = [0] * (len(Pr) + j)
                for idx, v in enumerate(Pr):
                    nxt[idx] += v
                    nxt[idx + j] -= v
                Pr = nxt
            deg_Pr = len(Pr) - 1
            # Multiply Pr(q) * L(q)
            c_PrL = []
            for k in range(MAX_D + 1):
                acc = flint.fmpq(0)
                for j in range(min(k, deg_Pr) + 1):
                    acc += Pr[j] * c_L[k - j]
                c_PrL.append(acc)
            # Run Type I Hermite-Pade: A(q) + B0(q) * (Pr(q) L(q)) + C(q) * ln(1-q) = O(q^{3N+2})
            # with deg B0 = N, deg C = N, deg A = N + deg_Pr
            print(f"  --- Pre-factor (q; q)_{r} (deg={deg_Pr}) ---", flush=True)
            for N in [3, 5, 7, 9]:
                dA = N + deg_Pr
                n_eq = 2 * N + 1
                n_unk = 2 * N + 2
                mat = flint.fmpq_mat(n_eq, n_unk)
                for idx in range(n_eq):
                    k = dA + 1 + idx
                    for j in range(N + 1):
                        mat[idx, j] = c_PrL[k - j]
                        mat[idx, N + 1 + j] = c_ln[k - j]
                vec, _ = fmpq_nullspace_prim(mat)
                B0_i = vec[:N + 1]
                C_i = vec[N + 1:]
                A_rat = []
                for k in range(dA + 1):
                    acc = flint.fmpq(0)
                    for j in range(min(k, N) + 1):
                        acc += B0_i[j] * c_PrL[k - j] + C_i[j] * c_ln[k - j]
                    A_rat.append(-acc)
                Dp = 1
                for x in A_rat:
                    Dp = math.lcm(Dp, int(x.q))
                A_i = [int((x * Dp).p) for x in A_rat]
                B0_i = [v * Dp for v in B0_i]
                C_i = [v * Dp for v in C_i]
                # Full B(q) = B0(q) * Pr(q)
                B_i = [0] * (len(B0_i) + deg_Pr)
                for i1, v1 in enumerate(B0_i):
                    for i2, v2 in enumerate(Pr):
                        B_i[i1 + i2] += v1 * v2
                g = 0
                for v in A_i + B_i + C_i:
                    g = math.gcd(g, abs(v))
                A_i = [v // g for v in A_i]; B_i = [v // g for v in B_i]; C_i = [v // g for v in C_i]
                Av = eval_poly_q(A_i, 1, 1000)
                Bv = eval_poly_q(B_i, 1, 1000)
                Cv = eval_poly_q(C_i, 1, 1000)
                Dc = math.lcm(int(Av.q), int(Bv.q), int(Cv.q))
                Ai, Bi, Ci = int((Av * Dc).p), int((Bv * Dc).p), int((Cv * Dc).p)
                g3 = math.gcd(abs(Ai), math.gcd(abs(Bi), abs(Ci)))
                Ai //= g3; Bi //= g3; Ci //= g3
                val = abs(mp.mpf(Ai) + mp.mpf(Bi) * Lq_1000 + mp.mpf(Ci) * ln_1000)
                H = max(abs(Ai), abs(Bi), abs(Ci))
                tau = float(-mp.log(val) / mp.log(H))
                print(
                    f"    N={N:2d}: log_max_coeff={math.log(max(abs(v) for v in A_i+B_i+C_i)):6.2f} | "
                    f"m=1000: logH={float(mp.log(H)):6.1f}, log|F|={float(mp.log(val)):+7.1f}, tau={tau:+.4f}",
                    flush=True,
                )


def section_A4_pslq_check_q_gamma():
    print("\n=========================================================================", flush=True)
    print("[A4] 80-DIGIT PSLQ INDEPENDENCE CHECK ON {1, L(1/m), ln(1-1/m), ln(m)}:", flush=True)
    print("=========================================================================", flush=True)
    with mp.workdps(90):
        for m in [2, 3, 5, 10]:
            qv = mp.mpf(1) / m
            Lq = eval_L_mp(qv, terms=2000)
            ln1 = mp.log(1 - qv)
            lnm = mp.log(m)
            rel = mp.pslq([mp.mpf(1), Lq, ln1, lnm], maxcoeff=10**8, maxsteps=5000)
            print(f"  m={m:2d}: PSLQ(1, L(1/m), ln(1-1/m), ln(m)) [maxcoeff=10^8] = {rel}", flush=True)


if __name__ == "__main__":
    section_A1_borwein_exact()
    section_A2_asymmetric_hermite_pade()
    section_A3_borwein_factored_hybrid()
    section_A4_pslq_check_q_gamma()
