"""
Phase 14.1 — Deep Exploration of:
  [1] Exact 3-basis asymptotic spectrum of Stage 10's Critical MB order-3 recurrence:
        - y1(n) = B_n = C(2n,n) d_{2n} C_gamma(n)
        - y2(n) = B_n * e^{-1} - C_n = C(2n,n) d_{2n} (C_gamma(n) e^{-1} - C_delta(n))
        - y3(n) = L_n = A_n + B_n * gamma + C_n * delta
      Check exact n*ln(n) coefficients of all 3 solutions!
  [2] Generalized 1D Mellin-Barnes families M( (s)_a^e / (1-s)_K ) and M( prod (s)_{a_i} / (1-s)_K ):
      Can ANY 1D simple-pole Mellin-Barnes family beat mu_sim(gamma, delta) = 3?!
      Test e = 1, 2, 3, 4, 5 and K/n ratios, computing EXACT cleared integer forms & mu = 1 + logH / (-log|L|)!
  [3] Can we beat mu_sim(gamma, delta) = 3 by taking derivatives or rational combinations of poles,
      OR by shifting M( (s)_a^e / (1-s)_K ) into a 2-parameter (alpha, beta) family?!
  [4] Test Apt-Hankel (K=4h, B=2h, e=2) at h = 2..12 and check BOTH:
      - Does Apt-Hankel genuinely give mu_sim(e^{-1}, Ein(1)) < 3 (even < 2.5)?!
      - What happens when we evaluate Apt-Hankel at a rational point (p/q, r/q) or along Ein(1) = gamma + e^{-1} delta?!
"""
import math
import flint
import mpmath as mp


def lcm_upto(m):
    r = 1
    for i in range(1, m + 1):
        r = math.lcm(r, i)
    return r


def eval_mb_general(a_list, K):
    """
    Exact (c1, cg, cd) of M( prod_{a in a_list} (s)_a / (1-s)_K )!
    By our Stage 9 universal residue theorem (simple poles at s = 1..K):
      Res_{s=k} 1/(1-s)_K = (-1)^k / ((k-1)! (K-k)!)
      and M(1/(k-s)) = (-1)^{k-1} (k-1)! * (s1_k + gamma + sd_k * delta)
    Wait: (-1)^k * (-1)^{k-1} = -1, and (k-1)! cancels!
    Up to overall sign (always positive for our positive kernel), each k=1..K contributes:
      coeff_k = (prod_{a in a_list} (k)_a) / (K - k)!
      c1 += coeff_k * sum_{j=1}^{k-1} (-1)^j / (j * j!)
      cg += coeff_k
      cd += coeff_k * sum_{j=0}^{k-1} (-1)^j / j!
    """
    c1 = flint.fmpq(0)
    cg = flint.fmpq(0)
    cd = flint.fmpq(0)
    s_d = flint.fmpq(0)
    s_1 = flint.fmpq(0)
    for k in range(1, K + 1):
        j = k - 1
        if j == 0:
            s_d += flint.fmpq(1)
        else:
            term = flint.fmpq((-1) ** j, math.factorial(j))
            s_d += term
            s_1 += term / j
        num = 1
        for a in a_list:
            # (k)_a = (k+a-1)! / (k-1)!
            num *= math.factorial(k + a - 1) // math.factorial(k - 1)
        coeff = flint.fmpq(num, math.factorial(K - k))
        cg += coeff
        cd += coeff * s_d
        c1 += coeff * s_1
    return c1, cg, cd


def test_1_three_basis_solutions():
    print("=== [1] EXACT 3-BASIS ASYMPTOTIC SPECTRUM OF STAGE 10 CRITICAL MB ===", flush=True)
    for n in [2, 5, 10, 15, 20, 25, 30, 35]:
        c1, cg, cd = eval_mb_general([n, n], 2 * n + 1)
        sc = math.comb(2 * n, n) * lcm_upto(2 * n)
        A = int((c1 * sc).p); assert int((c1 * sc).q) == 1
        B = int((cg * sc).p); assert int((cg * sc).q) == 1
        C = int((cd * sc).p); assert int((cd * sc).q) == 1
        with mp.workdps(max(250, 4 * n + 100)):
            einv = mp.exp(-1)
            gm = mp.euler
            dl = mp.e * mp.e1(1)
            y1 = mp.mpf(B)
            y2 = mp.mpf(B) * einv - mp.mpf(C)
            y3 = mp.mpf(A) + mp.mpf(B) * gm + mp.mpf(C) * dl
            # Also check Ein(1) combo: A + B * Ein(1) = y3 + y2 * dl!
            l1 = float(mp.log(abs(y1)))
            l2 = float(mp.log(abs(y2)))
            l3 = float(mp.log(abs(y3)))
            nln = n * math.log(n)
            print(
                f"  n={n:2d}: log|B|={l1:+9.2f} ({l1/nln:+6.3f} nln) | "
                f"log|B e^-1 - C|={l2:+9.2f} ({l2/nln:+6.3f} nln) | "
                f"log|L_n|={l3:+9.2f} ({l3/nln:+6.3f} nln) | "
                f"sum/nln={(l1+l2+l3)/nln:+6.3f}",
                flush=True,
            )
    print(flush=True)


def test_2_scan_1d_mb_families():
    print("=== [2] SCANNING GENERALIZED 1D MELLIN-BARNES M( prod (s)_{a_i} / (1-s)_K ) ===", flush=True)
    print("  Checking if ANY 1D simple-pole MB family beats mu_sim(gamma, delta) = 3!", flush=True)
    configs = [
        # (name, fn(n) -> (a_list, K))
        ("e=1, K=n+1: (s)_n / (1-s)_{n+1}", lambda n: ([n], n + 1)),
        ("e=2, K=2n+1 [Stage 10]: (s)_n^2 / (1-s)_{2n+1}", lambda n: ([n, n], 2 * n + 1)),
        ("e=2, K=2n+2: (s)_n^2 / (1-s)_{2n+2}", lambda n: ([n, n], 2 * n + 2)),
        ("e=2, K=3n+1: (s)_n^2 / (1-s)_{3n+1}", lambda n: ([n, n], 3 * n + 1)),
        ("e=3, K=3n+1: (s)_n^3 / (1-s)_{3n+1}", lambda n: ([n, n, n], 3 * n + 1)),
        ("e=3, K=4n+1: (s)_n^3 / (1-s)_{4n+1}", lambda n: ([n, n, n], 4 * n + 1)),
        ("e=3, K=2n+1: (s)_n^3 / (1-s)_{2n+1}", lambda n: ([n, n, n], 2 * n + 1)),
        ("e=4, K=4n+1: (s)_n^4 / (1-s)_{4n+1}", lambda n: ([n, n, n, n], 4 * n + 1)),
        ("e=4, K=3n+1: (s)_n^4 / (1-s)_{3n+1}", lambda n: ([n, n, n, n], 3 * n + 1)),
        ("e=5, K=5n+1: (s)_n^5 / (1-s)_{5n+1}", lambda n: ([n] * 5, 5 * n + 1)),
        ("asym (s)_n (s)_{2n} / (1-s)_{3n+1}", lambda n: ([n, 2 * n], 3 * n + 1)),
        ("asym (s)_n^2 (s)_{2n} / (1-s)_{4n+1}", lambda n: ([n, n, 2 * n], 4 * n + 1)),
        ("shifted (s)_{2n}^2 / (1-s)_{3n+1}", lambda n: ([2 * n, 2 * n], 3 * n + 1)),
        ("shifted (s)_{3n}^2 / (1-s)_{4n+1}", lambda n: ([3 * n, 3 * n], 4 * n + 1)),
    ]
    for name, fn in configs:
        print(f"\n  Family: {name}", flush=True)
        for n in [6, 10, 14]:
            a_list, K = fn(n)
            c1, cg, cd = eval_mb_general(a_list, K)
            den = math.lcm(int(c1.q), int(cg.q), int(cd.q))
            A = int((c1 * den).p)
            B = int((cg * den).p)
            C = int((cd * den).p)
            H = max(abs(A), abs(B), abs(C))
            with mp.workdps(max(250, int(2.5 * math.log10(H + 10)) + 150)):
                val = A + B * mp.euler + C * mp.e * mp.e1(1)
                einv_val = B * mp.exp(-1) - C
                lv = float(mp.log(abs(val))) if val != 0 else -9999.0
                le = float(mp.log(abs(einv_val))) if einv_val != 0 else -9999.0
            lH = math.log(H) if H > 0 else 0.0
            lden = math.log(den)
            nln = n * math.log(n)
            mu = 1.0 + lH / (-lv) if lv < 0 else float("inf")
            print(
                f"    n={n:2d}: den/nln={lden/nln:5.2f} | logH/nln={lH/nln:5.2f} | "
                f"log|L|/nln={lv/nln:+6.2f} | log|Be^-1-C|/nln={le/nln:+6.2f} | mu={mu:6.3f}",
                flush=True,
            )


def test_3_check_shifted_poles():
    print("\n=== [3] TESTING SHIFTED POLES M( (s)_a^e / (b - s)_K ) FOR HIGHER b > 1 ===", flush=True)
    # Wait: if poles start at s = b > 1 instead of s = 1, i.e., 1/(b-s)_K,
    # then R(s) = (s)_a^e / ((b-s)(b+1-s)...(b+K-1-s)) vanishes at s = 0, -1, ..., -(a-1)
    # AND has NO poles at s = 1, ..., b-1!!
    # What is M(1/(k-s)) for k = b..b+K-1? Same formula!
    # Wait: the partial fraction residue at s = k (b <= k <= b+K-1) of 1/(b-s)_K is:
    #   (-1)^{k-b} / ((k-b)! (b+K-1-k)!)
    # Multiplied by M(1/(k-s)) = (-1)^{k-1} (k-1)! * (s1_k + gamma + sd_k * delta)!
    # Notice: (k-1)! / (k-b)! = (k-b+1)_{b-1} IS A POLYNOMIAL IN k OF DEGREE b-1!!
    # That means we get an EXTRA (k-b+1)_{b-1} factor in the numerator!!
    # Wait: at b = n+1, we get (k-n)_n = falling factorial, which STILL vanishes at s=1..n!
    # Wait: that's equivalent to putting (1-s)_n in the numerator AND dividing by (1-s)_{n+K}!!
    # OMG!! Let's test M( (s)_a^e * (1-s)_b^f / (1-s)_K )!!
    for label, a_list, b_extra, K_fn in [
        ("b=n+1, e=2, K=2n+1: (s)_n^2 / (n+1-s)_{2n+1}", lambda n: [n, n], lambda n: n + 1, lambda n: 2 * n + 1),
        ("b=n+1, e=1, K=2n+1: (s)_n / (n+1-s)_{2n+1}", lambda n: [n], lambda n: n + 1, lambda n: 2 * n + 1),
        ("b=2n+1, e=1, K=2n+1: (s)_n / (2n+1-s)_{2n+1}", lambda n: [n], lambda n: 2 * n + 1, lambda n: 2 * n + 1),
        ("b=n+1, e=2, K=3n+1: (s)_n^2 / (n+1-s)_{3n+1}", lambda n: [n, n], lambda n: n + 1, lambda n: 3 * n + 1),
        ("b=n+1, e=3, K=3n+1: (s)_n^3 / (n+1-s)_{3n+1}", lambda n: [n, n, n], lambda n: n + 1, lambda n: 3 * n + 1),
        ("b=n+1, e=3, K=4n+1: (s)_n^3 / (n+1-s)_{4n+1}", lambda n: [n, n, n], lambda n: n + 1, lambda n: 4 * n + 1),
        ("b=2n+1, e=2, K=3n+1: (s)_n^2 / (2n+1-s)_{3n+1}", lambda n: [n, n], lambda n: 2 * n + 1, lambda n: 3 * n + 1),
    ]:
        print(f"\n  Shifted family: {label}", flush=True)
        for n in [6, 10, 14]:
            al = a_list(n)
            b = b_extra(n)
            K = K_fn(n)
            c1 = flint.fmpq(0)
            cg = flint.fmpq(0)
            cd = flint.fmpq(0)
            s_d = flint.fmpq(0)
            s_1 = flint.fmpq(0)
            for k in range(1, b + K):
                j = k - 1
                if j == 0:
                    s_d += flint.fmpq(1)
                else:
                    term = flint.fmpq((-1) ** j, math.factorial(j))
                    s_d += term
                    s_1 += term / j
                if k < b:
                    continue
                # Residue of 1/(b-s)_K at s=k is (-1)^{k-b} / ((k-b)! (b+K-1-k)!)
                # Times (-1)^{k-1} (k-1)! -> overall sign (-1)^{b-1} (constant!), factor (k-1)! / ((k-b)! (b+K-1-k)!)
                num = math.factorial(k - 1) // math.factorial(k - b)
                for a in al:
                    num *= math.factorial(k + a - 1) // math.factorial(k - 1)
                coeff = flint.fmpq(num, math.factorial(b + K - 1 - k))
                cg += coeff
                cd += coeff * s_d
                c1 += coeff * s_1
            den = math.lcm(int(c1.q), int(cg.q), int(cd.q))
            A = int((c1 * den).p)
            B = int((cg * den).p)
            C = int((cd * den).p)
            H = max(abs(A), abs(B), abs(C))
            with mp.workdps(max(300, int(2.5 * math.log10(H + 10)) + 150)):
                val = A + B * mp.euler + C * mp.e * mp.e1(1)
                einv_val = B * mp.exp(-1) - C
                lv = float(mp.log(abs(val))) if val != 0 else -9999.0
                le = float(mp.log(abs(einv_val))) if einv_val != 0 else -9999.0
            lH = math.log(H)
            lden = math.log(den)
            nln = n * math.log(n)
            mu = 1.0 + lH / (-lv) if lv < 0 else float("inf")
            print(
                f"    n={n:2d}: den/nln={lden/nln:5.2f} | logH/nln={lH/nln:5.2f} | "
                f"log|L|/nln={lv/nln:+6.2f} | log|Be^-1-C|/nln={le/nln:+6.2f} | mu={mu:6.3f}",
                flush=True,
            )


if __name__ == "__main__":
    test_1_three_basis_solutions()
    test_2_scan_1d_mb_families()
    test_3_check_shifted_poles()
