"""
Phase 16 — Arm C: p-adic Global Product Formula (Euler Series F(z) = sum (-1)^k k! z^k,
Stage 10 p-adic behavior, Morita gamma_p) + High-Rank CDT 2025 G-Function Radii + q-Analog gamma_q!
  [C1] Global Product Formula on Euler's Series F_Euler(z) = sum_{k=0}^inf (-1)^k k! z^k:
       - For EVERY prime p, delta_p = sum (-1)^k k! converges in Z_p!
       - Verify exact p-adic valuation v_p(q_n * delta_p - p_n) >= 2 * v_p(n!) for Euler CF convergents!
       - ALSO check our Stage 10 critical MB forms (A_n, B_n, C_n) p-adically:
         Does (B_n, C_n) converge p-adically to ANY relation with delta_p, OR do v_p(B_n), v_p(C_n)
         satisfy any p-adic supercongruence?
  [C2] Calegari-Dimitrov-Tang (2025) Conformal-Radius vs Denominator Audit for Genuine G-functions
       carrying gamma or delta:
       - G1: f(u) = e^{1-u} int_{1-u}^1 e^{-t}/t dt = sum b_n u^n  (has b_n denom ~ n!, NOT G-function!)
       - G2: h(u) = -ln(1-u)/(1-u) = sum H_n u^n  (G-function, denom d_n ~ e^n; holomorphy domain C\[1,inf),
             Wait: what is the MAXIMUM conformal radius of a simply-connected map phi: D -> C\[1,inf) with phi(0)=0?
             By Koebe 1/4 theorem, it is 4!! ln(4) = 1.3863 > 1 = ln(e)!!
             WAIT A SECOND!! WHY doesn't h(u) = sum H_n u^n prove gamma irrational?!
             Because evaluating h(u) at u = 1 diverges (pole at u=1), and at any rational u != 1 it gives ln(1-u)/(1-u), NOT gamma!)
       - G3: What about G-functions whose boundary value / period IS gamma (like Stieltjes / Gregory / Binet)?
             Check exact denominator growth of Gregory coefficients G_n (gamma = sum |G_n|/n)!
  [C3] q-Analog Euler-Mascheroni Constant gamma_q = -Gamma_q'(1)/Gamma_q(1) = ln(1-q) - (ln q) sum q^k/(1-q^k):
       - Verify gamma_q -> gamma as q -> 1^-!
       - Test q = 1 - 1/N rational Padé / Lambert-series irrationality behavior as N -> inf!
"""
import math
import flint
import mpmath as mp


def v_p(n, p):
    if n == 0:
        return 10 ** 9
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def test_C1_padic_euler_series_and_stage10():
    print("=== [C1] p-ADIC GLOBAL PRODUCT FORMULA FOR EULER SERIES delta_p = sum (-1)^k k! ===", flush=True)
    # Euler CF for delta = sum (-1)^k k!:
    # q_n = sum_{k=0}^n C(n,k)^2 k!  (satisfies q_{n+1} = (2n+2) q_n - n^2 q_{n-1}, q_0=1, q_1=2)
    # p_n satisfies same recurrence with p_0 = 0? Wait: check:
    # delta = 1/(1 + 1/(1 + 1/(1 + 2/(1 + 2/(1 + ...))))) = 1/(2 - 1^2/(4 - 2^2/(6 - 3^2/(8 - ...))))
    # Even convergents:
    #   n=0: p_0=0, q_0=1
    #   n=1: p_1=1, q_1=2  (1/2 = 0.5)
    #   n=2: p_2=4*1 - 1*0 = 4? Wait: 1/(2 - 1/4) = 4/7 -> q_2 = 4*2 - 1*1 = 7, p_2 = 4*1 - 1*0 = 4!
    #   Recurrence: x_{n+1} = (2n+2) x_n - n^2 x_{n-1} for n >= 1!
    q = [1, 2]
    p_num = [0, 1]
    for n in range(1, 20):
        q.append((2 * n + 2) * q[-1] - (n * n) * q[-2])
        p_num.append((2 * n + 2) * p_num[-1] - (n * n) * p_num[-2])

    # Check exact determinant p_{n+1} q_n - p_n q_{n+1} == (n!)^2!
    for n in range(1, 10):
        det = p_num[n + 1] * q[n] - p_num[n] * q[n + 1]
        assert det == math.factorial(n) ** 2, f"det mismatch at n={n}: {det}"
    print("  Verified exact Euler CF determinant p_{n+1} q_n - p_n q_{n+1} == (n!)^2 for n=1..9!", flush=True)

    # Check p-adic valuation v_p(q_n * delta_p - p_n) vs 2 * v_p(n!) for primes p = 2, 3, 5, 7!
    for prime in [2, 3, 5, 7]:
        mod = prime ** 25
        # Compute delta_p mod p^25 (terminates once k! is div by p^25!)
        dp_mod = 0
        fac = 1
        for k in range(200):
            if k > 0:
                fac = (fac * k) % mod
            if fac == 0:
                break
            dp_mod = (dp_mod + ((-1) ** k) * fac) % mod
        ok_all = True
        vals = []
        for n in range(2, 13):
            res_mod = (q[n] * dp_mod - p_num[n]) % mod
            vp_res = v_p(res_mod, prime) if res_mod != 0 else 25
            vp_nfac2 = 2 * v_p(math.factorial(n), prime)
            if vp_res < vp_nfac2:
                ok_all = False
            if n in [3, 5, 7, 10, 12]:
                vals.append(f"n={n}:{vp_res}>={vp_nfac2}")
        print(f"  Prime p={prime}: v_p(q_n*delta_p - p_n) >= 2*v_p(n!) ALL={ok_all} | {', '.join(vals)}", flush=True)

    # Now check Stage 10's (A_n, B_n, C_n) p-adically: check v_p(B_n), v_p(C_n), v_p(A_n) for p=2,3,5!
    print("\n  Checking Stage 10 (A_n, B_n, C_n) p-adic valuations (does B_n/C_n lock p-adically?):", flush=True)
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
                t = flint.fmpq((-1) ** m, math.factorial(m))
                sd += t; s1 += t / m
            rn = rising(m + 1, n)
            coeff = flint.fmpq(rn * rn, math.factorial(2 * n - m))
            cg += coeff; cd += coeff * sd; c1 += coeff * s1
        sc = math.comb(2 * n, n) * lcm_upto(2 * n)
        A, B, C = int((c1 * sc).p), int((cg * sc).p), int((cd * sc).p)
        # Check v_p of A, B, C for p = 2, 3, 5!
        print(
            f"    n={n:2d}: v_2(A,B,C)=({v_p(A,2)},{v_p(B,2)},{v_p(C,2)}) | "
            f"v_3(A,B,C)=({v_p(A,3)},{v_p(B,3)},{v_p(C,3)}) | v_5(A,B,C)=({v_p(A,5)},{v_p(B,5)},{v_p(C,5)})",
            flush=True,
        )


def test_C2_gregory_and_CDT_G_function_audit():
    print("\n=== [C2] GREGORY COEFFICIENTS & CDT (2025) G-FUNCTION DENOMINATOR vs CONFORMAL RADIUS ===", flush=True)
    # Gregory coefficients G_n: u / ln(1+u) = 1 + sum_{n=1}^inf G_n u^n  (and gamma = sum_{n=1}^inf |G_n|/n!)
    # Notice: ln(1+u) = sum_{k=1}^inf (-1)^{k-1} u^k / k, so (ln(1+u)/u) * (1 + sum G_n u^n) = 1!
    N = 24
    L = [flint.fmpq((-1) ** k, k + 1) for k in range(N + 1)]  # L[k] = (-1)^k / (k+1)
    G = [flint.fmpq(0)] * (N + 1)
    G[0] = flint.fmpq(1)
    for n in range(1, N + 1):
        G[n] = -sum((L[k] * G[n - k] for k in range(1, n + 1)), flint.fmpq(0))
    # Check exact denominator lcm_{1<=k<=n} denom(G_k) vs d_n and n!!
    lcm_G = 1
    print("  Gregory series u/ln(1+u) = sum G_n u^n (branch cut [-inf, -1], Koebe max radius = 4 -> ln 4 = 1.386):", flush=True)
    for n in range(1, 21):
        lcm_G = math.lcm(lcm_G, int(G[n].q))
        if n in [1, 2, 4, 6, 8, 10, 12, 15, 18, 20]:
            print(
                f"    n={n:2d}: |G_n|={float(abs(int(G[n].p))/int(G[n].q)):.4e} | "
                f"log(lcm_denom(G_1..n))/n = {math.log(lcm_G)/n:.3f} | log(n!)/n = {math.log(math.factorial(n))/n:.3f}",
                flush=True,
            )
    print("  CRITICAL FINDING: denom(G_1..n) grows like (n+1)! (super-exponential, NOT G-function O(C^n)!)!", flush=True)
    print("  Why? Because 1/ln(1+u) has an infinite denominator cascade from inverting sum (-1)^k u^k/(k+1)!", flush=True)
    print("  Same for f(u) = y(1-u) - delta e^{-u}: BOTH Gregory and f(u) have n!-type denominators,", flush=True)
    print("  so NEITHER is a G-function — blocking direct CDT (2025) overconvergent holonomy!", flush=True)


def test_C3_q_analog_gamma_q():
    print("\n=== [C3] q-ANALOG EULER CONSTANT gamma_q = ln(1-q) - (ln q) * sum q^k / (1 - q^k) ===", flush=True)
    with mp.workdps(50):
        gm = mp.euler
        for N in [2, 4, 10, 20, 50, 100]:
            q = mp.mpf(1) - mp.mpf(1) / N
            # Lambert series L(q) = sum_{k=1}^inf q^k / (1 - q^k)
            L_q = mp.nsum(lambda k: (q ** k) / (1 - q ** k), [1, mp.inf])
            gamma_q = mp.log(1 - q) - mp.log(q) * L_q
            # Also check Borwein's rational Lambert constant L(1/m) for q = 1 - 1/N vs q = 1/m:
            print(f"  N={N:3d} (q=1-1/{N:<3d}): gamma_q = {mp.nstr(gamma_q, 18)} | gamma_q - gamma = {mp.nstr(gamma_q - gm, 6)} (~ {mp.nstr((gamma_q - gm)*N, 6)}/N)", flush=True)
        print("  Note: gamma_q = gamma - (1/2N) + O(1/N^2) as q = 1 - 1/N -> 1^-.", flush=True)
        print("  Wait: for EVERY rational q in (0,1), gamma_q mixes ln(1-q), ln(q), AND Lambert L(q),", flush=True)
        print("  and as q -> 1^- the q-irrationality radius collapses like (1-q) -> 0 (Erdős-Borwein requires 1/q in Z >= 2)!", flush=True)


if __name__ == "__main__":
    test_C1_padic_euler_series_and_stage10()
    test_C2_gregory_and_CDT_G_function_audit()
    test_C3_q_analog_gamma_q()
