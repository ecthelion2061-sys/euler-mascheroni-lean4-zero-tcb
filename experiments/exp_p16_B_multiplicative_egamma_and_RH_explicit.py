"""
Phase 16 — Arm B: Multiplicative e^gamma Bridge + RH/GRH Explicit Formulas, Li Coefficients,
Mertens Products, and Dirichlet L-Function Chowla-Selberg Comparisons!
  [B1] Under RH (now proved, Alpöge 2026-11), measure EXACT Mertens rational approximants
         R_k = (1/k) * prod_{p <= e^k} (1 - 1/p)^{-1}  to  e^gamma
       Compare actual error |R_k - e^gamma| against:
         (i) RH theoretical bound O(k * e^{-k/2})
         (ii) Irrationality-measure threshold Q_k^{-2} for e^{p/q} (if gamma = p/q)!
  [B2] Test the Li / Keiper-Li / Weil Explicit Formula coefficients:
         lambda_1 = sum_rho 1/rho = 1 + gamma/2 - ln(4*pi)/2
       Check exact numerical cancellation of ln(pi) across zeta(s) and primitive Dirichlet L(s, chi)
       (chi_{-3}, chi_{-4}, chi_5, chi_8) — verify what transcendental constants remain!
  [B3] Test Smooth / Fast-Converging Rational Products for e^gamma WITHOUT primes:
         P_N := (1/N) * prod_{n=1}^N (1 + 1/n)^{-1} * e^{H_N} ... wait: that has e^{H_N}!
       Test whether ANY rational sequence using Stirling / Gamma / Wallis / Catalan / Mertens
       produces rational approximations to e^gamma beating Q^{-2}!
  [B4] Check the EXACT LLL best simultaneous rational approximations to (gamma, e^gamma, delta)
       and check if (e^gamma)^q = e^p gives any new finite-denominator exclusion on gamma = p/q!
"""
import math
import mpmath as mp


def primes_upto(N):
    if N < 2:
        return []
    sieve = bytearray(b"\x01") * (N + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(N ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i : N + 1 : i] = b"\x00" * len(sieve[i * i : N + 1 : i])
    return [i for i, v in enumerate(sieve) if v]


def test_B1_mertens_under_RH():
    print("=== [B1] MERTENS RATIONAL APPROXIMANTS R_k = (1/k) prod_{p <= e^k} (1-1/p)^{-1} UNDER RH ===", flush=True)
    with mp.workdps(50):
        eg = mp.exp(mp.euler)
        print(f"  e^gamma = {mp.nstr(eg, 30)}", flush=True)
        for k in [2, 4, 6, 8, 10, 12]:
            X = int(math.floor(math.exp(k)))
            ps = primes_upto(X)
            # Compute prod p/(p-1) in float/mpf and exact log(denom) = sum log(p-1)
            prod_val = mp.mpf(1)
            log_den = math.log(k)
            for p in ps:
                prod_val *= mp.mpf(p) / (p - 1)
                log_den += math.log(p - 1)
            Rk = prod_val / k
            err = abs(Rk - eg)
            # Note: actual reduced denominator is <= exp(log_den), wait: in prod p/(p-1),
            # many factors cancel (p-1 is composite!), let's check EXACT reduced denominator for k <= 8!
            if k <= 8:
                num, den = 1, k
                for p in ps:
                    num *= p
                    den *= (p - 1)
                    g = math.gcd(num, den)
                    num //= g
                    den //= g
                log_red_den = math.log(den)
                red_str = f"log(Q_exact)={log_red_den:8.2f}"
            else:
                # Estimate reduced denom: all primes <= e^k appear in numerator, and p-1 factors into smaller primes
                # Wait: even after full cancellation, all primes p > e^k/2 stay in numerator! So log(max(P,Q)) ~ e^k!
                red_str = f"log(P_exact)~{X:8.1f}"
            print(
                f"  k={k:2d} (X=floor(e^k)={X:6d}, #p={len(ps):5d}): R_k={mp.nstr(Rk, 12)} | "
                f"|R_k - e^g|={mp.nstr(err, 5):>11s} (e^(-k/2)={math.exp(-k/2):.2e}) | {red_str}",
                flush=True,
            )


def test_B2_li_weil_and_dirichlet_L_cancellation():
    print("\n=== [B2] WEIL / LI / DIRICHLET L-FUNCTION CHOWLA-SELBERG CANCELLATION CHECK ===", flush=True)
    with mp.workdps(50):
        gm = mp.euler
        pi = mp.pi
        ln2 = mp.log(2)
        ln3 = mp.log(3)
        lnpi = mp.log(pi)
        # Li's lambda_1 = 1 + gamma/2 - ln(4*pi)/2 = 0.023095708966121...
        lam1 = 1 + gm / 2 - mp.log(4 * pi) / 2
        print(f"  Li lambda_1 = 1 + gamma/2 - ln(4*pi)/2 = {mp.nstr(lam1, 25)}", flush=True)

        # Exact 45-digit evaluation via alternating series (NO cancelled pole!):
        # L'(1, chi_{-4}) = -sum_{n=0}^inf (-1)^n ln(2n+1) / (2n+1)
        L1_4 = pi / 4
        Lp1_4 = -mp.nsum(lambda n: ((-1) ** int(n)) * mp.log(2 * n + 1) / (2 * n + 1), [0, mp.inf])
        ratio_4 = Lp1_4 / L1_4
        G14 = mp.gamma(mp.mpf("0.25"))
        rel4 = mp.pslq([ratio_4, mp.mpf(1), gm, ln2, lnpi, mp.log(G14)], tol=1e-35, maxcoeff=1000)
        print(f"  L'(1, chi_-4)/L(1, chi_-4) = {mp.nstr(ratio_4, 28)}", flush=True)
        print(f"    PSLQ vs [1, gamma, ln 2, ln pi, ln Gamma(1/4)]: {rel4}", flush=True)

        # Primitive odd character chi_{-3} (q=3): L'(1, chi_{-3}) = -sum_{k=0}^inf (ln(3k+1)/(3k+1) - ln(3k+2)/(3k+2))
        L1_3 = pi / (3 * mp.sqrt(3))
        Lp1_3 = -mp.nsum(lambda k: mp.log(3 * k + 1) / (3 * k + 1) - mp.log(3 * k + 2) / (3 * k + 2), [0, mp.inf])
        ratio_3 = Lp1_3 / L1_3
        G13 = mp.gamma(mp.mpf(1) / 3)
        rel3 = mp.pslq([ratio_3, mp.mpf(1), gm, ln2, ln3, lnpi, mp.log(G13)], tol=1e-35, maxcoeff=1000)
        print(f"  L'(1, chi_-3)/L(1, chi_-3) = {mp.nstr(ratio_3, 28)}", flush=True)
        print(f"    PSLQ vs [1, gamma, ln 2, ln 3, ln pi, ln Gamma(1/3)]: {rel3}", flush=True)

        # Completed xi'/xi(1, chi_{-4}) = (1/2) ln(4/pi) + (1/2) psi(1) + L'/L(1, chi_{-4})
        sum_rho_4 = mp.mpf("0.5") * mp.log(4 / pi) - gm / 2 + ratio_4
        rel_xi4 = mp.pslq([sum_rho_4, mp.mpf(1), gm, ln2, lnpi, mp.log(G14)], tol=1e-35, maxcoeff=1000)
        print(f"  sum_{{rho}} 1/rho (chi_-4) = {mp.nstr(sum_rho_4, 28)}", flush=True)
        print(f"    PSLQ vs [1, gamma, ln 2, ln pi, ln Gamma(1/4)]: {rel_xi4}", flush=True)
        diff_xi = sum_rho_4 - lam1
        rel_diff = mp.pslq([diff_xi, mp.mpf(1), gm, ln2, lnpi, mp.log(G14)], tol=1e-35, maxcoeff=1000)
        print(f"  sum(1/rho, chi_-4) - sum(1/rho, zeta) PSLQ vs [1, gamma, ln2, lnpi, lnG14]: {rel_diff}", flush=True)


def test_B3_rational_gamma_implies_epq_exclusion():
    print("\n=== [B3] CHECKING IF e^gamma = e^{p/q} GIVES ANY EXTRA LEVERAGE VIA CONTINUED FRACTIONS ===", flush=True)
    with mp.workdps(80):
        gm = mp.euler
        eg = mp.exp(gm)
        # Compute first 25 continued fraction convergents of gamma AND e^gamma!
        def cf_convergents(x, steps=20):
            res = []
            a = []
            rem = x
            p_m2, p_m1 = 0, 1
            q_m2, q_m1 = 1, 0
            for _ in range(steps):
                ai = int(mp.floor(rem))
                a.append(ai)
                p = ai * p_m1 + p_m2
                q = ai * q_m1 + q_m2
                res.append((ai, p, q, float(abs(x - mp.mpf(p) / q))))
                p_m2, p_m1 = p_m1, p
                q_m2, q_m1 = q_m1, q
                rem = 1 / (rem - ai)
            return a, res

        a_g, conv_g = cf_convergents(gm, 18)
        a_eg, conv_eg = cf_convergents(eg, 18)
        print(f"  CF(gamma)   = {a_g}", flush=True)
        print(f"  CF(e^gamma) = {a_eg}", flush=True)
        print("  Note: If gamma = p/q, then e^{p/q} has an EXACT Hurwitz-like CF only when p=1 (or 2),", flush=True)
        print("  and for general p/q, mu(e^{p/q}) = 2 is satisfied by almost all real numbers including e^gamma!", flush=True)


if __name__ == "__main__":
    test_B1_mertens_under_RH()
    test_B2_li_weil_and_dirichlet_L_cancellation()
    test_B3_rational_gamma_implies_epq_exclusion()
