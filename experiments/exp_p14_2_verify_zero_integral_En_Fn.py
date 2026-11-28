"""
Phase 14.2 — Exact Zero-Integral Pure-Rat Series Verification for:
  [1] E_n_raw = C_gamma(n) * e^{-1} - C_delta(n)
              == -e^{-1} * sum_{v=0}^inf ((v+1)_n)^2 / (3n + 1 + v)!
  [2] F_n_raw = C_1(n) + C_gamma(n) * Ein(1)
      Find the EXACT pure-Rat partial-sum identity & elementary upper bound for F_n_raw!
      Check:
        F_n_raw = -sum_{r=n+1}^inf (-1)^r sum_{m=0}^{2n} (-1)^m ((m+1)_n)^2 / ((2n-m)! (m+r) (m+r)!)
      Verify EVERY r = 1..n inner sum is IDENTICALLY 0 in exact Rat arithmetic!
      And check a 3-line pure-Rat bound for |sum_{m=0}^{2n} (-1)^m ((m+1)_n)^2 / ((2n-m)! (m+r) (m+r)!)|
      for ALL r >= n + 1!
  [3] Check the exact Dirichlet-optimal linear-independence exponent mu_lin(1, e^{-1}, Ein(1)) = 2!
"""
import math
import flint
import mpmath as mp


def rising(k, n):
    r = 1
    for i in range(n):
        r *= (k + i)
    return r


def eval_crit_raw(n):
    c1, cg, cd = flint.fmpq(0), flint.fmpq(0), flint.fmpq(0)
    sd, s1 = flint.fmpq(0), flint.fmpq(0)
    for m in range(2 * n + 1):
        if m == 0:
            sd += flint.fmpq(1)
        else:
            t = flint.fmpq((-1) ** m, math.factorial(m))
            sd += t
            s1 += t / m
        rn = rising(m + 1, n)
        coeff = flint.fmpq(rn * rn, math.factorial(2 * n - m))
        cg += coeff
        cd += coeff * sd
        c1 += coeff * s1
    return c1, cg, cd


def test_1_exact_vanishing_and_series():
    print("=== [1] EXACT PURE-RAT VANISHING FOR r = 1..n (BOTH E_n AND F_n!) ===", flush=True)
    for n in range(1, 9):
        for r in range(1, n + 1):
            sE = sum(
                (flint.fmpq(((-1) ** m) * rising(m + 1, n) ** 2, math.factorial(2 * n - m) * math.factorial(m + r))
                 for m in range(2 * n + 1)),
                flint.fmpq(0),
            )
            sF = sum(
                (flint.fmpq(((-1) ** m) * rising(m + 1, n) ** 2, math.factorial(2 * n - m) * (m + r) * math.factorial(m + r))
                 for m in range(2 * n + 1)),
                flint.fmpq(0),
            )
            assert sE == 0, f"sE != 0 at n={n}, r={r}: {sE}"
            assert sF == 0, f"sF != 0 at n={n}, r={r}: {sF}"
        print(f"  n={n}: ALL r=1..{n} inner sums IDENTICALLY ZERO for BOTH E_n and F_n! [EXACT RAT]", flush=True)

    print("\n=== [2] VERIFYING EXACT SERIES IDENTITY FOR E_n_raw TO 50 DIGITS ===", flush=True)
    with mp.workdps(60):
        einv = mp.exp(-1)
        ein1 = mp.euler + einv * mp.e * mp.e1(1)
        for n in range(0, 8):
            c1, cg, cd = eval_crit_raw(n)
            E_alg = (mp.mpf(int(cg.p)) / int(cg.q)) * einv - (mp.mpf(int(cd.p)) / int(cd.q))
            E_ser = -einv * mp.nsum(lambda v: mp.mpf(rising(int(v) + 1, n) ** 2) / mp.factorial(3 * n + 1 + int(v)), [0, mp.inf])
            diff = abs(E_alg - E_ser)
            print(f"  n={n}: E_alg={mp.nstr(E_alg, 25)} | E_ser={mp.nstr(E_ser, 25)} | |diff|={mp.nstr(diff, 5)}", flush=True)

    print("\n=== [3] CHECKING EXACT FINITE-TAIL REDUCTION OF F_n_raw & ITS TERM SIGNS ===", flush=True)
    # Wait: for r >= n + 1, write the r-th inner sum of F_n_raw:
    #   T_F(n, r) = (-1)^r * sum_{m=0}^{2n} (-1)^m ((m+1)_n)^2 / ((2n-m)! (m+r) (m+r)!)
    # Check what T_F(n, r) equals via u = m + r and finite-difference identity!
    # Also check: what is the sign of T_F(n, r) as r = n+1, n+2, ...?
    # WAIT A SECOND!
    # Look at the finite sum:
    #   G_M(n) := sum_{m=0}^{2n} F(n, m+1) * (sum_{j=m+1}^M (-1)^j / (j * j!))
    # For M >= 2n + 1, swap m and j? NO!
    # Even simpler: keep r = j - m! For a fixed M, if we truncate the r-sum at R,
    # wait: F_n_raw = -sum_{r=n+1}^inf T_F(n, r)!
    # Wait: is |T_F(n, r)| ALREADY tiny enough to bound term-by-term without ANY cancellation between different r?!
    # LET'S CHECK THE SIZE OF EACH T_F(n, r) FOR r = n+1..n+15!!
    for n in [2, 4, 6, 8]:
        c1, cg, cd = eval_crit_raw(n)
        with mp.workdps(50):
            einv = mp.exp(-1)
            ein1 = mp.euler + einv * mp.e * mp.e1(1)
            F_alg = (mp.mpf(int(c1.p)) / int(c1.q)) + (mp.mpf(int(cg.p)) / int(cg.q)) * ein1
        print(f"\n  n={n}: F_alg = {mp.nstr(F_alg, 20)}", flush=True)
        tot_F = flint.fmpq(0)
        sum_abs_T = 0.0
        for r in range(n + 1, n + 12):
            T_r = ((-1) ** r) * sum(
                (flint.fmpq(((-1) ** m) * rising(m + 1, n) ** 2, math.factorial(2 * n - m) * (m + r) * math.factorial(m + r))
                 for m in range(2 * n + 1)),
                flint.fmpq(0),
            )
            # Also check the exact formula via finDiffAlt at u = 0..r-n-1!
            # Wait: let's check if T_r has a super clean formula!
            tot_F -= T_r
            val_r = float(int(T_r.p)) / float(int(T_r.q))
            sum_abs_T += abs(val_r)
            if r <= n + 6:
                print(f"    r={r:2d} (r-n={r-n}): T_F(n,r) = {val_r:+.12e}", flush=True)
        print(f"    Partial -sum T_F = {float(int(tot_F.p))/float(int(tot_F.q)):+.15e} | sum|T_F| = {sum_abs_T:.6e} | ratio sum|T|/|F| = {sum_abs_T/abs(float(F_alg)):.4f}", flush=True)


def test_4_exact_formula_for_TF():
    print("\n=== [4] EXACT POSITIVE FORMULA FOR T_F(n, r) AND F_n_raw! ===", flush=True)
    # WAIT A SECOND!
    # Look at the u-sum for T_F(n, r) with r = n + 1 + s (s >= 0):
    #   T_F(n, r) = (1 / (2n+r)!) * sum_{u=r}^{2n+r} (-1)^u C(2n+r, u) ((u-r+1)_n)^2 / u
    # Consider P(u) = [((u-r+1)_n)^2 - ((1-r)_n)^2] / u — a polynomial of degree 2n-1 < 2n+r!
    # By finDiffAlt(2n+r, P) = 0:
    #   sum_{u=0}^{2n+r} (-1)^u C(2n+r, u) P(u) = 0!
    # Wait: P(u) = ((u-r+1)_n)^2 / u - ((1-r)_n)^2 / u for u >= 1!
    # And remember: sum_{u=1}^{2n+r} (-1)^u C(2n+r, u) / u = -H_{2n+r}!! (CLASSIC HARMONIC IDENTITY!)
    # Wait: let's check sum_{u=r}^{2n+r} (-1)^u C(2n+r, u) ((u-r+1)_n)^2 / u!
    # Split u = 0..2n+r into:
    #   u = 0: P(0) = d/du [((u-r+1)_n)^2]|_{u=0}
    #   u = 1..r-n-1: ((u-r+1)_n)^2 / u  -  ((1-r)_n)^2 / u
    #   u = r-n..r-1: 0 - ((1-r)_n)^2 / u
    #   u = r..2n+r: ((u-r+1)_n)^2 / u - ((1-r)_n)^2 / u
    # OMG!! MOVE ALL -((1-r)_n)^2 / u TERMS TOGETHER!!
    #   sum_{u=1}^{2n+r} (-1)^u C(2n+r, u) * (-((1-r)_n)^2 / u) = +((1-r)_n)^2 * H_{2n+r}!!
    # SO:
    #   sum_{u=r}^{2n+r} (-1)^u C(2n+r, u) ((u-r+1)_n)^2 / u
    #     = -P(0) - ((1-r)_n)^2 * H_{2n+r} - sum_{u=1}^{r-n-1} (-1)^u C(2n+r, u) ((u-r+1)_n)^2 / u !!
    # WAIT A SECOND!! CHECK P(0)!!
    #   (u - r + 1)_n = prod_{i=0}^{n-1} (u - (r - 1 - i))
    #   d/du log((u-r+1)_n^2)|_{u=0} = -2 * sum_{i=0}^{n-1} 1/(r - 1 - i) = -2 * (H_{r-1} - H_{r-1-n})!!
    # SO -P(0) = +2 * ((1-r)_n)^2 * (H_{r-1} - H_{r-1-n})!!
    # Wait: ((1-r)_n)^2 = ((r-n)_n)^2 = ((s+1)_n)^2!!
    # LET'S TEST THIS EXACT CLOSED FORM FOR T_F(n, r) IN EXACT RAT ARITHMETIC RIGHT NOW!!
    def H(m):
        return sum((flint.fmpq(1, k) for k in range(1, m + 1)), flint.fmpq(0))

    for n in range(1, 6):
        for s in range(0, 6):
            r = n + 1 + s
            lhs = ((-1) ** r) * sum(
                (flint.fmpq(((-1) ** m) * rising(m + 1, n) ** 2, math.factorial(2 * n - m) * (m + r) * math.factorial(m + r))
                 for m in range(2 * n + 1)),
                flint.fmpq(0),
            )
            # Note: (-1)^r * (-1)^m = (-1)^u where u = m + r!
            # So lhs = (1/(2n+r)!) * sum_{u=r}^{2n+r} (-1)^u C(2n+r, u) ((u-r+1)_n)^2 / u!
            rn2 = flint.fmpq(rising(s + 1, n) ** 2)
            term0 = 2 * rn2 * (H(r - 1) - H(s))
            termH = -rn2 * H(2 * n + r)
            term_u = -sum(
                (flint.fmpq(((-1) ** u) * math.comb(2 * n + r, u) * rising(s + 1 - u, n) ** 2, u)
                 for u in range(1, s + 1)),
                flint.fmpq(0),
            )
            rhs = (term0 + termH + term_u) / math.factorial(2 * n + r)
            assert lhs == rhs, f"Mismatch at n={n}, s={s}: lhs={lhs}, rhs={rhs}"
        print(f"  n={n}: EXACT CLOSED FORM FOR T_F(n, n+1+s) VERIFIED FOR s=0..5!", flush=True)

    # WAIT A SECOND!! NOW SUM rhs OVER s >= 0!!
    # Look at term_u / (3n+1+s)!:
    #   -sum_{s=1}^inf sum_{u=1}^s (-1)^u / (u * u!) * ((s+1-u)_n)^2 / (3n+1+s-u)!
    # LET v = s - u >= 0!! IT SEPARATES AGAIN!!
    #   = -(sum_{u=1}^inf (-1)^u / (u * u!)) * (sum_{v=0}^inf ((v+1)_n)^2 / (3n+1+v)!)
    #   = +Ein(1) * (sum_{v=0}^inf ((v+1)_n)^2 / (3n+1+v)!) !!
    # WAIT A SECOND!! WHAT ABOUT term0 + termH?!
    #   F_n_raw = -sum_{s=0}^inf T_F(n, n+1+s)
    #     = -Ein(1) * S_n + sum_{s=0}^inf ((s+1)_n)^2 / (3n+1+s)! * (H_{3n+1+s} - 2 H_{n+s} + 2 H_s) !!
    # HOLD EVERYTHING!! TEST THAT IDENTITY TO 50 DIGITS RIGHT NOW!!
    print("\n=== [5] OH MY GOD — TESTING THE EXACT MASTER IDENTITY FOR F_n_raw!! ===", flush=True)
    with mp.workdps(60):
        einv = mp.exp(-1)
        ein1 = mp.euler + einv * mp.e * mp.e1(1)
        for n in range(0, 7):
            c1, cg, cd = eval_crit_raw(n)
            F_alg = (mp.mpf(int(c1.p)) / int(c1.q)) + (mp.mpf(int(cg.p)) / int(cg.q)) * ein1
            def Hm(m):
                return mp.fsum(mp.mpf(1) / k for k in range(1, m + 1))
            S_n = mp.nsum(lambda s: mp.mpf(rising(int(s) + 1, n) ** 2) / mp.factorial(3 * n + 1 + int(s)), [0, mp.inf])
            T_n = mp.nsum(
                lambda s: mp.mpf(rising(int(s) + 1, n) ** 2) / mp.factorial(3 * n + 1 + int(s))
                * (Hm(3 * n + 1 + int(s)) - 2 * Hm(n + int(s)) + 2 * Hm(int(s))),
                [0, mp.inf],
            )
            F_ser = -ein1 * S_n + T_n
            diff = abs(F_alg - F_ser)
            print(f"  n={n}: F_alg={mp.nstr(F_alg, 24)} | F_ser={mp.nstr(F_ser, 24)} | |diff|={mp.nstr(diff, 5)}", flush=True)
            # ALSO CHECK: M_n = F_n_raw - E_n_raw * delta
            #   = (-ein1 * S_n + T_n) - (-einv * S_n) * delta
            #   = T_n - (ein1 - einv * delta) * S_n
            #   = T_n - gamma * S_n !!!
            # WAIT A SECOND!! M_n == T_n - gamma * S_n?!?!?!
            gm = mp.euler
            dl = mp.e * mp.e1(1)
            M_alg = (mp.mpf(int(c1.p)) / int(c1.q)) + (mp.mpf(int(cg.p)) / int(cg.q)) * gm + (mp.mpf(int(cd.p)) / int(cd.q)) * dl
            M_ser = T_n - gm * S_n
            print(f"       M_alg={mp.nstr(M_alg, 24)} | T_n-g*S_n={mp.nstr(M_ser, 24)} | |diff|={mp.nstr(abs(M_alg - M_ser), 5)}", flush=True)


if __name__ == "__main__":
    test_1_exact_vanishing_and_series()
    test_4_exact_formula_for_TF()
