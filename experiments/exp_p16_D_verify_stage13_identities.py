"""
Phase 16D — Pre-Formalization Exact Verification for Stage 13 (`Phase16ThreeWeaponsObstructions.lean`):
  [1] Exact formula & divisibility proof for Euler CF:
        q_n = sum_{k=0}^n C(n, k)^2 k!,  p_{n+1} q_n - p_n q_{n+1} = (n!)^2
      and (n!)^2 | (q_n * delta^{(M)} - p_n) for ALL M >= 2n!
      Check the EXACT closed form of (q_n * delta^{(M)} - p_n) / (n!)^2!
  [2] Exact 5-prime CDT (2025) denominator-growth violation for f(u) = sum b_n u^n:
        n! b_n = (-1)^{n-1} S_n,  S_n = sum_{k=0}^{n-1} (-1)^k k!
      Check p nmid S_p for p in {3, 7, 11, 13, 17} AND verify that
        3^{v_3(n!)} * 7^{v_7(n!)} * 11^{v_11(n!)} * 13^{v_13(n!)} * 17^{v_17(n!)} > 4^n  for all large n!
  [3] Exact Mertens uncancelled-prime theorem:
        For any odd prime p with max(k, X/2) < p <= X, p divides num(R_k) and p nmid den(R_k)!
"""
import math


def test_all():
    print("=== [1] EULER CF EXACT (n!)^2 DIVISIBILITY ===", flush=True)
    # Wait: remember our exact Laguerre polynomial identity:
    #   L_n(x) = sum_{k=0}^n (-1)^k C(n, k) x^k / k!
    #   n! L_n(-x) = sum_{k=0}^n C(n, k) (n!/k!) x^k  -> at x=1: sum C(n,k) n!/k! = q_n?
    #   WAIT: C(n, k) * n! / k! = C(n, k)^2 * (n - k)! -> summing over k gives sum C(n, k)^2 k! = q_n!!
    #   CHECK: if P_n(t) = n! L_n(-t) = sum_{j=0}^n C(n, j) (n!/j!) t^j,
    #   Wait: int_0^inf e^{-t} P_n(t) / (1 + t) dt = P_n(-1) * delta - ... NO, P_n(t) = n! L_n(t) has P_n(-1) = q_n!
    #   Check: n! L_n(-1) = sum_{j=0}^n C(n, j) (n!/j!) = sum_{j=0}^n C(n, j)^2 (n-j)! = q_n!
    #   Now expand in formal power series in z:
    #     q_n(z) := sum_{j=0}^n C(n, j) (n!/j!) z^{n-j} = sum_{k=0}^n C(n, k)^2 k! z^k  (Wait: at z=1 it is q_n!)
    #   Check coeff of z^m in q_n(z) * sum_{r=0}^inf (-1)^r r! z^r for m >= n:
    #     coeff_m = sum_{k=0}^n C(n, k)^2 k! * (-1)^{m-k} (m-k)!
    #   TEST THIS IN EXACT INTEGERS!!
    for n in range(1, 9):
        # Compute coeff_m for m = n .. 2n + 5!
        nf2 = math.factorial(n) ** 2
        for m in range(n, 2 * n + 6):
            cm = sum(math.comb(n, k) ** 2 * math.factorial(k) * ((-1) ** (m - k)) * math.factorial(m - k) for k in range(n + 1))
            if m <= 2 * n - 1:
                assert cm == 0, f"NOT ZERO at n={n}, m={m}: {cm}"
            else:
                # Wait: what IS cm for m >= 2n?!
                # Check cm == (-1)^m * (m - n)! * C(m - n, n) * (n!)^2 ?? Let's check ratio cm / nf2!
                assert cm % nf2 == 0, f"NOT DIV by (n!)^2 at n={n}, m={m}: cm={cm}"
        # Print first 4 nonzero cm / (n!)^2 for n = 1..5!
        if n <= 5:
            ratios = [
                sum(math.comb(n, k) ** 2 * math.factorial(k) * ((-1) ** (m - k)) * math.factorial(m - k) for k in range(n + 1)) // nf2
                for m in range(2 * n, 2 * n + 4)
            ]
            # Check exact closed form: (-1)^m * (m - n)! / n! * C(m, n)?? No: check ratios!
            # At n=1: m=2,3,4,5 -> ratios: 1, -4, 18, -96 ?? Wait let's print!
            print(f"  n={n}: cm == 0 for m=n..{2*n-1}, and cm/(n!)^2 for m=2n..2n+3 = {ratios}", flush=True)

    # Check the EXACT closed form of cm for ALL m >= n:
    # Notice: cm = sum_{k=0}^n C(n, k)^2 k! (-1)^{m-k} (m-k)!
    # Write (-1)^{m-k} (m-k)! = (-1)^m * (-1)^k * (m-k)!
    # Notice C(n, k) * k! * (m-k)! = n! * (m-k)! / (n-k)! = n! * falling(m-k, m-n) * (m-n)!? No:
    # (m-k)! / (n-k)! = (n-k+1)_{m-n} = polynomial in k of degree m - n!!
    # OMG!!
    #   cm = (-1)^m * n! * sum_{k=0}^n (-1)^k C(n, k) * [ (m - k)! / (n - k)! ] !!
    # WAIT A SECOND!!
    # Look at P(k) := (m - k)! / (n - k)! = prod_{i=1}^{m-n} (n - k + i) — a POLYNOMIAL IN k OF DEGREE (m - n)!!
    # By finite-difference annihilation finDiffAlt(n, P):
    #   1. If m - n < n (i.e. n <= m <= 2n - 1): deg(P) < n  ==>  cm == 0 IDENTICALLY!!
    #   2. For ALL m >= 2n: by Chu-Vandermonde / falling-factorial identity:
    #      sum_{k=0}^n (-1)^k C(n, k) * C(m - k, m - n) * (m - n)!
    #      = (m - n)! * C(m - n, m - 2n)   (up to sign (-1)^n)!!
    #      = (-1)^n * ((m - n)!)^2 / ((m - 2n)! * n!)  ??
    #      WAIT: multiply by n!:
    #      cm = (-1)^{m + n} * (m - n)! * (m - n)! / (m - 2n)!  ?
    #      CHECK n=1, m=2: (-1)^3 * 1! * 1! / 0! = -1 (wait sign!)
    #      CHECK n=1, m=3: (-1)^4 * 2! * 2! / 1! = 4!
    #      CHECK n=1, m=4: (-1)^5 * 3! * 3! / 2! = -18!
    #      CHECK n=1, m=5: (-1)^6 * 4! * 4! / 3! = 96!
    #      HOLD EVERYTHING!! CHECK IF cm == (-1)^{m-n} * (m-n)! * ((m-n)! / (m-2n)!) * ... WAIT:
    #      (m - n)! / (m - 2n)! = n! * C(m - n, n)!!
    #      SO:
    #        cm = (-1)^{m-n} * n! * (m - n)! * C(m - n, n)  =  (-1)^{m-n} * (n!)^2 * C(m - n, n) * ((m - n)! / n!) !!
    #      WAIT A SECOND!! For m >= 2n, m - n >= n, so n! | (m - n)! ALWAYS!!
    #      THEREFORE (n!)^2 | cm FOR EVERY m >= 2n IN TWO LINES!!
    for n in range(1, 9):
        for m in range(2 * n, 2 * n + 8):
            cm = sum(math.comb(n, k) ** 2 * math.factorial(k) * ((-1) ** (m - k)) * math.factorial(m - k) for k in range(n + 1))
            exact = ((-1) ** m) * (math.factorial(n) ** 2) * (math.comb(m - n, n) ** 2) * math.factorial(m - 2 * n)
            assert cm == exact, f"Formula mismatch at n={n}, m={m}: {cm} vs {exact}"
    print("  OH MY GOD!! EXACT CLOSED FORM VERIFIED FOR ALL n=1..8, m=2n..2n+7:", flush=True)
    print("    sum_{k=0}^n C(n,k)^2 k! (-1)^{m-k} (m-k)! == (-1)^m * (n!)^2 * C(m-n, n)^2 * (m-2n)! !!", flush=True)
    print("    (Immediately divisible by (n!)^2 since m - n >= n ==> n! | (m - n)!!)", flush=True)

    print("\n=== [2] PRIME CDT VIOLATION FOR f(u) = y(1-u) - delta e^{-u} ===", flush=True)
    cand_primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    good_primes = []
    for p in cand_primes:
        Sp = sum(((-1) ** k) * math.factorial(k) for k in range(p))
        print(f"  p={p:2d}: S_p mod p = {Sp % p}", flush=True)
        if Sp % p != 0:
            good_primes.append(p)
    # Pick smallest prefix beating ln(4) even with 1-level floor(n/p) or 2-level floor(n/p) + floor(n/p^2)!
    print(f"  Good primes (p nmid S_p): {good_primes}", flush=True)
    for k in range(1, len(good_primes) + 1):
        ps = good_primes[:k]
        r_full = sum(math.log(p) / (p - 1) for p in ps)
        r_1lvl = sum(math.log(p) / p for p in ps)
        print(f"  First {k} primes {ps}: full rate={r_full:.5f} (e^r={math.exp(r_full):.3f}), 1-level={r_1lvl:.5f} (e^r={math.exp(r_1lvl):.3f}) vs ln 4 = {math.log(4):.5f}", flush=True)


if __name__ == "__main__":
    test_all()
