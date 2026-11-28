"""
Experiment P2-7: Multiplicative-Hankel Matrices for Euler-Mascheroni gamma!

Brand-new identity discovered in P2-6 analysis:
  Let F(z) = ln(z) - psi(z) = int_0^inf e^{-zt} (1/(1-e^{-t}) - 1/t) dt = 1/(2z) + 1/(12 z^2) - ... > 0.
  Then for ALL integers a, b >= 2:
      M[a, b] = F(a*b) - F(a) - F(b) = H_{a-1} + H_{b-1} - H_{a*b - 1} - gamma.
  Properties:
    1. ZERO ln(p) identically (ln(ab) - ln(a) - ln(b) = 0)!
    2. ZERO zeta(2)!
    3. ZERO n! (only harmonic numbers)!
    4. BREAKS shift-invariance: M(gamma) -> 0 as a,b -> inf, whereas M(t) -> gamma - t != 0!
    5. Exact degree 1 in gamma: det(M(t)) = c_0 + c_1 * t -> DIRECT rational approximation -c_0/c_1 to gamma!

We also test:
  - Variant 1: F(z) = ln(z) - psi(z)            [O(1/z), H_{a-1}+H_{b-1}-H_{ab-1} - gamma]
  - Variant 2: F+(z) = ln(z) - psi(z+1)         [O(1/z), H_a + H_b - H_{ab} - gamma]
  - Variant 3: F~(z) = ln(z) - (psi(z)+psi(z+1))/2  [O(1/z^2)!! EVEN asymptotic series, faster decay!]
  - Variant 4: F_k(z) = ln(z) - psi(z+1/2)?? No, introduces ln 2.
               Wait: F_lin(z) = ln(z) - (psi(z+1) + psi(z-1))/2? Still O(1/z^2).
               Better: F_4(z) = ln(z) - (psi(z) + 4*psi(z+1) + psi(z+2))/6? Check B_2 cancellation!
               Wait: ln(z) - psi(z+1/2) has NO 1/z term, ONLY -1/(24 z^2)!
               AND ln(2z) - 2*ln(z)? Wait: psi(z+1/2) = 2*psi(2z) - psi(z) - 2*ln 2!
               So F_even(z) := ln(z) - (2*psi(2z) - psi(z) - 2*ln 2) = ln(z) - psi(z+1/2) = -1/(24 z^2) + ...!
               CHECK F_even(ab) - F_even(a) - F_even(b)!!
               WAIT A SECOND!! ln 2 DOES NOT CANCEL in F_even(ab) - F_even(a) - F_even(b) because -2*ln 2 appears once vs twice!
               HOWEVER: in F_S(z) := ln(z) - (1/6)*psi(z-1) - (4/6)*psi(z) - ... wait:
               psi(z) = ln(z) - 1/(2z) - 1/(12 z^2) + 1/(120 z^4)
               psi(z+1) = ln(z) + 1/(2z) - 1/(12 z^2) + 1/(120 z^4)
               What linear combo sum w_j psi(z + j) cancels 1/z AND 1/z^2?!
               We can cancel 1/z, 1/z^2, 1/z^3, ... up to ANY order O(1/z^K) using ONLY integer shifts psi(z+j)!!
               Check: (psi(z) + psi(z+1))/2 = ln(z) - 1/(12 z^2) + O(1/z^4) [already O(1/z^2)!]
               Add c*(psi(z+1)-psi(z))? No, that's 1/z.
               Add c*(psi(z+2) - 2*psi(z+1) + psi(z)) = c*(1/(z+1) - 1/z) = -c/(z(z+1)) = -c/z^2 + c/z^3 - ...!
               So F3(z) := ln(z) - (psi(z)+psi(z+1))/2 - (1/12)*(1/(z+1) - 1/z) = ln(z) - (psi(z)+psi(z+1))/2 + 1/(12 z(z+1)) = O(1/z^3)!!
               AND even better: symmetric combo cancelling 1/z, 1/z^2, 1/z^3 -> O(1/z^4)!!
               Let's test F3 (O(1/z^3)) and F4 (O(1/z^4)) too!!
  - Variant 5: Non-contiguous / prime-power / geometric / Chebyshev-like subsets A, B (e.g. A = {2,3,4,...}, A = {2,4,6,...}, A = {2,3,5,7,...}, shifted A = {s..s+N-1})!
  - Variant 6: DIFFERENCED multiplicative matrix (M[a,b] - M[a,b0])? Wait: that kills gamma, UNLESS we keep 1 row/col!
  - Variant 7: HIGHER-DEGREE gamma via F(ab)^2 - ...? No, F(ab)^2 has (ln(ab))^2 which doesn't cancel!
               Wait: WHAT ABOUT (F(ab) - F(a) - F(b)) * something, OR 3D / multi-factor?!
"""
import sys, time, math
sys.stdout.reconfigure(encoding="utf-8")

from fractions import Fraction
from math import gcd, lcm
import mpmath as mp
from flint import fmpq, fmpq_mat

mp.mp.dps = 80
GAMMA = mp.euler


def harmonic_table(nmax):
    H = [Fraction(0)] * (nmax + 1)
    for k in range(1, nmax + 1):
        H[k] = H[k - 1] + Fraction(1, k)
    return H


def test_mult_hankel(name, A_fn, B_fn, rat_F_fn, Ns):
    """
    M[a, b](t) = (rat_F(a*b) - rat_F(a) - rat_F(b)) - t
    where F(z) = ln(z) - psi(z) + rational_correction = ln(z) + rat_F(z) + gamma
    Wait: check sign!
      F(z) = ln(z) - psi(z) = ln(z) - H_{z-1} + gamma  => rat_F(z) = -H_{z-1}
      F(ab) - F(a) - F(b) = (rat_F(ab) - rat_F(a) - rat_F(b)) - gamma!
      So M[a, b](t) = (rat_F(ab) - rat_F(a) - rat_F(b)) - t.
    Because -t * 1*1^T is rank-1, det(M(t)) = c0 + c1 * t!
    Exact eval at t=0 and t=1 gives c0 = det(M(0)), c1 = det(M(1)) - det(M(0))!
    """
    print(f"\n--- {name} ---")
    print("  N |  log|det|   log(1/c)  |  log|P|    log(ht)    delta     |gamma - (-c0/c1)|   t(s)")
    print("-" * 92)
    for N in Ns:
        t0 = time.time()
        A = A_fn(N)
        B = B_fn(N)
        assert len(A) == N and len(B) == N
        M0_rows = []
        M1_rows = []
        for a in A:
            r0 = []
            r1 = []
            ra = rat_F_fn(a)
            for b in B:
                val = rat_F_fn(a * b) - ra - rat_F_fn(b)
                q0 = fmpq(val.numerator, val.denominator)
                r0.append(q0)
                r1.append(q0 - fmpq(1))
            M0_rows.append(r0)
            M1_rows.append(r1)
        d0 = fmpq_mat(M0_rows).det()
        d1 = fmpq_mat(M1_rows).det()
        c0 = Fraction(int(d0.p), int(d0.q))
        c1 = Fraction(int(d1.p), int(d1.q)) - c0
        if c0 == 0 and c1 == 0:
            print(f"{N:3d} | ZERO DETERMINANT")
            continue
        L = lcm(c0.denominator, c1.denominator)
        i0 = int(c0 * L)
        i1 = int(c1 * L)
        g = gcd(abs(i0), abs(i1))
        p0, p1 = i0 // g, i1 // g
        log_invc = math.log(L) - math.log(g)
        val_P = mp.mpf(p0) + mp.mpf(p1) * GAMMA
        abs_P = abs(val_P)
        log_P = float(mp.log(abs_P)) if abs_P > 0 else -1e9
        log_det = log_P - log_invc
        ht = max(abs(p0), abs(p1))
        log_ht = math.log(ht) if ht > 0 else 0.0
        delta = -log_P / log_ht if log_ht > 0 else 0.0
        err_str = f"{float(abs(GAMMA + mp.mpf(p0)/mp.mpf(p1))):.3e}" if p1 != 0 else "N/A"
        dt = time.time() - t0
        print(
            f"{N:3d} | {log_det:+9.3f} {log_invc:+10.3f} | {log_P:+8.3f} {log_ht:+10.3f} {delta:+8.4f}   {err_str:>16s}  {dt:5.2f}"
        )


def main():
    print("=" * 96)
    print("EXPERIMENT P2-7: MULTIPLICATIVE-HANKEL MATRICES M[a,b] = F(ab) - F(a) - F(b) FOR gamma")
    print("=" * 96)

    H = harmonic_table(1000)

    # Verify F_tilde and F4 asymptotics numerically first!
    # F1(z) = ln(z) - psi(z) = 1/(2z) + 1/(12 z^2) - 1/(120 z^4) + ...
    # F2(z) = ln(z) - psi(z+1) = -1/(2z) + 1/(12 z^2) - 1/(120 z^4) + ...
    # F3(z) = ln(z) - (psi(z)+psi(z+1))/2 = 1/(12 z^2) - 1/(120 z^4) + ...  [O(1/z^2)]
    # F4(z) = F3(z) - 1/(12 z^2)?? Wait: can we subtract 1/(12 z^2) directly?!
    #   WAIT A SECOND!! YES!! 1/(12 z^2) IS PURE RATIONAL AND HAS NO ln(z) AND NO gamma!!
    #   HOLD ON!! You can subtract ANY rational function R(z) from F(z)!!
    #   F_K(z) = ln(z) - psi(z) - 1/(2z) - sum_{m=1}^K (-1)^{m-1} ... = O(1/z^{2K+2})!!
    #   Let's check F_B2(z) = ln(z) - psi(z) - 1/(2z) - 1/(12 z^2) = -1/(120 z^4) + O(1/z^6)!!
    #   Check: rat_F(z) = -H_{z-1} - 1/(2z) - 1/(12 z^2)!
    #   And F_B4(z) = ln(z) - psi(z) - 1/(2z) - 1/(12 z^2) + 1/(120 z^4) = O(1/z^6)!!
    z_t = mp.mpf(10)
    f3_v = mp.log(z_t) - (mp.digamma(z_t) + mp.digamma(z_t + 1)) / 2
    f4_v = f3_v - mp.mpf(1) / (12 * z_t**2)
    f6_v = f4_v + mp.mpf(1) / (120 * z_t**4)
    print(f"Asymptotic check at z=10: F3={float(f3_v):.3e} (O(z^-2)), F4={float(f4_v):.3e} (O(z^-4)), F6={float(f6_v):.3e} (O(z^-6))")

    # 1. F1(z) = ln(z) - psi(z) on A=B={2..N+1}
    test_mult_hankel(
        "M1: F1(z) = ln(z) - psi(z) [O(1/z)], A=B={2..N+1}",
        lambda N: list(range(2, N + 2)),
        lambda N: list(range(2, N + 2)),
        lambda n: -H[n - 1],
        [2, 3, 4, 5, 6, 8, 10, 12],
    )

    # 2. F2(z) = ln(z) - psi(z+1) on A=B={2..N+1}
    test_mult_hankel(
        "M2: F2(z) = ln(z) - psi(z+1) [O(1/z)], A=B={2..N+1}",
        lambda N: list(range(2, N + 2)),
        lambda N: list(range(2, N + 2)),
        lambda n: -H[n],
        [2, 3, 4, 5, 6, 8, 10, 12],
    )

    # 3. F3(z) = ln(z) - (psi(z)+psi(z+1))/2 [O(1/z^2)] on A=B={2..N+1}
    test_mult_hankel(
        "M3: F3(z) = ln(z) - psi(z) - 1/(2z) [O(1/z^2)], A=B={2..N+1}",
        lambda N: list(range(2, N + 2)),
        lambda N: list(range(2, N + 2)),
        lambda n: -H[n - 1] - Fraction(1, 2 * n),
        [2, 3, 4, 5, 6, 8, 10, 12],
    )

    # 4. F4(z) = F3(z) - 1/(12 z^2) [O(1/z^4)] on A=B={2..N+1}
    test_mult_hankel(
        "M4: F4(z) = ln(z) - psi(z) - 1/(2z) - 1/(12 z^2) [O(1/z^4)], A=B={2..N+1}",
        lambda N: list(range(2, N + 2)),
        lambda N: list(range(2, N + 2)),
        lambda n: -H[n - 1] - Fraction(1, 2 * n) - Fraction(1, 12 * n * n),
        [2, 3, 4, 5, 6, 8, 10, 12],
    )

    # 5. F6(z) = F4(z) + 1/(120 z^4) [O(1/z^6)] on A=B={2..N+1}
    test_mult_hankel(
        "M5: F6(z) = F4(z) + 1/(120 z^4) [O(1/z^6)], A=B={2..N+1}",
        lambda N: list(range(2, N + 2)),
        lambda N: list(range(2, N + 2)),
        lambda n: -H[n - 1] - Fraction(1, 2 * n) - Fraction(1, 12 * n * n) + Fraction(1, 120 * (n ** 4)),
        [2, 3, 4, 5, 6, 8, 10],
    )

    # 6. Disjoint interleaved A={2,4,...,2N}, B={3,5,...,2N+1} for F1 and F3
    test_mult_hankel(
        "M6: F3(z) [O(1/z^2)], Interleaved A={2,4..2N}, B={3,5..2N+1}",
        lambda N: [2 * i + 2 for i in range(N)],
        lambda N: [2 * i + 3 for i in range(N)],
        lambda n: -H[n - 1] - Fraction(1, 2 * n),
        [2, 3, 4, 5, 6, 8, 10],
    )

    # 7. Shifted A=B={s..s+N-1} with s=N for F3
    test_mult_hankel(
        "M7: F3(z) [O(1/z^2)], Shifted A=B={N+1..2N}",
        lambda N: list(range(N + 1, 2 * N + 1)),
        lambda N: list(range(N + 1, 2 * N + 1)),
        lambda n: -H[n - 1] - Fraction(1, 2 * n),
        [2, 3, 4, 5, 6, 8, 10],
    )

    # 8. Wait: WHAT IF A = {1, 2, ..., N} is replaced by A = {2..N+1} with F(z) = ln(z) - psi(z)
    #    AND we ALSO test the RATIONAL-CORRECTION-FREE F(z) = ln(z) - psi(z+1/2)??
    #    WAIT: earlier I noticed -2*ln 2 doesn't cancel in F(ab)-F(a)-F(b),
    #    SO fix it: F_half(z) = ln(z) - psi(z+1/2) - 2*ln(2)?? Wait: psi(z+1/2) = -gamma - 2*ln 2 + 2*H_{2z} - H_z!
    #    YES!! So psi(z+1/2) + 2*ln 2 = -gamma + 2*H_{2z} - H_z HAS ZERO ln 2!!
    #    Wait: then ln(z) - (psi(z+1/2) + 2*ln 2) = ln(z) - 2*ln 2 - psi(z+1/2) -> -2*ln 2 as z->inf (NOT 0!).
    #    Instead, ln(4z) - (psi(z+1/2) + 2*ln 2) = ln(z) - psi(z+1/2) -> 0!
    #    And ln(4ab) - ln(4a) - ln(4b) = -ln 4 = -2*ln 2 (doesn't cancel!).
    #    OK, what about psi(z+1/2) + psi(z) -> 2*psi(2z) - 2*ln 2? Same!
    #    What about A, B = {2, 3, 4, 6, 8, 9, 12, ...} (3-smooth numbers!)?
    smooth3 = sorted([2**i * 3**j for i in range(6) for j in range(5) if 2 <= 2**i * 3**j <= 30])
    test_mult_hankel(
        f"M8: F3(z) [O(1/z^2)], 3-smooth nodes A=B={smooth3[:8]}...",
        lambda N: smooth3[:N],
        lambda N: smooth3[:N],
        lambda n: -H[n - 1] - Fraction(1, 2 * n),
        [2, 3, 4, 5, 6, 7, 8],
    )


if __name__ == "__main__":
    main()
