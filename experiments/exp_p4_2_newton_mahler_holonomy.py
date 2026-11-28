"""
Experiment P4-2: Tool A Prototype — Newton / Mahler-Basis Conformal Holonomy Bound
and Gregory-Cauchy Conformal Pullback for Pure Euler's Constant gamma (ZERO delta coupling!).

Deep Mathematical Questions Tested at 100-digit + Exact Rational Precision:
1. Pure-gamma generating function F_gamma(w) = -(gamma + log(1-w))/(1-w) = sum (H_n - gamma) w^n:
   Compare the EXACT Hankel determinant log|det(H_{i+j} - gamma)| vs its denominator log(D_N)
   and verify our theoretical gap +1.500 vs -ln(4) = -1.386 (and check why rank-1 update cannot
   distinguish gamma from 0!).
2. Gregory-Cauchy G-function g(z) = 1/log(1+z) - 1/z = sum_{n>=0} G_{n+1} z^n:
   - Holomorphic on C \ (-infty, -1] (conformal radius 4 > e = 2.71828!).
   - Rational coefficients G_n with denominator dividing d_{n+1} = lcm(1..n+1) ~ e^n!
   - Satisfies integral_0^1 (1/log(1+z) - 1/z) dz = gamma (Wait: check! Actually
     sum_{n>=1} |G_n|/n = gamma, and integral_0^1 (1/log(1+x) - 1/x) dx = ? Let's check!).
   - Test conformal Koebe / rational pullback z = phi(w) = 4w/(1-w)^2 (and z = a*w/(1-b*w))
     on g(z) AND on the antiderivative G_int(z) = int_0^z (1/log(1+t) - 1/t) dt (evaluated at z=1)!
   - Compute EXACT Bost / CDT holonomy exponent: log(denom of Hankel det) + log|Hankel det|!
3. Newton / Mahler-basis interpolation of psi(1+z) - log(z + c) (where ONLY TRUE gamma kills
   the O(1) singularity at infinity!):
   - Compute divided-difference & weighted Norlund-Rice linear forms with conformal node clustering
     (Chebyshev / Fejer / Koebe nodes on [0, N] and on Q_>0) and measure log(denom * |form|).
4. Dirichlet-character twisted Mahler / harmonic series:
   - For primitive quadratic character chi_D (D = -3, -4, 5, 8), test whether twisting
     sum_{n>=1} chi(n) / n^s or harmonic-character sums yields extra p-adic cancellation Phi_n!
"""

import math
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 80


def lcm_upto(n: int) -> int:
    d = 1
    for k in range(1, n + 1):
        d = math.lcm(d, k)
    return d


def harmonic_frac(n: int) -> Fraction:
    s = Fraction(0)
    for k in range(1, n + 1):
        s += Fraction(1, k)
    return s


def gregory_numbers(N: int):
    """
    Compute exact Gregory / Cauchy numbers of the first kind G_n:
      z / log(1 + z) = sum_{n>=0} G_n z^n
      so 1/log(1+z) - 1/z = sum_{n>=0} G_{n+1} z^n.
    Recurrence: sum_{k=0}^n (-1)^k G_{n-k} / (k+1) = [n == 0].
    """
    G = [Fraction(1)]
    for n in range(1, N + 1):
        s = Fraction(0)
        for k in range(1, n + 1):
            s += Fraction((-1) ** k, k + 1) * G[n - k]
        G.append(-s)
    return G


def exact_hankel_det_denom_and_val(seq_frac):
    """Given a_0 .. a_{2m-2} as Fraction, compute exact Hankel det H_m = det(a_{i+j})_{0<=i,j<m}."""
    m = (len(seq_frac) + 1) // 2
    # Compute via exact Gaussian elimination over Fraction
    M = [[seq_frac[i + j] for j in range(m)] for i in range(m)]
    det = Fraction(1)
    for col in range(m):
        piv = None
        for r in range(col, m):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det *= pv
        for r in range(col + 1, m):
            if M[r][col] != 0:
                f = M[r][col] / pv
                for c in range(col + 1, m):
                    M[r][c] -= f * M[col][c]
    return det


def mp_hankel_logdet(seq_mp, m):
    M = mp.matrix([[seq_mp[i + j] for j in range(m)] for i in range(m)])
    d = mp.det(M)
    return float(mp.log(abs(d))) if d != 0 else float('-inf')


def main():
    print("=" * 80)
    print("EXPERIMENT P4-2: TOOL A — NEWTON/MAHLER & GREGORY-CAUCHY CONFORMAL HOLONOMY")
    print("=" * 80)

    gamma_mp = mp.euler

    # ------------------------------------------------------------------
    # TEST 1: Exact Hankel determinant of a_n = H_n vs a_n = H_n - gamma
    # ------------------------------------------------------------------
    print("\n--- TEST 1: HANKEL DETERMINANT OF F_0(w) = -log(1-w)/(1-w) vs F_gamma(w) ---")
    N_H = 26
    H_frac = [harmonic_frac(n) for n in range(N_H)]
    H_mp = [mp.mpf(h.numerator) / mp.mpf(h.denominator) for h in H_frac]
    Hg_mp = [h - gamma_mp for h in H_mp]

    for m in [4, 6, 8, 10, 12]:
        det0 = exact_hankel_det_denom_and_val(H_frac[:2 * m - 1])
        log_det0 = float(mp.log(abs(mp.mpf(det0.numerator) / mp.mpf(det0.denominator))))
        log_den0 = float(mp.log(mp.mpf(det0.denominator)))
        log_num0 = float(mp.log(mp.mpf(abs(det0.numerator)))) if det0.numerator != 0 else float('-inf')
        log_detg = mp_hankel_logdet(Hg_mp, m)
        # Compare per m^2!
        print(
            f"  m={m:2d}: log|det(H)|/m^2={log_det0/(m*m):+.4f}, "
            f"log(den)/m^2={log_den0/(m*m):+.4f}, "
            f"log|num|/m^2={log_num0/(m*m):+.4f}, "
            f"log|det(H-gamma)|/m^2={log_detg/(m*m):+.4f}"
        )

    # ------------------------------------------------------------------
    # TEST 2: Gregory / Cauchy numbers G_n and integral_0^1 (1/log(1+z)-1/z) dz
    # ------------------------------------------------------------------
    print("\n--- TEST 2: GREGORY-CAUCHY SERIES & CONFORMAL PULLBACK (RAD = 4 > e!) ---")
    G = gregory_numbers(36)
    # Verify Fontana-Mascheroni / Gregory series: gamma = sum_{n=1}^infty |G_n| / n!
    s_greg = mp.fsum(abs(mp.mpf(G[n].numerator) / mp.mpf(G[n].denominator)) / n for n in range(1, 37))
    # Verify exact integral: int_0^1 (1/log(1+t) - 1/t) dt = ?
    int_greg = mp.quad(lambda t: 1 / mp.log(1 + t) - 1 / t, [0, 1])
    # Wait: int_0^1 (1/log(1+t) - 1/t) dt = li(2) - gamma? Let's check via PSLQ!
    li2_val = mp.li(2)
    print(f"  sum_{{n=1}}^{{36}} |G_n|/n = {mp.nstr(s_greg, 15)} (gamma = {mp.nstr(gamma_mp, 15)})")
    print(f"  int_0^1 (1/log(1+t)-1/t) dt = {mp.nstr(int_greg, 18)}, li(2) - gamma = {mp.nstr(li2_val - gamma_mp, 18)}")
    # Wait: what IS the generating function of |G_n|/n = (-1)^{n-1} G_n / n?
    # Note G_n = (-1)^{n-1} |G_n| for n >= 1! So sum_{n>=1} (-1)^{n-1} G_n z^n / n = int_0^z (1/t - 1/log(1-t)??)
    # Check sign: G_1 = +1/2, G_2 = -1/12, G_3 = +1/24, G_4 = -19/720!
    # So (-1)^{n-1} G_n = |G_n| > 0!
    # Therefore sum_{n=1}^infty |G_n| z^n / n = -int_0^z (1/log(1-t) + 1/t) dt!
    # And at z = 1: -int_0^1 (1/log(1-t) + 1/t) dt = int_0^1 (-1/log(1-t) - 1/t) dt = gamma!!
    int_true_gamma = mp.quad(lambda t: -1 / mp.log(1 - t) - 1 / t, [0, 1])
    print(f"  EXACT CHECK: int_0^1 (-1/log(1-t) - 1/t) dt = {mp.nstr(int_true_gamma, 25)}")
    print(f"  EXACT CHECK: gamma                          = {mp.nstr(gamma_mp, 25)}")
    print(f"  DIFF = {mp.nstr(abs(int_true_gamma - gamma_mp), 6)}")

    # HOLY COW!! Look at f_G(z) := -int_0^z (1/log(1-t) + 1/t) dt = sum_{n=1}^infty |G_n| z^n / n!
    # At z = 1, f_G(1) = gamma!!
    # Let's check the EXACT denominators AND Hankel determinants of:
    #   (a) g_n = |G_n| (Taylor coeffs of -1/log(1-t) - 1/t)
    #   (b) c_n = |G_n| / n (Taylor coeffs of f_G(z))
    #   (c) Conformal Euler-transformed series! Set t = w / (w - 1) or t = 1 - e^{-u} (Wait: t = 1 - e^{-u} gives u -> 1/u - 1/(1-e^{-u})!)
    #   WAIT A SECOND!! Look at t = 4w / (1+w)^2 (Koebe conformal map of C \ [1, infty) to |w| < 1!!):
    #   Let's check the EXACT denominators AND Hankel determinants of:
    #     h(w) := f_G(4w / (1+w)^2)  AND  h_gamma(w) := (gamma - f_G(4w/(1+w)^2)) / (1 - w)!!
    print("\n  [2a] Exact denominator profile of Gregory coeffs c_n = |G_n|/n vs d_{n+1}:")
    c_greg = [Fraction(0)] + [abs(G[n]) / n for n in range(1, 31)]
    for n in [5, 10, 15, 20, 25, 30]:
        dn1 = lcm_upto(n + 1)
        # Check whether d_{n+1} * c_n is integer? Or d_{n+1} * d_n?
        den = c_greg[n].denominator
        print(f"    n={n:2d}: log(den(c_n))/n = {math.log(den)/n:.4f}, log(d_{{n+1}})/n = {math.log(dn1)/n:.4f}, ratio={math.log(den)/math.log(dn1):.4f}")

    # Test 2b: Conformal map t = 4w/(1+w)^2 (conformal radius 4 at t=0, maps w=1 to t=1!!):
    # Wait: if w -> 1, t = 4w/(1+w)^2 -> 1! And 1 - t = ((1-w)/(1+w))^2!
    # So log(1 - t) = 2 log((1-w)/(1+w)) = -4 (w + w^3/3 + w^5/5 + ...)!
    # WAIT A SECOND!! STOP EVERYTHING!!
    # COMPUTE -1/log(1 - t) - 1/t WITH t = 4w/(1+w)^2!!
    #   dt/dw = 4(1-w)/(1+w)^3
    #   f_G(4w/(1+w)^2) = int_0^w ( -1/(2 log((1-u)/(1+u))) - (1+u)^2/(4u) ) * 4(1-u)/(1+u)^3 du
    #   It is HOLOMORPHIC ON THE ENTIRE UNIT DISK |w| < 1, AND EVEN AT w = -1? No, pole at w=-1 (t=infty).
    #   At w = +1: t -> 1, so f_G(4w/(1+w)^2) -> gamma!
    #   Let's expand F_koebe(w) = f_G(4w/(1+w)^2) = sum b_k w^k in EXACT RATIONALS and test its
    #   convergence to gamma at w = 1 AND its Bost/CDT Hankel determinant!!
    print("\n  [2b] Koebe conformal pullback F_koebe(w) = f_G(4w/(1+w)^2) = sum b_k w^k:")
    # Expand t(w) = 4w/(1+w)^2 as power series up to degree M_ser
    M_ser = 28
    # Compute power series composition f_G(t(w)) using exact Fraction!
    # First t(w) = sum_{k=1}^{M_ser} (-1)^{k-1} * 4*k * w^k
    t_ser = [Fraction(0)] + [Fraction((-1) ** (k - 1) * 4 * k) for k in range(1, M_ser + 1)]
    # Compute powers t(w)^j truncated to M_ser
    def poly_mul_trunc(A, B, M):
        C = [Fraction(0)] * (M + 1)
        for i in range(M + 1):
            if A[i] == 0:
                continue
            for j in range(M + 1 - i):
                if B[j] != 0:
                    C[i + j] += A[i] * B[j]
        return C

    F_koebe = [Fraction(0)] * (M_ser + 1)
    t_pow = [Fraction(1)] + [Fraction(0)] * M_ser
    for j in range(1, M_ser + 1):
        t_pow = poly_mul_trunc(t_pow, t_ser, M_ser)
        cj = c_greg[j]
        for k in range(j, M_ser + 1):
            F_koebe[k] += cj * t_pow[k]

    # Check partial sums F_koebe(1) -> gamma AND denominator growth!
    ps = Fraction(0)
    for k in range(1, M_ser + 1):
        ps += F_koebe[k]
        if k in [4, 8, 12, 16, 20, 24, 28]:
            err = abs(mp.mpf(ps.numerator) / mp.mpf(ps.denominator) - gamma_mp)
            den_k = ps.denominator
            log_err = float(mp.log(err))
            log_den = float(mp.log(mp.mpf(den_k)))
            # Irrationality exponent delta = -1 - log|err| / log(den)
            delta = -1 - log_err / log_den
            print(f"    k={k:2d}: log|F_koebe_k(1)-gamma|={log_err:9.3f}, log(den)={log_den:8.3f}, log(den)/k={log_den/k:.3f}, delta={delta:+.4f}")

    # Check Hankel determinant of F_koebe(w) vs its exact denominator!
    print("\n  [2c] EXACT Bost/CDT Hankel determinant of F_koebe(w) = f_G(4w/(1+w)^2):")
    for m in [4, 6, 8, 10, 12]:
        det_k = exact_hankel_det_denom_and_val(F_koebe[1:2 * m])
        if det_k != 0:
            l_val = float(mp.log(abs(mp.mpf(det_k.numerator) / mp.mpf(det_k.denominator))))
            l_den = float(mp.log(mp.mpf(det_k.denominator)))
            l_num = float(mp.log(mp.mpf(abs(det_k.numerator))))
            print(f"    m={m:2d}: log|det|/m^2={l_val/(m*m):+.4f}, log(den)/m^2={l_den/(m*m):+.4f}, log|num|/m^2={l_num/(m*m):+.4f}")

    # ------------------------------------------------------------------
    # TEST 3: Conformal-Mapped Rational Approximation to gamma via t = a*w/(1 + b*w)
    # Check family of Möbius maps t = w / (1 - alpha*(1-w)) so w=1 -> t=1!
    # Wait: if t = c*w / (1 + (c-1)*w), then t(0)=0, t(1)=1, and 1 - t = (1-w)/(1+(c-1)w)!
    # Notice: as c > 1, the singularity t = 1 is at w = 1, and t = -infty is at w = -1/(c-1).
    # What if c is rational (c = 2, 3, 4, 1/2) — does ANY Möbius map give delta > 0?!
    # ------------------------------------------------------------------
    print("\n--- TEST 3: MOBIUS CONFORMAL FAMILY t = c*w/(1 + (c-1)*w) ON f_G(t) ---")
    for c_num, c_den in [(1, 2), (2, 1), (3, 1), (4, 1), (1, 3)]:
        c_val = Fraction(c_num, c_den)
        # t(w) = c w / (1 + (c-1) w) = sum_{k>=1} c * (-(c-1))^{k-1} w^k
        M_m = 24
        t_m = [Fraction(0)] + [c_val * (-(c_val - 1)) ** (k - 1) for k in range(1, M_m + 1)]
        F_m = [Fraction(0)] * (M_m + 1)
        tp = [Fraction(1)] + [Fraction(0)] * M_m
        for j in range(1, M_m + 1):
            tp = poly_mul_trunc(tp, t_m, M_m)
            for k in range(j, M_m + 1):
                F_m[k] += c_greg[j] * tp[k]
        ps = sum(F_m[1:], Fraction(0))
        err = abs(mp.mpf(ps.numerator) / mp.mpf(ps.denominator) - gamma_mp)
        log_err = float(mp.log(err))
        log_den = float(mp.log(mp.mpf(ps.denominator)))
        delta = -1 - log_err / log_den
        print(f"  c={c_num}/{c_den} (k={M_m}): log|err|={log_err:9.3f}, log(den)={log_den:8.3f}, delta={delta:+.4f}")

    # ------------------------------------------------------------------
    # TEST 4: Pade approximants [n/n] to f_G(z) = sum_{k>=1} |G_k|/k z^k evaluated at z = 1!
    # THIS IS THE PURE-gamma ANALOGUE OF APERY'S PADE APPROXIMANTS!
    # Does the [n/n] diagonal Pade approximant of f_G(z) at z=1 beat delta = 0?!
    # ------------------------------------------------------------------
    print("\n--- TEST 4: EXACT DIAGONAL PADE APPROXIMANTS [n/n] TO f_G(z) AT z = 1 (PURE gamma!) ---")
    # f_G(z) = sum_{k=1}^{2n} c_k z^k + O(z^{2n+1}), c_0 = 0
    # Find Q(z) = 1 + q_1 z + ... + q_n z^n such that [z^{n+1}..z^{2n}] (Q(z) f_G(z)) = 0
    G_big = gregory_numbers(52)
    c_big = [Fraction(0)] + [abs(G_big[k]) / k for k in range(1, 52)]

    for n in [4, 6, 8, 10, 12, 14, 16, 18, 20]:
        # Solve Toeplitz/Hankel linear system for q_1..q_n:
        # For m = n+1 .. 2n: c_m + sum_{j=1}^n q_j c_{m-j} = 0
        A = [[c_big[m - j] for j in range(1, n + 1)] + [-c_big[m]] for m in range(n + 1, 2 * n + 1)]
        # Exact Gauss-Jordan
        for col in range(n):
            piv = next(r for r in range(col, n) if A[r][col] != 0)
            A[col], A[piv] = A[piv], A[col]
            pv = A[col][col]
            A[col] = [x / pv for x in A[col]]
            for r in range(n):
                if r != col and A[r][col] != 0:
                    fac = A[r][col]
                    A[r] = [A[r][k] - fac * A[col][k] for k in range(n + 1)]
        q_coeffs = [Fraction(1)] + [A[j][n] for j in range(n)]
        # P(z) = trunc_n (Q(z) f_G(z))
        p_coeffs = [Fraction(0)] * (n + 1)
        for m in range(1, n + 1):
            p_coeffs[m] = sum(q_coeffs[j] * c_big[m - j] for j in range(m + 1))
        val_P = sum(p_coeffs, Fraction(0))
        val_Q = sum(q_coeffs, Fraction(0))
        approx = val_P / val_Q  # EXACT reduced Fraction!
        err = abs(mp.mpf(approx.numerator) / mp.mpf(approx.denominator) - gamma_mp)
        log_err = float(mp.log(err))
        log_den = float(mp.log(mp.mpf(approx.denominator)))
        delta = -1 - log_err / log_den
        print(
            f"  Pade [{n:2d}/{n:2d}]: log|err|={log_err:9.3f}, log(Q_red)={log_den:9.3f}, "
            f"log(Q_red)/n^2={log_den/(n*n):.4f}, delta={delta:+.5f}"
        )


if __name__ == "__main__":
    main()
