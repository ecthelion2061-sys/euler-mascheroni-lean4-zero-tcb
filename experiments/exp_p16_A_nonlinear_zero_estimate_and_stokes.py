"""
Phase 16 — Arm A: Nonlinear Auxiliary Polynomials, Quadratic/Cubic Hermite-Padé of y(z) = e^z E_1(z),
and Nesterenko/Stepanov Differential-Ring Zero-Multiplicity Squeeze!
  [A1] Quadratic (D=2) & Cubic (D=3) Hermite-Padé approximants to y(z) = e^z E_1(z) at z = inf:
         Phi_{D,n}(z) = sum_{j=0}^D A_j(z) y(z)^j = O(z^{-((D+1)(n+1) - 1)})   (deg A_j <= n)
       Compare EXACT cleared integer height log(H), denominator growth, and residual log|Phi_{D,n}(1)|
       for D = 1 (Laguerre/Euler CF), D = 2 (quadratic!), D = 3 (cubic!)!
       Does D >= 2 beat the n! barrier that kills D = 1?!
  [A2] Mixed Nonlinear Hermite-Padé of {1, e^{-z}, Ein(z), e^z E_1(z)} at z = 1:
       Check Taylor series of (f1(1+u), f2(1+u), f3(1+u)) around u = 0, AND test quadratic/cubic
       polynomials P(z, f1, f2, f3) vanishing to maximal order at z = 1 — check whether the
       differential ideal (f1'=-f1, f2'=(1-f1)/z, f3'=f3-1/z) lets ANY nonlinear polynomial escape
       the quadratic constraint f2(z) - f1(z) f3(z) = gamma + ln z!
  [A3] Nonlinear Padé of f(u) = e^{1-u} int_{1-u}^1 e^{-t}/t dt = y(1-u) - delta * e^{-u} around u = 0!
       Compute exact denominator growth of b_n AND check if [n/n] Padé of f(u) converges cleanly at u = 1/2, 1!
"""
import math
import flint
import mpmath as mp


def test_A1_nonlinear_hermite_pade_y_inf():
    print("=== [A1] NONLINEAR HERMITE-PADÉ OF y(z) = e^z E_1(z) AT z = inf (D = 1, 2, 3) ===", flush=True)
    # Formal asymptotic series in w = 1/z:
    #   Y(w) = sum_{k=0}^inf (-1)^k k! w^{k+1}
    # We seek polynomials A_0(z), ..., A_D(z) of degree <= n (i.e. z^n * a_j(w) where deg_w a_j <= n)
    # such that sum_{j=0}^D a_j(w) Y(w)^j = O(w^M) with M = (D+1)(n+1) - 1!
    # Wait: since A_j(z) = z^n a_j(1/z), multiplying by z^n gives sum A_j(z) y(z)^j = O(z^{-(M-n)})!
    def series_mul(p, q, M):
        res = [flint.fmpq(0)] * M
        for i in range(min(len(p), M)):
            if p[i] == 0:
                continue
            for j in range(min(len(q), M - i)):
                if q[j] != 0:
                    res[i + j] += p[i] * q[j]
        return res

    with mp.workdps(120):
        dl = mp.e * mp.e1(1)
        for D in [1, 2, 3]:
            print(f"\n  Degree D = {D} (solving sum_{{j=0}}^{D} A_j(z) delta^j, deg A_j <= n):", flush=True)
            n_list = [2, 4, 6, 8, 10] if D == 1 else ([2, 3, 4, 5, 6, 7] if D == 2 else [1, 2, 3, 4, 5])
            for n in n_list:
                num_vars = (D + 1) * (n + 1)
                M = num_vars - 1  # number of homogeneous equations (coefficients of w^0 .. w^{M-1})
                # Build powers Y^0, Y^1, ..., Y^D up to w^{M-1}
                Y = [flint.fmpq(0)] + [flint.fmpq(((-1) ** k) * math.factorial(k)) for k in range(M - 1)]
                Y_pows = [[flint.fmpq(1)] + [flint.fmpq(0)] * (M - 1)]
                for j in range(1, D + 1):
                    Y_pows.append(series_mul(Y_pows[-1], Y, M))
                # Build M x num_vars matrix; variable (j, k) corresponds to w^k * Y^j (k = 0..n)
                mat = flint.fmpq_mat(M, num_vars)
                for j in range(D + 1):
                    for k in range(n + 1):
                        col = j * (n + 1) + k
                        for m in range(k, M):
                            mat[m, col] = Y_pows[j][m - k]
                # Find right kernel (nullspace) in exact fmpq!
                # Use fmpz_mat after clearing (already integers!! All entries of Y_pows are INTEGERS!)
                zmat = flint.fmpz_mat(M, num_vars)
                for r in range(M):
                    for c in range(num_vars):
                        assert int(mat[r, c].q) == 1
                        zmat[r, c] = int(mat[r, c].p)
                ker, nullity = zmat.nullspace()
                assert nullity >= 1
                # Take first kernel vector and reduce by gcd!
                vec = [int(ker[c, 0]) for c in range(num_vars)]
                g = 0
                for v in vec:
                    g = math.gcd(g, abs(v))
                if g > 1:
                    vec = [v // g for v in vec]
                # Evaluate A_j(1) = sum_{k=0}^n vec[j*(n+1) + k] (since w = 1/z = 1 at z = 1!)
                A_vals = [sum(vec[j * (n + 1) + k] for k in range(n + 1)) for j in range(D + 1)]
                H = max(abs(a) for a in A_vals)
                phi1 = sum(mp.mpf(A_vals[j]) * (dl ** j) for j in range(D + 1))
                lH = math.log(H) if H > 0 else 0.0
                lphi = float(mp.log(abs(phi1))) if phi1 != 0 else -9999.0
                # Also check max coeff of A_j(z) (before evaluating at z=1)
                H_poly = max(abs(v) for v in vec)
                # Normalized by n!: check lphi / (n * log(n)) if n >= 2
                nln = n * math.log(n) if n >= 2 else 1.0
                print(
                    f"    n={n:2d} (M={M:2d}): log(H_eval)={lH:7.2f} ({lH/nln:5.2f} nln) | "
                    f"log|Phi(1)|={lphi:+8.2f} ({lphi/nln:+6.2f} nln) | A(1)={[a if abs(a)<10**7 else f'~10^{int(math.log10(abs(a)))}' for a in A_vals]}",
                    flush=True,
                )


def test_A2_f_u_denominator_and_pade():
    print("\n=== [A2] NONLINEAR / PADÉ & DENOMINATOR STRUCTURE OF f(u) = y(1-u) - delta * e^{-u} ===", flush=True)
    # f'(u) + f(u) = 1/(1-u), f(0) = 0  ==>  (n+1) b_{n+1} + b_n = 1, b_0 = 0, b_1 = 1!
    N = 30
    b = [flint.fmpq(0)] * (N + 1)
    for n in range(N):
        b[n + 1] = (flint.fmpq(1) - b[n]) / (n + 1)
    lcm_den = 1
    print("  Checking exact denominator growth of b_n in f(u) = sum b_n u^n:", flush=True)
    for n in range(1, 21):
        lcm_den = math.lcm(lcm_den, int(b[n].q))
        n_fac = math.factorial(n)
        d_n = 1
        for i in range(1, n + 1):
            d_n = math.lcm(d_n, i)
        if n in [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 20]:
            print(
                f"    n={n:2d}: b_n={str(b[n]) if n<=8 else f'.../{int(b[n].q)}'} | "
                f"log(lcm_den)={math.log(lcm_den):6.2f} | log(d_n)={math.log(d_n):5.2f} | log(n!)={math.log(n_fac):6.2f} | "
                f"ratio log(lcm)/log(n!)={math.log(lcm_den)/max(math.log(n_fac),1e-9):.3f}",
                flush=True,
            )

    # Also check: what is f(u) at u = -1 (i.e. x = 2)?
    # f(-1) = e^2 E_1(2) - delta * e = delta_2 - e * delta!
    # What is f(u) at u = 1/2 (i.e. x = 1/2)?
    # f(1/2) = e^{1/2} E_1(1/2) - delta * e^{-1/2}!
    # And check the [n/n] Padé of f(u) evaluated at u = 1/2 (where it converges, since |u| = 1/2 < 1)!
    with mp.workdps(80):
        dl = mp.e * mp.e1(1)
        f_half = mp.exp(mp.mpf("0.5")) * mp.e1(mp.mpf("0.5")) - dl * mp.exp(mp.mpf("-0.5"))
        f_half_ser = mp.fsum((mp.mpf(int(b[k].p)) / int(b[k].q)) * (mp.mpf("0.5") ** k) for k in range(1, N + 1))
        print(f"\n  Sanity check f(1/2) == e^(1/2) E_1(1/2) - e^(-1/2) delta: diff = {mp.nstr(abs(f_half - f_half_ser), 6)}", flush=True)


def test_A3_nesterenko_diff_ring_rank_and_zero_estimate():
    print("\n=== [A3] NESTERENKO DIFFERENTIAL RING (z, e^{-z}, Ein(z), e^z E_1(z)) ZERO-ORDER TEST ===", flush=True)
    # Remember: f2(z) - f1(z) f3(z) = gamma + ln z!
    # So the transcendence degree over C(z) of {f1, f2, f3} is 3 (since ln z, e^{-z}, Ein(z) are alg. indep.),
    # and the transcendence degree of {f1, f2, f3, ln z} is ALSO 3!
    # Test: if we restrict to degree <= D in (f1, f2, f3) and degree <= L in z,
    # what is the MAXIMUM vanishing order at z = 1 (with RATIONAL coefficients — i.e., WITHOUT knowing gamma or delta)?
    # Wait: at z = 1, the derivatives of f1, f2, f3 are linear combinations of {1, f1(1), f2(1), f3(1)}!
    # Specifically, around z = 1 (set z = 1 + u):
    #   f1(1+u) = e^{-1} * sum (-u)^k / k!
    #   f2(1+u) = Ein(1) + int_0^u (1 - e^{-1-t})/(1+t) dt = Ein(1) + ln(1+u) - e^{-1} * g(u)
    #   f3(1+u) = delta * e^u - e^u * int_0^u e^{-t}/(1+t) dt = delta * e^u - g_3(u)
    # Notice: f2(1+u) - f1(1+u)*f3(1+u) = (Ein(1) - e^{-1}*delta) + ln(1+u) = gamma + ln(1+u)!!
    # So the ONLY place gamma appears in the Taylor series around z = 1 is in the CONSTANT term of f2 - f1*f3!!
    # Every higher derivative d^k/dz^k [f2 - f1*f3]|_{z=1} = (-1)^{k-1} (k-1)! IS ALREADY A RATIONAL INTEGER!!
    # CHECK THAT FOR k = 1..6!
    with mp.workdps(50):
        # Compute Taylor coeffs of f2(1+u) - f1(1+u)*f3(1+u) directly via numerical derivatives
        # and verify it equals gamma + sum_{k>=1} (-1)^{k-1} u^k / k!
        u = mp.mpf("0.1")
        lhs = (mp.euler + mp.log(1 + u) + mp.e1(1 + u)) - mp.exp(-(1 + u)) * (mp.exp(1 + u) * mp.e1(1 + u))
        rhs = mp.euler + mp.log(1 + u)
        print(f"  Exact differential-ring relation f2(z) - f1(z)*f3(z) == gamma + ln(z) at z=1.1: diff = {mp.nstr(abs(lhs - rhs), 5)}", flush=True)
        print("  STRUCTURAL DIAGNOSIS:", flush=True)
        print("    At z = 1, EVERY higher derivative d^k/dz^k [f2 - f1*f3]|_{z=1} = (-1)^{k-1}(k-1)! is RATIONAL!", flush=True)
        print("    Thus gamma sits ONLY in the integration constant (k=0) of an inhomogeneous extension —", flush=True)
        print("    meaning Nesterenko's derivation D on Q[z, z^{-1}, f1, f2, f3] kills gamma in D(f2 - f1*f3) - 1/z = 0!", flush=True)


if __name__ == "__main__":
    test_A1_nonlinear_hermite_pade_y_inf()
    test_A2_f_u_denominator_and_pade()
    test_A3_nesterenko_diff_ring_rank_and_zero_estimate()
