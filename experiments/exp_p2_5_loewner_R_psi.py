"""
Phase 2 NUCLEAR PROBE #2 — Experiment P2-5:
Half-Denominator Off-Diagonal Loewner Determinants of F(z) = R(z) * psi(z+1) !
==============================================================================
Key breakthrough observation from P2-4:
  - F(z) = psi(z+1)^2 gave CONSTANT rho = +1.455 (log|det|/N^2 = -1.74 vs log(1/c)/N^2 = +3.19)!
  - WHY was log(1/c)/N^2 = +3.19 so high? Because H_x^2 squares the harmonic denominator d_{2N}^2!
  - Replacing psi(z+1)^2 by F(z) = R(z) * psi(z+1) (for rational/polynomial R(z)):
      L_{R*psi}[x, y] = (R(x) H_x - R(y) H_y)/(x - y)  -  gamma * (R(x) - R(y))/(x - y)
    -> ONLY FIRST POWER OF H_x (halves harmonic denominator from d_{2N}^2 to d_{2N}^1!)
    -> ZERO ln(p), ZERO zeta(2) (for X cap Y = empty), ZERO n! denominators!
    -> Degree in gamma = rank(L_R) = deg(R) (tunable from 1 up to N!)

Tests:
  1. R(z) = 1 / (z + a)  (a = 1, 1/2, N, -1/2) -> degree 1 in gamma, F(z) ~ (ln z)/z -> 0!
  2. R(z) = z, z^2, z^3, z^m (polynomial R of degree m = 1, 2, 3, N/2) -> degree m in gamma!
  3. R(z) = 1 / ((z+1)(z+2)...(z+m))  (m = 2, 3, N/2) -> super-fast decay F(z) ~ (ln z)/z^m!
  4. R(z) = sum_{k=1}^m c_k / (z + k)  (partial-fraction pole comb)
  5. R(z) = 1 / (z^2 + 1)  (complex conjugate poles at +-i!)
  6. Non-uniform / Chebyshev-clustered & shifted node sets X, Y (trying to beat log|det|/N^2 = -1.74!)
"""

import math
import sys
import time
from fractions import Fraction
import mpmath as mp
import flint

sys.stdout.reconfigure(encoding="utf-8")
mp.mp.dps = 220
GAMMA_MP = mp.euler


def harmonic_list(M):
    H = [Fraction(0)] * (M + 1)
    for k in range(1, M + 1):
        H[k] = H[k - 1] + Fraction(1, k)
    return H


def frac_linear_matrix_det_prim(A_mat, B_mat, max_deg=None):
    """
    Exact determinant of N x N rational matrix M(gamma) = A + B * gamma in Q[gamma].
    Uses exact scaling per row + evaluation at X = 0..D_eval via flint.fmpz_mat.det() + Newton interpolation!
    """
    N = len(A_mat)
    D_eval = N if max_deg is None else min(N, max_deg)
    row_denoms = []
    A_int = []
    B_int = []
    for i in range(N):
        rlcm = 1
        for j in range(N):
            rlcm = math.lcm(rlcm, A_mat[i][j].denominator)
            rlcm = math.lcm(rlcm, B_mat[i][j].denominator)
        row_denoms.append(rlcm)
        A_int.append([int(A_mat[i][j] * rlcm) for j in range(N)])
        B_int.append([int(B_mat[i][j] * rlcm) for j in range(N)])

    log_D_tot = sum(math.log(d) for d in row_denoms)

    vals = []
    for x in range(D_eval + 1):
        mat = flint.fmpz_mat([[A_int[i][j] + x * B_int[i][j] for j in range(N)] for i in range(N)])
        vals.append(int(mat.det()))

    diffs = list(vals)
    newt = [Fraction(diffs[0])]
    fact = 1
    for k in range(1, D_eval + 1):
        diffs = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
        fact *= k
        newt.append(Fraction(diffs[0], fact))

    coeffs_f = [Fraction(0)] * (D_eval + 1)
    basis = [Fraction(1)]
    for k in range(D_eval + 1):
        ck = newt[k]
        for j, bj in enumerate(basis):
            coeffs_f[j] += ck * bj
        new_b = [Fraction(0)] * (len(basis) + 1)
        for j, bj in enumerate(basis):
            new_b[j + 1] += bj
            new_b[j] -= k * bj
        basis = new_b

    int_coeffs = []
    for c in coeffs_f:
        assert c.denominator == 1
        int_coeffs.append(int(c.numerator))

    deg = D_eval
    while deg > 0 and int_coeffs[deg] == 0:
        deg -= 1

    g_all = 0
    for c in int_coeffs:
        g_all = math.gcd(g_all, abs(c))
    if g_all == 0:
        return {"zero": True}

    prim_coeffs = [c // g_all for c in int_coeffs]
    log_inv_cont = log_D_tot - math.log(g_all)

    val_prim = mp.mpf(0)
    gp = mp.mpf(1)
    for c in prim_coeffs:
        val_prim += mp.mpf(c) * gp
        gp *= GAMMA_MP

    M_mp = mp.matrix([
        [mp.mpf(A_mat[i][j].numerator) / A_mat[i][j].denominator
         + GAMMA_MP * mp.mpf(B_mat[i][j].numerator) / B_mat[i][j].denominator
         for j in range(N)]
        for i in range(N)
    ])
    val_det = abs(mp.det(M_mp))
    log_det = float(mp.log(val_det)) if val_det > 0 else -9999.0
    log_prim = log_det + log_inv_cont
    if val_prim != 0 and val_det > 0:
        log_prim_chk = float(mp.log(abs(val_prim)))
        assert abs(log_prim - log_prim_chk) < 1e-3, f"Mismatch: {log_prim} vs {log_prim_chk} (maybe degree > max_deg?)"

    max_coeff = max(abs(c) for c in prim_coeffs)
    return {
        "zero": False,
        "deg": deg,
        "log_det": log_det,
        "log_inv_cont": log_inv_cont,
        "log_prim": log_prim,
        "rho": log_prim / (N * N),
        "log_D_naive": log_D_tot,
        "log_cancel": math.log(g_all),
        "log_ht": math.log(max_coeff) if max_coeff > 0 else 0.0,
    }


def run_R_psi_tests():
    H = harmonic_list(500)
    print("==================================================================================================================")
    print("EXPERIMENT P2-5: HALF-DENOMINATOR LOEWNER DETERMINANTS OF F(z) = R(z) * psi(z+1) (FIRST POWER OF H_x!)")
    print("==================================================================================================================")

    tests = [
        ("1A: R(z) = 1/(z+1) [Interleaved s=0]", lambda N: (
            [2 * i for i in range(N)], [2 * j + 1 for j in range(N)],
            lambda z: Fraction(1, z + 1), 1
        )),
        ("1B: R(z) = 1/(z+1) [Interleaved s=N]", lambda N: (
            [N + 2 * i for i in range(N)], [N + 2 * j + 1 for j in range(N)],
            lambda z: Fraction(1, z + 1), 1
        )),
        ("1C: R(z) = 1/(2z+1) [Interleaved s=0]", lambda N: (
            [2 * i for i in range(N)], [2 * j + 1 for j in range(N)],
            lambda z: Fraction(1, 2 * z + 1), 1
        )),
        ("1D: R(z) = 1/(z+N) [Interleaved s=0]", lambda N: (
            [2 * i for i in range(N)], [2 * j + 1 for j in range(N)],
            lambda z: Fraction(1, z + N), 1
        )),
        ("2A: R(z) = z [Interleaved s=0]", lambda N: (
            [2 * i for i in range(N)], [2 * j + 1 for j in range(N)],
            lambda z: Fraction(z, 1), 1
        )),
        ("2B: R(z) = z^2 [Interleaved s=0]", lambda N: (
            [2 * i for i in range(N)], [2 * j + 1 for j in range(N)],
            lambda z: Fraction(z * z, 1), 2
        )),
        ("2C: R(z) = z^{N//2} [Interleaved s=0]", lambda N: (
            [2 * i for i in range(N)], [2 * j + 1 for j in range(N)],
            lambda z: Fraction(z ** (N // 2), 1), N // 2
        )),
        ("3A: R(z) = 1/((z+1)(z+2)) [s=0]", lambda N: (
            [2 * i for i in range(N)], [2 * j + 1 for j in range(N)],
            lambda z: Fraction(1, (z + 1) * (z + 2)), 2
        )),
        ("3B: R(z) = 1/((z+1)(z+2)(z+3)) [s=0]", lambda N: (
            [2 * i for i in range(N)], [2 * j + 1 for j in range(N)],
            lambda z: Fraction(1, (z + 1) * (z + 2) * (z + 3)), 3
        )),
        ("3C: R(z) = 1/(z+1)_m (m=N//2) [s=0]", lambda N: (
            [2 * i for i in range(N)], [2 * j + 1 for j in range(N)],
            lambda z: Fraction(math.factorial(z), math.factorial(z + N // 2)), N // 2
        )),
        ("4A: R(z) = 1/(z^2+1) [Interleaved s=0]", lambda N: (
            [2 * i for i in range(N)], [2 * j + 1 for j in range(N)],
            lambda z: Fraction(1, z * z + 1), 2
        )),
        ("4B: R(z) = 1/(z+1/2) [Interleaved s=0]", lambda N: (
            [2 * i for i in range(N)], [2 * j + 1 for j in range(N)],
            lambda z: Fraction(2, 2 * z + 1), 1
        )),
        ("5A: R(z) = 1/(z+1) [Step-1 shifted: X={0..N-1}, Y={N..2N-1}]", lambda N: (
            list(range(N)), list(range(N, 2 * N)),
            lambda z: Fraction(1, z + 1), 1
        )),
        ("5B: R(z) = 1/((z+1)(z+2)) [Separated s=N]", lambda N: (
            list(range(N, 2 * N)), list(range(2 * N, 3 * N)),
            lambda z: Fraction(1, (z + 1) * (z + 2)), 2
        )),
        ("6A: R(z) = C(2N, z) / 2^{2N} -> Binomial(2N,z) [s=0]", lambda N: (
            [2 * i for i in range(N)], [2 * j + 1 for j in range(N)],
            lambda z: Fraction(math.comb(2 * N, z), 1), N
        )),
        ("6B: R(z) = 1/C(z+N, N) [s=0]", lambda N: (
            [2 * i for i in range(N)], [2 * j + 1 for j in range(N)],
            lambda z: Fraction(1, math.comb(z + N, N)), N
        )),
    ]

    for name, cfg_fn in tests:
        print(f"\n--- {name} ---")
        print(f"{'N':>3} {'deg':>3} | {'log|det|/N^2':>13} {'log(1/c)/N^2':>13} {'cancel/N^2':>11} | {'rho = P/N^2':>12} {'log|P|':>9} {'log(ht)':>9} {'delta':>8} {'t(s)':>5}")
        print("-" * 112)
        for N in [4, 6, 8, 10, 12, 16]:
            if ("6A" in name or "6B" in name or "3C" in name) and N > 12:
                continue
            t0 = time.time()
            X, Y, R_fn, md = cfg_fn(N)
            RX = [R_fn(x) for x in X]
            RY = [R_fn(y) for y in Y]
            A_mat = [[(RX[i] * H[X[i]] - RY[j] * H[Y[j]]) / (X[i] - Y[j]) for j in range(N)] for i in range(N)]
            B_mat = [[-(RX[i] - RY[j]) / (X[i] - Y[j]) for j in range(N)] for i in range(N)]
            res = frac_linear_matrix_det_prim(A_mat, B_mat, max_deg=md)
            dt = time.time() - t0
            if res["zero"]:
                print(f"{N:>3}   ZERO DETERMINANT ({dt:.2f}s)")
            else:
                delt = -res["log_prim"] / res["log_ht"] if res["log_ht"] > 0 else 0.0
                tag = "  <=== NEGATIVE RHO !!" if res["rho"] < 0 else ""
                print(
                    f"{N:>3} {res['deg']:>3} | {res['log_det']/(N*N):>+13.4f} {res['log_inv_cont']/(N*N):>+13.4f} "
                    f"{res['log_cancel']/(N*N):>+11.4f} | {res['rho']:>+12.4f} {res['log_prim']:>+9.3f} {res['log_ht']:>+9.3f} {delt:>+8.4f} {dt:>5.2f}{tag}"
                )


if __name__ == "__main__":
    run_R_psi_tests()
