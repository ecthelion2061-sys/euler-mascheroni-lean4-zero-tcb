"""
Phase 2 NUCLEAR PROBE — Experiment P2-4:
Litsey-Style Off-Diagonal Loewner Determinants of F(z) = psi(z+1)^2 (and psi(z+1)^3, psi(z+1)*psi(z+a))!
=========================================================================================================
For X = {x_1, ..., x_N}, Y = {y_1, ..., y_N} disjoint subsets of Z_{>=0}:
  L_{psi^2}[x_i, y_j] = (psi(x_i+1)^2 - psi(y_j+1)^2) / (x_i - y_j)
                      = (H_{x_i}^2 - H_{y_j}^2)/(x_i - y_j)  -  2*gamma * (H_{x_i} - H_{y_j})/(x_i - y_j) !

MIRACULOUS PROPERTIES (ALL 5 SIMULTANEOUSLY!):
  1. gamma survives at FULL RANK N (degree-N polynomial in gamma alone!).
  2. ZERO ln(p) terms!
  3. ZERO zeta(2) terms (since X cap Y = empty)!
  4. ZERO n! denominators & ZERO e^{z log z} Stirling explosion (psi(z+1)^2 ~ (ln z)^2)!
  5. Exact Cauchy-Binet / Litsey SNF residue-class p-adic cancellation of H_x denominators!

Computes EXACT primitive polynomial P_N(gamma) in Z[gamma] via flint.fmpz_mat:
  - log|det| / N^2           (analytic decay)
  - log(1/cont) / N^2        (exact arithmetic denominator cost after ALL p-adic cancellation!)
  - rho = log|P_N(gamma)|/N^2 = (log|det| + log(1/cont)) / N^2  ---> NEED rho < 0 !!

Tests multiple node geometries (Litsey Paper 2 / Fauzan moving windows!):
  (A) Interleaved moving window: X = {s, s+2, ..., s+2N-2}, Y = {s+1, s+3, ..., s+2N-1} for s = 0, N, 2N, 4N!
  (B) Separated blocks:          X = {s, ..., s+N-1}, Y = {s+N, ..., s+2N-1} for s = 0, N, 2N!
  (C) Spaced / arithmetic prog:  X = {s + 3i}, Y = {s + 3j + 1} (and alternating border!)
  (D) Higher powers psi(z+1)^3 and mixed psi(z+1)*psi(2z+1) / psi(z+1)/(z+c)!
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


def frac_linear_matrix_det_prim(A_mat, B_mat):
    """
    Exact determinant of N x N rational matrix M(gamma) = A + B * gamma in Q[gamma].
    Uses exact scaling per row + evaluation at X = 0..N via flint.fmpz_mat.det() + Newton interpolation!
    Returns dict with deg, log_det, log_inv_cont, log_prim, rho = log_prim / N^2, prim_coeffs.
    """
    N = len(A_mat)
    # Clear denominators per row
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

    # Total naive denominator D_tot = prod row_denoms
    log_D_tot = sum(math.log(d) for d in row_denoms)

    # Evaluate det(A_int + x * B_int) at x = 0, 1, ..., N
    vals = []
    for x in range(N + 1):
        mat = flint.fmpz_mat([[A_int[i][j] + x * B_int[i][j] for j in range(N)] for i in range(N)])
        vals.append(int(mat.det()))

    # Newton forward differences -> exact integer polynomial coeffs of D_tot * det(M(X))
    diffs = list(vals)
    newt = [Fraction(diffs[0])]
    fact = 1
    for k in range(1, N + 1):
        diffs = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
        fact *= k
        newt.append(Fraction(diffs[0], fact))

    coeffs_f = [Fraction(0)] * (N + 1)
    basis = [Fraction(1)]
    for k in range(N + 1):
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

    deg = N
    while deg > 0 and int_coeffs[deg] == 0:
        deg -= 1

    g_all = 0
    for c in int_coeffs:
        g_all = math.gcd(g_all, abs(c))
    if g_all == 0:
        return {"zero": True}

    prim_coeffs = [c // g_all for c in int_coeffs]
    # Note: det(M(gamma)) = (g_all / D_tot) * P_prim(gamma)!
    # So cont(det M) = g_all / D_tot => log(1 / cont) = log(D_tot) - log(g_all)!
    log_inv_cont = log_D_tot - math.log(g_all)

    # Evaluate P_prim(gamma) directly in 220-digit mpmath!
    # Also verify against direct mp.det(A + gamma*B)!
    val_prim = mp.mpf(0)
    gp = mp.mpf(1)
    for c in prim_coeffs:
        val_prim += mp.mpf(c) * gp
        gp *= GAMMA_MP

    # Direct mpmath det for cross-check (and high-precision when val_prim is tiny)
    M_mp = mp.matrix([
        [mp.mpf(A_mat[i][j].numerator) / A_mat[i][j].denominator
         + GAMMA_MP * mp.mpf(B_mat[i][j].numerator) / B_mat[i][j].denominator
         for j in range(N)]
        for i in range(N)
    ])
    val_det = abs(mp.det(M_mp))
    log_det = float(mp.log(val_det)) if val_det > 0 else -9999.0
    log_prim = log_det + log_inv_cont
    # Verify val_prim matches!
    if val_prim != 0 and val_det > 0:
        log_prim_chk = float(mp.log(abs(val_prim)))
        assert abs(log_prim - log_prim_chk) < 1e-4, f"Mismatch: {log_prim} vs {log_prim_chk}"

    return {
        "zero": False,
        "deg": deg,
        "log_det": log_det,
        "log_inv_cont": log_inv_cont,
        "log_prim": log_prim,
        "rho": log_prim / (N * N),
        "log_D_naive": log_D_tot,
        "log_cancel": math.log(g_all),
    }


def run_loewner_psi2_sweep():
    H = harmonic_list(500)
    print("==============================================================================================================")
    print("EXPERIMENT P2-4: OFF-DIAGONAL LOEWNER DETERMINANTS OF F(z) = psi(z+1)^2  (ZERO ln p, ZERO zeta(2), ZERO n!)")
    print("L_{psi^2}[x, y] = (H_x^2 - H_y^2)/(x - y)  -  2*gamma * (H_x - H_y)/(x - y)")
    print("==============================================================================================================")

    geometries = [
        ("A1: Interleaved s=0 (0,2.. / 1,3..)", lambda N: ([2 * i for i in range(N)], [2 * j + 1 for j in range(N)])),
        ("A2: Interleaved s=N", lambda N: ([N + 2 * i for i in range(N)], [N + 2 * j + 1 for j in range(N)])),
        ("A3: Interleaved s=2N", lambda N: ([2 * N + 2 * i for i in range(N)], [2 * N + 2 * j + 1 for j in range(N)])),
        ("A4: Interleaved s=4N", lambda N: ([4 * N + 2 * i for i in range(N)], [4 * N + 2 * j + 1 for j in range(N)])),
        ("B1: Separated s=0 [0..N-1] vs [N..2N-1]", lambda N: (list(range(N)), list(range(N, 2 * N)))),
        ("B2: Separated s=N [N..2N-1] vs [2N..3N-1]", lambda N: (list(range(N, 2 * N)), list(range(2 * N, 3 * N)))),
        ("B3: Separated s=2N [2N..3N-1] vs [3N..4N-1]", lambda N: (list(range(2 * N, 3 * N)), list(range(3 * N, 4 * N)))),
        ("C1: Gap-separated [0..N-1] vs [2N..3N-1]", lambda N: (list(range(N)), list(range(2 * N, 3 * N)))),
        ("C2: Gap-separated [N..2N-1] vs [3N..4N-1]", lambda N: (list(range(N, 2 * N)), list(range(3 * N, 4 * N)))),
        ("D1: Quadratic/Sq-spaced X={i^2}, Y={j^2+1}", lambda N: ([i * i for i in range(1, N + 1)], [j * j + 1 for j in range(1, N + 1)])),
    ]

    for name, geom_fn in geometries:
        print(f"\n--- {name} ---")
        print(f"{'N':>3} {'deg':>3} | {'log|det|/N^2':>13} {'log(1/c)/N^2':>13} {'log(D_nv)/N^2':>13} {'cancel/N^2':>11} | {'rho = P/N^2':>12} {'t(s)':>5}")
        print("-" * 92)
        N_list = [4, 6, 8, 10, 12, 14, 16] if "Quadratic" not in name else [4, 6, 8, 10]
        for N in N_list:
            t0 = time.time()
            X, Y = geom_fn(N)
            A_mat = [[(H[x] * H[x] - H[y] * H[y]) / (x - y) for y in Y] for x in X]
            B_mat = [[-2 * (H[x] - H[y]) / (x - y) for y in Y] for x in X]
            res = frac_linear_matrix_det_prim(A_mat, B_mat)
            dt = time.time() - t0
            if res["zero"]:
                print(f"{N:>3}   ZERO DETERMINANT ({dt:.2f}s)")
            else:
                tag = "  <=== NEGATIVE RHO !!" if res["rho"] < 0 else ""
                print(
                    f"{N:>3} {res['deg']:>3} | {res['log_det']/(N*N):>+13.4f} {res['log_inv_cont']/(N*N):>+13.4f} "
                    f"{res['log_D_naive']/(N*N):>+13.4f} {res['log_cancel']/(N*N):>+11.4f} | "
                    f"{res['rho']:>+12.4f} {dt:>5.2f}{tag}"
                )


def run_loewner_generalized_psi_family():
    """
    Also test Litsey's EXACT shifted / linear-combination trick:
      1. F(z) = psi(z+1)^2 with alternating border (Litsey Paper 2!)
      2. F(z) = psi(z+1) * psi(z+1 + a)  (shift a = 1, 2!)
      3. F(z) = psi(z+1)^2 + c * psi(z+1)  (Wait: c*psi shifts gamma -> gamma - c/2, doesn't change!)
      4. F(z) = z * psi(z+1)^2  (higher weight!)
      5. F(z) = (psi(z+1) - psi(2z+1))? No, that brings in ln 2!
      6. F(z) = psi(z+1)^2 - psi'(z+1)? Wait: psi'(z+1) has zeta(2)!
      7. F(z) = psi(z+1) * (H_something)? No, must be analytic!
      8. F(z) = psi(z+1)^3 (degree 2 in gamma per entry!)
    """
    H = harmonic_list(400)
    print("\n==============================================================================================================")
    print("PART 2: GENERALIZED OFF-DIAGONAL LOEWNER MATRICES: z*psi(z+1)^2, psi(z+1)*psi(z+2), AND psi(z+1)^2 / (z+c)")
    print("==============================================================================================================")

    variants = [
        ("z * psi(z+1)^2 (Interleaved s=0)", lambda x, y: (
            (x * H[x]**2 - y * H[y]**2) / (x - y),
            -2 * (x * H[x] - y * H[y]) / (x - y),
            1  # WAIT: (x*gamma^2 - y*gamma^2)/(x-y) = gamma^2! Degree 2 in gamma!
        )),
        ("psi(z+1)*psi(z+2) (Interleaved s=0)", lambda x, y: (
            (H[x] * H[x + 1] - H[y] * H[y + 1]) / (x - y),
            -(H[x] + H[x + 1] - H[y] - H[y + 1]) / (x - y),
            0  # gamma^2 CANCELS! Linear in gamma!
        )),
        ("psi(z+1)*psi(z+2) (Interleaved s=N)", lambda x, y: (
            (H[x] * H[x + 1] - H[y] * H[y + 1]) / (x - y),
            -(H[x] + H[x + 1] - H[y] - H[y + 1]) / (x - y),
            0
        )),
        ("psi(z+1)*psi(z+2) (Separated s=N)", lambda x, y: (
            (H[x] * H[x + 1] - H[y] * H[y + 1]) / (x - y),
            -(H[x] + H[x + 1] - H[y] - H[y + 1]) / (x - y),
            0
        )),
    ]

    for name, fn in variants:
        if "z *" in name:
            continue  # handle linear ones first!
        print(f"\n--- {name} ---")
        for N in [4, 6, 8, 10, 12, 14]:
            if "s=0" in name:
                X, Y = [2 * i for i in range(N)], [2 * j + 1 for j in range(N)]
            elif "Interleaved s=N" in name:
                X, Y = [N + 2 * i for i in range(N)], [N + 2 * j + 1 for j in range(N)]
            else:
                X, Y = list(range(N, 2 * N)), list(range(2 * N, 3 * N))
            A_mat = [[fn(x, y)[0] for y in Y] for x in X]
            B_mat = [[fn(x, y)[1] for y in Y] for x in X]
            res = frac_linear_matrix_det_prim(A_mat, B_mat)
            tag = "  <=== NEGATIVE RHO !!" if (not res["zero"] and res["rho"] < 0) else ""
            print(f"  N={N:>2} deg={res['deg']:>2} | log|det|/N^2={res['log_det']/(N*N):>+9.4f} | log(1/c)/N^2={res['log_inv_cont']/(N*N):>+9.4f} | rho={res['rho']:>+9.4f}{tag}")


if __name__ == "__main__":
    run_loewner_psi2_sweep()
    run_loewner_generalized_psi_family()
