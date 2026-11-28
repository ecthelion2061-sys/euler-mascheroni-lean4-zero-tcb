"""
Phase 2 Quick Probe — Experiment T2-1:
Aptekarev Simultaneous (gamma, delta) Pure-Integer Hankel Determinant H_m(gamma, delta)
=======================================================================================
l_n = u_n*delta - v_n*gamma + w_n in Z*delta + Z*gamma + Z (exact integers, NO denominators!).
Computes for m = 2..12:
  - exact bivariate integer polynomial H_m(gamma, delta) = det_{0<=i,j<m}[l_{i+j}] in Z[gamma, delta]
  - exact integer content cont_m = gcd of ALL bivariate coefficients
  - exact height log||H_{m,prim}||_inf / m^2
  - exact value log|H_{m,prim}(gamma, delta)| / m^2!
Checks whether cont_m cancels the (n!)^2 factorial growth of u_n, v_n, w_n!
"""

import math
import sys
import time
from fractions import Fraction
import mpmath as mp
import flint

sys.stdout.reconfigure(encoding="utf-8")
mp.mp.dps = 250
GAMMA_MP = mp.euler
# Euler-Gompertz constant delta = int_0^inf e^{-t}/(1+t) dt = -e * Ei(-1) = e * E_1(1)
DELTA_MP = mp.e * mp.e1(1)


def generate_aptekarev_uvw(N):
    u = [-2, 7, 558]
    v = [-1, -22, -1518]
    w = [0, -17, -1209]
    for n in range(2, N):
        lhs = (16 * n + 1) * (16 * n - 15)
        c0 = (16 * n - 15) * (256 * n**3 + 528 * n**2 + 352 * n + 73)
        c1 = -(16 * n + 17) * (128 * n**3 + 40 * n**2 - 82 * n - 45)
        c2 = n**2 * (16 * n + 17) * (16 * n + 1)
        for seq in (u, v, w):
            num = c0 * seq[n] + c1 * seq[n - 1] + c2 * seq[n - 2]
            assert num % lhs == 0
            seq.append(num // lhs)
    return u, v, w


def bivariate_det_coeffs(u, v, w, m, shift=0):
    """
    Exact coefficients c_{a,b} of H_m(X, Y) = det_{0<=i,j<m}[u_{s+i+j}*Y - v_{s+i+j}*X + w_{s+i+j}]
    (total degree <= m) via 2D Newton finite differences on grid (X, Y) in {0..m}^2!
    Actually only need X + Y <= m, or full (m+1)x(m+1) grid -> exact Newton -> exact monomial!
    """
    # Compute f[x][y] = det at (X=x, Y=y) for 0 <= x, y <= m
    f = [[0] * (m + 1) for _ in range(m + 1)]
    for x in range(m + 1):
        for y in range(m + 1):
            mat = flint.fmpz_mat([
                [u[shift + i + j] * y - v[shift + i + j] * x + w[shift + i + j] for j in range(m)]
                for i in range(m)
            ])
            f[x][y] = int(mat.det())

    # 1D Newton-to-monomial transform helper (for list of length m+1)
    def newton_1d_to_mono(vals):
        diffs = list(vals)
        newt = [Fraction(diffs[0])]
        fact = 1
        for k in range(1, len(vals)):
            diffs = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
            fact *= k
            newt.append(Fraction(diffs[0], fact))
        coeffs = [Fraction(0)] * len(vals)
        basis = [Fraction(1)]
        for k in range(len(vals)):
            ck = newt[k]
            for j, bj in enumerate(basis):
                coeffs[j] += ck * bj
            new_b = [Fraction(0)] * (len(basis) + 1)
            for j, bj in enumerate(basis):
                new_b[j + 1] += bj
                new_b[j] -= k * bj
            basis = new_b
        return coeffs

    # Transform along y first for each x
    fy = [newton_1d_to_mono(f[x]) for x in range(m + 1)]
    # Transform along x for each power b of Y
    C = [[0] * (m + 1) for _ in range(m + 1)]
    for b in range(m + 1):
        col = [fy[x][b] for x in range(m + 1)]
        mono_x = newton_1d_to_mono(col)
        for a in range(m + 1):
            assert mono_x[a].denominator == 1
            C[a][b] = int(mono_x[a].numerator)
    return C


def run_t2_1():
    print("==============================================================================================================")
    print("EXPERIMENT T2-1: APTEKAREV SIMULTANEOUS (gamma, delta) INTEGER HANKEL H_m(gamma, delta) CONTENT & HEIGHT")
    print("==============================================================================================================")
    u, v, w = generate_aptekarev_uvw(45)
    print(f"{'m':>2} {'deg':>3} | {'log(cont)/m^2':>13} {'log(H_raw)/m^2':>14} {'log(H_prim)/m^2':>15} | {'log|val_raw|/m^2':>16} {'log|val_prim|/m^2':>17} | {'ratio(-v/h)':>11} {'t(s)':>5}")
    print("-" * 124)

    for m in [2, 3, 4, 5, 6, 7, 8, 9, 10]:
        t0 = time.time()
        C = bivariate_det_coeffs(u, v, w, m, shift=0)
        cont = 0
        max_raw = 0
        tot_deg = 0
        for a in range(m + 1):
            for b in range(m + 1):
                val_c = abs(C[a][b])
                if val_c:
                    cont = math.gcd(cont, val_c)
                    if val_c > max_raw:
                        max_raw = val_c
                    if a + b > tot_deg:
                        tot_deg = a + b
        max_prim = max_raw // cont

        # Evaluate raw det directly via mpmath
        M_mp = mp.matrix([[mp.mpf(u[i + j]) * DELTA_MP - mp.mpf(v[i + j]) * GAMMA_MP + mp.mpf(w[i + j]) for j in range(m)] for i in range(m)])
        val_raw = abs(mp.det(M_mp))
        val_prim = val_raw / mp.mpf(cont)

        lc = math.log(cont) / (m * m) if cont > 1 else 0.0
        lhr = math.log(max_raw) / (m * m)
        lhp = math.log(max_prim) / (m * m)
        lvr = float(mp.log(val_raw)) / (m * m)
        lvp = float(mp.log(val_prim)) / (m * m)
        dt = time.time() - t0
        print(f"{m:>2} {tot_deg:>3} | {lc:>13.4f} {lhr:>14.4f} {lhp:>15.4f} | {lvr:>16.4f} {lvp:>17.4f} | {-lvp/lhp:>11.4f} {dt:>5.2f}")


if __name__ == "__main__":
    run_t2_1()
