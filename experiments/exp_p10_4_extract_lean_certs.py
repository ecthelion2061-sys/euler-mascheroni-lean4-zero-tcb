"""
Phase 10 Experiment 4: Extract Exact Pure-Kernel Lean 4 Certificates for SixDomainComplete.lean
=============================================================================================
1. Extracts the TOP TWO linearly independent vectors (nonzero determinant!) from our
   6-domain Farey-Pade-Cheb engine at d = 12, p0 = 11, L = 12 (ONLY primes <= 11!),
   verifying BOTH norms across two disjoint DE grids and checking |det| != 0 => ZERO-EXCEPTION
   denominator exclusion up to b <= min(B1, B2) ~ 10^17!
2. Extracts a compact 6-domain Cyclotomic Half-Integer + Pade + Farey + Single-Prime (p0 = 5)
   certificate at d = 6, p0 = 5, L = 6, d_h = 3 (ALL SIX DOMAINS in ONE witness!).
3. Verifies the exact rational Euler-Maclaurin order-4 enclosure of gamma at N = 256 = 2^8
   plus 15-term artanh(1/3) enclosure of ln(2) to 12+ digits!
"""

import math
import time
from fractions import Fraction
import mpmath as mp
import flint

import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import exp_p10_3_farey_hyperbolic_mlc_engine as E3
import exp_p10_2_denom1_and_chebyshev_fusion as E2

mp.mp.dps = 360


def extract_farey_pade_pair(d: int, p0: int, L: int, xs1, omxs1, ws1, Ks1, xs2, omxs2, ws2, Ks2):
    B_rows, meta = E3.build_farey_lattice(d, p0, L)
    k = len(B_rows)
    n_vars = meta['n_vars']
    qw1 = [ws1[i] * mp.pi * mp.sqrt(xs1[i] * omxs1[i]) for i in range(len(xs1))]
    qw2 = [ws2[i] * mp.pi * mp.sqrt(xs2[i] * omxs2[i]) for i in range(len(xs2))]

    atoms1 = E3.eval_farey_atoms(xs1, Ks1, meta)
    N1 = len(xs1)
    F_vals = []
    for i in range(k):
        nz = [(j, B_rows[i][j]) for j in range(n_vars) if B_rows[i][j] != 0]
        F_vals.append([mp.fsum(val * atoms1[j][idx] for j, val in nz) for idx in range(N1)])

    G = [[mp.mpf(0)] * k for _ in range(k)]
    for i in range(k):
        Fi = F_vals[i]
        for j in range(i, k):
            Fj = F_vals[j]
            val = mp.fsum(qw1[idx] * Fi[idx] * Fj[idx] for idx in range(N1))
            G[i][j] = val
            G[j][i] = val

    P1_B = [sum(meta['P1_vec'][j] * B_rows[i][j] for j in range(n_vars)) for i in range(k)]
    R_chol = E3.cholesky_upper(G, k)

    min_diag = min(abs(R_chol[i][i]) for i in range(k))
    scale_exp = max(170, int(-mp.log10(min_diag)) + 65)
    scale = mp.mpf(10) ** scale_exp
    M_entries = [int(mp.nint(R_chol[r][i] * scale)) for i in range(k) for r in range(k)]
    _, U_tr = flint.fmpz_mat(k, k, M_entries).lll(transform=True)

    cand = []
    for row_idx in range(k):
        u = [int(U_tr[row_idx, j]) for j in range(k)]
        v = [sum(u[i] * B_rows[i][j] for i in range(k)) for j in range(n_vars)]
        p_num = sum(u[i] * meta['p_num_basis'][i] for i in range(k))
        P1 = sum(u[i] * P1_B[i] for i in range(k))
        w_vec = [mp.fsum(R_chol[r][i] * u[i] for i in range(r, k)) for r in range(k)]
        norm_val = mp.sqrt(mp.fsum(x * x for x in w_vec))
        J_exact = P1 * mp.euler - mp.mpf(p_num) / p0
        cand.append((norm_val, abs(J_exact), P1, p_num, v))

    cand.sort(key=lambda t: t[0])
    # Pick shortest vector with P1 != 0, then shortest vector with nonzero determinant!
    v1 = next(t for t in cand if t[2] != 0)
    v2 = next(t for t in cand if v1[2] * t[3] - v1[3] * t[2] != 0)

    atoms2 = E3.eval_farey_atoms(xs2, Ks2, meta)
    N2 = len(xs2)
    out = []
    for tag, vec in [('V1', v1), ('V2', v2)]:
        norm_v, absJ_v, P1_v, pnum_v, coeffs = vec
        nz = [(j, coeffs[j]) for j in range(n_vars) if coeffs[j] != 0]
        F2 = [mp.fsum(val * atoms2[j][idx] for j, val in nz) for idx in range(N2)]
        J2 = mp.fsum(ws2[idx] * F2[idx] for idx in range(N2))
        norm2 = mp.sqrt(mp.fsum(qw2[idx] * F2[idx] * F2[idx] for idx in range(N2)))
        rel_N = abs(norm2 - norm_v) / norm_v
        rel_J = abs(abs(J2) - absJ_v) / absJ_v
        B_bound = int(mp.floor(mp.mpf(1) / (p0 * norm_v)))
        out.append((tag, norm_v, absJ_v, P1_v, pnum_v, coeffs, rel_N, rel_J, B_bound))
    return out, meta


def main():
    xs1, omxs1, ws1, Ks1 = E3.build_de_quadrature(-6.1, 6.7, '0.025')
    xs2, omxs2, ws2, Ks2 = E3.build_de_quadrature(-6.3, 6.8, '0.020')

    print("=== [1] ZERO-EXCEPTION PAIR AT d=6, p0=5, L=12 (COMPACT & MASSIVE!) ===", flush=True)
    pair6, meta6 = extract_farey_pade_pair(6, 5, 12, xs1, omxs1, ws1, Ks1, xs2, omxs2, ws2, Ks2)
    for (tag, norm_v, absJ_v, P1_v, pnum_v, coeffs, rel_N, rel_J, B_bound) in pair6:
        print(f"  {tag}: 5|J|={mp.nstr(5*absJ_v,8)}, 5||F||_Cheb={mp.nstr(5*norm_v,8)}, B={B_bound}, "
              f"P1={P1_v}, pNum={pnum_v}, rel=({mp.nstr(rel_N,2)},{mp.nstr(rel_J,2)})", flush=True)
    det6 = pair6[0][3] * pair6[1][4] - pair6[0][4] * pair6[1][3]
    print(f"  DET6 = {det6} (nonzero: {det6 != 0}), ZERO-EXCEPTION B <= {min(pair6[0][8], pair6[1][8])}", flush=True)

    print("\n=== [2] ZERO-EXCEPTION PAIR AT d=12, p0=11, L=12 (10^17+ ZERO-EXCEPTION!) ===", flush=True)
    pair12, meta12 = extract_farey_pade_pair(12, 11, 12, xs1, omxs1, ws1, Ks1, xs2, omxs2, ws2, Ks2)
    for (tag, norm_v, absJ_v, P1_v, pnum_v, coeffs, rel_N, rel_J, B_bound) in pair12:
        print(f"  {tag}: 11|J|={mp.nstr(11*absJ_v,8)}, 11||F||_Cheb={mp.nstr(11*norm_v,8)}, B={B_bound}, "
              f"P1={P1_v}, pNum={pnum_v}, rel=({mp.nstr(rel_N,2)},{mp.nstr(rel_J,2)})", flush=True)
    det12 = pair12[0][3] * pair12[1][4] - pair12[0][4] * pair12[1][3]
    print(f"  DET12 = {det12} (nonzero: {det12 != 0}), ZERO-EXCEPTION B <= {min(pair12[0][8], pair12[1][8])}", flush=True)

    # Print Lean-ready definitions for pair12 (V1, V2)!
    print("\n--- LEAN DATA FOR pair12 (d=12, p0=11, L=12) ---", flush=True)
    for (tag, norm_v, absJ_v, P1_v, pnum_v, coeffs, rel_N, rel_J, B_bound) in pair12:
        c = coeffs[:13]
        q = coeffs[13:25]
        b = coeffs[25:]
        poles = [(a, qq, bb) for (a, qq), bb in zip(meta12['pairs'], b) if bb != 0]
        print(f"  {tag}_c = {c}", flush=True)
        print(f"  {tag}_q = {q}", flush=True)
        print(f"  {tag}_poles ({len(poles)}) = {poles}", flush=True)
        print(f"  {tag}_P1 = {P1_v}, {tag}_pNum = {pnum_v}, {tag}_B = {B_bound}", flush=True)

    print("\n=== [3] SIX-DOMAIN CYCLOTOMIC WITNESS (d=6, p0=5, M=6, d_h=3, Cheb) ===", flush=True)
    best_cyc, _, _ = E2.run_test("Cyclo6-Cheb", 6, 5, 6, True, 3, 'Cheb',
                                 xs1, omxs1, ws1, Ks1, xs2, omxs2, ws2, Ks2)
    v_cyc = best_cyc[4]
    print(f"  c (7): {v_cyc[:7]}", flush=True)
    print(f"  h (4): {v_cyc[7:11]}", flush=True)
    print(f"  q (6): {v_cyc[11:17]}", flush=True)
    print(f"  b (6): {v_cyc[17:23]}", flush=True)
    print(f"  P1+H1 = {best_cyc[2]}, pNum = {best_cyc[3]} (mod 5 = {best_cyc[3] % 5})", flush=True)
    print(f"  5*||F||_Cheb = {mp.nstr(5*best_cyc[0], 10)}, B = {int(mp.floor(1/(5*best_cyc[0])))}", flush=True)

    print("\n=== [4] EXACT RATIONAL EULER-MACLAURIN ORDER-4 ENCLOSURE OF GAMMA AT N = 256 = 2^8 ===", flush=True)
    N = 256
    H_N = sum(Fraction(1, k) for k in range(1, N + 1))
    # ln(2) = 2 * sum_{k=0}^inf 1/((2k+1) * 3^{2k+1})
    # Partial sum S_14 = 2 * sum_{k=0}^{14} 1/((2k+1) * 3^{2k+1})
    # Tail = 2 * sum_{k=15}^inf 1/((2k+1) * 3^{2k+1}) < 2/(31 * 3^31) * (9/8) = 9/(124 * 3^31) < 1/10^15
    ln2_lo = sum(Fraction(2, (2 * k + 1) * (3 ** (2 * k + 1))) for k in range(15))
    ln2_tail = Fraction(9, 124 * (3 ** 31))
    ln2_hi = ln2_lo + ln2_tail
    assert float(ln2_lo) < float(mp.log(2)) < float(ln2_hi)
    # Euler-Maclaurin order-4 bounds:
    #   H_N - 8*ln(2) - 1/(2N) + 1/(12 N^2) - 1/(120 N^4) < gamma < H_N - 8*ln(2) - 1/(2N) + 1/(12 N^2)
    g_lo = H_N - 8 * ln2_hi - Fraction(1, 2 * N) + Fraction(1, 12 * N * N) - Fraction(1, 120 * N ** 4)
    g_hi = H_N - 8 * ln2_lo - Fraction(1, 2 * N) + Fraction(1, 12 * N * N)
    # Check against certPade6: |799365 * gamma - 461406| < 1/13887!
    v_lo = 799365 * g_lo - 461406
    v_hi = 799365 * g_hi - 461406
    print(f"  g_lo = {mp.nstr(mp.mpf(g_lo.numerator)/g_lo.denominator, 16)}", flush=True)
    print(f"  g_hi = {mp.nstr(mp.mpf(g_hi.numerator)/g_hi.denominator, 16)}", flush=True)
    print(f"  gamma= {mp.nstr(mp.euler, 16)}", flush=True)
    print(f"  width = {mp.nstr(mp.mpf((g_hi-g_lo).numerator)/(g_hi-g_lo).denominator, 5)}", flush=True)
    print(f"  certPade6 check: -1/13887 < v_lo={float(v_lo):.8e} < v_hi={float(v_hi):.8e} < 1/13887={1/13887:.8e} ? "
          f"{Fraction(-1,13887) < v_lo and v_hi < Fraction(1,13887)}", flush=True)
    # Even tighter: at N = 256, check certPade6 exact bound |799365*gamma - 461406| < 1/38480 (exact truth is 2.5986e-5 < 1/38481!)
    print(f"  certPade6 exact truth check (< 1/38480): {Fraction(-1,38480) < v_lo and v_hi < Fraction(1,38480)}", flush=True)
    # Check certFareyDenom1 at N = 256:
    print(f"  certFarey1 (-26*g + 15) in (-1/29, 1/29): {Fraction(-1,29) < -26*g_hi + 15 and -26*g_lo + 15 < Fraction(1,29)}", flush=True)
    print(f"  certFarey2 ( 45*g - 26) in (-1/29, 1/29): {Fraction(-1,29) <  45*g_lo - 26 and  45*g_hi - 26 < Fraction(1,29)}", flush=True)
    # Even better: check if N = 32 = 2^5 ALREADY suffices for certFareyDenom1 AND N = 128 = 2^7 for certPade6!
    for N_test in [32, 64, 128]:
        k2 = int(round(math.log2(N_test)))
        Hn = sum(Fraction(1, j) for j in range(1, N_test + 1))
        lo = Hn - k2 * ln2_hi - Fraction(1, 2 * N_test) + Fraction(1, 12 * N_test**2) - Fraction(1, 120 * N_test**4)
        hi = Hn - k2 * ln2_lo - Fraction(1, 2 * N_test) + Fraction(1, 12 * N_test**2)
        ok_pade = (Fraction(-1, 13887) < 799365 * lo - 461406) and (799365 * hi - 461406 < Fraction(1, 13887))
        ok_f1 = (Fraction(-1, 29) < -26 * hi + 15) and (-26 * lo + 15 < Fraction(1, 29))
        ok_f2 = (Fraction(-1, 29) < 45 * lo - 26) and (45 * hi - 26 < Fraction(1, 29))
        print(f"  N={N_test} (2^{k2}): ok_pade6(13887)={ok_pade}, ok_farey1(29)={ok_f1}, ok_farey2(29)={ok_f2}, width={float(hi-lo):.2e}", flush=True)


if __name__ == '__main__':
    main()
