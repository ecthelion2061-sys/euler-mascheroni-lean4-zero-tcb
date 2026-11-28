"""
Phase 1 — Experiment T1-4:
3D Compact-Support Pure Sondow Kernel K_3(x,y,z) = 1 / ((1-xyz)(-ln(xyz))) on [0,1]^3
======================================================================================
Exact closed form:
  F(A,B,C) = iiint_{[0,1]^3} x^{A-1} y^{B-1} z^{C-1} / ((1-xyz)(-ln(xyz))) dx dy dz
  - A=B=C:      (1/2)*(zeta(2) - H_{A-1}^{(2)})
  - A=B != C:   (gamma - H_{A-1})/(C-A) + ln((C-1)!/(A-1)!)/(C-A)^2
  - distinct:   sum_{cyc} ln((A-1)!) / ((B-A)(C-A))

1. Numerically verify F(A,B,C) against direct 1D/3D mpmath integration to 30 digits!
2. Compute exact 180-digit continuous L^2([0,1]^3) projection Phi_{3D, L2}(d)
   with ALL pi(d) prime logs killed AND coeff_{zeta(2)} = 0 AND coeff_gamma = 1,
   compared against denominator d_d^2 ~ e^{2d} (need log(Phi)/d < -2.0)!
3. Also test exact L^2-metric LLL on the symmetric 3D integer lattice (d = 4, 6, 8, 10)
   to see if d_d^2 * ||P||_{L2} beats 2D Sondow!
"""

import math
import sys
import time
from fractions import Fraction
import mpmath as mp
import flint

sys.stdout.reconfigure(encoding="utf-8")
mp.mp.dps = 180
GAMMA_MP = mp.euler
ZETA2_MP = mp.pi**2 / 6


def primes_up_to(N):
    sieve = [True] * (N + 1)
    sieve[0] = sieve[1] = False
    for p in range(2, int(N**0.5) + 1):
        if sieve[p]:
            for k in range(p * p, N + 1, p):
                sieve[k] = False
    return [p for p, ok in enumerate(sieve) if ok]


def v_p_fact(n, p):
    s = 0
    while n >= p:
        n //= p
        s += n
    return s


def lcm_upto(N):
    ans = 1
    for k in range(2, N + 1):
        ans = math.lcm(ans, k)
    return ans


def F3_exact(A, B, C, primes, H1, H2):
    """
    Returns (rat_coeff, gamma_coeff, zeta2_coeff, log_dict) as exact Fractions
    for F(A,B,C) with A,B,C >= 1.
    """
    s = sorted([A, B, C])
    A, B, C = s[0], s[1], s[2]
    logs = {}
    if A == B == C:
        return -Fraction(1, 2) * H2[A - 1], Fraction(0), Fraction(1, 2), logs
    elif A == B or B == C:
        if A == B:
            eq, diff = A, C
        else:
            eq, diff = B, A
        denom = diff - eq
        g_c = Fraction(1, denom)
        r_c = -H1[eq - 1] / denom
        mmax = max(eq, diff) - 1
        for p in primes:
            if p > mmax:
                break
            v = v_p_fact(diff - 1, p) - v_p_fact(eq - 1, p)
            if v != 0:
                logs[p] = Fraction(v, denom * denom)
        return r_c, g_c, Fraction(0), logs
    else:
        mmax = C - 1
        dA = (B - A) * (C - A)
        dB = (A - B) * (C - B)
        dC = (A - C) * (B - C)
        for p in primes:
            if p > mmax:
                break
            v = (Fraction(v_p_fact(A - 1, p), dA)
                 + Fraction(v_p_fact(B - 1, p), dB)
                 + Fraction(v_p_fact(C - 1, p), dC))
            if v != 0:
                logs[p] = v
        return Fraction(0), Fraction(0), Fraction(0), logs


def verify_F3_numerically():
    print("================ VERIFYING F(A,B,C) CLOSED FORM VS DIRECT INTEGRAL ================")
    mp.mp.dps = 45
    ps = primes_up_to(20)
    H1 = [Fraction(0)] * 20
    H2 = [Fraction(0)] * 20
    for k in range(1, 20):
        H1[k] = H1[k - 1] + Fraction(1, k)
        H2[k] = H2[k - 1] + Fraction(1, k * k)

    test_cases = [(1, 1, 1), (2, 2, 2), (1, 1, 2), (1, 1, 4), (3, 3, 1), (1, 2, 3), (2, 4, 7)]
    for A0, B0, C0 in test_cases:
        A, B, C = sorted([A0, B0, C0])
        rc, gc, zc, ld = F3_exact(A, B, C, ps, H1, H2)
        val_exact = (mp.mpf(rc.numerator) / rc.denominator
                     + (mp.mpf(gc.numerator) / gc.denominator) * mp.euler
                     + (mp.mpf(zc.numerator) / zc.denominator) * (mp.pi**2 / 6))
        for p, v in ld.items():
            val_exact += (mp.mpf(v.numerator) / v.denominator) * mp.log(p)
        # Numerical check via sum_{k=0}^inf int_0^inf 1/((k+t+A)(k+t+B)(k+t+C)) dt
        # Wait: integrate t first! Or integrate u = xyz via exact 1D integral:
        # Actually int_0^inf sum_{k>=0} = int_0^1 u^0 ... easier: use Hurwitz / digamma integral over t in [0, inf)!
        # Direct sum of int_0^1 int_0^1 int_0^1: transform t in [0, inf) via t = u/(1-u)
        def integrand_u(u):
            # Substitute t = u / (1-u), dt = du / (1-u)^2
            if u == 1:
                return mp.mpf("0.5") if (A == B or B == C) else mp.mpf(0)
            t = u / (1 - u)
            jac = 1 / (1 - u)**2
            if A == B == C:
                val = -mp.mpf("0.5") * mp.psi(2, t + A)
            elif A == B:
                # psi(0, t+C) - psi(0, t+A) = sum_{j=A}^{C-1} 1/(t+j)
                diff_psi = sum(1 / (t + j) for j in range(A, C))
                val = mp.psi(1, t + A) / (C - A) - diff_psi / (C - A)**2
            elif B == C:
                diff_psi = sum(1 / (t + j) for j in range(A, B))
                val = -mp.psi(1, t + B) / (B - A) + diff_psi / (B - A)**2
            else:
                # sum_{k=0}^inf 1/((k+t+A)(k+t+B)(k+t+C)) = (psi(t+B)-psi(t+A))/((B-A)(C-A)) ...
                # Better: express via finite sums of 1/(t+j):
                # 1/((B-A)(C-A)) * (-psi(t+A)) + 1/((A-B)(C-B)) * (-psi(t+B)) + 1/((A-C)(B-C)) * (-psi(t+C))
                # = (psi(t+B)-psi(t+A))/((B-A)(C-B)) - (psi(t+C)-psi(t+A))/((C-A)(C-B))  Wait:
                # Let d1 = psi(t+B)-psi(t+A), d2 = psi(t+C)-psi(t+A); coeff of psi(t+A) is -cB-cC:
                dBA = sum(1 / (t + j) for j in range(A, B))
                dCA = sum(1 / (t + j) for j in range(A, C))
                val = -(dBA / ((A - B) * (C - B)) + dCA / ((A - C) * (B - C)))
            return val * jac
        val_num = mp.quad(integrand_u, [0, mp.mpf("0.5"), mp.mpf("0.9"), mp.mpf("0.99"), 1])
        err = abs(val_exact - val_num)
        print(f"  F({A},{B},{C}): exact={mp.nstr(val_exact, 20)}, err={mp.nstr(err, 4)}")
        assert err < mp.mpf("1e-25")
    mp.mp.dps = 180


def shifted_legendre_coeffs(d):
    P = []
    for k in range(d + 1):
        row = [0] * (d + 1)
        for j in range(k + 1):
            row[j] = ((-1) ** (k + j)) * math.comb(k, j) * math.comb(k + j, j)
        P.append(row)
    return P


def run_3d_continuous_l2():
    print("\n================ 3D PURE SONDOW: 180-DIGIT CONTINUOUS L^2([0,1]^3) PROJECTION ================")
    print("Minimize ||P||_L2 on S_3-symmetric polynomials bideg<=(d,d,d) s.t. coeff_{ln p}=0, coeff_{zeta(2)}=0, coeff_gamma=1.")
    print("Compare log(Phi_3D)/d vs log(d_d^2)/d ~ +2.000! (Need log(Phi_3D)/d < -2.000!)")
    print(f"{'d':>3} {'M_sym':>5} {'K+1':>4} | {'log(Phi_nolog)':>14} {'per_d':>8} | {'log(Phi_3D)':>12} {'per_d':>8} | {'margin vs 2d':>12} | {'t(s)':>5}")
    print("-" * 96)

    H1 = [Fraction(0)] * 40
    H2 = [Fraction(0)] * 40
    for k in range(1, 40):
        H1[k] = H1[k - 1] + Fraction(1, k)
        H2[k] = H2[k - 1] + Fraction(1, k * k)

    for d in [2, 4, 6, 8, 10, 12, 14, 16]:
        t0 = time.time()
        ps = primes_up_to(d)
        K = len(ps)
        n = d + 1
        P_int = shifted_legendre_coeffs(d)
        # Orthonormal 1D Legendre matrix P_mp[k, j] = coeff of x^j in sqrt(2k+1) P_k(x)
        P_mp = [[mp.mpf(0)] * n for _ in range(n)]
        for k in range(n):
            sc = mp.sqrt(2 * k + 1)
            for j in range(k + 1):
                P_mp[k][j] = mp.mpf(P_int[k][j]) * sc

        # S_3-symmetric orthonormal basis: triples 0 <= i <= j <= k <= d
        # Norm of sum over distinct perms of P_i(x) P_j(y) P_k(z):
        # if i=j=k: mult=1, norm=1
        # if 2 equal: 3 terms, norm=sqrt(3)
        # if all distinct: 6 terms, norm=sqrt(6)
        triples = []
        for i in range(n):
            for j in range(i, n):
                for k in range(j, n):
                    triples.append((i, j, k))
        M_sym = len(triples)

        # Evaluate each functional (gamma, zeta2, ln p) on each S_3-orthonormal basis function!
        # Wait: by symmetry, if we evaluate a symmetric tensor T[a,b,c] on basis (i,j,k):
        # First transform T along axis 0, then axis 1, then axis 2 using P_mp (O(n^4) per functional, tiny for d<=16!).
        def transform_3d_tensor(T):
            # T is n x n x n list
            # Axis 0: T1[i][b][c] = sum_a P_mp[i][a] * T[a][b][c]
            T1 = [[[mp.mpf(0)] * n for _ in range(n)] for _ in range(n)]
            for i in range(n):
                row = P_mp[i]
                for b in range(n):
                    for c in range(n):
                        s = mp.mpf(0)
                        for a in range(i + 1):
                            v = T[a][b][c]
                            if v:
                                s += row[a] * v
                        T1[i][b][c] = s
            # Axis 1: T2[i][j][c] = sum_b P_mp[j][b] * T1[i][b][c]
            T2 = [[[mp.mpf(0)] * n for _ in range(n)] for _ in range(n)]
            for i in range(n):
                for j in range(i, n):
                    row = P_mp[j]
                    for c in range(n):
                        s = mp.mpf(0)
                        for b in range(j + 1):
                            v = T1[i][b][c]
                            if v:
                                s += row[b] * v
                        T2[i][j][c] = s
            # Axis 2: only need i <= j <= k!
            vec = []
            sqrt3 = mp.sqrt(3)
            sqrt6 = mp.sqrt(6)
            for i, j, k in triples:
                row = P_mp[k]
                s = mp.mpf(0)
                for c in range(k + 1):
                    v = T2[i][j][c]
                    if v:
                        s += row[c] * v
                if i == j == k:
                    vec.append(s)
                elif i == j or j == k:
                    vec.append(s * sqrt3)
                else:
                    vec.append(s * sqrt6)
            return vec

        p_idx = {p: idx for idx, p in enumerate(ps)}
        G_T = [[[mp.mpf(0)] * n for _ in range(n)] for _ in range(n)]
        Z_T = [[[mp.mpf(0)] * n for _ in range(n)] for _ in range(n)]
        L_Ts = [[[[mp.mpf(0)] * n for _ in range(n)] for _ in range(n)] for _ in range(K)]

        for a in range(n):
            for b in range(n):
                for c in range(n):
                    _, gc, zc, ld = F3_exact(a + 1, b + 1, c + 1, ps, H1, H2)
                    if gc != 0:
                        G_T[a][b][c] = mp.mpf(gc.numerator) / gc.denominator
                    if zc != 0:
                        Z_T[a][b][c] = mp.mpf(zc.numerator) / zc.denominator
                    for p, v in ld.items():
                        L_Ts[p_idx[p]][a][b][c] = mp.mpf(v.numerator) / v.denominator

        g_vec = transform_3d_tensor(G_T)
        z_vec = transform_3d_tensor(Z_T)
        C_vecs = [z_vec] + [transform_3d_tensor(L_Ts[idx]) for idx in range(K)]

        def dot(u, v):
            s = mp.mpf(0)
            for x, y in zip(u, v):
                s += x * y
            return s

        # No-log (only killing zeta(2)):
        z_nrm = mp.sqrt(dot(z_vec, z_vec))
        z_unit = [x / z_nrm for x in z_vec]
        g_nolog = list(g_vec)
        proj = dot(g_nolog, z_unit)
        for idx in range(M_sym):
            g_nolog[idx] -= proj * z_unit[idx]
        phi_nolog = 1 / mp.sqrt(dot(g_nolog, g_nolog))

        # Full constraints (zeta(2) + all pi(d) prime logs) via re-orthogonalized Gram-Schmidt
        ortho = []
        for v in C_vecs:
            w = list(v)
            for q in ortho:
                pr = dot(w, q)
                for idx in range(M_sym):
                    w[idx] -= pr * q[idx]
            for q in ortho:
                pr = dot(w, q)
                for idx in range(M_sym):
                    w[idx] -= pr * q[idx]
            nrm = mp.sqrt(dot(w, w))
            if nrm > mp.mpf("1e-100"):
                ortho.append([x / nrm for x in w])

        g_perp = list(g_vec)
        for q in ortho:
            pr = dot(g_perp, q)
            for idx in range(M_sym):
                g_perp[idx] -= pr * q[idx]
        for q in ortho:
            pr = dot(g_perp, q)
            for idx in range(M_sym):
                g_perp[idx] -= pr * q[idx]
        phi_3d = 1 / mp.sqrt(dot(g_perp, g_perp))

        l_nl = float(mp.log(phi_nolog))
        l_3d = float(mp.log(phi_3d))
        dt = time.time() - t0
        print(f"{d:>3} {M_sym:>5} {K+1:>4} | {l_nl:>14.4f} {l_nl/d:>8.4f} | {l_3d:>12.4f} {l_3d/d:>8.4f} | {l_3d/d + 2.0:>+12.4f} | {dt:>5.2f}")


if __name__ == "__main__":
    verify_F3_numerically()
    run_3d_continuous_l2()
