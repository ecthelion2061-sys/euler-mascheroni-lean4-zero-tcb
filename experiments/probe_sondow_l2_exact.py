import math
import sys
import time
from fractions import Fraction
import mpmath as mp

sys.stdout.reconfigure(encoding="utf-8")
mp.mp.dps = 180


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


def v_p_int(n, p):
    s = 0
    while n % p == 0:
        n //= p
        s += 1
    return s


def sondow_J_exact(a, b, primes, H):
    logs = {}
    if a == b:
        for p in primes:
            if p > a + 1:
                break
            vp = v_p_int(a + 1, p)
            if vp:
                logs[p] = Fraction(vp, 1)
        return -H[a], Fraction(1), logs
    elif b == a + 1:
        for p in primes:
            if p > a + 1:
                break
            vp = v_p_int(a + 1, p)
            if vp:
                logs[p] = Fraction(-vp, 1)
        return H[a + 1], Fraction(-1), logs
    else:
        s = a - b
        mmax = max(a + 1, b)
        for p in primes:
            if p > mmax:
                break
            va1 = v_p_fact(a + 1, p)
            va = v_p_fact(a, p)
            vb = v_p_fact(b, p)
            c = Fraction(va1 - vb, s + 1) - Fraction(va - vb, s)
            if c != 0:
                logs[p] = c
        return Fraction(0), Fraction(0), logs


def shifted_legendre_coeffs(d):
    """
    Exact integer coefficients of shifted Legendre polynomials P_k(x) = sum_{j=0}^k (-1)^{k+j} C(k,j) C(k+j,j) x^j
    Note: int_0^1 P_k(x)^2 dx = 1 / (2k + 1), so orthonormal basis is sqrt(2k+1) * P_k(x).
    """
    P = []
    for k in range(d + 1):
        row = [0] * (d + 1)
        for j in range(k + 1):
            row[j] = ((-1) ** (k + j)) * math.comb(k, j) * math.comb(k + j, j)
        P.append(row)
    return P


def run_l2_exact():
    print("================ EXACT 180-DIGIT L2([0,1]^2) PROJECTION OF SONDOW LOG-KILLING (d=4..40) ================")
    print("Phi_L2(d) = min { ||P||_L2 : bideg(P)<=d, coeff_{ln p}(I(P))=0 forall p<=d+1, coeff_gamma(I(P))=1 }")
    print("Note: ||P||_L2 <= ||P||_Linf <= (d+1)^2 ||P||_L2. Compare -log(Phi_L2) vs log(lcm(1..d+1)) ~ d !")
    print("CRITICAL: For integer P with |I(P)| * d_{d+1} -> 0, we need sup|P| < e^{-d}, so if |q| >= 1,")
    print("          a NECESSARY condition is Phi_L2(d) << e^{-d} (i.e. log(Phi_L2)/d < -1.0)!")
    H = [Fraction(0)] * 100
    for k in range(1, 100):
        H[k] = H[k - 1] + Fraction(1, k)

    for d in [4, 6, 8, 10, 12, 16, 20, 24, 28, 32, 36]:
        t0 = time.time()
        ps = primes_up_to(d + 1)
        K = len(ps)
        P_int = shifted_legendre_coeffs(d)
        # Precompute J_gam, J_log as exact mpfs (or Fractions -> mpf after transform? Transform exact in int/Fraction?
        # Even faster: convert P_int to mp.matrix and do exact 180-digit matrix mult!)
        n = d + 1
        P_mp = mp.matrix(n, n)
        for k in range(n):
            scale = mp.sqrt(2 * k + 1)
            for j in range(k + 1):
                P_mp[k, j] = mp.mpf(P_int[k][j]) * scale

        # Build G_mono (n x n) and L_mono[p_i] (n x n) in 180-digit mpf
        G_mono = mp.matrix(n, n)
        L_monos = [mp.matrix(n, n) for _ in range(K)]
        p_idx = {p: idx for idx, p in enumerate(ps)}
        for a in range(n):
            for b in range(n):
                _, gc, ldict = sondow_J_exact(a, b, ps, H)
                if gc != 0:
                    G_mono[a, b] = mp.mpf(gc.numerator) / gc.denominator
                for p, val in ldict.items():
                    L_monos[p_idx[p]][a, b] = mp.mpf(val.numerator) / val.denominator

        # Orthonormal Legendre coords: M_leg = P_mp * M_mono * P_mp.T
        P_mp_T = P_mp.T
        G_leg = P_mp * G_mono * P_mp_T
        g_vec = [G_leg[i, j] for i in range(n) for j in range(n)]
        N = n * n

        L_vecs = []
        for p_i in range(K):
            M_leg = P_mp * L_monos[p_i] * P_mp_T
            L_vecs.append([M_leg[i, j] for i in range(n) for j in range(n)])

        # Compute Gram-Schmidt orthonormal basis of span(L_vecs) in 180-digit precision!
        def dot(u, v):
            s = mp.mpf(0)
            for x, y in zip(u, v):
                s += x * y
            return s

        ortho = []
        for v in L_vecs:
            w = list(v)
            for q in ortho:
                proj = dot(w, q)
                for idx in range(N):
                    w[idx] -= proj * q[idx]
            # Re-orthogonalize once for 180-digit accuracy
            for q in ortho:
                proj = dot(w, q)
                for idx in range(N):
                    w[idx] -= proj * q[idx]
            nrm = mp.sqrt(dot(w, w))
            if nrm > mp.mpf("1e-120"):
                ortho.append([x / nrm for x in w])

        # Project g_vec onto orthogonal complement of ortho
        g_norm_sq = dot(g_vec, g_vec)
        g_perp = list(g_vec)
        for q in ortho:
            proj = dot(g_perp, q)
            for idx in range(N):
                g_perp[idx] -= proj * q[idx]
        for q in ortho:
            proj = dot(g_perp, q)
            for idx in range(N):
                g_perp[idx] -= proj * q[idx]
        gp_norm_sq = dot(g_perp, g_perp)

        lphi_nl = -0.5 * float(mp.log(g_norm_sq))
        lphi = -0.5 * float(mp.log(gp_norm_sq))
        dt = time.time() - t0
        print(
            f"  d={d:2d} (#p={K:2d}, {dt:4.1f}s) | "
            f"NO-LOG: log(Phi_nl)={lphi_nl:+9.3f} (/d={lphi_nl/d:+6.3f}) | "
            f"LOG-KILLED: log(Phi)={lphi:+9.3f} | /d={lphi/d:+6.3f} | /d^(2/3)={lphi/(d**(2/3)):+6.3f} | /sqrt(d)={lphi/math.sqrt(d):+6.3f}"
        )


if __name__ == "__main__":
    run_l2_exact()
