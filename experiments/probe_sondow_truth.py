import math
import sys
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
import mpmath as mp

sys.stdout.reconfigure(encoding="utf-8")
mp.mp.dps = 120
GAMMA_MP = mp.euler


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


def sondow_J_float(a, b, primes, H):
    logs = {}
    if a == b:
        for p in primes:
            if p > a + 1:
                break
            vp = v_p_int(a + 1, p)
            if vp:
                logs[p] = float(vp)
        return -H[a], 1.0, logs
    elif b == a + 1:
        for p in primes:
            if p > a + 1:
                break
            vp = v_p_int(a + 1, p)
            if vp:
                logs[p] = float(-vp)
        return H[a + 1], -1.0, logs
    else:
        s = a - b
        mmax = max(a + 1, b)
        for p in primes:
            if p > mmax:
                break
            va1 = v_p_fact(a + 1, p)
            va = v_p_fact(a, p)
            vb = v_p_fact(b, p)
            c = (va1 - vb) / (s + 1) - (va - vb) / s
            if c != 0.0:
                logs[p] = c
        return 0.0, 0.0, logs


def run_lp_test():
    """
    Test 1: Exact continuous LP for
      Phi(d) = min { t : |P(x_i, y_j)| <= t on grid of [0,1]^2, coeff_{ln p}(I(P)) = 0 for all p <= d+1, coeff_gamma(I(P)) = 1 }
    Use shifted Chebyshev polynomial basis T_a(2x-1) T_b(2y-1) for numerical stability!
    Wait: even simpler, let's check BOTH:
      (A) Real LP: min sup_{[0,1]^2} |P| s.t. logs=0, gam=1
      (B) Real LP: min |I(P)| = |rat + gam*gamma|? No, we want to know if there exists ANY polynomial P of bidegree d
          with logs=0, gam=1, and sup_{[0,1]^2} |P| << 1 (so that |I(P)| <= gamma * Phi(d)!)!
    Wait: remember if P has gam = 1 (monic in gamma) and sup|P| = Phi(d), then:
      - If P has INTEGER coefficients (in monomial basis? Wait: if P in Z[x,y] has gam = q, then P/q has gam=1 and sup|P/q| >= Phi(d),
        so sup|P| >= |q| * Phi(d)!!).
      - WAIT A SECOND! Look at that inequality:
        If P in Z[x,y] has logs=0 and gam=q, then |I(P)| = |q*gamma + p/d_{d+1}| <= gamma * sup|P|.
        Meanwhile, by definition of Phi(d), sup|P| >= |q| * Phi(d)!
        Wait: that bounds sup|P| from BELOW by |q| * Phi(d), NOT from above!
        Even better: what is the MAXIMUM of |q| / sup|P| = 1 / Phi(d)!!
        Let's compute -log(Phi(d)) / d !!
        Remember:
        - If -log(Phi(d)) ~ c * d, then a polynomial with sup|P| <= 1 can have |q| up to e^{c * d}!
        - For Apéry/Beukers (zeta(2)): on [0,1]^2, the ratio |q_n| / sup|P_n| is ((sqrt(5)+1)/2)^{10n} = e^{4.812 n},
          and sup|P_n| = e^{-2.406 n}, |q_n| = e^{+2.406 n}!
        - For Sondow WITHOUT log-cancellation: P(x,y) = (x(1-x)y(1-y))^{d/2} has sup|P| = 4^{-d} = e^{-1.386 d} and |q| = C(d, d/2) ~ 2^d = e^{+0.693 d},
          so |q| / sup|P| ~ 8^d = e^{+2.079 d}!
        - WHAT DOES KILLING ALL ln(p) (p <= d+1) DO TO -log(Phi(d))?!
          Does -log(Phi(d)) STILL grow linearly like c * d, OR does it drop to O(d / log d) or O(sqrt(d)) or O(d^{2/3})?!
    """
    print("================ CONTINUOUS LP: Phi(d) = min sup_{[0,1]^2} |P(x,y)| s.t. logs=0, coeff_gamma=1 ================")
    print("Using shifted Chebyshev basis T_a(2x-1) T_b(2y-1) on Chebyshev-Lobatto grid (exact up to ~1% grid factor)")
    H = [0.0] * 100
    for k in range(1, 100):
        H[k] = H[k - 1] + 1.0 / k

    for d in [4, 6, 8, 10, 12, 14, 16, 18, 20, 24]:
        t0 = time.time()
        ps = primes_up_to(d + 1)
        # Precompute shifted Chebyshev T_k(2x-1) in monomial basis x^j
        # T_0(u)=1, T_1(u)=u=2x-1, T_{k+1}(u) = 2(2x-1)T_k - T_{k-1}
        T = [[0.0] * (d + 1) for _ in range(d + 1)]
        T[0][0] = 1.0
        if d >= 1:
            T[1][0] = -1.0
            T[1][1] = 2.0
        for k in range(1, d):
            for j in range(d + 1):
                T[k + 1][j] -= T[k - 1][j]
                T[k + 1][j] -= 2.0 * T[k][j]
                if j >= 1:
                    T[k + 1][j] += 4.0 * T[k][j - 1]

        # Precompute J_float(a, b)
        J_gam = np.zeros((d + 1, d + 1))
        J_log = np.zeros((len(ps), d + 1, d + 1))
        p_idx = {p: idx for idx, p in enumerate(ps)}
        for a in range(d + 1):
            for b in range(d + 1):
                _, gc, ldict = sondow_J_float(a, b, ps, H)
                J_gam[a, b] = gc
                for p, val in ldict.items():
                    J_log[p_idx[p], a, b] = val

        # Transform J_gam, J_log into Chebyshev basis: M_cheb = T @ M_mono @ T.T
        Tmat = np.array(T)
        G_cheb = Tmat @ J_gam @ Tmat.T
        L_cheb = np.einsum("ia,pab,jb->pij", Tmat, J_log, Tmat)

        # Variables: c_{i,j} (0<=i,j<=d), plus t >= 0 (index N = (d+1)^2)
        N = (d + 1) ** 2
        # Grid points: Chebyshev-Lobatto nodes on [0, 1], G_pts = max(d+4, 16)
        G_pts = min(24, max(d + 4, 14))
        theta = np.linspace(0, np.pi, G_pts)
        # T_k(cos(theta)) = cos(k * theta)
        Tk_grid = np.cos(np.outer(np.arange(d + 1), theta))  # (d+1, G_pts)
        # Build evaluation matrix E of shape (G_pts^2, N): E[(u,v), (i,j)] = Tk_grid[i, u] * Tk_grid[j, v]
        E = np.einsum("iu,jv->uvij", Tk_grid, Tk_grid).reshape(G_pts * G_pts, N)

        # Inequalities: E c - t <= 0 and -E c - t <= 0
        m_ineq = E.shape[0]
        A_ub = np.vstack([
            np.hstack([E, -np.ones((m_ineq, 1))]),
            np.hstack([-E, -np.ones((m_ineq, 1))]),
        ])
        b_ub = np.zeros(2 * m_ineq)

        # Equalities: L_cheb . c = 0 (len(ps) rows), G_cheb . c = 1 (1 row)
        A_eq = np.zeros((len(ps) + 1, N + 1))
        for p_i in range(len(ps)):
            A_eq[p_i, :N] = L_cheb[p_i].ravel()
        A_eq[len(ps), :N] = G_cheb.ravel()
        b_eq = np.zeros(len(ps) + 1)
        b_eq[len(ps)] = 1.0

        c_obj = np.zeros(N + 1)
        c_obj[N] = 1.0
        bounds = [(None, None)] * N + [(0, None)]

        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        # Also solve WITHOUT log constraints for comparison!
        res_nolog = linprog(
            c_obj, A_ub=A_ub, b_ub=b_ub,
            A_eq=A_eq[len(ps):, :], b_eq=b_eq[len(ps):],
            bounds=bounds, method="highs"
        )
        dt = time.time() - t0
        phi = res.fun if res.success else float("nan")
        phi_nl = res_nolog.fun if res_nolog.success else float("nan")
        lphi = math.log(phi) if phi > 0 else float("nan")
        lphi_nl = math.log(phi_nl) if phi_nl > 0 else float("nan")
        print(
            f"  d={d:2d} (#p={len(ps):2d}, {dt:4.1f}s) | "
            f"NO-LOG: log(Phi_nl)={lphi_nl:+8.3f} (/d={lphi_nl/d:+6.3f}) | "
            f"LOG-KILLED: log(Phi)={lphi:+8.3f} (/d={lphi/d:+6.3f}, /d^(2/3)={lphi/(d**(2/3)):+6.3f}, /sqrt(d)={lphi/math.sqrt(d):+6.3f})"
        )


if __name__ == "__main__":
    run_lp_test()
