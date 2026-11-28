import math
import sys
import time
from fractions import Fraction
import mpmath as mp
import flint

sys.stdout.reconfigure(encoding="utf-8")
mp.mp.dps = 180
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


def bernstein_sup_log(d, r, s):
    # max_{[0,1]^2} x^r (1-x)^{d-r} y^s (1-y)^{d-s}
    def one_d(d, k):
        if k == 0 or k == d:
            return 0.0
        p = k / d
        return k * math.log(p) + (d - k) * math.log(1.0 - p)
    return one_d(d, r) + one_d(d, s)


def weighted_lll_kernel(rows_int, weights_int, M):
    """
    Find vectors u in Z^M with A u = 0 minimizing sum (weights_int[i] * u[i])^2
    via LLL on [ diag(weights_int) | W * A^T ]!
    """
    K = len(rows_int)
    max_w = max(weights_int)
    max_a = max(max(abs(x) for x in row) for row in rows_int) if K > 0 else 1
    # Make W >> max_w * (M * max_a)^K
    bits = max(160, int(math.log2(max(2, max_w)) + K * (math.log2(max(2, max_a)) + math.log2(M)) + 160))
    W = 1 << bits
    aug = []
    for i in range(M):
        row = [0] * (M + K)
        row[i] = weights_int[i]
        for r in range(K):
            row[M + r] = W * rows_int[r][i]
        aug.append(row)
    mat = flint.fmpz_mat(aug)
    red = mat.lll()
    ker_vecs = []
    for i in range(M):
        if all(int(red[i, M + r]) == 0 for r in range(K)):
            u = []
            ok = True
            for j in range(M):
                v = int(red[i, j])
                assert v % weights_int[j] == 0
                u.append(v // weights_int[j])
            for r in range(K):
                assert sum(rows_int[r][j] * u[j] for j in range(M)) == 0
            ker_vecs.append(u)
    return ker_vecs


def run_d_sweep():
    print("================ WEIGHTED FULL/CENTRAL BERNSTEIN SONDOW PROBE (d=4..24) ================")
    print("NOTE: LLL NEVER sees gamma! It ONLY minimizes L1/L2 analytic bound subject to exact ln(p)=0!")
    for d in [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24]:
        t0 = time.time()
        H = [Fraction(0)] * (d + 5)
        for k in range(1, d + 5):
            H[k] = H[k - 1] + Fraction(1, k)
        ps = primes_up_to(d + 1)
        J_tab = [[sondow_J_exact(a, b, ps, H) for b in range(d + 1)] for a in range(d + 1)]
        lcm_d1 = 1
        for k in range(1, d + 2):
            lcm_d1 = math.lcm(lcm_d1, k)
        log_lcm = float(mp.log(lcm_d1))

        # Use a band of central Bernstein polynomials: r, s in [lo, hi] where sup is small
        # Wait: let's test [lo, hi] = [d//5, d - d//5] with WEIGHTED LLL using true sup-norm!
        # To keep M <= 150 for fast LLL at d=24, let's use ALL (r,s) with lo = d//4, hi = d - d//4
        # (at d=24: 13x13 = 169 -> fast, maybe 3s!)
        lo = d // 4
        hi = d - d // 4
        basis = [(r, s) for r in range(lo, hi + 1) for s in range(lo, hi + 1)]
        M = len(basis)

        rat_vec = []
        gam_vec = []
        log_mat = [[Fraction(0)] * M for _ in range(len(ps))]
        p_idx = {p: idx for idx, p in enumerate(ps)}
        sup_logs = []

        for col, (r, s) in enumerate(basis):
            sup_logs.append(bernstein_sup_log(d, r, s))
            rv = Fraction(0)
            gv = Fraction(0)
            for i in range(d - r + 1):
                ci = ((-1) ** i) * math.comb(d - r, i)
                a = r + i
                for j in range(d - s + 1):
                    cj = ((-1) ** j) * math.comb(d - s, j)
                    b = s + j
                    c = ci * cj
                    rp, gc, ldict = J_tab[a][b]
                    rv += c * rp
                    gv += c * gc
                    for p, lc in ldict.items():
                        log_mat[p_idx[p]][col] += c * lc
            rat_vec.append(rv)
            gam_vec.append(gv)

        # Integer weights proportional to max_{[0,1]^2} |B_{r,s}|!
        min_sl = min(sup_logs)
        weights_int = [max(1, int(round(1000.0 * math.exp(sl - min_sl)))) for sl in sup_logs]

        rows_int = []
        for row in log_mat:
            L = 1
            for x in row:
                L = math.lcm(L, x.denominator)
            rows_int.append([x.numerator * (L // x.denominator) for x in row])

        ker_vecs = weighted_lll_kernel(rows_int, weights_int, M)

        # Evaluate ALL nonzero (rat, gam) vectors in ker_vecs
        best_actual = None
        best_analytic = None
        n_nz = 0
        for u in ker_vecs:
            r_val = sum(u[i] * rat_vec[i] for i in range(M))
            g_val = sum(u[i] * gam_vec[i] for i in range(M))
            if g_val == 0 and r_val == 0:
                continue
            n_nz += 1
            L_den = math.lcm(r_val.denominator, g_val.denominator)
            # Note L_den ALWAYS divides lcm_d1! Check!
            assert lcm_d1 % L_den == 0, f"L_den={L_den} does not divide lcm(1..d+1)!"
            p_int = r_val.numerator * (L_den // r_val.denominator)
            q_int = g_val.numerator * (L_den // g_val.denominator)
            gg = math.gcd(abs(p_int), abs(q_int))
            p_int //= gg
            q_int //= gg
            if q_int == 0:
                continue
            # Actual value of primitive integer form |q*gamma + p|
            form_val = abs(mp.mpf(p_int) + mp.mpf(q_int) * GAMMA_MP)
            log_form = float(mp.log(form_val))
            log_q = float(mp.log(abs(q_int)))
            delta = -log_form / log_q if log_q > 0 else float("-inf")

            # RIGOROUS ANALYTIC UPPER BOUND on |L_den / gg * I(P)|:
            # |I(P)| <= sum_i |u_i| * sup|B_i| * gamma
            # Multiply by L_den / gg:
            scale_factor = mp.mpf(L_den) / gg
            l1_sup = mp.mpf(0)
            for i in range(M):
                if u[i] != 0:
                    l1_sup += abs(u[i]) * mp.exp(sup_logs[i])
            an_bound = scale_factor * l1_sup * GAMMA_MP
            log_an = float(mp.log(an_bound))

            rec = {
                "log_form": log_form,
                "log_an": log_an,
                "log_q": log_q,
                "delta": delta,
                "log_Lden": float(mp.log(L_den)),
                "max_u": max(abs(x) for x in u),
                "u": u,
            }
            if best_actual is None or log_form < best_actual["log_form"]:
                best_actual = rec
            if best_analytic is None or log_an < best_analytic["log_an"]:
                best_analytic = rec

        dt = time.time() - t0
        print(f"  d={d:2d} (M={M:3d}, #p={len(ps):2d}, nz={n_nz:2d}, lcm={log_lcm:5.2f}, {dt:4.1f}s):")
        if best_actual:
            print(
                f"    BEST ACTUAL:   log|q*g+p|={best_actual['log_form']:+8.3f} | "
                f"log(an_bnd)={best_actual['log_an']:+8.3f} | log|q|={best_actual['log_q']:+7.2f} | "
                f"delta={best_actual['delta']:+7.4f} | max|u|={best_actual['max_u']:.2e}"
            )
        if best_analytic and best_analytic is not best_actual:
            print(
                f"    BEST ANALYTIC: log|q*g+p|={best_analytic['log_form']:+8.3f} | "
                f"log(an_bnd)={best_analytic['log_an']:+8.3f} | log|q|={best_analytic['log_q']:+7.2f} | "
                f"delta={best_analytic['delta']:+7.4f} | max|u|={best_analytic['max_u']:.2e}"
            )


if __name__ == "__main__":
    run_d_sweep()
