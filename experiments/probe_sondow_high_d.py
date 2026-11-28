import math
import sys
import time
from fractions import Fraction
import mpmath as mp
import flint

sys.stdout.reconfigure(encoding="utf-8")
mp.mp.dps = 220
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
    def one_d(d, k):
        if k == 0 or k == d:
            return 0.0
        p = k / d
        return k * math.log(p) + (d - k) * math.log(1.0 - p)
    return one_d(d, r) + one_d(d, s)


def weighted_lll_kernel(rows_int, weights_int, M):
    K = len(rows_int)
    max_w = max(weights_int)
    max_a = max(max(abs(x) for x in row) for row in rows_int) if K > 0 else 1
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
            u = [int(red[i, j]) // weights_int[j] for j in range(M)]
            ker_vecs.append(u)
    return ker_vecs


def test_sondow_high_d(d, M_cap=90):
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

    # Pick the M_cap Bernstein pairs (r, s) with the SMALLEST sup-norm on [0, 1]^2!
    # Wait: ALSO ensure we include enough diversity near center!
    all_pairs = [(bernstein_sup_log(d, r, s), r, s) for r in range(1, d) for s in range(1, d)]
    all_pairs.sort()
    chosen = all_pairs[:M_cap]
    basis = [(r, s) for (_, r, s) in chosen]
    sup_logs = [sl for (sl, _, _) in chosen]
    M = len(basis)

    rat_vec = []
    gam_vec = []
    log_mat = [[Fraction(0)] * M for _ in range(len(ps))]
    p_idx = {p: idx for idx, p in enumerate(ps)}

    for col, (r, s) in enumerate(basis):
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

    min_sl = min(sup_logs)
    max_sl = max(sup_logs)
    weights_int = [max(1, int(round(1000.0 * math.exp(sl - min_sl)))) for sl in sup_logs]

    rows_int = []
    for row in log_mat:
        L = 1
        for x in row:
            L = math.lcm(L, x.denominator)
        rows_int.append([x.numerator * (L // x.denominator) for x in row])

    ker_vecs = weighted_lll_kernel(rows_int, weights_int, M)

    best_actual = None
    best_an = None
    n_nz = 0
    for u in ker_vecs:
        r_val = sum(u[i] * rat_vec[i] for i in range(M))
        g_val = sum(u[i] * gam_vec[i] for i in range(M))
        if g_val == 0 and r_val == 0:
            continue
        n_nz += 1
        L_den = math.lcm(r_val.denominator, g_val.denominator)
        assert lcm_d1 % L_den == 0
        p_int = r_val.numerator * (L_den // r_val.denominator)
        q_int = g_val.numerator * (L_den // g_val.denominator)
        gg = math.gcd(abs(p_int), abs(q_int))
        p_int //= gg
        q_int //= gg
        if q_int == 0:
            continue
        form_val = abs(mp.mpf(p_int) + mp.mpf(q_int) * GAMMA_MP)
        log_form = float(mp.log(form_val))
        log_q = float(mp.log(abs(q_int)))
        delta = -log_form / log_q if log_q > 0 else float("-inf")

        scale_factor = mp.mpf(L_den) / gg
        l1_sup = mp.mpf(0)
        for i in range(M):
            if u[i] != 0:
                l1_sup += abs(u[i]) * mp.exp(sup_logs[i])
        an_bound = scale_factor * l1_sup * GAMMA_MP
        log_an = float(mp.log(an_bound))

        # Check actual degree of P(x, y) in x and y after expanding!
        rec = {
            "log_form": log_form,
            "log_an": log_an,
            "log_q": log_q,
            "delta": delta,
            "log_Lden": float(mp.log(L_den)),
            "max_u": max(abs(x) for x in u),
            "p": p_int,
            "q": q_int,
        }
        if best_actual is None or log_form < best_actual["log_form"]:
            best_actual = rec
        if best_an is None or log_an < best_an["log_an"]:
            best_an = rec

    dt = time.time() - t0
    print(
        f"d={d:2d} (M={M:3d}, #p={len(ps):2d}, nz={n_nz:2d}, sup=[{min_sl:.2f},{max_sl:.2f}], "
        f"lcm={log_lcm:5.2f}, {dt:4.1f}s):"
    )
    if best_actual:
        print(
            f"  BEST ACT: log|qg+p|={best_actual['log_form']:+8.3f} | "
            f"log(an)={best_actual['log_an']:+8.3f} | log|q|={best_actual['log_q']:+7.2f} | "
            f"delta={best_actual['delta']:+7.4f} | log|u|={math.log(max(1,best_actual['max_u'])):6.2f} | "
            f"logL={best_actual['log_Lden']:5.2f}"
        )
    if best_an and best_an is not best_actual:
        print(
            f"  BEST  AN: log|qg+p|={best_an['log_form']:+8.3f} | "
            f"log(an)={best_an['log_an']:+8.3f} | log|q|={best_an['log_q']:+7.2f} | "
            f"delta={best_an['delta']:+7.4f} | log|u|={math.log(max(1,best_an['max_u'])):6.2f} | "
            f"logL={best_an['log_Lden']:5.2f}"
        )


if __name__ == "__main__":
    print("=== SONDOW HIGH-DEGREE SWEEP (Top-M Smallest Bernstein Basis, M=90) ===")
    for d in [12, 16, 20, 24, 28, 32, 36, 40]:
        test_sondow_high_d(d, M_cap=90)
