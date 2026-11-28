import math
import sys
import time
from fractions import Fraction
import mpmath as mp
import flint

sys.stdout.reconfigure(encoding="utf-8")
mp.mp.dps = 150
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


def short_integer_kernel_lll(rows_int, M):
    """
    Find short basis vectors of the TRUE saturated integer kernel {u in Z^M : A u = 0}
    using exact LLL on the M x (M + K) matrix [ I_M | W * A^T ] with huge integer weight W!
    """
    K = len(rows_int)
    if K == 0:
        return [[1 if i == j else 0 for j in range(M)] for i in range(M)]
    max_entry = max(max(abs(x) for x in row) for row in rows_int)
    # Choose W >> (M * max_entry)^K so any vector with A*u != 0 is pushed to the end!
    # Actually W = 2^(bits) with bits large enough that W > norm of short kernel vectors.
    bits = max(120, int(K * (math.log2(max(2, max_entry)) + math.log2(M)) + 150))
    W = 1 << bits
    aug = []
    for i in range(M):
        row = [0] * (M + K)
        row[i] = 1
        for r in range(K):
            row[M + r] = W * rows_int[r][i]
        aug.append(row)
    mat = flint.fmpz_mat(aug)
    red = mat.lll()
    ker_vecs = []
    for i in range(M):
        # Check exact A * u == 0
        if all(int(red[i, M + r]) == 0 for r in range(K)):
            u = [int(red[i, j]) for j in range(M)]
            # Verify directly
            for r in range(K):
                assert sum(rows_int[r][j] * u[j] for j in range(M)) == 0
            ker_vecs.append(u)
    return ker_vecs


def test_sondow_basis(d, mode="central"):
    H = [Fraction(0)] * (d + 5)
    for k in range(1, d + 5):
        H[k] = H[k - 1] + Fraction(1, k)
    ps = primes_up_to(d + 1)
    J_tab = [[sondow_J_exact(a, b, ps, H) for b in range(d + 1)] for a in range(d + 1)]

    if mode == "central":
        lo = d // 4
        hi = d - d // 4
        basis = [(r, s) for r in range(lo, hi + 1) for s in range(lo, hi + 1)]
    elif mode == "all_bernstein":
        basis = [(r, s) for r in range(d + 1) for s in range(d + 1)]
    elif mode == "tight":
        lo = (3 * d) // 8
        hi = d - (3 * d) // 8
        basis = [(r, s) for r in range(lo, hi + 1) for s in range(lo, hi + 1)]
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

    rows_int = []
    for row in log_mat:
        L = 1
        for x in row:
            L = math.lcm(L, x.denominator)
        rows_int.append([x.numerator * (L // x.denominator) for x in row])

    ker_vecs = short_integer_kernel_lll(rows_int, M)
    # Count how many kernel vectors have nonzero gam_val vs zero gam_val
    n_gam_nz = 0
    n_both_zero = 0
    best = None
    best_all = []
    for u in ker_vecs:
        r_val = sum(u[i] * rat_vec[i] for i in range(M))
        g_val = sum(u[i] * gam_vec[i] for i in range(M))
        if g_val == 0 and r_val == 0:
            n_both_zero += 1
            continue
        if g_val != 0:
            n_gam_nz += 1
        L_den = math.lcm(r_val.denominator, g_val.denominator)
        p_int = r_val.numerator * (L_den // r_val.denominator)
        q_int = g_val.numerator * (L_den // g_val.denominator)
        gg = math.gcd(abs(p_int), abs(q_int))
        p_int //= gg
        q_int //= gg
        if q_int == 0:
            continue
        form_val = abs(mp.mpf(p_int) + mp.mpf(q_int) * GAMMA_MP)
        # Double-check actual integral magnitude!
        log_form = float(mp.log(form_val)) if form_val > 0 else float("-inf")
        log_q = float(mp.log(abs(q_int)))
        max_u = max(abs(x) for x in u)
        delta = -(log_form / log_q) if log_q > 0 else float("-inf")
        rec = {
            "log_form": log_form,
            "log_q": log_q,
            "delta": delta,
            "max_u": max_u,
            "L_den": L_den,
            "p": p_int,
            "q": q_int,
        }
        best_all.append(rec)
        if best is None or log_form < best["log_form"]:
            best = rec

    print(
        f"  [{mode:13s}] d={d:2d} M={M:3d} #p={len(ps):2d} |ker|={len(ker_vecs):3d} "
        f"(gam!=0: {n_gam_nz:2d}, zero: {n_both_zero:2d})"
    )
    if best is None:
        print("      NO nonzero gamma-form found in kernel!")
    else:
        print(
            f"      BEST: log|q*g+p|={best['log_form']:+9.4f} | log|q|={best['log_q']:+8.3f} | "
            f"delta={best['delta']:+8.4f} | max|u|={best['max_u']:.2e} | log(L_den)={float(mp.log(best['L_den'])):.2f}"
        )
        # Also show the vector with SMALLEST max|u| that has gam!=0
        sm = min(best_all, key=lambda x: x["max_u"])
        if sm is not best:
            print(
                f"      MIN|u|: log|q*g+p|={sm['log_form']:+9.4f} | log|q|={sm['log_q']:+8.3f} | "
                f"delta={sm['delta']:+8.4f} | max|u|={sm['max_u']:.2e}"
            )
    return ker_vecs, rat_vec, gam_vec, basis


def main():
    print("================ TRUE SATURATED KERNEL LLL ON SONDOW [0,1]^2 INTEGRAL ================")
    for d in [4, 6, 8, 10, 12, 14, 16]:
        test_sondow_basis(d, "central")

    print("\n================ TIGHT CENTRAL BERNSTEIN [3d/8, 5d/8] ================")
    for d in [8, 12, 16, 20]:
        test_sondow_basis(d, "tight")


if __name__ == "__main__":
    t0 = time.time()
    main()
    print(f"\nElapsed: {time.time() - t0:.2f}s")
