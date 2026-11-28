import math
import sys
import time
from fractions import Fraction
import mpmath as mp
import flint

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


def sondow_J_exact(a, b, primes, H):
    """
    Exact evaluation of
      J(a, b) = int_0^1 int_0^1 (1 - x) x^a y^b / ((1 - x*y) * (-ln(x*y))) dx dy
    Returns (rat_part, gam_coeff, log_coeffs_dict) where log_coeffs_dict maps p -> Fraction.
    """
    logs = {}
    if a == b:
        # J(a, a) = gamma - H_a + ln(a + 1)
        for p in primes:
            if p > a + 1:
                break
            vp = v_p_int(a + 1, p)
            if vp:
                logs[p] = Fraction(vp, 1)
        return -H[a], Fraction(1), logs
    elif b == a + 1:
        # J(a, a+1) = -gamma + H_{a+1} - ln(a + 1)
        for p in primes:
            if p > a + 1:
                break
            vp = v_p_int(a + 1, p)
            if vp:
                logs[p] = Fraction(-vp, 1)
        return H[a + 1], Fraction(-1), logs
    else:
        # s = a - b (not 0, -1)
        # J(a, b) = (1/(s+1)) * ln((a+1)!/b!) - (1/s) * ln(a!/b!)
        # Wait: CHECK SIGN CAREFULLY!
        # Let's re-derive carefully for BOTH s > 0 and s < -1:
        # sum_{k=0}^N [ (ln(a+k+1) - ln(b+k+1))/(a-b) - (ln(a+k+2) - ln(b+k+1))/(a+1-b) ]
        # For any u, v: sum_{k=0}^N (ln(u+k+1) - ln(v+k+1))
        #   = ln((u+N+1)!/u!) - ln((v+N+1)!/v!)
        #   = ln((u+N+1)!/(v+N+1)!) - ln(u!/v!)
        #   = (u - v) ln(N) + o(1) - (ln(u!) - ln(v!)) !!
        # Divide by (u - v):
        #   ln(N) - (ln(u!) - ln(v!)) / (u - v) + o(1) !!
        # So:
        #   term1 (u=a, v=b):   ln(N) - (ln(a!) - ln(b!)) / (a - b)
        #   term2 (u=a+1, v=b): ln(N) - (ln((a+1)!) - ln(b!)) / (a + 1 - b)
        # Subtract (term1 - term2):
        #   J(a, b) = (ln((a+1)!) - ln(b!)) / (a + 1 - b) - (ln(a!) - ln(b!)) / (a - b) !!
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


def main():
    H = [Fraction(0)] * 100
    for k in range(1, 100):
        H[k] = H[k - 1] + Fraction(1, k)
    primes = primes_up_to(100)

    print("=== STEP 1: Verify J(a, b) exact formula vs 30-digit numerical quadrature ===")
    with mp.workdps(35):
        for (a, b) in [(0, 0), (0, 1), (1, 0), (2, 0), (0, 2), (1, 1), (3, 1), (1, 3), (2, 3), (3, 2)]:
            rp, gc, logs = sondow_J_exact(a, b, primes, H)
            val_ex = mp.mpf(rp.numerator) / rp.denominator + mp.mpf(gc.numerator) / gc.denominator * mp.euler
            for p, c in logs.items():
                val_ex += (mp.mpf(c.numerator) / c.denominator) * mp.log(p)
            # Numerical: substitute t = x*y => y = t/x, dy = dt/x, t in [0, x]:
            # J(a, b) = int_0^1 int_0^1 (1-x) x^a y^b / ((1-xy)(-ln(xy))) dx dy
            # Better: int_0^inf (int_0^1 (1-x) x^{a+u} dx) ... wait:
            # 1/(-ln(xy)) = int_0^inf (xy)^u du!
            # And (1-x)/(1-xy) = sum_{k>=0} (x^k y^k - x^{k+1} y^k)
            # So J(a, b) = int_0^inf sum_{k>=0} [ 1/((a+k+u+1)(b+k+u+1)) - 1/((a+k+u+2)(b+k+u+1)) ] du
            # Let's just sum directly with mp.nsum!
            def term_k(k):
                u1, v1 = a + k + 1, b + k + 1
                t1 = 1 / mp.mpf(u1) if u1 == v1 else (mp.log(u1) - mp.log(v1)) / (u1 - v1)
                u2 = a + k + 2
                t2 = 1 / mp.mpf(u2) if u2 == v1 else (mp.log(u2) - mp.log(v1)) / (u2 - v1)
                return t1 - t2
            val_num = mp.nsum(term_k, [0, mp.inf])
            err = abs(val_ex - val_num)
            print(f"  J({a},{b}): rat={str(rp):5s} gam={str(gc):3s} logs={ {p: str(c) for p,c in logs.items()} } | err={float(err):.2e}")
            assert err < mp.mpf("1e-20"), f"Mismatch at ({a},{b})!"

    print("\n=== STEP 2: Test Log-Killed Small Polynomials P(x, y) on [0, 1]^2 ===")
    # Take basis of small Bernstein polynomials B_{r,s}(x, y) = x^r (1-x)^{d-r} y^s (1-y)^{d-s}
    # For fixed d, take ALL (r, s) in [lo, hi]^2, compute the EXACT log_p coefficients and gamma & rat parts!
    # Wait: FIRST test a simpler fundamental question:
    # For ALL polynomials P(x, y) of bidegree <= (d, d) in the Bernstein basis with r, s in [lo, hi]:
    # 1. What is the rank of the log-constraints matrix L?
    # 2. Is the gamma-functional linearly independent of the log-constraints on this small-polynomial subspace?!
    # 3. What is the smallest |I(P)| * d_{d+1} achievable via LLL over Z on the EXACT integer kernel of L?!
    for d in [4, 6, 8, 10, 12, 16]:
        ps = primes_up_to(d + 1)
        # Precompute J(a, b) for 0 <= a, b <= d
        J_tab = [[sondow_J_exact(a, b, ps, H) for b in range(d + 1)] for a in range(d + 1)]
        # Choose basis: central Bernstein polynomials r, s in [d//4, d - d//4]
        lo = d // 4
        hi = d - d // 4
        basis = [(r, s) for r in range(lo, hi + 1) for s in range(lo, hi + 1)]
        M = len(basis)
        # For each basis element B_{r,s}(x, y) = sum_{i=0}^{d-r} sum_{j=0}^{d-s} (-1)^{i+j} C(d-r, i) C(d-s, j) x^{r+i} y^{s+j}
        # Compute I(B_{r,s}) = rat + gam * gamma + sum_p log_p * ln(p)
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

        # Check rank of log_mat vs rank of [log_mat; gam_vec] over Q using flint.fmpq_mat!
        # Convert to fmpz_mat by clearing row LCMs
        rows_int = []
        for row in log_mat:
            L = 1
            for x in row:
                L = math.lcm(L, x.denominator)
            rows_int.append([x.numerator * (L // x.denominator) for x in row])

        L_gam = 1
        for x in gam_vec:
            L_gam = math.lcm(L_gam, x.denominator)
        gam_row_int = [x.numerator * (L_gam // x.denominator) for x in gam_vec]

        mat_log = flint.fmpz_mat(rows_int) if rows_int else None
        rank_log = mat_log.rank() if mat_log is not None else 0
        mat_aug = flint.fmpz_mat(rows_int + [gam_row_int])
        rank_aug = mat_aug.rank()

        # Also check rank of [log_mat; gam_vec; rat_vec]
        L_rat = 1
        for x in rat_vec:
            L_rat = math.lcm(L_rat, x.denominator)
        rat_row_int = [x.numerator * (L_rat // x.denominator) for x in rat_vec]
        mat_aug2 = flint.fmpz_mat(rows_int + [gam_row_int, rat_row_int])
        rank_aug2 = mat_aug2.rank()

        # Compute exact right nullspace of mat_log (over Q -> primitive integer basis) via flint!
        K_mat, nullity = mat_log.nullspace()
        # K_mat is M x M, first `nullity` columns form a basis of ker(mat_log) over Q (entries are fmpz!)
        # Extract nullity x M integer matrix B_null (rows = kernel basis vectors)
        B_null_rows = []
        for k in range(nullity):
            col_vec = [int(K_mat[i, k]) for i in range(M)]
            g = 0
            for v in col_vec:
                g = math.gcd(g, abs(v))
            if g > 1:
                col_vec = [v // g for v in col_vec]
            B_null_rows.append(col_vec)

        # LLL-reduce the integer kernel lattice B_null_rows using flint.fmpz_mat.lll()!
        B_lll = flint.fmpz_mat(B_null_rows).lll() if nullity > 0 else None

        # Evaluate EVERY LLL-reduced kernel vector u:
        # Compute exact linear form u . rat_vec + (u . gam_vec) * gamma!
        # Clear denominator of (u . rat_vec, u . gam_vec) -> primitive integer pair (p, q)!
        best = None
        if B_lll is not None:
            for k in range(nullity):
                u = [int(B_lll[k, i]) for i in range(M)]
                r_val = sum(u[i] * rat_vec[i] for i in range(M))
                g_val = sum(u[i] * gam_vec[i] for i in range(M))
                if g_val == 0 and r_val == 0:
                    continue
                L_den = math.lcm(r_val.denominator, g_val.denominator)
                p_int = r_val.numerator * (L_den // r_val.denominator)
                q_int = g_val.numerator * (L_den // g_val.denominator)
                gg = math.gcd(abs(p_int), abs(q_int))
                p_int //= gg
                q_int //= gg
                if q_int == 0:
                    continue
                form_val = abs(mp.mpf(p_int) + mp.mpf(q_int) * GAMMA_MP)
                log_form = float(mp.log(form_val)) if form_val > 0 else float("-inf")
                log_q = float(mp.log(abs(q_int)))
                max_u = max(abs(x) for x in u)
                delta = -(log_form / log_q) if log_q > 0 else float("-inf")
                # Wait: |q*gamma + p| = q^{-delta} => |gamma + p/q| = q^{-(1+delta)}!
                # So irrationality needs log_form < 0 (i.e. delta > 0)!!
                if best is None or log_form < best["log_form"]:
                    best = {
                        "log_form": log_form,
                        "log_q": log_q,
                        "delta": delta,
                        "max_u": max_u,
                        "p": p_int,
                        "q": q_int,
                    }

        print(
            f"  d={d:2d}: M={M:3d}, #primes={len(ps):2d}, rank(log)={rank_log:2d}, "
            f"rank(log+gam)={rank_aug:2d}, rank(log+gam+rat)={rank_aug2:2d}, nullity={nullity:3d}"
        )
        if best is None:
            print("        -> ALL kernel vectors have gam_coeff == 0 or form == 0!!")
        else:
            print(
                f"        -> BEST LLL kernel form: log|q*gamma+p|={best['log_form']:+8.3f}, "
                f"log|q|={best['log_q']:+8.3f}, delta={best['delta']:+7.4f}, max|u|={best['max_u']:.2e}"
            )


if __name__ == "__main__":
    t0 = time.time()
    main()
    print(f"\nElapsed: {time.time() - t0:.2f}s")
