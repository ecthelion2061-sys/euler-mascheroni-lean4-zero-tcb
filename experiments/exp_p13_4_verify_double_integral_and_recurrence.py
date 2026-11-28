"""
Phase 13.4 — Exact Verification of:
  [1] The Master Positive Double-Integral Identity:
        M((s)_n^2 / (1-s)_{2n+1}) == (n! / (2n)!) * int_0^inf int_0^1 e^{-t} t^n x^n (1-x)^{2n} / (x+t)^{n+1} dx dt
      for n = 0, 1, 2, 3, 4, 5 to 40 digits!
  [2] Exact Zeilberger / Apéry-style 3-term or 4-term polynomial recurrence for the 1D sequence
        (A_n, B_n, C_n) of M((s)_n^2 / (1-s)_{2n+1})!
      And exact closed-form Casoratian Delta_n = det[(c1, cg, cd)_{n, n+1, n+2}]!
  [3] Check if C(2n, n) * M((s)_n^2 / (1-s)_{2n+1}) is related to Aptekarev (2009) or Rivoal (2012)
      — specifically check the EXACT n*ln(n) asymptotics of B_n, C_n, |L_n| up to n = 45,
      AND check the smoothed h=4 -> h=12 asymptotics of MB-Hankel (K=3h+1, N=h/2 and K=4h+1, N=h)!
"""
import math
import flint
import mpmath as mp

MAX_K = 120
POLY_FALL = [[flint.fmpq(1)]]
for _k in range(1, MAX_K):
    prev = POLY_FALL[-1]
    nxt = [flint.fmpq(0)] * (_k + 1)
    for j, cj in enumerate(prev):
        nxt[j] += _k * cj
        nxt[j + 1] -= cj
    POLY_FALL.append(nxt)

M_POLE = [None]
for _k in range(1, MAX_K):
    fac = flint.fmpz(((-1)**(_k - 1)) * math.factorial(_k - 1))
    s_d = sum((flint.fmpq((-1)**j, math.factorial(j)) for j in range(_k)), flint.fmpq(0))
    s_1 = sum((flint.fmpq((-1)**j, j * math.factorial(j)) for j in range(1, _k)), flint.fmpq(0))
    M_POLE.append((fac * s_1, flint.fmpq(fac), fac * s_d))


def eval_critical_MB(n):
    """Exact (c1, cg, cd) of M((s)_n^2 / (1-s)_{2n+1}) using our 3-line binomial formula!"""
    c1, cg, cd = flint.fmpq(0), flint.fmpq(0), flint.fmpq(0)
    K = 2 * n + 1
    for k in range(1, K + 1):
        # (k)_n = (k+n-1)! / (k-1)! = n! * C(k+n-1, n)
        kn = math.factorial(n) * math.comb(k + n - 1, n)
        coeff = flint.fmpq(kn * kn, math.factorial(K - k))
        # sum_{j=0}^{k-1} (-1)^j / j! and sum_{j=1}^{k-1} (-1)^j / (j * j!)
        s_d = sum((flint.fmpq((-1)**j, math.factorial(j)) for j in range(k)), flint.fmpq(0))
        s_1 = sum((flint.fmpq((-1)**j, j * math.factorial(j)) for j in range(1, k)), flint.fmpq(0))
        c1 += coeff * s_1
        cg += coeff
        cd += coeff * s_d
    return c1, cg, cd


def test_1_double_integral_identity():
    print("=== [1] VERIFYING MASTER POSITIVE DOUBLE-INTEGRAL IDENTITY (40 dps) ===", flush=True)
    with mp.workdps(45):
        gm = mp.euler
        dl = mp.e * mp.e1(1)
        for n in range(0, 6):
            c1, cg, cd = eval_critical_MB(n)
            val_alg = (mp.mpf(int(c1.p)) / int(c1.q)
                       + (mp.mpf(int(cg.p)) / int(cg.q)) * gm
                       + (mp.mpf(int(cd.p)) / int(cd.q)) * dl)
            # Compute (n! / (2n)!) * int_0^inf e^{-t} t^n [ int_0^1 x^n (1-x)^{2n} / (x+t)^{n+1} dx ] dt
            # Use substitution t = u/(1-u) or direct quadrature
            pref = mp.factorial(n) / mp.factorial(2 * n)
            def inner(t):
                if t == 0:
                    return mp.mpf(0)
                return mp.exp(-t) * (t**n) * mp.quad(lambda x: (x**n) * ((1 - x)**(2 * n)) / ((x + t)**(n + 1)), [0, 1])
            val_int = pref * mp.quad(inner, [0, 1, 5, 20, 60, mp.inf])
            diff = abs(val_alg - val_int)
            ratio = val_int / val_alg
            print(f"  n={n}: alg={mp.nstr(val_alg, 25)} | int={mp.nstr(val_int, 25)} | ratio={mp.nstr(ratio, 12)} | |diff|={mp.nstr(diff, 5)}", flush=True)
    print(flush=True)


def test_2_recurrence_and_casoratian():
    print("=== [2] HUNTING EXACT RECURRENCE & CLOSED-FORM CASORATIAN OF M((s)_n^2 / (1-s)_{2n+1}) ===", flush=True)
    # Note: let U_n = C(2n, n) * M(W_n) so U_n = u1_n + ug_n * gamma + ud_n * delta where ug_n, ud_n in Z!
    # Wait: check if (c1, cg, cd) of M_n or U_n satisfies a 3-term or 4-term polynomial recurrence!
    data = []
    for n in range(0, 22):
        c1, cg, cd = eval_critical_MB(n)
        # Scale by 1 / (n!)^2 or C(2n, n) or (2n)! / (n!)^2!
        # Let's check RAW M_n first, AND U_n = C(2n,n) * M_n!
        sc = math.comb(2 * n, n)
        data.append((c1, cg, cd, c1 * sc, cg * sc, cd * sc))
    print("  First 8 values of C_delta(n) (RAW, integer!) and C(2n,n)*C_gamma(n) (integer!):", flush=True)
    for n in range(8):
        c1, cg, cd, u1, ug, ud = data[n]
        print(f"    n={n}: C_delta={cd} | C(2n,n)*C_gamma={ug} | C(2n,n)*C_delta={ud}", flush=True)

    # Search for linear recurrence sum_{j=0}^r P_j(n) * M_{n+j} = 0 with deg(P_j) <= d!
    # Simultaneously on ALL THREE components (c1, cg, cd) — 3 equations per n!
    for name, idx_off in [("RAW M_n", 0), ("U_n = C(2n,n) M_n", 3)]:
        found = False
        for order in [2, 3, 4]:
            for deg in range(1, 7):
                ncols = (order + 1) * (deg + 1)
                nrows = 3 * (len(data) - order - 1)
                if nrows <= ncols + 3:
                    continue
                # Build FLINT rational matrix
                rows_flat = []
                for n in range(1, len(data) - order):
                    for comp in range(3):
                        row = []
                        for j in range(order + 1):
                            val = data[n + j][idx_off + comp]
                            npow = 1
                            for p in range(deg + 1):
                                row.append(val * npow)
                                npow *= n
                        rows_flat.extend(row)
                M = flint.fmpq_mat(nrows, ncols, rows_flat)
                # Check nullspace via rref!
                R, rank = M.rref()
                if rank < ncols:
                    print(f"\n  *** FOUND EXACT RECURRENCE FOR {name}: order={order}, deg={deg}, nullity={ncols - rank}! ***", flush=True)
                    # Extract one nullspace vector!
                    pivots = []
                    for r_i in range(rank):
                        for c_i in range(ncols):
                            if R[r_i, c_i] != 0:
                                pivots.append(c_i)
                                break
                    free_cols = [c for c in range(ncols) if c not in pivots]
                    fc = free_cols[0]
                    vec = [flint.fmpq(0)] * ncols
                    vec[fc] = flint.fmpq(1)
                    for r_i, pc in enumerate(pivots):
                        vec[pc] = -R[r_i, fc]
                    den = 1
                    for v in vec:
                        den = math.lcm(den, int(v.q))
                    ivec = [int(v.p) * (den // int(v.q)) for v in vec]
                    g = 0
                    for x in ivec:
                        g = math.gcd(g, abs(x))
                    ivec = [x // g for x in ivec]
                    for j in range(order + 1):
                        poly_j = ivec[j * (deg + 1):(j + 1) * (deg + 1)]
                        print(f"    P_{j}(n) [c_0..c_{deg}] = {poly_j}", flush=True)
                    found = True
                    break
            if found:
                break

    # Also check exact 3x3 Casoratian of U_n = C(2n,n)*M_n AND check prime factors of its numerator!
    print("\n  Exact 3x3 Casoratian of U_n = C(2n,n)*M_n for n=0..10:", flush=True)
    for n in range(11):
        M = flint.fmpq_mat(3, 3, [
            data[n][3], data[n][4], data[n][5],
            data[n+1][3], data[n+1][4], data[n+1][5],
            data[n+2][3], data[n+2][4], data[n+2][5],
        ])
        d = M.det()
        # Compare d with (n!)^2 or similar!
        print(f"    n={n:2d}: det(U) = {d} | det(U) / (n!^2) ~ {float(int(d.p))/float(int(d.q)) / (math.factorial(n)**2):.6e}", flush=True)
    print(flush=True)


def test_3_check_Rivoal_2012_comparison():
    print("=== [3] EXACT ASYMPTOTICS OF L_n = C(2n,n)*d_{2n}*M((s)_n^2/(1-s)_{2n+1}) UP TO n=45 ===", flush=True)
    def lcm_upto(m):
        r = 1
        for i in range(1, m + 1): r = math.lcm(r, i)
        return r
    for n in [5, 10, 15, 20, 25, 30, 35, 40, 45]:
        c1, cg, cd = eval_critical_MB(n)
        sc = math.comb(2 * n, n) * lcm_upto(2 * n)
        A = int((c1 * sc).p); assert int((c1 * sc).q) == 1
        B = int((cg * sc).p); assert int((cg * sc).q) == 1
        C = int((cd * sc).p); assert int((cd * sc).q) == 1
        H = max(abs(A), abs(B), abs(C))
        with mp.workdps(max(300, int(2.5 * math.log10(H + 10)) + 150)):
            val = A + B * mp.euler + C * mp.e * mp.e1(1)
            lv = float(mp.log(abs(val)))
        lH = math.log(H)
        # Check exact (lv + n*ln(n))/n and (lH - 2*n*ln(n))/n!
        rem_v = (lv + n * math.log(n)) / n
        rem_H = (lH - 2 * n * math.log(n)) / n
        mu = 1.0 + lH / (-lv)
        print(
            f"  n={n:2d}: log|L_n|={lv:+10.2f} (rem/n={rem_v:+7.3f}) | logH={lH:9.2f} (rem/n={rem_H:+7.3f}) | mu={mu:6.3f}",
            flush=True,
        )


if __name__ == "__main__":
    test_1_double_integral_identity()
    test_2_recurrence_and_casoratian()
    test_3_check_Rivoal_2012_comparison()
