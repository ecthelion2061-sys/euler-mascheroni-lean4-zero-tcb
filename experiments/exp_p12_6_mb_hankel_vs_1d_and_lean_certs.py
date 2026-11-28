"""
Phase 12.6 — Fair 1D Rivoal-MB vs h x h MB-Hankel Comparison + Exact Lean 4 Witness Extraction!
"""
import math
import flint
import mpmath as mp

MAX_N = 140
H_CACHE = [flint.fmpq(0)] * (MAX_N + 1)
for _k in range(1, MAX_N + 1):
    H_CACHE[_k] = H_CACHE[_k - 1] + flint.fmpq(1, _k)

S_ALT = [0] * (MAX_N + 1)
for _k in range(1, MAX_N + 1):
    S_ALT[_k] = S_ALT[_k - 1] + ((-1)**(_k - 1)) * math.factorial(_k - 1)

POLY_FALL = [[flint.fmpq(1)]]
for _k in range(1, 120):
    prev = POLY_FALL[-1]
    nxt = [flint.fmpq(0)] * (_k + 1)
    for j, cj in enumerate(prev):
        nxt[j] += _k * cj
        nxt[j + 1] -= cj
    POLY_FALL.append(nxt)

M_POW = []
for _m in range(120):
    I_m_1 = flint.fmpq(-((-1)**_m) * S_ALT[_m])
    I_m_d = flint.fmpq((-1)**_m)
    rem_1, rem_d = I_m_1, I_m_d
    for j in range(_m):
        rem_1 -= POLY_FALL[_m][j] * M_POW[j][0]
        rem_d -= POLY_FALL[_m][j] * M_POW[j][1]
    lead = POLY_FALL[_m][_m]
    M_POW.append((rem_1 / lead, rem_d / lead))

M_POLE = [None]
for _k in range(1, 120):
    fac = flint.fmpz(((-1)**(_k - 1)) * math.factorial(_k - 1))
    s_d = flint.fmpq(0)
    for j in range(_k):
        s_d += flint.fmpq((-1)**j, math.factorial(j))
    s_1 = flint.fmpq(0)
    for j in range(1, _k):
        s_1 += flint.fmpq((-1)**j, j * math.factorial(j))
    M_POLE.append((fac * s_1, flint.fmpq(fac), fac * s_d))


def poly_mul(p, q):
    res = [flint.fmpq(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            if b != 0:
                res[i + j] += a * b
    return res


def rising_poly(N):
    p = [flint.fmpq(1)]
    for j in range(N):
        p = poly_mul(p, [flint.fmpq(j), flint.fmpq(1)])
    return p


def eval_MB_rational(poly_Q, K):
    D = POLY_FALL[K]
    rem = list(poly_Q)
    degD = K
    quo = [flint.fmpq(0)] * max(0, len(rem) - degD)
    for deg in range(len(rem) - 1, degD - 1, -1):
        if rem[deg] != 0:
            fac = rem[deg] / D[degD]
            quo[deg - degD] = fac
            for j in range(degD + 1):
                rem[deg - degD + j] -= fac * D[j]
    c1, cg, cd = flint.fmpq(0), flint.fmpq(0), flint.fmpq(0)
    for m, qm in enumerate(quo):
        if qm != 0:
            c1 += qm * M_POW[m][0]
            cd += qm * M_POW[m][1]
    for k in range(1, K + 1):
        rk = flint.fmpq(0)
        for coeff in reversed(rem[:degD]):
            rk = rk * k + coeff
        if rk == 0:
            continue
        denom_pf = ((-1)**(k - 1)) * math.factorial(k - 1) * math.factorial(K - k)
        res_k = rk / flint.fmpz(denom_pf)
        p1, pg, pd = M_POLE[k]
        c1 += res_k * p1
        cg += res_k * pg
        cd += res_k * pd
    return c1, cg, cd


def test_1_optimal_1d_vs_hankel():
    print("=== [1] OPTIMAL 1D RIVOAL-MB SWEEP: W(s) = (s)_N^e / (1 - s)_K ===", flush=True)
    for label, fn in [
        ("K=3n, N=n, e=2", lambda n: (3 * n, n, 2)),
        ("K=4n, N=n, e=2", lambda n: (4 * n, n, 2)),
        ("K=5n, N=2n, e=2", lambda n: (5 * n, 2 * n, 2)),
        ("K=3n, N=n, e=1", lambda n: (3 * n, n, 1)),
        ("K=2n, N=n, e=1", lambda n: (2 * n, n, 1)),
        ("K=5n, N=n, e=3", lambda n: (5 * n, n, 3)),
        ("K=4n, N=n, e=3", lambda n: (4 * n, n, 3)),
    ]:
        print(f"  -- 1D Family: {label} --", flush=True)
        for n in [4, 8, 12, 16]:
            K, N, e = fn(n)
            if K >= 115 or N * e >= 115:
                continue
            A = [flint.fmpq(1)]
            rp = rising_poly(N)
            for _ in range(e):
                A = poly_mul(A, rp)
            c1, cg, cd = eval_MB_rational(A, K)
            den = math.lcm(int(c1.q), int(cg.q), int(cd.q))
            n1 = int(c1.p) * (den // int(c1.q))
            ng = int(cg.p) * (den // int(cg.q))
            nd = int(cd.p) * (den // int(cd.q))
            g = math.gcd(abs(n1), math.gcd(abs(ng), abs(nd)))
            n1 //= g; ng //= g; nd //= g
            H = max(abs(n1), abs(ng), abs(nd))
            with mp.workdps(max(250, int(2.5 * math.log10(H + 10)) + 100)):
                val = mp.mpf(n1) + mp.mpf(ng) * mp.euler + mp.mpf(nd) * mp.e * mp.e1(1)
                lpp = float(mp.log(abs(val)))
            lH = math.log(H)
            mu_1d = 1.0 + lH / (-lpp) if lpp < 0 else float("inf")
            print(f"    n={n:2d} (K={K:2d},N={N:2d},e={e}): log|L_prim|={lpp:+9.3f} logH={lH:8.3f} | mu_1D = {mu_1d:8.3f}", flush=True)
    print(flush=True)


def test_2_extract_lean_certs():
    print("=== [2] EXACT LEAN 4 CERTIFICATES: MB-HANKEL (h=2) & APT-HANKEL (h=2) ===", flush=True)
    # 2A: MB-Hankel K=6, N=1, e=2, h=2 (W(s) = s^2 / (1-s)_6)
    K, N, e, h = 6, 1, 2, 2
    A = [flint.fmpq(0), flint.fmpq(0), flint.fmpq(1)]  # s^2
    moms = [eval_MB_rational([flint.fmpq(0)] * m + A, K) for m in range(2 * h - 1)]
    print("  [2A] MB-Hankel (K=6, W(s)=s^2/(1-s)_6, h=2) exact moments M(s^{2+m}/(1-s)_6):", flush=True)
    for m, (c1, cg, cd) in enumerate(moms):
        print(f"    m={m}: c1 = {c1}, cg = {cg}, cd = {cd}", flush=True)

    # Exact 2x2 det = (a0 + b0*g + d0*d)(a2 + b2*g + d2*d) - (a1 + b1*g + d1*d)^2
    (a0, b0, d0), (a1, b1, d1), (a2, b2, d2) = moms
    p00 = a0 * a2 - a1 * a1
    p10 = a0 * b2 + b0 * a2 - 2 * a1 * b1
    p01 = a0 * d2 + d0 * a2 - 2 * a1 * d1
    p20 = b0 * b2 - b1 * b1
    p11 = b0 * d2 + d0 * b2 - 2 * b1 * d1
    p02 = d0 * d2 - d1 * d1
    ps = [p00, p10, p01, p20, p11, p02]
    den = 1
    for c in ps:
        den = math.lcm(den, int(c.q))
    ints = [int(c.p) * (den // int(c.q)) for c in ps]
    g = 0
    for x in ints:
        g = math.gcd(g, abs(x))
    prim = [x // g for x in ints]
    print(f"    den = {den}, gcd = {g}, scale = {den}/{g}", flush=True)
    print(f"    prim [1, g, d, g^2, g*d, d^2] = {prim}", flush=True)
    with mp.workdps(80):
        gm = mp.euler
        dl = mp.e * mp.e1(1)
        ein = gm + mp.e1(1)
        def ev(x, y):
            return prim[0] + prim[1]*x + prim[2]*y + prim[3]*x*x + prim[4]*x*y + prim[5]*y*y
        v_gd = ev(gm, dl)
        v_ein0 = ev(ein, mp.mpf(0))
        xs = ein / (1 + mp.exp(-1))
        v_eq = ev(xs, xs)
        print(f"    P_MB2(gamma, delta)  = {mp.nstr(v_gd, 25)}", flush=True)
        print(f"    P_MB2(Ein(1), 0)     = {mp.nstr(v_ein0, 25)}", flush=True)
        print(f"    P_MB2(x*, x*)        = {mp.nstr(v_eq, 25)}", flush=True)
        # Also verify the 3 individual moments at (gamma, delta)!
        for m, (c1, cg, cd) in enumerate(moms):
            mv = mp.mpf(int(c1.p))/int(c1.q) + mp.mpf(int(cg.p))/int(cg.q)*gm + mp.mpf(int(cd.p))/int(cd.q)*dl
            print(f"    M_m={m} = {mp.nstr(mv, 18)}", flush=True)

    # 2B: Apt-Hankel K=4, B=0, e=0, h=2 (W(t) = 1 / prod_{k=1}^4 (t+k)^2)
    I_tab = [None]
    J_tab = [None]
    for k in range(1, 10):
        fac = flint.fmpz(math.factorial(k - 1))
        s_inv = sum((flint.fmpq(1, math.factorial(j)) for j in range(k)), flint.fmpq(0))
        ik = (flint.fmpq(fac), -fac * s_inv, flint.fmpq(0))
        I_tab.append(ik)
        if k == 1:
            J_tab.append((flint.fmpq(0), flint.fmpq(0), flint.fmpq(1)))
        else:
            jp, ip = J_tab[k - 1], I_tab[k - 1]
            J_tab.append(((k - 1) * jp[0] - ip[0], (k - 1) * jp[1] - ip[1], (k - 1) * jp[2] - ip[2]))

    def eval_apt(poly_P, K):
        c1, ce, cein = flint.fmpq(0), flint.fmpq(0), flint.fmpq(0)
        for k in range(1, K + 1):
            pk = flint.fmpq(0)
            dpk = flint.fmpq(0)
            for idx in range(len(poly_P) - 1, -1, -1):
                pk = pk * (-k) + poly_P[idx]
            for idx in range(len(poly_P) - 1, 0, -1):
                dpk = dpk * (-k) + idx * poly_P[idx]
            dk = flint.fmpz(math.factorial(k - 1) * math.factorial(K - k))**2
            log_deriv = 2 * (H_CACHE[K - k] - H_CACHE[k - 1])
            a2 = pk / dk
            a1 = (dpk - pk * log_deriv) / dk
            c1 += a2 * J_tab[k][0] + a1 * I_tab[k][0]
            ce += a2 * J_tab[k][1] + a1 * I_tab[k][1]
            cein += a2 * J_tab[k][2] + a1 * I_tab[k][2]
        return c1, ce, cein

    moms_a = [eval_apt([flint.fmpq(0)] * m + [flint.fmpq(1)], 4) for m in range(3)]
    print("\n  [2B] Apt-Hankel (K=4, B=0, e=0, h=2) exact moments S(t^m / prod_{k=1}^4 (t+k)^2):", flush=True)
    for m, (c1, ce, cein) in enumerate(moms_a):
        print(f"    m={m}: c1 = {c1}, ce = {ce}, cein = {cein}", flush=True)
    (a0, b0, d0), (a1, b1, d1), (a2, b2, d2) = moms_a
    ps = [a0*a2 - a1*a1, a0*b2 + b0*a2 - 2*a1*b1, a0*d2 + d0*a2 - 2*a1*d1,
          b0*b2 - b1*b1, b0*d2 + d0*b2 - 2*b1*d1, d0*d2 - d1*d1]
    den = 1
    for c in ps:
        den = math.lcm(den, int(c.q))
    ints = [int(c.p) * (den // int(c.q)) for c in ps]
    g = 0
    for x in ints:
        g = math.gcd(g, abs(x))
    prim = [x // g for x in ints]
    print(f"    den = {den}, gcd = {g}", flush=True)
    print(f"    prim [1, e^-1, Ein, e^-2, e^-1*Ein, Ein^2] = {prim}", flush=True)
    with mp.workdps(80):
        ei = mp.exp(-1)
        ein = mp.euler + mp.e1(1)
        v_apt = prim[0] + prim[1]*ei + prim[2]*ein + prim[3]*ei*ei + prim[4]*ei*ein + prim[5]*ein*ein
        print(f"    P_Apt2(e^-1, Ein(1)) = {mp.nstr(v_apt, 25)}", flush=True)


if __name__ == "__main__":
    test_1_optimal_1d_vs_hankel()
    test_2_extract_lean_certs()
