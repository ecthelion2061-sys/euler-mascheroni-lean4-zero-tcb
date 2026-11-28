"""
Phase 1 — Experiment T1-5:
Exact Algebraic & Combinatorial Anatomy of ker_Z(A_d) and ker_Z(I) in 2D & 3D Bernstein Bases
=============================================================================================
Inspects the ACTUAL integer vectors b_1, ..., b_R of LLL-reduced ker_Z(A_d) in 2D Bernstein [d/4, 3d/4]^2:
  1. What are the constant-length ||b_1|| = sqrt(3) (non-sym) / sqrt(52) (sym) vectors?
     Are they in ker(I) or outside ker(I)?
  2. What do the SHORTEST non-trivial vectors (q0 != 0 or P0 != 0) look like?
  3. What is the EXACT structure of ker(I) inside Z[x,y]_{<=(d,d)}?
     (Wait: since R_P(u) = int int P(x,y)(1-x)(xy)^u dx dy determines I(P) completely,
      EVERY polynomial P(x,y) with int_0^1 int_0^1 P(x,y)(1-x)(xy)^u dx dy = 0 identically for all u
      is automatically in ker(I)! Specifically, ANY P(x,y) = F(x,y) whose diagonal Mellin transform
      vanishes — e.g. P(x,y) = (x - y) * ...? Let's check!)
"""

import math
import sys
from fractions import Fraction
import flint

sys.stdout.reconfigure(encoding="utf-8")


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


def lcm_upto(N):
    ans = 1
    for k in range(2, N + 1):
        ans = math.lcm(ans, k)
    return ans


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


def inspect_2d_kernel(d=12, symmetric=False):
    lo = d // 4
    hi = d - lo
    ps = primes_up_to(d + 1)
    K = len(ps)
    D_d = lcm_upto(d)
    H = [Fraction(0)] * (d + 3)
    for k in range(1, d + 3):
        H[k] = H[k - 1] + Fraction(1, k)
    n = d + 1
    p_idx = {p: i for i, p in enumerate(ps)}

    J_r = [[Fraction(0)] * n for _ in range(n)]
    J_g = [[0] * n for _ in range(n)]
    J_l = [[{} for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            rc, gc, ld = sondow_J_exact(a, b, ps, H)
            J_r[a][b] = rc
            J_g[a][b] = int(gc.numerator)
            J_l[a][b] = ld

    B1d = {}
    for r in range(lo, hi + 1):
        vec = [0] * n
        for i in range(d - r + 1):
            vec[r + i] = ((-1) ** i) * math.comb(d - r, i)
        B1d[r] = vec

    pairs = [(r, s) for r in range(lo, hi + 1) for s in range(r if symmetric else lo, hi + 1)]
    M = len(pairs)
    L_frac = [[Fraction(0)] * M for _ in range(K)]
    q0_vec = [0] * M
    P0_vec = [0] * M

    for col, (r, s) in enumerate(pairs):
        br, bs = B1d[r], B1d[s]
        rc, gc, ld = Fraction(0), 0, {}
        for a in range(r, n):
            ca = br[a]
            if not ca:
                continue
            for b in range(s, n):
                cb = bs[b]
                if not cb:
                    continue
                w = ca * cb
                if (not symmetric) or (r == s):
                    rc += w * J_r[a][b]
                    gc += w * J_g[a][b]
                    for p, v in J_l[a][b].items():
                        ld[p] = ld.get(p, Fraction(0)) + w * v
                else:
                    rc += w * (J_r[a][b] + J_r[b][a])
                    gc += w * (J_g[a][b] + J_g[b][a])
                    for p, v in J_l[a][b].items():
                        ld[p] = ld.get(p, Fraction(0)) + w * v
                    for p, v in J_l[b][a].items():
                        ld[p] = ld.get(p, Fraction(0)) + w * v
        q0_vec[col] = gc
        v_p0 = rc * D_d
        assert v_p0.denominator == 1
        P0_vec[col] = int(v_p0.numerator)
        for p, v in ld.items():
            if v:
                L_frac[p_idx[p]][col] = v

    A_rows = []
    for r in range(K):
        rlcm = 1
        for x in L_frac[r]:
            rlcm = math.lcm(rlcm, x.denominator)
        irow = [int(x * rlcm) for x in L_frac[r]]
        g = 0
        for x in irow:
            g = math.gcd(g, abs(x))
        if g > 1:
            irow = [x // g for x in irow]
        A_rows.append(irow)

    A_mat = flint.fmpz_mat(A_rows)
    rk = A_mat.rank()
    R = M - rk
    _, U_hnf = A_mat.transpose().hnf(transform=True)
    Z_mat = flint.fmpz_mat([[int(U_hnf[r, j]) for j in range(M)] for r in range(rk, M)])
    Z_red, _ = Z_mat.lll(transform=True)

    print(f"\n================ 2D BERNSTEIN [{lo},{hi}]^2 (d={d}, sym={symmetric}, M={M}, K={K}, R={R}) ================")
    kerI_cnt = 0
    nontriv_list = []
    for i in range(R):
        vec = [int(Z_red[i, j]) for j in range(M)]
        norm2 = sum(x * x for x in vec)
        q0 = sum(q0_vec[j] * vec[j] for j in range(M))
        P0 = sum(P0_vec[j] * vec[j] for j in range(M))
        terms = [(pairs[j], vec[j]) for j in range(M) if vec[j] != 0]
        if q0 == 0 and P0 == 0:
            kerI_cnt += 1
            if i < 6:
                print(f"  b[{i:2d}] ||b||^2={norm2:6d} [in ker(I)]: {terms[:6]}{'...' if len(terms)>6 else ''}")
        else:
            nontriv_list.append((i, norm2, q0, P0, terms))
    print(f"  Total in ker(I): {kerI_cnt}/{R}; Non-trivial (I != 0): {len(nontriv_list)}/{R}")
    for i, norm2, q0, P0, terms in nontriv_list[:6]:
        print(f"  NONTRIV b[{i:2d}] ||b||^2={norm2:8d}, q0={q0}, P0={P0}, nnz={len(terms)}: {terms[:5]}{'...' if len(terms)>5 else ''}")

    # Also check: how many of the R basis vectors come from the IDENTICAL-MELLIN kernel {R_P(u) == 0}?
    # Notice R_P(u) is a rational function with at most 2*(d+2) partial fraction coeffs!
    # Wait: the map P -> (A_1..A_{d+1}, B_1..B_{d+2}) has image dimension <= 2d + 1!
    # In [lo, hi]^2, poles are only at m in [lo+1, d+2], so image dim <= 2*(d - lo + 1)!
    # For d=12, lo=3, hi=9: M=49 (non-sym), 2*(d-lo+1) = 20 => ker(R_P) has dim >= 29!
    # Check dim of ker(R_P)!
    # Evaluate R_{B_{r,s}}(u) at 30 integer points u = 0, 1, ..., 29 using exact Fraction beta!
    fact = [math.factorial(k) for k in range(3 * d + 50)]
    M_mellin = []
    for u_val in range(2 * d + 6):
        row = []
        for r, s in pairs:
            # int_0^1 x^{u+r}(1-x)^{d-r+1} dx * int_0^1 y^{u+s}(1-y)^{d-s} dy
            def f_rs(rr, ss):
                v1 = Fraction(fact[u_val + rr] * fact[d - rr + 1], fact[u_val + d + 2])
                v2 = Fraction(fact[u_val + ss] * fact[d - ss], fact[u_val + d + 1])
                return v1 * v2
            val = f_rs(r, s) if ((not symmetric) or r == s) else (f_rs(r, s) + f_rs(s, r))
            row.append(val)
        M_mellin.append(row)
    # Convert to flint fmpq_mat or scaled fmpz_mat to get rank!
    M_int = []
    for row in M_mellin:
        rlcm = 1
        for x in row:
            rlcm = math.lcm(rlcm, x.denominator)
        M_int.append([int(x * rlcm) for x in row])
    rk_mellin = flint.fmpz_mat(M_int).rank()
    print(f"  EXACT rank of Mellin map P -> R_P(u): {rk_mellin} (so trivial ker(R_P) has dim {M - rk_mellin} out of M={M}!)")


if __name__ == "__main__":
    inspect_2d_kernel(d=12, symmetric=False)
    inspect_2d_kernel(d=12, symmetric=True)
    inspect_2d_kernel(d=16, symmetric=True)
