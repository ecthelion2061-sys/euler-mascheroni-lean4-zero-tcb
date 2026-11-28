"""
Phase 9 — Inventing Tool 1: The Multiplicative-Log-Cancelling Stieltjes + Prime-Sieve Engine (MLC-SPS)
========================================================================================================
Fast C-speed flint.fmpz_mat LLL + 200-digit mpmath verification, testing d = 12..72!
"""

import math
import time
from fractions import Fraction
import mpmath as mp
import flint

mp.mp.dps = 220


def primes_up_to(n: int):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i in range(2, n + 1) if sieve[i]]


def v_p(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def lcm_up_to(n: int) -> int:
    res = 1
    for k in range(2, n + 1):
        res = math.lcm(res, k)
    return res


def harmonic_fractions(d: int):
    H = [Fraction(0)] * (d + 1)
    for m in range(1, d + 1):
        H[m] = H[m - 1] + Fraction(1, m)
    return H


def verify_stieltjes_identity():
    """Verify K(x) = 1/(1-x) + 1/ln(x) == int_0^infty dr / ((r+x)*((ln r)^2 + pi^2)) and moment identity."""
    old_dps = mp.mp.dps
    mp.mp.dps = 40
    max_err = mp.mpf(0)
    for x_val in [mp.mpf('0.1'), mp.mpf('0.37'), mp.mpf('0.9')]:
        lhs = 1 / (1 - x_val) + 1 / mp.log(x_val)
        f = lambda u: mp.exp(u) / ((mp.exp(u) + x_val) * (u**2 + mp.pi**2))
        rhs = mp.quad(f, [-mp.inf, -10, 0, 10, mp.inf])
        err = abs(lhs - rhs)
        if err > max_err:
            max_err = err
    mom_err = mp.mpf(0)
    H_f = harmonic_fractions(5)
    for m in [0, 1, 3, 5]:
        # Substitute x = e^{-t}: int_0^infty e^{-(m+1)t} (1/(1-e^{-t}) - 1/t) dt
        num_int = mp.quad(lambda t: mp.exp(-(m + 1) * t) * (1 / (1 - mp.exp(-t)) - 1 / t), [0, 1, 10, mp.inf])
        exact = mp.euler - mp.mpf(H_f[m].numerator) / mp.mpf(H_f[m].denominator) + mp.log(m + 1)
        err = abs(num_int - exact)
        if err > mom_err:
            mom_err = err
    print(f"[Verify 1] Stieltjes identity max error (40 dps): {mp.nstr(max_err, 6)}", flush=True)
    print(f"[Verify 2] Moment identity int_0^1 x^m K(x)dx = gamma - H_m + ln(m+1) max err: {mp.nstr(mom_err, 6)}", flush=True)
    mp.mp.dps = old_dps


def build_mlc_basis(d: int):
    """Exact canonical unimodular Z-basis of L_mult(d) of rank (d + 1) - pi(d + 1)."""
    ps = primes_up_to(d + 1)
    pset = set(ps)
    basis = []
    for m in range(d + 1):
        val = m + 1
        if val in pset:
            continue
        vec = [0] * (d + 1)
        vec[m] = 1
        tmp = val
        for p in ps:
            if p * p > tmp:
                break
            while tmp % p == 0:
                vec[p - 1] -= 1
                tmp //= p
        if tmp > 1:
            vec[tmp - 1] -= 1
        basis.append(vec)
    for vec in basis:
        for p in ps:
            assert sum(vec[m] * v_p(m + 1, p) for m in range(d + 1)) == 0
    return basis


def build_sieved_mlc_basis(d: int, alpha: float):
    """Intersect L_mult(d) with exact p-adic harmonic cancellation for all primes p in (alpha*d, d], p > sqrt(d)."""
    basis = build_mlc_basis(d)
    ps = [p for p in primes_up_to(d) if p > alpha * d and p * p > d]
    for p in ps:
        w = [0] * (d + 1)
        for m in range(p, d + 1):
            acc = 0
            for j in range(1, m // p + 1):
                acc = (acc + pow(j, -1, p)) % p
            w[m] = acc
        vals = [sum(v[m] * w[m] for m in range(d + 1)) % p for v in basis]
        piv = None
        for idx, val in enumerate(vals):
            if val != 0:
                piv = idx
                break
        if piv is None:
            continue
        inv_piv = pow(vals[piv], -1, p)
        v_piv = basis[piv]
        new_basis = []
        for idx, v in enumerate(basis):
            if idx == piv:
                new_basis.append([p * x for x in v])
            else:
                factor = (vals[idx] * inv_piv) % p
                if factor == 0:
                    new_basis.append(v)
                else:
                    new_basis.append([v[m] - factor * v_piv[m] for m in range(d + 1)])
        basis = new_basis
    return basis, ps


def flint_lll_on_gram(basis_vecs, G_full, scale_bits=450):
    """
    C-speed exact LLL via Cholesky factor L of M = B G_full B^T (M = L L^T),
    so rows of L satisfy ||row_i(L)||^2 = M_{ii}!
    Scale L by 2^{scale_bits} -> fmpz_mat -> flint LLL(transform=True) -> apply exact unimodular T to B!
    """
    k = len(basis_vecs)
    d1 = len(basis_vecs[0])
    # Compute M = B G_full B^T in mpmath
    BG = [[sum(basis_vecs[i][a] * G_full[a][b] for a in range(d1)) for b in range(d1)] for i in range(k)]
    M = [[sum(BG[i][b] * basis_vecs[j][b] for b in range(d1)) for j in range(k)] for i in range(k)]
    # Cholesky: M = L L^T
    L = [[mp.mpf(0)] * k for _ in range(k)]
    for i in range(k):
        for j in range(i + 1):
            s = M[i][j] - sum(L[i][l] * L[j][l] for l in range(j))
            if i == j:
                if s <= 0:
                    raise ValueError(f"Not PD at pivot {i}/{k}: s={mp.nstr(s, 6)}")
                L[i][j] = mp.sqrt(s)
            else:
                L[i][j] = s / L[j][j]
    scale = mp.ldexp(1, scale_bits)
    # Build integer matrix of rows of L * scale
    rows = [[int(mp.nint(L[i][j] * scale)) for j in range(k)] for i in range(k)]
    A = flint.fmpz_mat(rows)
    _, T = A.lll(transform=True, delta=0.99, eta=0.51)
    # Multiply T * basis_vecs in exact Python ints
    B_mat = flint.fmpz_mat(basis_vecs)
    B_red_mat = T * B_mat
    B_red = [[int(B_red_mat[i, j]) for j in range(d1)] for i in range(k)]
    return B_red


def build_hilbert_gram(d: int):
    return [[mp.mpf(1) / (i + j + 1) for j in range(d + 1)] for i in range(d + 1)]


def build_stieltjes_gram(d: int, power_w: float = 0.0):
    """
    100% BLIND Stieltjes Energy Gram Matrix:
        Q(P) = int_{-inf}^{inf} [ e^{(1+power_w)*u} / (u^2 + pi^2) ] * (int_0^1 P(x)/(e^u + x) dx)^2 du
    ZERO digits of gamma enter this matrix!
    """
    N_q = max(90, 2 * d + 24)
    U_max = mp.mpf(32)
    du = 2 * U_max / N_q
    G = [[mp.mpf(0)] * (d + 1) for _ in range(d + 1)]
    for s in range(N_q + 1):
        u = -U_max + s * du
        r = mp.exp(u)
        wt = du * mp.exp((1 + mp.mpf(power_w)) * u) / (u * u + mp.pi ** 2)
        Mvec = [mp.mpf(0)] * (d + 1)
        if r <= 1:
            Mvec[0] = mp.log(1 + 1 / r)
            for m in range(d):
                Mvec[m + 1] = mp.mpf(1) / (m + 1) - r * Mvec[m]
        else:
            top = d + 180
            val = mp.mpf(1) / ((top + 1) * (r + mp.mpf('0.5')))
            for m in range(top - 1, -1, -1):
                val = (mp.mpf(1) / (m + 1) - val) / r
                if m <= d:
                    Mvec[m] = val
        for i in range(d + 1):
            wi = wt * Mvec[i]
            for j in range(i, d + 1):
                G[i][j] += wi * Mvec[j]
    for i in range(d + 1):
        for j in range(i):
            G[i][j] = G[j][i]
    return G


def build_gregory_hybrid_gram(d: int, num_moments: int, weight_scale):
    G = build_hilbert_gram(d)
    for j in range(num_moments):
        b = [mp.mpf(0)] * (d + 1)
        b[0] = mp.mpf(1) / (j + 1)
        for m in range(d):
            b[m + 1] = b[m] * (m + 1) / (m + j + 2)
        for i in range(d + 1):
            wi = weight_scale * b[i]
            for l in range(i, d + 1):
                G[i][l] += wi * b[l]
    for i in range(d + 1):
        for l in range(i):
            G[i][l] = G[l][i]
    return G


def evaluate_candidates(label: str, d: int, B_red, H_fracs, d_lcm: int):
    gamma = mp.euler
    ln_lcm = math.log(d_lcm)
    best = None
    for idx, c in enumerate(B_red):
        q = sum(c)
        if q == 0:
            continue
        p_rat = Fraction(0)
        for m in range(1, d + 1):
            if c[m] != 0:
                p_rat += c[m] * H_fracs[m]
        D_eff = p_rat.denominator
        p_num = p_rat.numerator
        I_val = mp.mpf(q) * gamma - mp.mpf(p_num) / mp.mpf(D_eff)
        abs_I = abs(I_val)
        if abs_I == 0:
            continue
        ln_I = float(mp.log(abs_I))
        ln_Deff = math.log(D_eff) if D_eff > 1 else 0.0
        rho_lcm = (ln_lcm + ln_I) / d
        rho_eff = (ln_Deff + ln_I) / d
        c_inf = max(abs(x) for x in c)
        rec = (rho_eff, rho_lcm, idx, q, D_eff, abs_I, c_inf, ln_Deff / d, ln_I / d, c)
        if best is None or rec[0] < best[0]:
            best = rec
    if best is None:
        print(f"  [{label:26s}] d={d:2d}: no vector with q != 0 found!", flush=True)
        return None
    rho_eff, rho_lcm, idx, q, D_eff, abs_I, c_inf, den_rate, err_rate, c = best
    print(
        f"  [{label:26s}] d={d:2d} | rk={len(B_red):2d} | "
        f"lnD/d={den_rate:6.3f} | ln|I|/d={err_rate:7.3f} | "
        f"rho_lcm={rho_lcm:+7.4f} | rho_eff={rho_eff:+7.4f} | "
        f"|q|={abs(q):9.2e} | |I|={mp.nstr(abs_I, 4)}",
        flush=True,
    )
    return best


def main():
    t0 = time.time()
    print("=" * 115, flush=True)
    print("PHASE 9 — TOOL 1: MULTIPLICATIVE-LOG-CANCELLING STIELTJES + PRIME-SIEVE ENGINE (MLC-SPS)", flush=True)
    print("100% BLIND TO GAMMA | C-speed flint LLL | 220-digit mpmath", flush=True)
    print("=" * 115, flush=True)
    verify_stieltjes_identity()
    print(flush=True)

    for d in [12, 18, 24, 30, 36, 48, 60]:
        H_fracs = harmonic_fractions(d)
        d_lcm = lcm_up_to(d)
        basis_mlc = build_mlc_basis(d)
        print(
            f"\n--- d = {d} | ln(d_d)/d = {math.log(d_lcm)/d:.4f} | "
            f"pi(d+1) = {len(primes_up_to(d+1))} | rank(L_mult) = {len(basis_mlc)} ---",
            flush=True,
        )

        # I-A: Blind Hilbert L^2([0,1])
        G_hilb = build_hilbert_gram(d)
        B_hilb = flint_lll_on_gram(basis_mlc, G_hilb, scale_bits=550)
        evaluate_candidates("I-A: Blind L2(Hilbert)", d, B_hilb, H_fracs, d_lcm)

        # I-B: Blind Stieltjes Energy (unweighted)
        G_st = build_stieltjes_gram(d, power_w=0.0)
        B_st = flint_lll_on_gram(basis_mlc, G_st, scale_bits=550)
        evaluate_candidates("I-B: Blind Stieltjes", d, B_st, H_fracs, d_lcm)

        # I-B2: Blind Stieltjes Energy (r-weighted: emphasizes small r near branch point!)
        G_st_neg = build_stieltjes_gram(d, power_w=-0.5)
        B_st_neg = flint_lll_on_gram(basis_mlc, G_st_neg, scale_bits=550)
        evaluate_candidates("I-B2: Blind Stieltjes r^-0.5", d, B_st_neg, H_fracs, d_lcm)

        # I-C: Blind Gregory-Moment Hybrid
        G_greg = build_gregory_hybrid_gram(d, num_moments=max(3, d // 2), weight_scale=mp.mpf(10) ** 30)
        B_greg = flint_lll_on_gram(basis_mlc, G_greg, scale_bits=550)
        evaluate_candidates("I-C: Blind Gregory-Mom", d, B_greg, H_fracs, d_lcm)

        # I-D: Prime-Sieved Sublattices alpha = 0.70, 0.55 on Blind Stieltjes
        for alpha in [0.70, 0.55]:
            basis_sieve, sieved_ps = build_sieved_mlc_basis(d, alpha)
            B_sieve = flint_lll_on_gram(basis_sieve, G_st, scale_bits=550)
            evaluate_candidates(f"I-D: Sieve a={alpha:.2f} ({len(sieved_ps)}p)", d, B_sieve, H_fracs, d_lcm)

    print(f"\nDone in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
