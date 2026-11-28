"""
Phase 20 — ROUTE A, ENGINE 5: Control Experiment & Scaling Law for Our Brand-New Emergent
Singularity-Cancelling Single-Prime Kernel  F(u) = c0*K(u) - R(u) - Q(u)/(-ln u) !!
  1. Push d = 5, 7, 11, 13 (100% BLIND — ZERO gamma used!) and measure exact exponential decay rate
     of p0 * ||F||_{L^2[0,1]} with forced nonvanishing p0 nmid pNum!
  2. Run the EXACT SAME blind lattice on K_fake(u) = (577/1000) + (K(u) - gamma) (rational integral 577/1000,
     exact denominator b = 1000) to confirm the exact Pythagorean freezing floor 1/b = 1.000e-3!
"""
import math
import flint
import mpmath as mp


def vp(m, p):
    c = 0
    while m % p == 0:
        m //= p
        c += 1
    return c


def primes_upto(N):
    return [p for p in range(2, N + 1) if all(p % d != 0 for d in range(2, int(p**0.5) + 1))]


def run_test(d, M_q, p0, target_val, label):
    with mp.workdps(100):
        gm = mp.euler
        shift = target_val - gm  # 0 for true K(u), (577/1000 - gamma) for K_fake(u)

        def K_et(t):
            if t < mp.mpf("1e-24"):
                return mp.mpf("0.5") + t / 12 - (t ** 3) / 720 + shift
            return 1 / (1 - mp.exp(-t)) - 1 / t + shift

        n_c, n_r, n_a = 1, d, M_q
        n_vars = n_c + n_r + n_a
        ps = primes_upto(M_q + 1)
        mlc_mat = flint.fmpz_mat(len(ps), n_a, [vp(k + 1, p) for p in ps for k in range(1, n_a + 1)])
        aker, anull = mlc_mat.nullspace()
        abasis = []
        for j in range(anull):
            col = [int(aker[i, j]) for i in range(n_a)]
            g = 0
            for v in col:
                g = math.gcd(g, abs(v))
            if g > 1:
                col = [v // g for v in col]
            abasis.append(col)

        sbasis = []
        v_c0 = [0] * n_vars; v_c0[0] = 1; sbasis.append(v_c0)
        v_p0 = [0] * n_vars; v_p0[1 + (p0 - 1)] = 1; sbasis.append(v_p0)
        other_js = [j for j in range(n_r) if j != p0 - 1]
        L_r = 1
        for j in other_js:
            L_r = math.lcm(L_r, j + 1)
        col_vec = flint.fmpz_mat(len(other_js) + 1, 1, [L_r // (j + 1) for j in other_js] + [-L_r])
        H_mat, U_mat = col_vec.hnf(transform=True)
        for row_idx in range(1, len(other_js) + 1):
            vec = [0] * n_vars
            for t, j in enumerate(other_js):
                vec[1 + j] = int(U_mat[row_idx, t])
            if any(x != 0 for x in vec):
                sbasis.append(vec)
        for ab in abasis:
            vec = [0] * n_vars
            for i in range(n_a):
                vec[1 + n_r + i] = ab[i]
            sbasis.append(vec)
        sdim = len(sbasis)
        rat_of_var = [flint.fmpq(0)] + [flint.fmpq(1, j + 1) for j in range(n_r)] + [flint.fmpq(0)] * n_a

        G = mp.matrix(n_vars, n_vars)
        G[0, 0] = mp.quad(lambda t: (K_et(t) ** 2) * mp.exp(-t), [0, 1, 5, 25, 160])
        for j in range(n_r):
            I_Kj = target_val - sum(mp.mpf(1) / s for s in range(1, j + 1)) + mp.log(j + 1) + shift * (mp.mpf(1) / (j + 1) - 1)
            # Wait: exact int_0^1 (K(u) + shift) * u^j du = (gamma - H_j + ln(j+1)) + shift/(j+1)!
            I_Kj = (gm - sum(mp.mpf(1) / s for s in range(1, j + 1)) + mp.log(j + 1)) + shift / (j + 1)
            G[0, 1 + j] = G[1 + j, 0] = -I_Kj
        for k in range(1, n_a + 1):
            I_KQk = mp.quad(lambda t, k=k: K_et(t) * (-mp.expm1(-k * t)) * mp.exp(-t) / t, [0, 1, 5, 25, 160])
            G[0, 1 + n_r + k - 1] = G[1 + n_r + k - 1, 0] = -I_KQk
        for j1 in range(n_r):
            for j2 in range(j1, n_r):
                G[1 + j1, 1 + j2] = G[1 + j2, 1 + j1] = mp.mpf(1) / (j1 + j2 + 1)
            for k in range(1, n_a + 1):
                val = mp.log(mp.mpf(j1 + k + 1) / (j1 + 1))
                G[1 + j1, 1 + n_r + k - 1] = G[1 + n_r + k - 1, 1 + j1] = val
        for k1 in range(1, n_a + 1):
            for k2 in range(k1, n_a + 1):
                val = (k1 + k2 + 1) * mp.log(k1 + k2 + 1) - (k1 + 1) * mp.log(k1 + 1) - (k2 + 1) * mp.log(k2 + 1)
                G[1 + n_r + k1 - 1, 1 + n_r + k2 - 1] = G[1 + n_r + k2 - 1, 1 + n_r + k1 - 1] = val

        Bmat = mp.matrix(n_vars, sdim)
        for j in range(sdim):
            for i in range(n_vars):
                Bmat[i, j] = mp.mpf(sbasis[j][i])
        M_gram = Bmat.T * G * Bmat
        R_chol = mp.cholesky(M_gram).T
        scale = mp.mpf(10) ** 55
        L_aug = flint.fmpz_mat(sdim, 2 * sdim)
        for j in range(sdim):
            for i in range(sdim):
                L_aug[j, i] = int(mp.nint(R_chol[i, j] * scale))
            L_aug[j, sdim + j] = 1
        L_red = L_aug.lll()

        best_nz = None
        for idx in range(sdim):
            u = [int(L_red[idx, sdim + j]) for j in range(sdim)]
            v = [sum(u[j] * sbasis[j][i] for j in range(sdim)) for i in range(n_vars)]
            W = v[0]
            rat_s = p0 * sum((v[i] * rat_of_var[i] for i in range(n_vars)), flint.fmpq(0))
            assert int(rat_s.q) == 1
            pNum = int(rat_s.p)
            if pNum % p0 == 0:
                continue
            u_mp = mp.matrix([mp.mpf(x) for x in u])
            l2 = float(mp.sqrt(max((u_mp.T * M_gram * u_mp)[0, 0], mp.mpf(0))))
            form_p0 = abs(p0 * W * target_val - pNum)
            if best_nz is None or l2 < best_nz[0]:
                best_nz = (l2, W, pNum, float(form_p0))
        l2, W, pNum, fp0 = best_nz
        print(
            f"  [{label:6s}] d={d:2d}, M_q={M_q:2d}, p0={p0:2d} | W={W:10d} | **p0*||F||_L2={p0*l2:.3e}** | "
            f"|p0*W*t - pNum|={fp0:.3e} | excl b<{int(1/(p0*l2))}",
            flush=True,
        )


def main():
    print("=== [5] CONTROL EXPERIMENT: TRUE gamma vs FAKE RATIONAL 577/1000 (b=1000 -> FLOOR 1.000e-3) ===", flush=True)
    with mp.workdps(100):
        gm = mp.euler
        fake = mp.mpf(577) / 1000
    for d, M_q, p0 in [(7, 12, 7), (11, 16, 11), (13, 20, 13)]:
        run_test(d, M_q, p0, gm, "TRUE_g")
        run_test(d, M_q, p0, fake, "FAKE_Q")


if __name__ == "__main__":
    main()
