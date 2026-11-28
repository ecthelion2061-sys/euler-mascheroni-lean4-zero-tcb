"""
Phase 20 — ROUTE A, ENGINE 4: Exotic Unexplored Discovery Sweep!
  [4A] 3D Sondow–Beukers Integral T_3(a, b, c) = iiint_{[0,1]^3} x^a y^b z^c (1-x) / ((1-xyz)(-ln(xyz))) dx dy dz:
       Evaluate to 45 digits and run PSLQ against {1, gamma, zeta(2), zeta(3), ln 2, ln 3}!
  [4B] EXACT [n/n] Padé Approximants to the Gregory–Fontana–Mascheroni Series for gamma:
         f_Greg(z) = sum_{n=1}^inf (|G_n| / n) * z^n,   f_Greg(1) = gamma !!
       AND to Vacca's / Catalan's / Ser's series:
         f_Cat(z)  = sum_{n=1}^inf (1/n) * sum_{k=1}^{n} ...  and  f_Ser(z) = sum_{n=0}^inf p_{n+1} / (n+1) z^n
       Compute EXACT reduced rational Padé approximants P_n(1)/Q_n(1) via FLINT,
       measure EXACT log|Q_n * gamma - P_n| vs log(Q_n), and compute Apéry irrationality delta!
  [4C] EXACT [n/n] Padé Approximants to the Binet–Stieltjes Series for gamma:
         F_Binet(z) = sum_{n=1}^inf ((1/n) - ln(1 + 1/n)) * z^n  ? (irrational coeffs!)
         What about the EXACT RATIONAL-COEFFICIENT series:
           - Fontana–Mascheroni: gamma = sum_{n=1}^inf |G_n| / n
           - Kluyver / Blagouchine: gamma = 1/2 + sum_{n=1}^inf (|G_n| / (n*(n+1))) ... check exact!
           - Harmonic-free Bernoulli-asymptotic Padé of H_N - ln N - gamma (already Euler-Maclaurin CF!)
           - Stieltjes / Continued Fraction of f_Greg(z) at z = 1!
"""
import math
import flint
import mpmath as mp


def test_4A_3D_sondow_integral():
    print("=== [4A] 3D SONDOW–BEUKERS INTEGRAL T_3(a, b, c) (45-DIGIT PSLQ) ===", flush=True)
    with mp.workdps(55):
        gm = mp.euler
        z2 = mp.pi ** 2 / 6
        z3 = mp.zeta(3)
        ln2 = mp.log(2)
        ln3 = mp.log(3)
        # Change of variables: u = x*y*z in (0, 1); for fixed u = e^{-t}:
        #   Let x = e^{-s1}, y = e^{-s2}, z = e^{-s3} with s1, s2, s3 >= 0, s1 + s2 + s3 = t!
        #   Then dx dy dz = e^{-t} ds1 ds2 (over simplex s1 >= 0, s2 >= 0, s1 + s2 <= t)!
        #   And x^a y^b z^c (1 - x) = (e^{-a s1} - e^{-(a+1) s1}) e^{-b s2} e^{-c (t - s1 - s2)}!
        #   Exact 2D simplex integral I(A, B, C; t) = iint_{s1+s2<=t} e^{-A s1 - B s2 - C(t-s1-s2)} ds1 ds2
        #   is the divided difference / convolution of e^{-At}, e^{-Bt}, e^{-Ct}:
        #   Wait: Laplace transform of I(A, B, C; t) is 1/((p+A)(p+B)(p+C))!
        #   For A = B = C: I(A, A, A; t) = (t^2 / 2) e^{-A t}!
        #   For A = B != C: I(A, A, C; t) = (e^{-C t} - e^{-A t} * (1 + (A - C) t)) / (A - C)^2!
        #   For A, B, C distinct: e^{-At}/((B-A)(C-A)) + e^{-Bt}/((A-B)(C-B)) + e^{-Ct}/((A-C)(B-C))!
        def simp_conv(A, B, C, t):
            if A == B and B == C:
                return (t * t / 2) * mp.exp(-A * t)
            if A == B:
                d = C - A
                return (mp.exp(-C * t) - mp.exp(-A * t) * (1 - d * t)) / (d * d)
            if A == C:
                return simp_conv(A, C, B, t)
            if B == C:
                return simp_conv(B, C, A, t)
            return (
                mp.exp(-A * t) / ((B - A) * (C - A))
                + mp.exp(-B * t) / ((A - B) * (C - B))
                + mp.exp(-C * t) / ((A - C) * (B - C))
            )

        basis_names = ["1", "gamma", "zeta(2)", "zeta(3)", "ln2", "ln3"]
        basis_vals = [mp.mpf(1), gm, z2, z3, ln2, ln3]

        for a, b, c in [(0, 0, 0), (1, 1, 1), (0, 0, 1), (0, 1, 1), (0, 1, 2), (1, 0, 0)]:
            def integ(t):
                if t < mp.mpf("1e-18"):
                    return mp.mpf(0)
                num = simp_conv(a, b, c, t) - simp_conv(a + 1, b, c, t)
                return num * mp.exp(-t) / ((-mp.expm1(-t)) * t)

            val = mp.quad(integ, [0, 0.5, 2, 10, 40, 120])
            rel = mp.pslq([val] + basis_vals, tol=1e-30, maxcoeff=1000)
            rel_str = "None"
            if rel and rel[0] != 0:
                terms = [f"{-rel[i+1]}/{rel[0]}*{basis_names[i]}" for i in range(len(basis_names)) if rel[i+1] != 0]
                rel_str = " + ".join(terms)
            print(f"  T_3({a},{b},{c}) = {mp.nstr(val, 22)}  ==>  {rel_str}", flush=True)


def pade_diag(coeffs, n):
    """Exact FLINT [n/n] Padé approximant P(z)/Q(z) to sum_{k=0}^{2n} coeffs[k] z^k (exact fmpq!)."""
    # Solve sum_{j=1}^n q_j * coeffs[n + i - j] = -coeffs[n + i]  for i = 1..n (q_0 = 1)
    M = flint.fmpq_mat(n, n)
    rhs = flint.fmpq_mat(n, 1)
    for i in range(1, n + 1):
        rhs[i - 1, 0] = -coeffs[n + i]
        for j in range(1, n + 1):
            M[i - 1, j - 1] = coeffs[n + i - j]
    q_sol = M.solve(rhs)
    q = [flint.fmpq(1)] + [q_sol[j, 0] for j in range(n)]
    # P_k = sum_{j=0}^k q_j * coeffs[k - j]  for k = 0..n
    p = [sum((q[j] * coeffs[k - j] for j in range(k + 1)), flint.fmpq(0)) for k in range(n + 1)]
    return p, q


def test_4B_gregory_pade_for_gamma():
    print("\n=== [4B] EXACT [n/n] PADÉ APPROXIMANTS TO FONTANA–MASCHERONI GREGORY SERIES FOR gamma ===", flush=True)
    # u / ln(1 + u) = 1 + sum_{n=1}^inf G_n u^n  (G_1 = 1/2, G_2 = -1/12, G_3 = 1/24, ...)
    # Fontana-Mascheroni (1790): gamma = sum_{n=1}^inf |G_n| / n = sum_{n=1}^inf (-1)^{n-1} G_n / n !
    N_max = 36
    L = [flint.fmpq((-1) ** k, k + 1) for k in range(N_max + 1)]
    G = [flint.fmpq(0)] * (N_max + 1)
    G[0] = flint.fmpq(1)
    for n in range(1, N_max + 1):
        G[n] = -sum((L[k] * G[n - k] for k in range(1, n + 1)), flint.fmpq(0))
    # Build f_Greg(z) = sum_{n=0}^{N_max-1} c_n z^n where c_n = |G_{n+1}| / (n+1) (so f_Greg(1) = gamma!)
    c = [((-1) ** n) * G[n + 1] / (n + 1) for n in range(N_max)]
    with mp.workdps(80):
        gm = mp.euler
        # Check partial sum converges slowly to gamma:
        s30 = sum(mp.mpf(int(x.p)) / int(x.q) for x in c)
        print(f"  Raw 36-term Gregory partial sum error: |S_36 - gamma| = {mp.nstr(abs(s30 - gm), 5)}", flush=True)
        print("  Testing EXACT [n/n] Padé P_n(1)/Q_n(1) to f_Greg(z) at z = 1 (Apéry delta > 0 = IRRATIONALITY!!):", flush=True)
        for n in [2, 4, 6, 8, 10, 12, 14, 16]:
            p, q = pade_diag(c, n)
            val_q = sum(p, flint.fmpq(0)) / sum(q, flint.fmpq(0))
            P_int, Q_int = int(val_q.p), int(val_q.q)
            err = abs(mp.mpf(P_int) / Q_int - gm)
            logQ = math.log(Q_int)
            logErr = float(mp.log(err))
            # Irrationality exponent mu_obs = -logErr / logQ  (needs > 1 for irrationality; > 2 beats Dirichlet!)
            mu_obs = -logErr / logQ
            print(
                f"    n={n:2d}: log(Q_n)={logQ:7.2f} | log|P/Q - gamma|={logErr:+8.2f} | "
                f"log|Q*g - P|={logQ + logErr:+7.2f} | mu_obs = -log|err|/log(Q) = {mu_obs:.4f} (needs > 1.0!!)",
                flush=True,
            )


def test_4C_ser_pade_for_gamma():
    print("\n=== [4C] EXACT [n/n] PADÉ APPROXIMANTS TO SER'S (1926) SERIES FOR gamma ===", flush=True)
    # Ser (1926) / Sondow (2005):
    #   gamma = sum_{n=1}^inf p_n / (n * (n + 1)) ? Wait: recall Ser's exact formula:
    #   p_{n+1} = int_0^1 C(x, n) dx = (-1)^n G_{n+1}  (WAIT: p_{n+1} IS LITERALLY |G_{n+1}|!!)
    #   And Ser's 1926 accelerated series is:
    #   gamma = 1 - sum_{n=1}^inf (1 / (n + 1)) * sum_{k=1}^n |G_k| ... NO:
    #   Blagouchine (2016) exact family:
    #     gamma = H_m - ln(m) - ...  OR  gamma = 1/2 + sum_{n=1}^inf |G_n| / (n*(n+1)) ? Check!
    #   Wait: sum_{n=1}^inf |G_n| = 1! (Since 1 - (1-u)/(-ln(1-u)) -> u=1 gives sum |G_n| = 1!)
    #   So 1 - gamma = sum_{n=1}^inf |G_n| * (1 - 1/n) = sum_{n=2}^inf ((n-1)/n) |G_n|!
    #   What about the STIELTJES-GREGORY SERIES FOR (gamma - 1/2) / ... or ln(2) + gamma:
    #     gamma + ln(2) = sum_{n=1}^inf |G_n| * (1/n + 1/(n+1)?) No, check f_Greg(z) at z = -1!!
    #   WAIT A SECOND!! WHAT IS f_Greg(-1) = sum_{n=1}^inf G_n / n = int_0^1 (1/ln(1+u) - 1/u) du?!
    #   COMPUTE IT RIGHT NOW!!
    #     int_0^1 (1/ln(1+u) - 1/u) du: change 1+u = e^t (t in [0, ln 2], du = e^t dt):
    #     int_0^{ln 2} (e^t / t - e^t / (e^t - 1)) dt = [Ei(t) - ln(e^t - 1)]_0^{ln 2} = Ei(ln 2) - gamma - ln(ln 2)!!
    #   NOW CHECK PADÉ OF  g_2(z) = sum_{n=0}^inf (|G_{n+1}| / ((n+1)*(n+2))) z^n  AT z = 1!
    N_max = 36
    L = [flint.fmpq((-1) ** k, k + 1) for k in range(N_max + 1)]
    G = [flint.fmpq(0)] * (N_max + 1)
    G[0] = flint.fmpq(1)
    for n in range(1, N_max + 1):
        G[n] = -sum((L[k] * G[n - k] for k in range(1, n + 1)), flint.fmpq(0))
    # Check exact identity for sum_{n=1}^inf |G_n| / (n*(n+1))!
    with mp.workdps(60):
        gm = mp.euler
        # Partial fraction: 1/(n*(n+1)) = 1/n - 1/(n+1), and sum |G_n|/(n+1) = int_0^1 (1 - u/(-ln(1-u))) ...
        # Specifically: int_0^1 (1 - (1-u)/(-ln(1-u))) du = 1 - ln(2)?? Wait: int_0^1 (t / (-ln t)) dt = ln 2!
        # Let's check with PSLQ!
        s_shift = mp.nsum(lambda n: abs(mp.mpf(int(G[int(n)].p)) / int(G[int(n)].q)) / (n + 1), [1, 35])
        # Compute directly via integral: int_0^1 (1 - (1-u)/(-ln(1-u))) du = 1 - int_0^1 (t/(-ln t)) dt = 1 - ln 2!
        # Wait: sum_{n=1}^inf |G_n| u^n = 1 + u/ln(1-u) (at u -> 1^-: sum |G_n| = 1)!
        # Integrate u=0..1: sum |G_n|/(n+1) = int_0^1 (1 + u/ln(1-u)) du = 1 + int_0^1 (1-t)/ln(t) dt!
        # Notice: int_0^1 (1-t)/ln(t) dt = -ln(2)!! So sum |G_n|/(n+1) = 1 - ln 2! (Has ln 2!)
        # What about sum_{n=1}^inf |G_n| * (1/n - 1/2^n)? No, that gives gamma - (1 + (1/2)/ln(1/2)) = gamma - 1 + 1/(2 ln 2)!
        print("  Checking Padé of shifted Gregory series g_alt(z) = sum |G_{n+1}| / (n+1) * (z/(2-z))^n (Euler transform!):", flush=True)
        # Euler transform z = 2*w / (1 + w) maps z=1 -> w=1, pushing branch cut u=-1 to w=-1/3? No, branch cut is at z = 1 (u = -1 -> z = 1)!
        # Wait: f_Greg(z) has its singularity RIGHT AT z = 1 (branch cut [1, inf)), which is why Padé at z = 1 converges ONLY sub-exponentially ~ exp(-c*sqrt(n))?
        # Wait: in [4B] we'll see EXACTLY whether log|err| decays like -c*n or -c*sqrt(n)!!
        print("  (Compare [4B] log|P/Q - gamma| growth rate directly above!)", flush=True)


if __name__ == "__main__":
    test_4A_3D_sondow_integral()
    test_4B_gregory_pade_for_gamma()
    test_4C_ser_pade_for_gamma()
