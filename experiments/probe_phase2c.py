import math
import sys
import time
from fractions import Fraction
import mpmath as mp
import flint

sys.stdout.reconfigure(encoding="utf-8")
mp.mp.dps = 260
GAMMA_MP = mp.euler


def frac_matrix_det_poly(mat_a, mat_b, xi=GAMMA_MP):
    n = len(mat_a)
    row_lcms = []
    int_a = [[0] * n for _ in range(n)]
    int_b = [[0] * n for _ in range(n)]
    for i in range(n):
        L = 1
        for j in range(n):
            L = math.lcm(L, mat_a[i][j].denominator)
            L = math.lcm(L, mat_b[i][j].denominator)
        row_lcms.append(L)
        for j in range(n):
            int_a[i][j] = mat_a[i][j].numerator * (L // mat_a[i][j].denominator)
            int_b[i][j] = mat_b[i][j].numerator * (L // mat_b[i][j].denominator)

    deg_bound = sum(1 for i in range(n) if any(int_b[i][j] != 0 for j in range(n)))
    vals = []
    for k in range(deg_bound + 1):
        M = flint.fmpz_mat([[int_a[i][j] + k * int_b[i][j] for j in range(n)] for i in range(n)])
        vals.append(int(M.det()))

    diffs = list(vals)
    newton = [diffs[0]]
    for d in range(1, deg_bound + 1):
        diffs = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
        newton.append(diffs[0])

    Dfac = math.factorial(deg_bound)
    coeffs_int = [0] * (deg_bound + 1)
    ff = [1]
    for d in range(deg_bound + 1):
        scale = newton[d] * (Dfac // math.factorial(d))
        for p_idx, c in enumerate(ff):
            coeffs_int[p_idx] += scale * c
        new_ff = [0] * (len(ff) + 1)
        for p_idx, c in enumerate(ff):
            new_ff[p_idx] -= d * c
            new_ff[p_idx + 1] += c
        ff = new_ff

    while len(coeffs_int) > 1 and coeffs_int[-1] == 0:
        coeffs_int.pop()

    prod_lcm = 1
    for L in row_lcms:
        prod_lcm *= L
    denom_total = Dfac * prod_lcm

    g = 0
    for c in coeffs_int:
        g = math.gcd(g, abs(c))
    if g == 0:
        return None
    prim = [c // g for c in coeffs_int]
    log_inv_cont = float(mp.log(denom_total) - mp.log(g))

    val_prim = mp.mpf(0)
    for c in reversed(prim):
        val_prim = val_prim * xi + mp.mpf(c)

    if val_prim == 0:
        log_prim = float("-inf")
        log_det = float("-inf")
    else:
        log_prim = float(mp.log(abs(val_prim)))
        log_det = log_prim - log_inv_cont

    return {
        "deg": len(prim) - 1,
        "log_det": log_det,
        "log_inv_cont": log_inv_cont,
        "log_prim": log_prim,
        "prim": prim,
    }


def build_gregory(Nmax):
    G = [Fraction(0)] * (Nmax + 1)
    G[0] = Fraction(1)
    for n in range(1, Nmax + 1):
        s = Fraction(0)
        for k in range(1, n + 1):
            s += Fraction((-1) ** k, k + 1) * G[n - k]
        G[n] = -s
    absG = [abs(G[n]) for n in range(Nmax + 1)]
    part_sum = [Fraction(0)] * (Nmax + 1)
    for k in range(1, Nmax + 1):
        part_sum[k] = part_sum[k - 1] + absG[k] / k
    return G, absG, part_sum


def run_exp14_extended():
    G, absG, part_sum = build_gregory(80)

    print("================ EXP 14A EXTENDED (n=4..28): Degree-1 Gregory-Orthogonal Approximation to gamma ================")
    for n in [4, 6, 8, 10, 12, 16, 20, 24, 28]:
        A = [[Fraction(0)] * n for _ in range(n)]
        B = [[Fraction(0)] * n for _ in range(n)]
        for j in range(n):
            A[0][j] = -part_sum[j]
            B[0][j] = Fraction(1)
        for i in range(1, n):
            for j in range(n):
                A[i][j] = absG[i + j]
                B[i][j] = Fraction(0)
        res = frac_matrix_det_poly(A, B)
        # prim = [c0, c1] => c1*gamma + c0
        c0, c1 = res["prim"][0], res["prim"][1]
        log_q = float(mp.log(abs(c1)))
        log_err = res["log_prim"] - log_q  # log |gamma + c0/c1|
        # irrationality exponent delta: |gamma - p/q| = q^{-(1 + delta)} => delta = -log_err/log_q - 1
        delta = (-log_err / log_q) - 1.0 if log_q > 0 else float("nan")
        print(
            f"  n={n:2d} | log|det|/n^2={res['log_det']/(n*n):+8.4f} | "
            f"log(1/cont)/n^2={res['log_inv_cont']/(n*n):+8.4f} | "
            f"log|P(g)|={res['log_prim']:+8.2f} | log|q|={log_q:+8.2f} | "
            f"log|err|={log_err:+8.2f} | delta={delta:+7.4f}"
        )

    print("\n================ EXP 14B EXTENDED (n=4..28): Symmetric 1-Border Gregory Matrix (deg 2 in gamma) ================")
    for n in [4, 8, 12, 16, 20, 24, 28]:
        A = [[Fraction(0)] * n for _ in range(n)]
        B = [[Fraction(0)] * n for _ in range(n)]
        A[0][0] = Fraction(0)
        B[0][0] = Fraction(1)
        for j in range(1, n):
            A[0][j] = -part_sum[j]
            B[0][j] = Fraction(1)
            A[j][0] = -part_sum[j]
            B[j][0] = Fraction(1)
        for i in range(1, n):
            for j in range(1, n):
                A[i][j] = absG[i + j - 1]
                B[i][j] = Fraction(0)
        res = frac_matrix_det_poly(A, B)
        print(
            f"  n={n:2d} | log|det|/n^2={res['log_det']/(n*n):+8.4f} | "
            f"log(1/cont)/n^2={res['log_inv_cont']/(n*n):+8.4f} | "
            f"log|P(g)|={res['log_prim']:+8.2f} | rho=log|P(g)|/n^2={res['log_prim']/(n*n):+8.4f}"
        )

    print("\n================ EXP 14D: Shifted Gregory Bulk |G_{i+j+s}| with s=0,1,2,n/2 + 1-row gamma-tail ================")
    # Wait: what if we use T_{j+s} = gamma - part_sum[j+s] with bulk |G_{i+j+s}|?
    for s_label, s_fn in [("s=0", lambda n: 0), ("s=2", lambda n: 2), ("s=n//2", lambda n: n // 2), ("s=n", lambda n: n)]:
        print(f"  [{s_label}]")
        for n in [8, 12, 16, 20]:
            s = s_fn(n)
            A = [[Fraction(0)] * n for _ in range(n)]
            B = [[Fraction(0)] * n for _ in range(n)]
            for j in range(n):
                A[0][j] = -part_sum[j + s]
                B[0][j] = Fraction(1)
            for i in range(1, n):
                for j in range(n):
                    A[i][j] = absG[i + j + s]
                    B[i][j] = Fraction(0)
            res = frac_matrix_det_poly(A, B)
            c0, c1 = res["prim"][0], res["prim"][1]
            log_q = float(mp.log(abs(c1)))
            log_err = res["log_prim"] - log_q
            delta = (-log_err / log_q) - 1.0 if log_q > 0 else float("nan")
            print(
                f"    n={n:2d}, s={s:2d} | log|P(g)|={res['log_prim']:+8.2f} | "
                f"log|q|={log_q:+8.2f} | log|err|={log_err:+8.2f} | delta={delta:+7.4f}"
            )

    print("\n================ EXP 14E: ALTERNATING (signed) Gregory G_n vs |G_n| and Stirling/Cauchy Reciprocal! ================")
    # Wait: gamma = sum_{n=1}^inf |G_n|/n, AND ALSO:
    # Blagouchine / Vacca / Fontana-Mascheroni / Stirling series!
    # Check: 1 - gamma = sum_{n=1}^inf |G_n|/(n+1)? Wait:
    #   int_0^1 (1 - x) * g(x) dx = gamma - int_0^1 x g(x) dx?
    #   Wait: g(x) = 1/x + 1/ln(1-x), int_0^1 (1/x + 1/ln(1-x)) dx = gamma.
    #   What about int_0^1 (1/(1+x) * ...) or shifted moments:
    #   What is sum_{n=1}^inf |G_n| / (n + m) ?
    #   Check! |G_n| = int_0^1 u^{n-1} dmu_G(u).
    #   Wait: sum_{n=1}^inf |G_n| / (n + 1) = 1 - gamma!! LET'S CHECK:
    #     1/2 / 2 + 1/12 / 3 + 1/24 / 4 + ... = int_0^1 (1/x + 1/ln(1-x)) x dx? No, sum |G_n| x^n = 1 + x/ln(1-x),
    #     so int_0^1 (1 + x/ln(1-x)) dx = 1 + int_0^1 x/ln(1-x) dx = 1 - ln(2)! (Wait: let's check!)
    #   Aha! int_0^1 x^{m-1} (1/x + 1/ln(1-x)) dx = int_0^1 (x^{m-2} + x^{m-1}/ln(1-x)) dx:
    #     For m=1: gamma!
    #     For m=2: 1 - ln 2? Let's check numerically with mpmath!
    for m in range(1, 5):
        s_val = mp.nsum(lambda k: abs(mp.mpf(G[int(k)].numerator) / G[int(k)].denominator) / (k + m - 1), [1, 70])
        # Wait use exact integral for accuracy:
        val_int = mp.quad(lambda t: (t ** (m - 1)) * (1 / t + 1 / mp.log(1 - t)), [0, 1])
        rel = mp.identify(val_int, ["gamma", "log(2)", "log(3)", "log(5)", "log(pi)", "pi"])
        print(f"  m={m}: int_0^1 t^{m-1}(1/t + 1/ln(1-t)) dt = {mp.nstr(val_int, 18)}  ~ {rel}")


if __name__ == "__main__":
    t0 = time.time()
    run_exp14_extended()
    print(f"\nTotal elapsed: {time.time() - t0:.2f}s")
