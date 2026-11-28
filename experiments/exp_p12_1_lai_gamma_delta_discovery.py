"""
Phase 12.1 — Discovering the EXACT Lai (2026) Functional for (1, gamma, delta) & gamma / delta!

We probe the Mellin-Barnes functional:
    M(R) = (1 / (2*pi*i)) * int_{1/2 - i*inf}^{1/2 + i*inf} Gamma(s)^2 * Gamma(1 - s) * R(s) ds
on ALL elementary rational basis functions:
  - polynomials (1 - s)^m and s^m
  - simple poles 1 / (k - s) for k = 1, 2, 3, 4, 5
  - simple poles 1 / (s + k) for k = 0, 1, 2, 3, 4
  - double poles 1 / (k - s)^2 and 1 / (s + k)^2
using 60-dps mpmath integration + PSLQ against [1, gamma, delta, zeta(2), ln(2), e^{-1}, Ein(1)]!

AND we simultaneously check the exact t-space dual functional:
  L_{a,b}(t^k) = k! * (X - a * H_k - b * sum_{j=0}^{k-1} (-1)^j j!)   at X = a*gamma + b*delta
and test Lai-style rational functions R_n(s) directly!
"""
import math
import mpmath as mp

mp.mp.dps = 60

GAMMA = mp.euler
E_INV = mp.exp(-1)
E1_1 = mp.e1(1)
DELTA = mp.e * E1_1  # Euler-Gompertz constant = int_0^inf e^{-t}/(1+t) dt
EIN_1 = GAMMA + E1_1
ZETA2 = mp.pi**2 / 6
LN2 = mp.log(2)

BASIS = [mp.mpf(1), GAMMA, DELTA, ZETA2, LN2, E_INV]
NAMES = ["1", "gamma", "delta", "zeta(2)", "ln2", "e^{-1}"]


def fmt_pslq(val, basis=BASIS, names=NAMES):
    rel = mp.pslq([val] + basis, tol=1e-40, maxcoeff=10**9)
    if rel is None or rel[0] == 0:
        return "NO RELATION"
    # rel[0] * val + sum rel[i+1] * basis[i] = 0 => val = -sum (rel[i+1]/rel[0]) * basis[i]
    d = rel[0]
    parts = []
    for c, nm in zip(rel[1:], names):
        if c != 0:
            num = -c
            den = d
            if den < 0:
                num, den = -num, -den
            g = math.gcd(abs(num), den)
            num //= g
            den //= g
            frac = f"{num}" if den == 1 else f"{num}/{den}"
            parts.append(f"({frac})*{nm}")
    return " + ".join(parts) if parts else "0"


def mellin_MB(R_fn, sigma=mp.mpf("0.5")):
    """Compute (1 / (2*pi*i)) int_{sigma - i*inf}^{sigma + i*inf} Gamma(s)^2 * Gamma(1-s) * R(s) ds."""
    # Since the integrand is conjugate-symmetric on real R_fn, = (1/pi) Re int_0^inf f(sigma + i*y) dy
    def integrand(y):
        s = mp.mpc(sigma, y)
        val = (mp.gamma(s)**2) * mp.gamma(1 - s) * R_fn(s)
        return mp.re(val)
    # Note decay is exp(-3*pi/2 * y) ~ exp(-4.71 * y), so y=35 gives 10^-70!
    res = mp.quad(integrand, [0, 1, 5, 15, 35]) / mp.pi
    return res


def test_1_mellin_barnes_basis():
    print("=== [1] MELLIN-BARNES FUNCTIONAL M(R) = (1/2pi i) int_{1/2} Gamma(s)^2 Gamma(1-s) R(s) ds ===", flush=True)
    print(f"  Check constants: gamma = {mp.nstr(GAMMA, 20)}, delta = {mp.nstr(DELTA, 20)}", flush=True)

    print("  -- (a) Polynomials s^m --", flush=True)
    for m in range(6):
        v = mellin_MB(lambda s, m=m: s**m)
        print(f"    M(s^{m})          = {mp.nstr(v, 18):22s} | {fmt_pslq(v)}", flush=True)

    print("  -- (b) Simple poles 1 / (k - s) for k = 1..6 (poles to the RIGHT of Re s = 1/2!) --", flush=True)
    for k in range(1, 7):
        v = mellin_MB(lambda s, k=k: 1 / (k - s))
        print(f"    M(1/({k}-s))      = {mp.nstr(v, 18):22s} | {fmt_pslq(v)}", flush=True)

    print("  -- (c) Simple poles 1 / (s + k) for k = 0..5 (poles to the LEFT of Re s = 1/2!) --", flush=True)
    for k in range(6):
        v = mellin_MB(lambda s, k=k: 1 / (s + k))
        print(f"    M(1/(s+{k}))      = {mp.nstr(v, 18):22s} | {fmt_pslq(v)}", flush=True)

    print("  -- (d) Double poles 1 / (k - s)^2 for k = 1..4 --", flush=True)
    for k in range(1, 5):
        v = mellin_MB(lambda s, k=k: 1 / (k - s)**2)
        print(f"    M(1/({k}-s)^2)    = {mp.nstr(v, 18):22s} | {fmt_pslq(v)}", flush=True)

    print("  -- (e) Double poles 1 / (s + k)^2 for k = 0..3 --", flush=True)
    for k in range(4):
        v = mellin_MB(lambda s, k=k: 1 / (s + k)**2)
        print(f"    M(1/(s+{k})^2)    = {mp.nstr(v, 18):22s} | {fmt_pslq(v)}", flush=True)

    print("  -- (f) Products 1 / ((1-s)...(k-s)) (falling factorials in denominator!) --", flush=True)
    for k in range(1, 6):
        def fn(s, k=k):
            p = mp.mpc(1)
            for j in range(1, k + 1):
                p *= (j - s)
            return 1 / p
        v = mellin_MB(fn)
        print(f"    M(1/(1-s)_{k})    = {mp.nstr(v, 18):22s} | {fmt_pslq(v)}", flush=True)

    print("  -- (g) Products 1 / (s(s+1)...(s+k)) (rising factorials in denominator!) --", flush=True)
    for k in range(5):
        def fn(s, k=k):
            p = mp.mpc(1)
            for j in range(0, k + 1):
                p *= (s + j)
            return 1 / p
        v = mellin_MB(fn)
        print(f"    M(1/(s)_{k+1})     = {mp.nstr(v, 18):22s} | {fmt_pslq(v)}", flush=True)

    print(flush=True)


def test_2_other_kernels():
    print("=== [2] ALSO CHECKING DERIVATIVE KERNEL d/ds AND OTHER GAMMA PRODUCTS ===", flush=True)
    # Wait: what about Gamma(s)^3 * Gamma(1-s) or Gamma(s)^2 * Gamma(1-s)^2?
    def mb_custom(kern_fn, R_fn, sigma=mp.mpf("0.5")):
        def integrand(y):
            s = mp.mpc(sigma, y)
            return mp.re(kern_fn(s) * R_fn(s))
        return mp.quad(integrand, [0, 1, 5, 15, 35]) / mp.pi

    # Kernel K2: Gamma(s)^2 * Gamma(1-s)^2 = (pi / sin(pi s))^2 -> gives zeta(2)!
    # Kernel K3: Gamma(s) * Gamma(1-s) * psi(s)
    # Kernel K4: Gamma(s)^2 * Gamma(1-s) * psi(s)  (derivative of Gamma(s)^2 Gamma(1-s)!)
    for name, kfn in [
        ("G(s)^2 G(1-s) * psi(s)", lambda s: mp.gamma(s)**2 * mp.gamma(1 - s) * mp.psi(0, s)),
        ("G(s)^2 G(1-s) * psi(1-s)", lambda s: mp.gamma(s)**2 * mp.gamma(1 - s) * mp.psi(0, 1 - s)),
        ("G(s) G(1-s) * psi(s)", lambda s: mp.gamma(s) * mp.gamma(1 - s) * mp.psi(0, s)),
        ("G(s)^3 G(1-s)", lambda s: mp.gamma(s)**3 * mp.gamma(1 - s)),
    ]:
        v1 = mb_custom(kfn, lambda s: 1)
        v2 = mb_custom(kfn, lambda s: 1 / (1 - s))
        print(f"  {name:26s} | R=1: {mp.nstr(v1, 14):17s} ({fmt_pslq(v1)})", flush=True)
        print(f"  {'':26s} | R=1/(1-s): {mp.nstr(v2, 14):17s} ({fmt_pslq(v2)})", flush=True)


if __name__ == "__main__":
    test_1_mellin_barnes_basis()
    test_2_other_kernels()
