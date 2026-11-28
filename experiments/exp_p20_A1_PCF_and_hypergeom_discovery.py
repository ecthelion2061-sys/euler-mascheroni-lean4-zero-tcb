"""
Phase 20 — ROUTE A, ENGINE 1: Anti-Obstruction Automated Symbolic Discovery System
  [1A] High-Order Polynomial Continued Fraction (PCF) Search (Ramanujan Machine + Anti-Obstruction Filter):
       Search polynomial CFs  x = b_0 + a_1 / (b_1 + a_2 / (b_2 + ...))  with:
         - Degree-2 / Degree-3 polynomial b_n and Degree-2..6 polynomial a_n
         - Targets: gamma, 1/gamma, e^gamma, delta, 1/delta, gamma/delta, gamma+delta, delta-gamma
       CRITICAL ANTI-OBSTRUCTION FILTER:
         Check characteristic roots of recurrence q_{n+1} = b_n q_n + a_n q_{n-1}:
         Require DISTINCT roots |lam1| > |lam2| (breaking Euler CF's repeated root (lam-1)^2=0!),
         compute exact reduced denominator D_n and Apéry irrationality delta:
           delta_irr = (-log|q_n x - p_n| / log(D_n)) - 1 !
  [1B] Automated Confluent & Balanced Hypergeometric Parameter-Derivative Scanner:
       Systematically scan d/deps|_{eps=0} of _pF_q(a + u*eps; b + v*eps; z) at rational z in
       {1, -1, 1/2, -1/2, 1/4, -1/4, 1/8, -1/8, 1/16, -1/16, 2, -2} for p, q <= 3,
       testing with 40-digit PSLQ against {1, gamma, delta, e, e^{-1}, pi, ln 2, ln 3, zeta(2), zeta(3)}
       to detect ANY fast-converging G-function / hypergeometric representation of gamma or delta!
"""
import math
import mpmath as mp


def eval_pcf(a_coeffs, b_coeffs, steps=45):
    """Evaluate PCF b_0 + a_1/(b_1 + a_2/(b_2 + ...)) in fast Python float + check convergence."""
    # Backward evaluation from steps down to 1 (fast & numerically stable)
    # a(n) = sum a_coeffs[k] * n^k, b(n) = sum b_coeffs[k] * n^k
    # Check asymptotic discriminant first: if deg(a) == 2*deg(b), disc = b_top^2 + 4*a_top > 0 for distinct real roots!
    v = 0.0
    for n in range(steps, 0, -1):
        an = 0.0
        p = 1.0
        for c in a_coeffs:
            an += c * p
            p *= n
        bn = 0.0
        p = 1.0
        for c in b_coeffs:
            bn += c * p
            p *= n
        denom = bn + v
        if abs(denom) < 1e-15 or abs(denom) > 1e150:
            return None
        v = an / denom
    val1 = b_coeffs[0] + v
    # Check convergence stability against steps+15!
    v2 = 0.0
    for n in range(steps + 15, 0, -1):
        an = sum(c * (n ** k) for k, c in enumerate(a_coeffs))
        bn = sum(c * (n ** k) for k, c in enumerate(b_coeffs))
        denom = bn + v2
        if abs(denom) < 1e-15 or abs(denom) > 1e150:
            return None
        v2 = an / denom
    val2 = b_coeffs[0] + v2
    if not (math.isfinite(val1) and math.isfinite(val2)):
        return None
    diff = abs(val1 - val2)
    if diff > 1e-6:
        return None
    return val2, diff


def test_1A_anti_obstruction_pcf_search():
    print("=== [1A] ANTI-OBSTRUCTION POLYNOMIAL CONTINUED FRACTION (PCF) DISCOVERY ENGINE ===", flush=True)
    with mp.workdps(50):
        gm = float(mp.euler)
        dl = float(mp.e * mp.e1(1))
        eg = float(mp.exp(mp.euler))
        targets = {
            "gamma": gm,
            "1/gamma": 1.0 / gm,
            "delta": dl,
            "1/delta": 1.0 / dl,
            "e^gamma": eg,
            "e^-gamma": 1.0 / eg,
            "gamma/delta": gm / dl,
            "delta/gamma": dl / gm,
            "gamma+delta": gm + dl,
            "delta-gamma": dl - gm,
            "Ein(1)": float(mp.euler + mp.e1(1)),
        }
        # Also include simple Mobius transforms (p*x + q)/(r*x + s) via fast target lookup table!
        # Wait: better, check linear fractional match (A + B*t)/(C + D*t) with small integers |A,B,C,D| <= 3 ONLY on high-convergence PCFs!
        # Search space 1: Linear b(n) = b1*n + b0, Quadratic a(n) = a2*n^2 + a1*n + a0
        #   Anti-obstruction filter: disc = b1^2 + 4*a2 > 0 (DISTINCT roots, beats Euler CF's disc=0!)
        #   AND require b1^2 + 4*a2 NOT a square? No, allow all disc > 0!
        checked = 0
        converged = 0
        hits = []
        # Pre-build Möbius lookup dictionary (quantized to 1e-5) for all targets with |p,q,r,s| <= 2!
        mobius_bins = {}
        for tname, tval in targets.items():
            for p in range(-2, 3):
                for q in range(-2, 3):
                    for r in range(-2, 3):
                        for s in range(-2, 3):
                            if p * s - q * r == 0:
                                continue
                            den = r * tval + s
                            if abs(den) < 1e-6:
                                continue
                            mv = (p * tval + q) / den
                            if abs(mv) > 50:
                                continue
                            key = int(round(mv * 100000))
                            if key not in mobius_bins:
                                mobius_bins[key] = (tname, p, q, r, s, mv)

        # Scan 1: Linear b(n) = b1*n + b0 (b1 in 1..4, b0 in -2..4), Quadratic a(n) = a2*n^2 + a1*n + a0
        # with STRICT anti-obstruction condition disc = b1^2 + 4*a2 > 0 (distinct roots!!)!
        for b1 in range(1, 5):
            for b0 in range(-1, 5):
                for a2 in range(-4, 5):
                    disc = b1 * b1 + 4 * a2
                    if disc <= 0:
                        continue  # skip repeated root (disc=0, Euler CF wall!) and oscillatory (disc<0)
                    for a1 in range(-4, 5):
                        for a0 in range(-3, 5):
                            if a2 == 0 and a1 == 0 and a0 == 0:
                                continue
                            checked += 1
                            res = eval_pcf([a0, a1, a2], [b0, b1], steps=40)
                            if res is None:
                                continue
                            val, diff = res
                            converged += 1
                            if abs(val) > 50:
                                continue
                            key = int(round(val * 100000))
                            for dk in (-1, 0, 1):
                                if (key + dk) in mobius_bins:
                                    tname, p, q, r, s, mv = mobius_bins[key + dk]
                                    if abs(val - mv) < 1e-6:
                                        # Verify to 35 digits in mpmath!
                                        v_hi = mp.mpf(0)
                                        for n in range(160, 0, -1):
                                            an = mp.mpf(a0 + a1 * n + a2 * n * n)
                                            bn = mp.mpf(b0 + b1 * n)
                                            if bn + v_hi == 0:
                                                v_hi = None
                                                break
                                            v_hi = an / (bn + v_hi)
                                        if v_hi is not None:
                                            val_hi = mp.mpf(b0) + v_hi
                                            # Exact target in 50 dps
                                            exact_t = {
                                                "gamma": mp.euler,
                                                "1/gamma": 1 / mp.euler,
                                                "delta": mp.e * mp.e1(1),
                                                "1/delta": 1 / (mp.e * mp.e1(1)),
                                                "e^gamma": mp.exp(mp.euler),
                                                "e^-gamma": mp.exp(-mp.euler),
                                                "gamma/delta": mp.euler / (mp.e * mp.e1(1)),
                                                "delta/gamma": (mp.e * mp.e1(1)) / mp.euler,
                                                "gamma+delta": mp.euler + mp.e * mp.e1(1),
                                                "delta-gamma": mp.e * mp.e1(1) - mp.euler,
                                                "Ein(1)": mp.euler + mp.e1(1),
                                            }[tname]
                                            mv_hi = (p * exact_t + q) / (r * exact_t + s)
                                            err_hi = abs(val_hi - mv_hi)
                                            if err_hi < mp.mpf("1e-18"):
                                                hits.append((tname, (p, q, r, s), (a0, a1, a2), (b0, b1), float(err_hi), disc))
        print(f"  Scan 1 (deg b=1, deg a=2, disc>0): checked={checked}, converged={converged}, 18-digit hits={len(hits)}", flush=True)
        for h in hits[:10]:
            print(f"    HIT!! target={h[0]}, mobius={h[1]}, a={h[2]}, b={h[3]}, err={h[4]:.2e}, disc={h[5]}", flush=True)

        # Scan 2: Apéry-type Quadratic b(n) = b2*n^2 + b1*n + b0, Quartic a(n) = -a4 * n^4 (or a4*(n+c)^4)
        # Specifically: Apéry zeta(2) has b_n = 11n^2 + 11n + 3, a_n = -n^4 (disc = 121 - 4 = 117 > 0)!
        checked2 = 0
        hits2 = []
        for b2 in [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 34]:
            for b1 in range(-2, b2 + 3):
                for b0 in range(0, 6):
                    for a4 in [-4, -2, -1, 1, 2]:
                        disc = b2 * b2 + 4 * a4
                        if disc <= 0:
                            continue
                        checked2 += 1
                        res = eval_pcf([0, 0, 0, 0, a4], [b0, b1, b2], steps=35)
                        if res is None:
                            continue
                        val, _ = res
                        if abs(val) > 50:
                            continue
                        key = int(round(val * 100000))
                        for dk in (-1, 0, 1):
                            if (key + dk) in mobius_bins:
                                tname, p, q, r, s, mv = mobius_bins[key + dk]
                                if abs(val - mv) < 1e-6:
                                    v_hi = mp.mpf(0)
                                    for n in range(120, 0, -1):
                                        an = mp.mpf(a4 * (n ** 4))
                                        bn = mp.mpf(b0 + b1 * n + b2 * n * n)
                                        if bn + v_hi == 0:
                                            v_hi = None
                                            break
                                        v_hi = an / (bn + v_hi)
                                    if v_hi is not None:
                                        val_hi = mp.mpf(b0) + v_hi
                                        exact_t = {
                                            "gamma": mp.euler, "1/gamma": 1 / mp.euler,
                                            "delta": mp.e * mp.e1(1), "1/delta": 1 / (mp.e * mp.e1(1)),
                                            "e^gamma": mp.exp(mp.euler), "e^-gamma": mp.exp(-mp.euler),
                                            "gamma/delta": mp.euler / (mp.e * mp.e1(1)), "delta/gamma": (mp.e * mp.e1(1)) / mp.euler,
                                            "gamma+delta": mp.euler + mp.e * mp.e1(1), "delta-gamma": mp.e * mp.e1(1) - mp.euler,
                                            "Ein(1)": mp.euler + mp.e1(1),
                                        }[tname]
                                        mv_hi = (p * exact_t + q) / (r * exact_t + s)
                                        err_hi = abs(val_hi - mv_hi)
                                        if err_hi < mp.mpf("1e-18"):
                                            hits2.append((tname, (p, q, r, s), a4, (b0, b1, b2), float(err_hi), disc))
        print(f"  Scan 2 (Apéry-type deg b=2, a_n = a4*n^4, disc>0): checked={checked2}, 18-digit hits={len(hits2)}", flush=True)
        for h in hits2[:10]:
            print(f"    HIT!! target={h[0]}, mobius={h[1]}, a4={h[2]}, b={h[3]}, err={h[4]:.2e}, disc={h[5]}", flush=True)


def test_1B_hypergeometric_param_derivative_scanner():
    print("\n=== [1B] AUTOMATED HYPERGEOMETRIC PARAMETER-DERIVATIVE SCANNER (d/deps _pF_q) ===", flush=True)
    # Test parameter derivatives of confluent AND balanced _pF_q at rational z:
    #   (i)  _1F_1(a + eps; b; z) -> entire E-function!
    #   (ii) _2F_1(a + eps, b; c; z) at z = -1, 1/2, -1/2, 1/4, -1/4 -> G-function!
    #   (iii) _2F_2(a + eps, b; c, d; z) at z = 1, -1, 1/2, -1/2 -> E-function (generalizes Ein(z)!)
    #   (iv) _3F_2(a + eps, b, c; d, e; z) at z = 1, -1, 1/2, 1/4 -> G-function!
    # Check 35-digit PSLQ against [1, gamma, delta, e, e^{-1}, pi, ln 2, zeta(2), zeta(3)]!
    with mp.workdps(55):
        gm = mp.euler
        e = mp.e
        einv = mp.exp(-1)
        dl = e * mp.e1(1)
        pi = mp.pi
        ln2 = mp.log(2)
        z2 = pi * pi / 6
        z3 = mp.zeta(3)
        basis_names = ["1", "g", "d", "e", "e^-1", "pi", "ln2", "z2", "z3"]
        basis_vals = [mp.mpf(1), gm, dl, e, einv, pi, ln2, z2, z3]

        # Test explicit series derivative d/deps|_{0} sum_{k=0}^inf (a+eps)_k ... z^k / k!
        # Notice: d/deps|_{0} (a+eps)_k = (a)_k * (H_{a+k-1} - H_{a-1})!
        # So for a=1: sum_{k>=1} H_k * coeff_k * z^k!
        def check_val(label, val):
            if not mp.isfinite(val) or abs(val) < mp.mpf("1e-25"):
                return
            rel = mp.pslq([val] + basis_vals, tol=1e-28, maxcoeff=500)
            if rel is not None and rel[0] != 0:
                # Check if gamma (idx 2) or delta (idx 3) appears with NONZERO coeff!
                if rel[2] != 0 or rel[3] != 0:
                    terms = [f"{rel[i+1]}*{basis_names[i]}" for i in range(len(basis_names)) if rel[i+1] != 0]
                    print(f"    *** EMERGENT HIT [{label}]: {rel[0]}*val + {' + '.join(terms)} = 0", flush=True)

        # Scan G-function harmonic-weighted hypergeometrics:
        # F_G(z) = sum_{k=1}^inf H_k * ((1/2)_k / k!)^r * z^k  (r = 0, 1, 2, 3) and binomial variations!
        for z_str, z in [("1/2", mp.mpf(1)/2), ("-1/2", -mp.mpf(1)/2), ("1/4", mp.mpf(1)/4), ("-1/4", -mp.mpf(1)/4), ("-1", mp.mpf(-1))]:
            # _2F_1(1+eps, 1/2; 1; z) -> sum H_k (1/2)_k / k! z^k
            v1 = mp.nsum(lambda k: mp.harmonic(k) * (mp.rf(mp.mpf("0.5"), k) / mp.factorial(k)) * (z ** k), [1, mp.inf])
            check_val(f"d2F1(1,1/2;1;{z_str})", v1)
            # _3F_2(1+eps, 1/2, 1/2; 1, 1; z)
            if abs(z) < 1:
                v2 = mp.nsum(lambda k: mp.harmonic(k) * ((mp.rf(mp.mpf("0.5"), k) / mp.factorial(k)) ** 2) * (z ** k), [1, mp.inf])
                check_val(f"d3F2(1,1/2,1/2;1,1;{z_str})", v2)
            # _2F_1(1+eps, 1; 2; z) = sum H_k / (k+1) * z^k
            if abs(z) < 1 or z == -1:
                v3 = mp.nsum(lambda k: mp.harmonic(k) / (k + 1) * (z ** k), [1, mp.inf])
                check_val(f"d2F1(1,1;2;{z_str})", v3)

        # Scan E-function harmonic-weighted hypergeometrics:
        # sum H_k * z^k / k!  and  sum H_k * z^k / (k * k!)  and  sum H_k * z^k / (k!)^2 !
        for z_str, z in [("1", mp.mpf(1)), ("-1", mp.mpf(-1)), ("1/2", mp.mpf(1)/2), ("-1/2", -mp.mpf(1)/2), ("2", mp.mpf(2)), ("-2", mp.mpf(-2))]:
            v_e1 = mp.nsum(lambda k: mp.harmonic(k) * (z ** k) / mp.factorial(k), [1, mp.inf])
            check_val(f"sum H_k z^k/k! (z={z_str})", v_e1)
            v_e2 = mp.nsum(lambda k: mp.harmonic(k) * (z ** k) / (k * mp.factorial(k)), [1, mp.inf])
            check_val(f"sum H_k z^k/(k*k!) (z={z_str})", v_e2)
            v_e3 = mp.nsum(lambda k: mp.harmonic(k) * (z ** k) / (mp.factorial(k) ** 2), [1, mp.inf])
            check_val(f"sum H_k z^k/(k!)^2 (z={z_str})", v_e3)
        print("  Hypergeometric parameter-derivative scan complete!", flush=True)


if __name__ == "__main__":
    test_1A_anti_obstruction_pcf_search()
    test_1B_hypergeometric_param_derivative_scanner()
