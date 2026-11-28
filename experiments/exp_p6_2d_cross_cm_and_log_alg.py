"""
Phase 6 Experiment 2d (exp_p6_2d_cross_cm_and_log_alg.py):
=========================================================
Exact 65-digit test of CM values AND cross-CM values of Kudla-Rapoport-Yang
weight-1 harmonic Maass form Q_full(tau) = E'_incoh(tau, 0; chi_{-D}) / theta_K(tau)
for D = 3, 4, 7, 11:
  - Already discovered to 60 digits:
      D = 3, tau_3 = (1+i*sqrt(3))/2 : Q_full(tau_3) = (1/2) * log(3)
      D = 4, tau_4 = i               : Q_full(i)     = ((1 + sqrt(2))/2) * log(2)
  - Now check D = 7, D = 11, AND cross-CM points (tau = i, rho, 2i, etc.) AND
    whether ANY weight-1 harmonic Maass / mock modular CM value can isolate gamma
    without log(eta) (or whether ALL CM values either kill BOTH gamma & log(eta) -> Qbar*log(Qbar*)
    or lock gamma + log(eta) together!).
"""

import mpmath as mp
from exp_p6_2b_exact_kry_modular import build_exact_kry
from exp_p6_2c_weight1_cm_period_pslq import theta_K_val
from exp_p6_1_kudla_eisenstein_hecke_borcherds import eta_dedekind

mp.mp.dps = 65


def check_alg(x, deg=6, maxc=10**4, tol='1e-45'):
    vec = [mp.power(x, k) for k in range(deg + 1)]
    return mp.pslq(vec, tol=mp.mpf(tol), maxcoeff=maxc)


def main():
    print("=" * 80)
    print("EXACT CM & CROSS-CM VALUES OF Q_full(tau) = E'_incoh(tau, 0; chi_{-D}) / theta_K(tau)")
    print("=" * 80)

    for D in [3, 4, 7, 11]:
        Ef, Em, En, c0, a_pos, rho, L0, L0p = build_exact_kry(D, Nmax=220)
        tau_D = (mp.mpf('0.5') + 1j * mp.sqrt(D) / 2) if (D % 4 == 3) else (1j * mp.sqrt(D) / 2)
        Q = mp.re(Ef(tau_D) / theta_K_val(D, L0, rho, tau_D))
        print(f"\n--- D = {D}, tau_D = {mp.nstr(tau_D, 12)} ---")
        print(f"  Q_full(tau_D)      = {mp.nstr(Q, 38)}")
        print(f"  exp(2*Q_full)      = {mp.nstr(mp.exp(2 * Q), 30)}")

        # 1. Check if Q / log(p) is algebraic (degree <= 4)
        found = False
        for p in [2, 3, 5, 7, 11]:
            r = Q / mp.log(p)
            rel = check_alg(r, deg=4, maxc=10**4)
            if rel:
                print(f"  >>> HIT! Q / log({p}) is ALGEBRAIC! minpoly [1,r,...,r^4] = {rel}")
                found = True
        # 2. Check if Q is a Q(sqrt(D))-linear combination of log(p) for small primes!
        if not found:
            sD = mp.sqrt(D)
            # Test over Q(sqrt(D)) with log(D), log(2), log(3), log(5), log(7), log(11), and fundamental units!
            # Fundamental units of real quadratic fields Q(sqrt(D)):
            # D=7: 8+3*sqrt(7), D=11: 10+3*sqrt(11), also check Q / log(D) and exp(Q) directly!
            for mult in [1, 2, 4, 6]:
                rel_e = check_alg(mp.exp(mult * Q), deg=4, maxc=10**4)
                if rel_e:
                    print(f"  >>> HIT! exp({mult}*Q) is ALGEBRAIC! minpoly = {rel_e}")
                    found = True
                    break
        if not found:
            # Check Q against {log(D), sqrt(D)*log(D), log(2), sqrt(D)*log(2), log(3), sqrt(D)*log(3), log(unit)}
            sD = mp.sqrt(D)
            uD = (8 + 3 * mp.sqrt(7)) if D == 7 else (10 + 3 * mp.sqrt(11))
            names = ["Q", "log(D)", "sD*log(D)", "log(2)", "sD*log(2)", "log(3)", "sD*log(3)", "log(uD)", "sD*log(uD)"]
            vec = [Q, mp.log(D), sD * mp.log(D), mp.log(2), sD * mp.log(2),
                   mp.log(3), sD * mp.log(3), mp.log(uD), sD * mp.log(uD)]
            rel_u = mp.pslq(vec, tol=mp.mpf('1e-40'), maxcoeff=10**4)
            print(f"  PSLQ(Q vs Q(sqrt({D}))-span of log(D,2,3,uD)): {rel_u}")
            # Also check with gamma and log|eta(tau_D)|^2!
            y_D = mp.im(tau_D)
            let = mp.log(mp.sqrt(y_D) * abs(eta_dedekind(tau_D))**2)
            names2 = ["Q", "1", "sD", "gamma", "sD*gamma", "logD", "sD*logD", "log2", "sD*log2", "logpi", "sD*logpi", "let", "sD*let"]
            vec2 = [Q, mp.mpf(1), sD, mp.euler, sD * mp.euler, mp.log(D), sD * mp.log(D),
                    mp.log(2), sD * mp.log(2), mp.log(mp.pi), sD * mp.log(mp.pi), let, sD * let]
            rel2 = mp.pslq(vec2, tol=mp.mpf('1e-40'), maxcoeff=10**4)
            print(f"  PSLQ(Q over Q(sqrt({D})) with gamma & log eta): {rel2}")

        # 3. Check CROSS-CM points: e.g., tau = i and tau = rho!
        for nm, tc in [("i", 1j * mp.mpf(1)), ("rho", mp.mpf('-0.5') + 1j * mp.sqrt(3) / 2)]:
            if (D == 4 and nm == "i") or (D == 3 and nm == "rho"):
                continue
            Qc = Ef(tc) / theta_K_val(D, L0, rho, tc)
            print(f"  Cross-CM tau={nm:>3}: Q_full = {mp.nstr(Qc, 28)}")
            # Test if Re(Qc) or exp(2*Re(Qc)) is algebraic or algebraic*log(p) or involves gamma!
            qr = mp.re(Qc)
            for p in [2, 3, 5, 7, 11]:
                relc = check_alg(qr / mp.log(p), deg=4, maxc=10**3, tol='1e-38')
                if relc:
                    print(f"    >>> CROSS HIT! Re(Q({nm}))/log({p}) ALGEBRAIC: {relc}")
            # Test PSLQ against [1, gamma, log2, log3, logD, logpi, log|eta(tc)|^2, log|eta(tau_D)|^2]
            let_c = mp.log(mp.sqrt(mp.im(tc)) * abs(eta_dedekind(tc))**2)
            let_D = mp.log(mp.sqrt(mp.im(tau_D)) * abs(eta_dedekind(tau_D))**2)
            b_list = [qr, mp.mpf(1), mp.euler, mp.log(2), mp.log(mp.pi), let_c, let_D]
            if D not in (2, 4):
                b_list.append(mp.log(D))
            if D != 3:
                b_list.append(mp.log(3))
            rel_g = mp.pslq(b_list, tol=mp.mpf('1e-38'), maxcoeff=10**4)
            print(f"    PSLQ(Re(Q({nm})) vs [1, gamma, logs, eta_c, eta_D]): {rel_g}")

    # 4. Also check Q_full(2i) for D = 4!
    print("\n--- D = 4 at tau = 2i (same CM field Q(i), conductor 2!) ---")
    Ef4, Em4, En4, c04, a4, r4, L04, L0p4 = build_exact_kry(4, Nmax=220)
    q2i = mp.re(Ef4(2j) / theta_K_val(4, L04, r4, 2j))
    print(f"  Q_full(2i) = {mp.nstr(q2i, 38)}")
    print(f"  Q_full(2i) / log(2) = {mp.nstr(q2i / mp.log(2), 30)}")
    print(f"  check_alg(Q_full(2i)/log(2), deg=4): {check_alg(q2i / mp.log(2), deg=4)}")
    # Test Q_full(2i) against {log(2), sqrt(2)*log(2), log(1+sqrt(2)), sqrt(2)*log(1+sqrt(2))}!
    u2 = 1 + mp.sqrt(2)
    s2 = mp.sqrt(2)
    rel_2i = mp.pslq([q2i, mp.log(2), s2 * mp.log(2), mp.log(u2), s2 * mp.log(u2)], tol=mp.mpf('1e-45'), maxcoeff=10**4)
    print(f"  PSLQ(Q_full(2i) vs [log2, s2*log2, log(1+s2), s2*log(1+s2)]): {rel_2i}")


if __name__ == "__main__":
    main()
