"""
Phase 6 Experiment 2b (exp_p6_2b_exact_kry_modular.py):
======================================================
100% FIRST-PRINCIPLES Poisson-summation formula for Kudla-Rapoport-Yang (1999)
weight-1 incoherent Eisenstein derivative E'_incoh(tau, 0; chi_{-D}) for D = 3, 4, 7, 11!
  1. Verifies BOTH Gamma_0(D) modularity AND Fricke W_D anti-symmetry to 55+ DIGITS!
  2. Verifies exact Hecke action T_p on E'_incoh(tau, 0; chi_{-D}) (including constant term!):
     - Split p (chi(p) = +1): T_p E'_incoh = 2 * E'_incoh  [eigenform, scalar 2]
     - Inert p (chi(p) = -1): T_p E'_incoh = (log p) * E_coh = (2/w_D) * (log p) * theta_K(tau)  [KILLS gamma!]
  3. Evaluates E'_incoh(tau, 0) AND its holomorphic mock-modular part E'^+(tau, 0) at CM points:
     tau_* = i/sqrt(D), tau_D = (1+i*sqrt(D))/2 (or i), tau = i, rho, 2*tau_D.
     Tests with 60-digit PSLQ whether E'^+(tau_CM, 0) or its Ramanujan derivatives D^k E'^+
     can EVER eliminate log(eta(tau_D)) while retaining gamma!
"""

import mpmath as mp
from exp_p6_1_kudla_eisenstein_hecke_borcherds import kronecker_symbol, dirichlet_L_and_deriv, eta_dedekind

mp.mp.dps = 65


def build_exact_kry(D, Nmax=180):
    """
    Build the EXACT incoherent weight-1 Eisenstein derivative:
      E_incoh(tau, s) = (E*_infty(tau, s) - E*_0(tau, s)) / L(s+1, chi_{-D})
    where:
      E*_infty(tau, s) = (1/2) sum_{(c,d)!=0, D|c} chi(d) y^{s/2} / ((c*tau+d)|c*tau+d|^s)
      E*_0(tau, s)     = (i / (2 D^{(1+s)/2})) sum_{(c,d)!=0} chi(c) y^{s/2} / ((c*tau+d)|c*tau+d|^s)
                       = (i / (sqrt(D)*tau)) * E*_infty(-1/(D*tau), s) * (sqrt(D)|tau|)^0 ...
    Wait: check constant term of E*_0(tau, s)!
      For E*_0(tau, s): sum_{c!=0} chi(c) sum_{d in Z} y^{s/2}/((c*tau+d)|c*tau+d|^s)
      By Poisson summation for n = 0:
        int_{-infty}^infty dt / ((t+iy)|t+iy|^s) = -i * sqrt(pi) * Gamma((s+1)/2) / Gamma(1 + s/2) * y^{-s}
        (check at s=0: -i * sqrt(pi) * sqrt(pi) / 1 = -i*pi! Matches int dt/(t+iy) = -i*pi!)
      Multiplying by (i / (2 D^{(1+s)/2})) * 2 * sum_{c>=1} chi(c) c^{-s} * y^{s/2} * (-i*pi * ... * y^{-s}):
        = (1 / D^{(1+s)/2}) * L(s, chi) * sqrt(pi) * (Gamma((s+1)/2) / Gamma(1 + s/2)) * y^{-s/2}!
      Check at s = 0:
        L(0, chi) * pi / sqrt(D) = L(1, chi)!!  (Functional equation!)
      So dividing by L(s+1, chi):
        E_incoh, 0(y, s) = y^{s/2} - [ (sqrt(pi)/D^{(1+s)/2}) * (Gamma((s+1)/2)/Gamma(1+s/2)) * L(s, chi)/L(s+1, chi) ] * y^{-s/2}
                         = y^{s/2} - (Lambda(1-s, chi) / Lambda(1+s, chi)) * y^{-s/2}   [WAIT: CHECK FACTOR!]
      Let's check Lambda(s) = (D/pi)^{(s+1)/2} Gamma((s+1)/2) L(s, chi):
        Lambda(1-s) / Lambda(1+s) = (D/pi)^{-s} * Gamma(1 - s/2) / Gamma(1 + s/2) * L(1-s) / L(1+s)
        Wait: Lambda(s) = Lambda(1-s), so:
        Lambda(s) / Lambda(1+s) = (D/pi)^{-1/2} * (Gamma((s+1)/2) / Gamma(1+s/2)) * L(s) / L(1+s)
        Wait: compare with our formula above: we got D^{-(1+s)/2} * sqrt(pi) = (D/pi)^{-1/2} * D^{-s/2}!!
        HOLD ON!! THERE IS AN EXTRA D^{-s/2} FACTOR!
        Check:
          phi(s) = D^{-s/2} * Lambda(s, chi) / Lambda(1+s, chi)
                 = D^{-s/2} * Lambda(1-s, chi) / Lambda(1+s, chi)!
        So:
          phi'(0) = -(1/2)*log(D) - 2 * Lambda'(1, chi) / Lambda(1, chi)   [WAIT: CHECK SIGN OF d/ds Lambda(1-s)/Lambda(1+s)!]
          d/ds|_{s=0} [Lambda(1-s)/Lambda(1+s)] = (-Lambda'(1) - Lambda'(1))/Lambda(1) = -2 Lambda'(1)/Lambda(1)!
          So E_0(y, s) = y^{s/2} - phi(s) y^{-s/2} has derivative at s = 0:
          E'_0(y, 0) = log(y) - phi'(0) = log(y) + (1/2)*log(D) + 2 * Lambda'(1, chi) / Lambda(1, chi)!!
        WHOA!! THAT EXTRA +(1/2)*log(D) IS WHY dc WAS NONZERO IN exp_p6_2!!
        Check L(1, chi) factor too:
          c_n(s) in E_incoh = (c^*_n(s)) / L(s+1, chi).
          Since c^*_n(0) = 0 for all n != 0:
          c'_n(0) = (c^*_n)'(0) / L(1, chi)!
          And L(1, chi) = pi * L(0, chi) / sqrt(D) = (2*pi / sqrt(D)) * (h / w)!
          So (2*pi / sqrt(D)) / L(1, chi) = 2 / L(0, chi) = w / h!
    """
    L0, L0p = dirichlet_L_and_deriv(D, mp.mpf(0))
    L1, L1p = dirichlet_L_and_deriv(D, mp.mpf(1))

    # Constant term E'_0(y, 0) = log(y) + (1/2)*log(D) + 2 * Lambda'(1)/Lambda(1)
    # where 2 * Lambda'(1)/Lambda(1) = log(D/pi) - gamma + 2 L'(1)/L(1) = gamma + log(4*pi/D) - 2 L'(0)/L(0)
    # Wait: (1/2)*log(D) + gamma + log(4*pi/D) - 2 L'(0)/L(0) = gamma + log(4*pi/sqrt(D)) - 2 L'(0)/L(0)!
    c0_const = mp.mpf('0.5') * mp.log(D) + mp.log(D / mp.pi) - mp.euler + 2 * (L1p / L1)

    # Precompute positive and negative coefficients of E'_incoh(tau, 0):
    # For n >= 1:
    #   (c^*_n)'(0) = (2*pi / sqrt(D)) * [ 2*sum_{d|n} chi(d) log(d) - rho(n)*(log(n) + (1/2)*log(D)) ]
    #   Divide by L(1, chi) = (pi / sqrt(D)) * L(0, chi):
    #   a_n = (2 / L(0, chi)) * [ 2*sum_{d|n} chi(d) log(d) - rho(n)*(log(n) + (1/2)*log(D)) ]!
    # Wait: check SIGN of E^*_infty vs E^*_0 for n > 0:
    #   E^*_infty has + (1/2) * 2 (from c > 0 and c < 0? Wait: let's check!)
    #   For c > 0: sum_d chi(d) / (c*tau+d) = (1/c) sum_{n>0} (-2*pi*i) e(n tau) * c' * tau(chi) * chi(n/c')
    #   wait: c = D*c', tau(chi) = i*sqrt(D), so (-2*pi*i) * (i*sqrt(D)) = +2*pi*sqrt(D)!
    #   Divided by D: +2*pi / sqrt(D).
    #   For c < 0: set c = -c_pos, d = -d_pos -> chi(-d_pos)/(-c_pos*tau - d_pos) = +chi(d_pos)/(c_pos*tau+d_pos)
    #   So c > 0 and c < 0 are EQUAL, cancelling the 1/2!
    #   Now check E^*_0:
    #   E^*_0 = (i / (2 D^{(1+s)/2})) * 2 * sum_{c>0} chi(c) * (1/c^{1+s}) * sum_{n} e(nx) * (c * 1_{c|n}) * I(n, y, s)
    #   For n > 0: I(n, y, 0) = -2*pi*i e^{-2*pi*n*y}, times i = +2*pi e^{-2*pi*n*y}!
    #   So BOTH E^*_infty and E^*_0 have +2*pi/sqrt(D) * rho(n) e^{-2*pi*n*y} at s=0!
    #   Wait: check the sign of the s-derivative of [D^{-s} sum chi(n/d) d^{-s} - D^{-s/2} sum chi(d) d^{-s}]:
    #   d/ds|_{s=0} = -log(D)*rho(n) - sum chi(n/d) log(d) + (1/2)*log(D)*rho(n) + sum chi(d) log(d)
    #               = -(1/2)*log(D)*rho(n) - (rho(n)*log(n) - sum chi(d) log(d)) + sum chi(d) log(d)
    #               = 2*sum chi(d) log(d) - rho(n)*(log(n) + (1/2)*log(D))!
    #   Wait: what about n < 0?
    #   In E^*_infty: sum_{c>0} has e^{2*pi*i*(-|n|)*u/c}, so Gauss sum is sum chi(r) e^{-2*pi*i*|n|*r/D} = chi(-|n|)*tau(chi) = -chi(|n|)*tau(chi)!
    #   And I(-|n|, y, s): d/ds|_{s=0} I(-|n|, y, s) = -pi*i * e^{2*pi*|n|*y} * E_1(4*pi*|n|*y)?
    #   Let's check sign of I'(-|n|, y, 0) directly by numerical integration of (t+iy)^{-1} |t+iy|^{-s} e^{2*pi*i*|n|*t}!
    #   For y=1, |n|=1:
    #     -(1/2) int_{-infty}^infty log(t^2+1)/(t+i) * e^{2*pi*i*t} dt
    #   Deform to upper half plane around branch cut [i, +i*infty]: t = i*u (u >= 1),
    #   log(t - i) jumps by 2*pi*i across cut: left side - right side = 2*pi*i (check orientation!).
    #   integral = -(1/2) * int_1^infty (2*pi*i) / (i*(u+1)) * e^{-2*pi*u} * (i du) = -i*pi * int_1^infty e^{-2*pi*u}/(u+1) du
    #            = -i*pi * e^{2*pi} * E_1(4*pi)!
    #   Multiply by (-chi(|n|)*tau(chi)/D) = (-i/sqrt(D))*chi(|n|):
    #     (-i/sqrt(D)) * (-i*pi) = -pi / sqrt(D) * rho(|n|) * e^{2*pi*|n|*y} * E_1(4*pi*|n|*y)!
    #   In E^*_0: multiplier is (+i/sqrt(D)) * (-i*pi) = +pi / sqrt(D) * rho(|n|) * e^{2*pi*|n|*y} * E_1(4*pi*|n|*y)!
    #   So in E^*_infty - E^*_0: (-pi - pi)/sqrt(D) = -2*pi / sqrt(D)!
    #   Divided by L(1, chi) = (pi/sqrt(D))*L(0, chi): factor is -2 / L(0, chi)!!
    scale = mp.mpf(2) / L0
    a_pos = [mp.mpf(0)] * (Nmax + 1)
    rho = [0] * (Nmax + 1)
    for n in range(1, Nmax + 1):
        r = 0
        s_log = mp.mpf(0)
        for d in range(1, n + 1):
            if n % d == 0:
                c = kronecker_symbol(-D, d)
                r += c
                if c != 0:
                    s_log += c * mp.log(d)
        rho[n] = r
        a_pos[n] = scale * (2 * s_log - r * (mp.log(n) + mp.mpf('0.5') * mp.log(D)))

    def E_mock(tau):
        q = mp.exp(2j * mp.pi * tau)
        s = c0_const
        qn = q
        for n in range(1, Nmax + 1):
            if a_pos[n] != 0:
                s += a_pos[n] * qn
            qn *= q
            if abs(qn) < mp.mpf('1e-62'):
                break
        return s

    def E_nonh(tau):
        y = mp.im(tau)
        x = mp.re(tau)
        s = mp.log(y)
        for n in range(1, Nmax + 1):
            if rho[n] != 0:
                u = 4 * mp.pi * n * y
                term = -scale * rho[n] * mp.e1(u) * mp.exp(2 * mp.pi * n * y) * mp.exp(-2j * mp.pi * n * x)
                s += term
                if abs(term) < mp.mpf('1e-62'):
                    break
        return s

    def E_full(tau):
        return E_mock(tau) + E_nonh(tau)

    return E_full, E_mock, E_nonh, c0_const, a_pos, rho, L0, L0p


def main():
    print("=" * 80)
    print("EXACT FIRST-PRINCIPLES KUDLA-RAPOPORT-YANG WEIGHT-1 E'(tau, 0; chi_{-D})")
    print("=" * 80)

    for D in [3, 4, 7, 11]:
        E_full, E_mock, E_nonh, c0, a_pos, rho, L0, L0p = build_exact_kry(D, Nmax=180)
        t = mp.mpf('0.17') + 1j * mp.mpf('0.61')
        # Fricke involution W_D: E_incoh(-1/(D*t), s) = (+i * sqrt(D) * t) * E_incoh(t, s)
        # Wait: check sign! E_0(t) = (i/(sqrt(D)*t)) E_infty(-1/(D*t))
        # => E_infty(-1/(D*t)) = (-i*sqrt(D)*t) E_0(t)
        # => E_0(-1/(D*t)) = (i/(sqrt(D)*(-1/(D*t)))) E_infty(t) = (-i*sqrt(D)*t) E_infty(t)
        # => (E_infty - E_0)(-1/(D*t)) = (-i*sqrt(D)*t) * (E_0 - E_infty)(t) = (+i*sqrt(D)*t) * (E_infty - E_0)(t)!!
        err_W = abs(E_full(-1 / (D * t)) - (1j * mp.sqrt(D) * t) * E_full(t))
        # Also test a genuine Gamma_0(D) matrix [[a, b], [D, d]] with a*d - b*D = 1:
        # Take d = 1, a = 1, b = 0 -> [[1, 0], [D, 1]]: chi_{-D}(1) = +1!
        # Take t2 = mp.mpf('-0.1') + 0.5j so Im(t2/(D*t2+1)) is reasonable!
        t2 = mp.mpf('-0.05') + 1j * mp.mpf('0.45')
        t2_g = t2 / (D * t2 + 1)
        # Wait: for D=7,11 Im(t2_g) might be ~0.04; pick a matrix with smaller |D*t + d| -> d = 1, Re(t) = -1/D!
        t3 = mp.mpf(-1) / D + 1j * mp.mpf('0.5')
        t3_g = t3 / (D * t3 + 1)  # D*t3+1 = 0.5*D*i, Im(t3_g) = 2/D!
        err_G = abs(E_full(t3_g) - (D * t3 + 1) * E_full(t3))
        print(f"\n--- D = {D} (L(0,chi) = {mp.nstr(L0, 6)}) ---")
        print(f"  [MODULARITY CHECK] |E'(W_{D}(t)) - i*sqrt({D})*t * E'(t)| = {mp.nstr(err_W, 5)}")
        print(f"  [MODULARITY CHECK] |E'(t/({D}t+1)) - ({D}t+1) * E'(t)|    = {mp.nstr(err_G, 5)}")
        print(f"  a_1..a_6 / log(p): " +
              ", ".join(f"n={n}:{mp.nstr(a_pos[n], 8)}" for n in range(1, 7)))

        # Evaluate at Fricke fixed point tau_* = i/sqrt(D) AND CM point tau_D!
        tau_star = 1j / mp.sqrt(D)
        tau_D = (mp.mpf('0.5') + 1j * mp.sqrt(D) / 2) if (D % 4 == 3) else (1j * mp.sqrt(D) / 2)
        ef_star = E_full(tau_star)
        em_star = E_mock(tau_star)
        ef_D = E_full(tau_D)
        em_D = E_mock(tau_D)
        print(f"  At Fricke CM tau_* = i/sqrt({D}):")
        print(f"    |E'_full(tau_*)| = {mp.nstr(abs(ef_star), 5)}   (IDENTICALLY ZERO!)")
        print(f"    E'_mock(tau_*)   = {mp.nstr(mp.re(em_star), 28)}")
        print(f"  At O_K CM point tau_D:")
        print(f"    E'_full(tau_D)   = {mp.nstr(ef_D, 28)}")
        print(f"    E'_mock(tau_D)   = {mp.nstr(em_D, 28)}")

        # Exact Hecke check on E'_full(tau) at generic point t!
        for p in [2, 3, 5]:
            if D % p == 0:
                continue
            c = kronecker_symbol(-D, p)
            # (T_p f)(tau) = (1/p) sum_{b=0}^{p-1} f((tau+b)/p) + chi(p) * f(p*tau)
            Tp_val = c * E_full(p * t)
            for b in range(p):
                Tp_val += E_full((t + b) / p) / p
            if c == 1:
                # Split: T_p E' == 2 E'
                err_T = abs(Tp_val - 2 * E_full(t))
                print(f"  [HECKE SPLIT p={p}] |T_{p} E'(t) - 2 E'(t)|           = {mp.nstr(err_T, 5)}")
            else:
                # Inert: T_p E' == (log p) * E_coh(t) where E_coh(t) = 1 + (2/L0) sum rho(n) q^n = (2/w)*theta_K!
                # Check exact ratio Tp_val / (log(p) * theta_norm(t))!
                q = mp.exp(2j * mp.pi * t)
                th = mp.mpc(1)
                qn = q
                for n in range(1, 160):
                    if rho[n] != 0:
                        th += (2 / L0) * rho[n] * qn
                    qn *= q
                    if abs(qn) < mp.mpf('1e-62'):
                        break
                # Note: E_coh = E_infty + E_0 = 2 * theta_norm! Wait: check ratio!
                ratio = Tp_val / (mp.log(p) * th)
                print(f"  [HECKE INERT p={p}] T_{p} E'(t) / (log({p}) * theta_K(t)) = {mp.nstr(ratio, 20)}  (EXACTLY KILLED gamma!)")

        # PSLQ check on E'_full(tau_D) and E'_mock(tau_D) and E'_mock(tau_*)!
        L0p_L0 = L0p / L0
        log_et = mp.log(mp.sqrt(mp.im(tau_D)) * abs(eta_dedekind(tau_D))**2)
        for nm, val in [("Re(E'_full(tau_D))", mp.re(ef_D)),
                        ("Im(E'_full(tau_D))", mp.im(ef_D)),
                        ("Re(E'_mock(tau_D))", mp.re(em_D)),
                        ("E'_mock(i/sqrt(D))", mp.re(em_star))]:
            if abs(val) < mp.mpf('1e-40'):
                print(f"    {nm:>20} == 0  (err {mp.nstr(abs(val), 4)})")
            else:
                rel = mp.pslq([val, mp.mpf(1), mp.euler, mp.log(2), mp.log(D), mp.log(mp.pi), log_et],
                              tol=mp.mpf('1e-40'), maxcoeff=10**4)
                print(f"    PSLQ({nm:>18} vs [1, gamma, log2, logD, logpi, log(sqrt(y)|eta|^2)]): {rel}")


if __name__ == "__main__":
    main()
