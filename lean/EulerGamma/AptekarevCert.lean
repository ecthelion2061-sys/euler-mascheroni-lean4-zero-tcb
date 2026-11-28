import EulerGamma.PrimeFreeMahler

/-!
# EulerGamma.AptekarevCert

Pure-kernel (`by decide`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms)
Lean 4 verification of:
1. Aptekarev's exact 4-term integer recurrences (arXiv:0902.1768, Eqs. (2), (8), (10))
   for `(p_n, q_n, r_n)` and the Casoratian sequences `(u_n, v_n, w_n)`, certifying
   exact integrality (zero division remainder) and exact `(n!)^2` Casoratian divisibility
   `u_n = (q_{n+1} p_n - q_n p_{n+1}) / (n!)^2`, etc., up to `n = 12`.
2. Concrete exact values of `lcmUpTo n` (`d_16 = 720720`, `d_12 = 27720`) and
   exact integer harmonic clearing `d_n * H_k`.
-/

namespace EulerGamma.Certificates

/-- Exact factorial `n!` as `Int`. -/
def factInt : Nat → Int
  | 0 => 1
  | n + 1 => Int.ofNat (n + 1) * factInt n

/-- One step of Aptekarev's Eq. (8) recurrence (arXiv:0902.1768, p. 3) returning `(quot, rem)`.
At step `n ≥ 2`:
`(16n - 15) x_{n+1} = (128n^3 + 40n^2 - 82n - 45) x_n
                     - n^2 (256n^3 - 240n^2 + 64n - 7) x_{n-1}
                     + n^2 (n - 1)^2 (16n + 1) x_{n-2}`. -/
def aptekarevStep8 (n : Nat) (x_n x_nm1 x_nm2 : Int) : Int × Int :=
  let k : Int := Int.ofNat n
  let denom : Int := 16 * k - 15
  let rhs : Int :=
    (128 * k^3 + 40 * k^2 - 82 * k - 45) * x_n
    - k^2 * (256 * k^3 - 240 * k^2 + 64 * k - 7) * x_nm1
    + k^2 * (k - 1)^2 * (16 * k + 1) * x_nm2
  (rhs / denom, rhs % denom)

/-- Generate `[x_0, x_1, ..., x_N]` via Eq. (8) together with a boolean certifying
that every division had remainder `0`. -/
def genEq8 (x0 x1 x2 : Int) (N : Nat) : List Int × Bool :=
  let rec go : Nat → Nat → List Int → Bool → List Int × Bool
    | 0, _, rev, ok => (rev.reverse, ok)
    | fuel + 1, n, rev, ok =>
      match rev with
      | xn :: xnm1 :: xnm2 :: _ =>
        let (q, r) := aptekarevStep8 n xn xnm1 xnm2
        go fuel (n + 1) (q :: rev) (ok && (r == 0))
      | _ => (rev.reverse, false)
  if N == 0 then ([x0], true)
  else if N == 1 then ([x0, x1], true)
  else go (N - 2) 2 [x2, x1, x0] true

/-- One step of Aptekarev's Eq. (2) recurrence (arXiv:0902.1768, p. 2) returning `(quot, rem)`.
At step `n ≥ 2`:
`(16n + 1)(16n - 15) u_{n+1} = (16n - 15)(256n^3 + 528n^2 + 352n + 73) u_n
                              - (16n + 17)(128n^3 + 40n^2 - 82n - 45) u_{n-1}
                              + n^2 (16n + 17)(16n + 1) u_{n-2}`. -/
def aptekarevStep2 (n : Nat) (u_n u_nm1 u_nm2 : Int) : Int × Int :=
  let k : Int := Int.ofNat n
  let denom : Int := (16 * k + 1) * (16 * k - 15)
  let rhs : Int :=
    (16 * k - 15) * (256 * k^3 + 528 * k^2 + 352 * k + 73) * u_n
    - (16 * k + 17) * (128 * k^3 + 40 * k^2 - 82 * k - 45) * u_nm1
    + k^2 * (16 * k + 17) * (16 * k + 1) * u_nm2
  (rhs / denom, rhs % denom)

/-- Generate `[u_0, u_1, ..., u_N]` via Eq. (2) together with exact-division certificate. -/
def genEq2 (u0 u1 u2 : Int) (N : Nat) : List Int × Bool :=
  let rec go : Nat → Nat → List Int → Bool → List Int × Bool
    | 0, _, rev, ok => (rev.reverse, ok)
    | fuel + 1, n, rev, ok =>
      match rev with
      | un :: unm1 :: unm2 :: _ =>
        let (q, r) := aptekarevStep2 n un unm1 unm2
        go fuel (n + 1) (q :: rev) (ok && (r == 0))
      | _ => (rev.reverse, false)
  if N == 0 then ([u0], true)
  else if N == 1 then ([u0, u1], true)
  else go (N - 2) 2 [u2, u1, u0] true

/-- Check Casoratian identity `c_n * (n!)^2 = a_{n+1} * b_n - a_n * b_{n+1}` for all `0 ≤ n ≤ N`. -/
def checkCasoratian (as bs cs : List Int) : Bool :=
  let rec go (n : Nat) (aL bL cL : List Int) : Bool :=
    match aL, bL, cL with
    | a0 :: a1 :: aRest, b0 :: b1 :: bRest, c0 :: cRest =>
      let f := factInt n
      let lhs := c0 * (f * f)
      let rhs := a1 * b0 - a0 * b1
      (lhs == rhs) && go (n + 1) (a1 :: aRest) (b1 :: bRest) cRest
    | _, _, [] => true
    | _, _, _ => false
  go 0 as bs cs

/-- Full Aptekarev verification bundle up to order `N`:
1. `p_n, q_n, r_n` satisfy Eq. (8) with zero remainder up to `N + 1`.
2. `u_n, v_n, w_n` satisfy Eq. (2) with zero remainder up to `N`.
3. All three Casoratian identities `u_n = Δ_n^(qp)/(n!)^2`, `v_n = Δ_n^(qr)/(n!)^2`,
   `w_n = Δ_n^(pr)/(n!)^2` hold identically for `0 ≤ n ≤ N`. -/
def verifyAptekarev (N : Nat) : Bool :=
  let (ps, okP) := genEq8 0 2 31 (N + 1)
  let (qs, okQ) := genEq8 1 3 50 (N + 1)
  let (rs, okR) := genEq8 0 1 24 (N + 1)
  let (us, okU) := genEq2 (-2) 7 558 N
  let (vs, okV) := genEq2 (-1) (-22) (-1518) N
  let (ws, okW) := genEq2 0 (-17) (-1209) N
  okP && okQ && okR && okU && okV && okW &&
    checkCasoratian qs ps us &&
    checkCasoratian qs rs vs &&
    checkCasoratian ps rs ws

/-- **Kernel-verified Aptekarev Integrality & Casoratian Certificate (`0 ≤ n ≤ 12`)**. -/
theorem aptekarev_exact_cert_12 : verifyAptekarev 12 = true := by decide

/-- **Kernel-verified Sharp Harmonic Denominators `d_n = lcm(1, ..., n)`**. -/
theorem lcmUpTo_12_eq : lcmUpTo 12 = 27720 := by decide
theorem lcmUpTo_16_eq : lcmUpTo 16 = 720720 := by decide

/-- **Kernel-verified Harmonic Numerators `d_12 * H_k`**. -/
theorem harmonicScaled_12_12 : harmonicScaled (lcmUpTo 12) 12 = 86021 := by decide

end EulerGamma.Certificates
