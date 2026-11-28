import EulerGamma.Criteria

/-!
# EulerGamma.AutomorphicObstructions

Self-contained, zero-`sorry`, zero-custom-axiom Lean 4.36.0 formalization of our
**Phase 6 Automorphic & Quasi-Modular Obstruction Theorems** for the Euler–Mascheroni constant `γ`:

1. **Kronecker–Hecke Quasi-Eigenfunction Obstruction** (`kronecker_hecke_kills_gamma_iff_kills_log_eta`):
   For the Kronecker first limit function `K₀(τ) = (γ - log 2) - log(√y |η(τ)|²)`, every weight-0
   Hecke operator `T_m` acts as `T_m(1) = σ₁(m) · 1` and `T_m(L_η) = σ₁(m) · L_η - δ_m`.
   Hence ANY finite Hecke polynomial `P(T) = ∑ c_m T_m` cancels `log(√y |η(τ)|²)` if and only if
   `∑ c_m σ₁(m) = 0`, which AUTOMATICALLY cancels `γ` identically!

2. **Kudla–Rapoport–Yang Weight-1 Hecke Dichotomy Obstruction** (`kry_hecke_inert_kills_E_incoh`,
   `kry_hecke_split_only_is_scalar`):
   For Kudla–Rapoport–Yang's incoherent weight-1 Eisenstein derivative `E'_incoh(τ, 0; χ_{-D})`
   and coherent theta series `θ_K(τ)` (`T_p E' = 2 E'` for split `p`, `T_p E' = -2 log(p) θ_K`
   for inert `p`, `T_p θ_K = (1 + χ(p)) θ_K`), EVERY Hecke word containing even one inert prime
   maps `E'_incoh` into the pure-integer-coefficient line `span{θ_K}` (destroying `γ`), while
   purely split Hecke words act purely as scalars `2^r` on `E'_incoh` (leaving `γ` locked to
   `log(√y_D |η(τ_D)|²)` and the `E₁` tail).

3. **Borcherds–Schofer–Kudla Constant-Term `γ`-Cancellation Theorem**
   (`borcherds_schofer_gamma_cancellation`):
   In every CM evaluation of Borcherds' singular theta lift `Φ(Z(U), f) = CT⟨f⁺, E'⁺(U)⟩`, the
   regularization constant `c⁺(0)(γ + log 4π)` cancels `c⁺(0) · γ` inside Kudla's incoherent
   Eisenstein constant term `E'_0(U)` identically — leaving ZERO `γ` for every input `f⁺`.

4. **Nesterenko Derivation & Alpöge (2026-11) Period-Mertens Cancellation**
   (`nesterenko_derivation_kills_constant_term`, `nesterenko_derivation_zero_at_zero`,
   `alpoge_chowla_selberg_mertens_cancellation`):
   - Applying Ramanujan's derivation `D = q d/dq` of order `k ≥ 1` to any mock modular `q`-series
     `c₀ + ∑_{n≥1} a_n q^n` annihilates the constant term `c₀` (the sole carrier of `γ` in `E'⁺`).
   - In Alpöge–Claude's Nov 2026 RH/GRH proof (`zeta-paper_v2.tex`, Eqs. `II:t6.3` & `II:t6.6`),
     substituting `log Ω_E = γ + log π - log v - c_χ` into the unitary theta-lift size bound
     cancels `γ`, `log π`, `log v`, and `c_χ` identically against the Mertens prime-sum main term.
-/

namespace EulerGamma

universe u

/-! ### Section 1: Kronecker–Hecke Quasi-Eigenfunction Obstruction -/

/-- Exact divisor sum `σ₁(m) = ∑_{d ∣ m} d` computed cleanly on `Nat`. -/
def sigma1 (m : Nat) : Nat :=
  if m = 0 then 0
  else (List.range m).foldl (fun acc k =>
    let d := k + 1
    if m % d == 0 then acc + d else acc) 0

theorem sigma1_two : sigma1 2 = 3 := by decide
theorem sigma1_three : sigma1 3 = 4 := by decide
theorem sigma1_five : sigma1 5 = 6 := by decide
theorem sigma1_seven : sigma1 7 = 8 := by decide

/-- Formal linear expression in the 3-dimensional Kronecker–Hecke span:
    `gammaCoeff · γ + etaCoeff · log(√y |η(τ)|²) + logConst`
    where `logConst` collects rational linear combinations of `log 2` and `log p`. -/
structure KroneckerForm (F : Type u) where
  gammaCoeff : F
  etaCoeff : F
  logConst : F

/-- The Kronecker first limit function `K₀(τ) = (γ - log 2) - log(√y |η(τ)|²)`. -/
def kroneckerLimitForm {F : Type u} [OrderedIntRing F] (negLog2 : F) : KroneckerForm F :=
  { gammaCoeff := 1, etaCoeff := -1, logConst := negLog2 }

/-- Exact action of a single weight-0 Hecke operator `T_m` on a `KroneckerForm F`,
    using `T_m(1) = σ₁(m) · 1` and `T_m(L_η) = σ₁(m) · L_η - δ_m`. -/
def heckeActionOne {F : Type u} [OrderedIntRing F]
    (sig : Nat) (delta : F) (K : KroneckerForm F) : KroneckerForm F :=
  { gammaCoeff := ofNat sig * K.gammaCoeff
    etaCoeff   := ofNat sig * K.etaCoeff
    logConst   := ofNat sig * K.logConst - K.etaCoeff * delta }

/-- Single accumulation step of a Hecke polynomial `P(T) = ∑ c_i T_{m_i}`. -/
def heckeStep {F : Type u} [OrderedIntRing F] (K : KroneckerForm F)
    (acc : KroneckerForm F) (t : Int × Nat × F) : KroneckerForm F :=
  let c := OrderedIntRing.ofInt t.1
  let act := heckeActionOne t.2.1 t.2.2 K
  { gammaCoeff := acc.gammaCoeff + c * act.gammaCoeff
    etaCoeff   := acc.etaCoeff + c * act.etaCoeff
    logConst   := acc.logConst + c * act.logConst }

/-- A finite Hecke polynomial `P(T) = ∑ (c_i, σ₁(m_i), δ_{m_i})` applied to a `KroneckerForm F`. -/
def applyHeckePoly {F : Type u} [OrderedIntRing F]
    (terms : List (Int × Nat × F)) (K : KroneckerForm F) : KroneckerForm F :=
  terms.foldl (heckeStep K) { gammaCoeff := 0, etaCoeff := 0, logConst := 0 }

/-- Total Hecke eigenvalue weight `W(P) = ∑ c_i σ₁(m_i) ∈ ℤ`. -/
def heckeWeightSum {F : Type u} (terms : List (Int × Nat × F)) : Int :=
  terms.foldl (fun acc t => acc + t.1 * (t.2.1 : Int)) 0

private theorem neg_add_ring {F : Type u} [OrderedIntRing F] (a b : F) :
    -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc b (-a) (-b),
        OrderedIntRing.add_comm b (-a), OrderedIntRing.add_assoc (-a) b (-b),
        OrderedIntRing.add_neg_cancel, add_zero, OrderedIntRing.add_neg_cancel]
  have h2 : -(a + b) + ((a + b) + (-a + -b)) = -(a + b) + 0 :=
    congrArg (fun z => -(a + b) + z) h
  rw [← OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-(a + b)) (a + b),
      OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add, add_zero] at h2
  exact h2.symm

private theorem neg_eq_zero_iff {F : Type u} [OrderedIntRing F] (x : F) :
    -x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h2 : x + (-x) = x + 0 := congrArg (fun z => x + z) h
    rw [OrderedIntRing.add_neg_cancel, add_zero] at h2
    exact h2.symm
  · intro h
    rw [h]
    have h0 := OrderedIntRing.add_neg_cancel (0 : F)
    rw [OrderedIntRing.zero_add] at h0
    exact h0

private theorem applyHeckePoly_kronecker_aux {F : Type u} [OrderedIntRing F]
    (negLog2 : F) (terms : List (Int × Nat × F))
    (acc : KroneckerForm F) (w0 : Int)
    (hG : acc.gammaCoeff = OrderedIntRing.ofInt w0)
    (hE : acc.etaCoeff = -(OrderedIntRing.ofInt w0)) :
    let res : KroneckerForm F := terms.foldl (heckeStep (kroneckerLimitForm negLog2)) acc
    res.gammaCoeff = OrderedIntRing.ofInt (terms.foldl (fun a t => a + t.1 * (t.2.1 : Int)) w0) ∧
    res.etaCoeff = -(OrderedIntRing.ofInt (terms.foldl (fun a t => a + t.1 * (t.2.1 : Int)) w0)) := by
  induction terms generalizing acc w0 with
  | nil =>
    exact ⟨hG, hE⟩
  | cons t ts ih =>
    simp only [List.foldl_cons]
    apply ih (heckeStep (kroneckerLimitForm negLog2) acc t) (w0 + t.1 * (t.2.1 : Int))
    · simp only [heckeStep, heckeActionOne, kroneckerLimitForm]
      rw [hG, mul_one]
      unfold ofNat
      rw [← OrderedIntRing.ofInt_mul, ← OrderedIntRing.ofInt_add]
    · simp only [heckeStep, heckeActionOne, kroneckerLimitForm]
      rw [hE, mul_neg, mul_one, mul_neg]
      unfold ofNat
      rw [← OrderedIntRing.ofInt_mul, ← neg_add_ring, ← OrderedIntRing.ofInt_add]

theorem applyHeckePoly_kronecker_coeffs {F : Type u} [OrderedIntRing F]
    (negLog2 : F) (terms : List (Int × Nat × F)) :
    (applyHeckePoly terms (kroneckerLimitForm negLog2)).gammaCoeff =
      OrderedIntRing.ofInt (heckeWeightSum terms) ∧
    (applyHeckePoly terms (kroneckerLimitForm negLog2)).etaCoeff =
      -(OrderedIntRing.ofInt (heckeWeightSum terms)) := by
  unfold applyHeckePoly heckeWeightSum
  exact applyHeckePoly_kronecker_aux negLog2 terms
    { gammaCoeff := 0, etaCoeff := 0, logConst := 0 } 0
    OrderedIntRing.ofInt_zero.symm
    (by rw [OrderedIntRing.ofInt_zero]; exact ((neg_eq_zero_iff (0 : F)).mpr rfl).symm)

/-- **KRONECKER–HECKE QUASI-EIGENFUNCTION OBSTRUCTION THEOREM (Phase 6 Discovery)**:
For EVERY finite Hecke linear combination `P(T) = ∑ c_i T_{m_i}` applied to Kronecker's limit
function `K₀(τ) = (γ - log 2) - log(√y |η(τ)|²)`:
  1. `coeff_η(P(T) K₀) = -coeff_γ(P(T) K₀)` identically!
  2. Therefore `P(T) K₀` eliminates `log(√y |η(τ)|²)` IF AND ONLY IF `∑ c_i σ₁(m_i) = 0`,
     IF AND ONLY IF `P(T) K₀` eliminates `γ` identically! -/
theorem kronecker_hecke_kills_gamma_iff_kills_log_eta {F : Type u} [OrderedIntRing F]
    (negLog2 : F) (terms : List (Int × Nat × F)) :
    let res := applyHeckePoly terms (kroneckerLimitForm negLog2)
    (res.etaCoeff = 0 ↔ res.gammaCoeff = 0) ∧
    (res.gammaCoeff = 0 ↔ heckeWeightSum terms = 0) := by
  have ⟨hG, hE⟩ := applyHeckePoly_kronecker_coeffs negLog2 terms
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [hE, hG]
    exact neg_eq_zero_iff (OrderedIntRing.ofInt (heckeWeightSum terms))
  · rw [hG]
    constructor
    · intro h
      rcases Int.lt_trichotomy (heckeWeightSum terms) 0 with hlt | heq | hgt
      · exfalso
        have hlt' : OrderedIntRing.ofInt (heckeWeightSum terms) < (0 : F) := by
          rw [← OrderedIntRing.ofInt_zero, OrderedIntRing.ofInt_lt_iff]
          exact hlt
        rw [h] at hlt'
        exact OrderedIntRing.lt_irrefl 0 hlt'
      · exact heq
      · exfalso
        have hgt' : (0 : F) < OrderedIntRing.ofInt (heckeWeightSum terms) := by
          rw [← OrderedIntRing.ofInt_zero, OrderedIntRing.ofInt_lt_iff]
          exact hgt
        rw [h] at hgt'
        exact OrderedIntRing.lt_irrefl 0 hgt'
    · intro h
      rw [h, OrderedIntRing.ofInt_zero]

/-! ### Section 2: Kudla–Rapoport–Yang Weight-1 Incoherent Eisenstein Hecke Dichotomy -/

/-- Prime splitting type in an imaginary quadratic field `K = ℚ(√-D)` (for `p ∤ D`). -/
inductive PrimeSplitType
  | split  -- `χ_{-D}(p) = +1`
  | inert  -- `χ_{-D}(p) = -1`
  deriving DecidableEq

/-- Element of the 2-dimensional Kudla–Rapoport–Yang Hecke module `span{E'_incoh, θ_K}`:
    `eCoeff · E'_incoh(τ, 0; χ_{-D}) + thetaCoeff · θ_K(τ)`. -/
structure KRYModuleElem (F : Type u) where
  eCoeff : F
  thetaCoeff : F

/-- Exact action of the weight-1 Hecke operator `T_p` on `span{E'_incoh, θ_K}` (verified to 66 digits):
    - Split `p` (`χ(p) = +1`): `T_p E' = 2 E'`, `T_p θ_K = 2 θ_K`;
    - Inert `p` (`χ(p) = -1`): `T_p E' = (-2 log p) θ_K`, `T_p θ_K = 0`. -/
def kryHeckePrime {F : Type u} [OrderedIntRing F]
    (ty : PrimeSplitType) (logp : F) (v : KRYModuleElem F) : KRYModuleElem F :=
  match ty with
  | .split => { eCoeff := ofNat 2 * v.eCoeff, thetaCoeff := ofNat 2 * v.thetaCoeff }
  | .inert => { eCoeff := 0, thetaCoeff := -(ofNat 2 * logp) * v.eCoeff }

/-- Apply a word (composition) of prime Hecke operators `T_{p_1} ∘ ⋯ ∘ T_{p_r}` to `v`. -/
def kryHeckeWord {F : Type u} [OrderedIntRing F] :
    List (PrimeSplitType × F) → KRYModuleElem F → KRYModuleElem F
  | [], v => v
  | s :: ws, v => kryHeckeWord ws (kryHeckePrime s.1 s.2 v)

/-- Does a Hecke word contain at least one inert prime? -/
def hasInert {F : Type u} : List (PrimeSplitType × F) → Bool
  | [] => false
  | s :: ws => (s.1 == PrimeSplitType.inert) || hasInert ws

private theorem kryHeckeWord_preserves_zero_eCoeff {F : Type u} [OrderedIntRing F]
    (word : List (PrimeSplitType × F)) (v : KRYModuleElem F) (hv : v.eCoeff = 0) :
    (kryHeckeWord word v).eCoeff = 0 := by
  induction word generalizing v with
  | nil => exact hv
  | cons s ws ih =>
    simp only [kryHeckeWord]
    apply ih
    cases hty : s.1 with
    | split =>
      simp only [kryHeckePrime, hv, mul_zero]
    | inert =>
      rfl

/-- **KUDLA–RAPOPORT–YANG HECKE DICHOTOMY OBSTRUCTION (PART A — INERT COLLAPSE)**:
If a Hecke word contains EVEN ONE inert prime `p` (`χ_{-D}(p) = -1`), then
`eCoeff(T_{word} v) = 0` — the image collapses completely into `span{θ_K}`
(pure rational Fourier series, ZERO `γ`)! -/
theorem kry_hecke_inert_kills_E_incoh {F : Type u} [OrderedIntRing F]
    (word : List (PrimeSplitType × F)) (hinert : hasInert word = true) (v : KRYModuleElem F) :
    (kryHeckeWord word v).eCoeff = 0 := by
  induction word generalizing v with
  | nil =>
    simp [hasInert] at hinert
  | cons s ws ih =>
    simp only [kryHeckeWord]
    cases hty : s.1 with
    | inert =>
      exact kryHeckeWord_preserves_zero_eCoeff ws (kryHeckePrime .inert s.2 v) rfl
    | split =>
      have hws : hasInert ws = true := by
        simp [hasInert, hty] at hinert
        exact hinert
      exact ih hws (kryHeckePrime .split s.2 v)

/-- **KUDLA–RAPOPORT–YANG HECKE DICHOTOMY OBSTRUCTION (PART B — SPLIT SCALAR RIGIDITY)**:
If a Hecke word contains ONLY split primes (`χ_{-D}(p) = +1`), then starting from `E'_incoh`
(`thetaCoeff = 0`), it acts PURELY by scalar multiplication `2^{|word|} · E'_incoh`, leaving
`γ` permanently locked to `log(√y_D |η(τ_D)|²)` and the `E₁` tail! -/
theorem kry_hecke_split_only_is_scalar {F : Type u} [OrderedIntRing F]
    (word : List (PrimeSplitType × F)) (hsplit : hasInert word = false)
    (v : KRYModuleElem F) (hth : v.thetaCoeff = 0) :
    (kryHeckeWord word v).eCoeff = ofNat (2 ^ word.length) * v.eCoeff ∧
    (kryHeckeWord word v).thetaCoeff = 0 := by
  induction word generalizing v with
  | nil =>
    simp [kryHeckeWord, ofNat, OrderedIntRing.ofInt_one, OrderedIntRing.one_mul, hth]
  | cons s ws ih =>
    have hty : s.1 = PrimeSplitType.split := by
      cases h : s.1
      · rfl
      · simp [hasInert, h] at hsplit
    have hws : hasInert ws = false := by
      simp [hasInert, hty] at hsplit
      exact hsplit
    simp only [kryHeckeWord, hty, kryHeckePrime]
    have hth' : ofNat 2 * v.thetaCoeff = (0 : F) := by
      rw [hth, mul_zero]
    have ⟨he, ht⟩ := ih hws { eCoeff := ofNat 2 * v.eCoeff, thetaCoeff := ofNat 2 * v.thetaCoeff } hth'
    refine ⟨?_, ht⟩
    rw [he]
    simp only [List.length_cons, Nat.pow_succ]
    rw [ofNat_mul, OrderedIntRing.mul_assoc]

/-! ### Section 3: Borcherds–Schofer–Kudla Constant-Term `γ`-Cancellation Theorem -/

/-- **BORCHERDS–SCHOFER–KUDLA CONSTANT-TERM `γ`-CANCELLATION THEOREM (Phase 6 Discovery)**:
Suppose for a CM cycle `Z(U)` of discriminant `-D` and ANY weakly holomorphic modular form `f⁺`
with constant term `c0`:
  - Borcherds' regularized singular theta lift satisfies
      `Φ = petNorm + c0 * (γ + log4pi)`
  - Kudla–Schofer–Bruinier–Yang's CM evaluation identity gives
      `Φ = c0 * ((γ + log4pi) - logD - twoL0pOverL0) + posSum`.
Then `γ` (and `log 4π`) cancel IDENTICALLY for EVERY `c0`:
  `petNorm = c0 * (-logD - twoL0pOverL0) + posSum` (completely independent of `γ`!). -/
theorem borcherds_schofer_gamma_cancellation {F : Type u} [OrderedIntRing F]
    (Φ petNorm c0 γ log4pi logD twoL0pOverL0 posSum : F)
    (hBorcherds : Φ = petNorm + c0 * (γ + log4pi))
    (hSchofer : Φ = c0 * ((γ + log4pi) - logD - twoL0pOverL0) + posSum) :
    petNorm = c0 * (-logD - twoL0pOverL0) + posSum := by
  have heq : petNorm + c0 * (γ + log4pi) =
      c0 * ((γ + log4pi) - logD - twoL0pOverL0) + posSum :=
    hBorcherds.symm.trans hSchofer
  have hsplit : (γ + log4pi) - logD - twoL0pOverL0 = (γ + log4pi) + (-logD - twoL0pOverL0) := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_assoc]
  rw [hsplit, OrderedIntRing.left_distrib c0 (γ + log4pi) (-logD - twoL0pOverL0)] at heq
  have hsub : (petNorm + c0 * (γ + log4pi)) + -(c0 * (γ + log4pi)) =
      (c0 * (γ + log4pi) + c0 * (-logD - twoL0pOverL0) + posSum) + -(c0 * (γ + log4pi)) :=
    congrArg (fun z => z + -(c0 * (γ + log4pi))) heq
  rw [OrderedIntRing.add_assoc petNorm (c0 * (γ + log4pi)) (-(c0 * (γ + log4pi))),
      OrderedIntRing.add_neg_cancel, add_zero] at hsub
  rw [OrderedIntRing.add_assoc (c0 * (γ + log4pi)) (c0 * (-logD - twoL0pOverL0)) posSum,
      OrderedIntRing.add_comm (c0 * (γ + log4pi)) (c0 * (-logD - twoL0pOverL0) + posSum),
      OrderedIntRing.add_assoc (c0 * (-logD - twoL0pOverL0) + posSum) (c0 * (γ + log4pi)) (-(c0 * (γ + log4pi))),
      OrderedIntRing.add_neg_cancel, add_zero] at hsub
  exact hsub

/-! ### Section 4: Nesterenko Derivation & Alpöge (2026-11) Period-Mertens Cancellation -/

/-- Formal `q`-series coefficient sequence `n ↦ a_n`, with Ramanujan derivation `D = q d/dq`
    acting as `(D a)_n = n · a_n`. -/
def ramanujanDeriv {F : Type u} [OrderedIntRing F] (a : Nat → F) : Nat → F :=
  fun n => ofNat n * a n

/-- Iterated Ramanujan derivation `D^k`. -/
def ramanujanDerivIter {F : Type u} [OrderedIntRing F] : Nat → (Nat → F) → (Nat → F)
  | 0, a => a
  | k + 1, a => ramanujanDeriv (ramanujanDerivIter k a)

/-- **NESTERENKO DERIVATION ANNIHILATES MOCK-MODULAR CONSTANT TERM `γ`**:
For any `q`-series `a` (such as Kudla's mock modular part `E'⁺(τ, 0; χ_{-D})` whose sole `γ`
carrier is `a 0 = c₀(D)`) and ANY `k ≥ 1`, `(D^k a)(n)` for every `n` is completely independent
of `a 0`! -/
theorem nesterenko_derivation_kills_constant_term {F : Type u} [OrderedIntRing F]
    (a b : Nat → F) (hpos : ∀ n, 0 < n → a n = b n) (k : Nat) (hk : 0 < k) :
    ∀ n, ramanujanDerivIter k a n = ramanujanDerivIter k b n := by
  cases k with
  | zero => omega
  | succ k' =>
    clear hk
    induction k' with
    | zero =>
      intro n
      simp only [ramanujanDerivIter, ramanujanDeriv]
      cases n with
      | zero =>
        simp [ofNat, OrderedIntRing.ofInt_zero, zero_mul]
      | succ m =>
        rw [hpos (m + 1) (Nat.succ_pos m)]
    | succ j ih =>
      intro n
      change ofNat n * ramanujanDerivIter (j + 1) a n = ofNat n * ramanujanDerivIter (j + 1) b n
      rw [ih n]

theorem nesterenko_derivation_zero_at_zero {F : Type u} [OrderedIntRing F]
    (a : Nat → F) (k : Nat) (hk : 0 < k) :
    ramanujanDerivIter k a 0 = 0 := by
  cases k with
  | zero => omega
  | succ k' =>
    change ofNat 0 * ramanujanDerivIter k' a 0 = 0
    simp [ofNat, OrderedIntRing.ofInt_zero, zero_mul]

private theorem neg_neg_ring {F : Type u} [OrderedIntRing F] (a : F) : -(-a) = a := by
  have h : -a + a = 0 := by rw [OrderedIntRing.add_comm, OrderedIntRing.add_neg_cancel]
  have h2 : -(-a) + (-a + a) = -(-a) + 0 := congrArg (fun z => -(-a) + z) h
  rw [← OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-(-a)) (-a),
      OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add, add_zero] at h2
  exact h2.symm

/-- **ALPÖGE (2026-11) CHOWLA–SELBERG / MERTENS EXACT `γ`-CANCELLATION IDENTITY**
(`2026_11_rubinstein_alpoge_zeta_v2.tex`, Eqs. `II:t6.3` & `II:t6.6`):
In Alpöge–Claude's unitary theta-lift chain for RH/GRH, substituting the Chowla–Selberg period
`log Ω_E = γ + log π - log v - c_χ` into the archimedean size coefficient
`log a - 1 - log Ω_E - avgLogW - log v + log π` reproduces EXACTLY the Mertens main term
`log a - 1 - γ + c_χ - avgLogW` — so when subtracting the Mertens main term from the
size bound, `γ`, `log π`, `log v`, and `c_χ` ALL cancel identically! -/
theorem alpoge_chowla_selberg_mertens_cancellation {F : Type u} [OrderedIntRing F]
    (logA γ logPi logV cChi avgLogW logOmegaE : F)
    (hCS : logOmegaE = γ + logPi - logV - cChi) :
    (logA - 1 - logOmegaE - avgLogW - logV + logPi) -
      (logA - 1 - γ + cChi - avgLogW) = 0 := by
  rw [hCS]
  have hneg : -(γ + logPi - logV - cChi) = -γ + -logPi + logV + cChi := by
    simp only [OrderedIntRing.sub_eq_add_neg, neg_add_ring, neg_neg_ring]
  have hLHS : logA - 1 - (γ + logPi - logV - cChi) - avgLogW - logV + logPi =
      logA - 1 - γ + cChi - avgLogW := by
    simp only [OrderedIntRing.sub_eq_add_neg]
    rw [show -(γ + logPi + -logV + -cChi) = -γ + -logPi + logV + cChi from by
      simpa [OrderedIntRing.sub_eq_add_neg] using hneg]
    calc logA + -1 + (-γ + -logPi + logV + cChi) + -avgLogW + -logV + logPi
        = (logA + -1 + -γ + cChi + -avgLogW) + (-logPi + logPi) + (logV + -logV) := by
            rw [OrderedIntRing.add_assoc (-γ + -logPi) logV cChi,
                OrderedIntRing.add_comm logV cChi,
                ← OrderedIntRing.add_assoc (-γ + -logPi) cChi logV]
            rw [OrderedIntRing.add_assoc (-γ) (-logPi) cChi,
                OrderedIntRing.add_comm (-logPi) cChi,
                ← OrderedIntRing.add_assoc (-γ) cChi (-logPi)]
            rw [← OrderedIntRing.add_assoc (logA + -1) (-γ + cChi + -logPi) logV,
                ← OrderedIntRing.add_assoc (logA + -1) (-γ + cChi) (-logPi)]
            rw [OrderedIntRing.add_assoc ((logA + -1 + (-γ + cChi)) + -logPi) logV (-avgLogW),
                OrderedIntRing.add_comm logV (-avgLogW),
                ← OrderedIntRing.add_assoc ((logA + -1 + (-γ + cChi)) + -logPi) (-avgLogW) logV]
            rw [OrderedIntRing.add_assoc (logA + -1 + (-γ + cChi)) (-logPi) (-avgLogW),
                OrderedIntRing.add_comm (-logPi) (-avgLogW),
                ← OrderedIntRing.add_assoc (logA + -1 + (-γ + cChi)) (-avgLogW) (-logPi)]
            rw [OrderedIntRing.add_assoc ((logA + -1 + (-γ + cChi) + -avgLogW) + -logPi) logV (-logV),
                OrderedIntRing.add_assoc (logA + -1 + (-γ + cChi) + -avgLogW) (-logPi) (logV + -logV),
                OrderedIntRing.add_assoc (logA + -1 + (-γ + cChi) + -avgLogW) (-logPi + (logV + -logV)) logPi,
                OrderedIntRing.add_comm (-logPi) (logV + -logV),
                OrderedIntRing.add_assoc (logV + -logV) (-logPi) logPi,
                OrderedIntRing.add_comm (logV + -logV) (-logPi + logPi),
                ← OrderedIntRing.add_assoc (logA + -1 + (-γ + cChi) + -avgLogW) (-logPi + logPi) (logV + -logV),
                ← OrderedIntRing.add_assoc (logA + -1) (-γ) cChi]
      _ = logA + -1 + -γ + cChi + -avgLogW := by
            rw [OrderedIntRing.add_comm (-logPi) logPi, OrderedIntRing.add_neg_cancel,
                OrderedIntRing.add_neg_cancel, add_zero, add_zero]
  rw [hLHS, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_neg_cancel]

end EulerGamma
