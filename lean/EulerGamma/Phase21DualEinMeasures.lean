import EulerGamma.Phase20RouteADiscoveries

/-!
# EulerGamma.Phase21DualEinMeasures

**STAGE 17 — PHASE 21 (DUAL-POTENTIAL `E`-FUNCTION SYSTEM `{1, e, -Ein(-1)}` & UNCONDITIONAL
DUAL APTEKAREV THEORY FOR `(γ, δ⁻)`): 100% UNCONDITIONAL, ZERO-INTEGRAL, ZERO-`sorry`,
ZERO-CUSTOM-AXIOM LEAN 4.36.0 PROOFS OF FIVE BRAND-NEW DIOPHANTINE THEOREMS:**

Here `e = ∑_{j=0}^∞ 1/j!` (`ePartial`), `Ein⁻(1) := -Ein(-1) = ∑_{j=1}^∞ 1/(j · j!)` (`einNegPartial`),
and `δ⁻ := e⁻¹ Ei(1) ≈ 0.697174883...` satisfies the exact dual-potential identity
`e · δ⁻ - γ = Ein⁻(1)` (equivalently `Ein(-1) = γ - e · δ⁻`).

Using the alternating-sign dual critical Mellin–Barnes / Hermite–Padé sequences
  `dualTerm n k := (-1)^{k-1} (k)_n^2 / (2n + 1 - k)!` (`1 ≤ k ≤ 2n + 1`),
this module establishes in ANY `[OrderedNatInvRing F]` using ONLY `IsLimitF ePartial eVal`
and `IsLimitF einNegPartial einNegVal` (ZERO integrals, ZERO Mathlib!):

1. **Exact Creative-Telescoping Certificate & Universal Order-3 Recurrence (`∀ n ∈ ℕ`)**:
   - `dual_certificate_poly_identity`: Explicit degree-3 integer certificate `dualCertB(n, s) ∈ ℤ[n, s]`
     satisfying `B⁻(n, s)(s - 1)² + B⁻(n, s + 1)(s + n)²(2n + 7 - s) = L_poly⁻(n, s)` identically;
   - `dual_order3_recurrence_gamma`, `dual_order3_recurrence_deltaNeg`, `dual_order3_recurrence_const`:
     Universal order-3 recurrence simultaneously on `(dualConst, dualGamma, dualDeltaNeg)` via
     Stage 10's `finDiffAlt_eq_zero_of_hasDegLe` (`deg 2n + 5 < 2n + 6` and `deg 2n + 4 < 2n + 6`)!

2. **Exact Closed-Form Strictly Positive `3 × 3` Casoratian (`∀ n ∈ ℕ`)**:
   - `dual_casoratian_closed_form`:
     `Δ_n⁻ = + Q⁻(n) (n!)² ((n + 1)!)² / (4 ((2n + 3)!)²) > 0`,
     where `Q⁻(n) = 2187 n⁴ + 11772 n³ + 22824 n² + 18528 n + 5099 > 0`!
   - `dual_int_casoratian_ne_zero` & `dual_exists_nonzero_linear_form_any`!

3. **Zero-Work Tail Transfer from Stage 11**:
   - The `r`-th diagonal tail sums of `dualGamma n * e - dualDeltaNeg n` and
     `dualGamma n * Ein⁻(1) - dualConst n` equal `(-1)^r * innerE n r` and `(-1)^r * innerF n r`
     IDENTICALLY — inheriting Stage 11's vanishing (`1 ≤ r ≤ n`) and exact bounds
     `|B⁻_n e - C⁻_n| < 244 · 60^n / n!` and `|B⁻_n Ein⁻(1) - A⁻_n| < 33050 · 120^n / n!`!

4. **FIVE Unconditional Quantitative Diophantine Theorems**:
   - `dirichlet_optimal_linear_independence_measure_one_e_einNeg`:
     **EXACT DIRICHLET OPTIMUM `μ_lin(1, e, Ein(-1)) = 2`**!
   - `dirichlet_optimal_simultaneous_measure_e_einNeg`:
     **EXACT DIRICHLET OPTIMUM `μ_sim(e, Ein(-1)) = 3/2`**!
   - `unconditional_sharp_mu3_simultaneous_gamma_deltaNeg`:
     **UNCONDITIONAL SHARP `μ_sim(γ, δ⁻) ≤ 3`** (under ONLY `e · δ⁻ - γ = Ein⁻(1)`)!
   - `unconditional_irrationality_measure_einNeg_le_3`:
     **UNCONDITIONAL `μ(Ein(-1)) ≤ 3`**!
   - `unconditional_dual_aptekarev_gamma_or_deltaNeg_irrational`:
     **UNCONDITIONAL DUAL APTEKAREV THEOREM `¬ (IsRational γ ∧ IsRational δ⁻)`**!
-/

namespace EulerGamma

namespace DualEinMeasures

open CriticalMB DirichletOptimal

/-! ### Section 1: Dual Critical Sequences, Three-Line Binomial Integrality & Height Bound -/

/-- Exact partial sum of `e = ∑_{j=0}^M 1 / j!` in `Rat`. -/
def ePartial (M : Nat) : Rat :=
  sumUpto M (fun j => (1 : Rat) / (fact j : Rat))

/-- Exact partial sum `∑_{j=1}^m 1 / (j · j!)` in `Rat` (with `posEinTailSum 0 = 0`). -/
def posEinTailSum : Nat → Rat
  | 0 => 0
  | k + 1 => posEinTailSum k + (1 : Rat) / (((k + 1 : Nat) : Rat) * (fact (k + 1) : Rat))

/-- Exact partial sum of `Ein⁻(1) = -Ein(-1) = ∑_{j=1}^{M+1} 1 / (j · j!)` in `Rat`. -/
def einNegPartial (M : Nat) : Rat :=
  posEinTailSum (M + 1)

/-- Dual critical summand `F⁻(n, k) = (-1)^{k-1} (k)_n^2 / (2n + 1 - k)!` for `1 ≤ k ≤ 2n + 1`. -/
def dualTerm (n k : Nat) : Rat :=
  if 1 ≤ k ∧ k ≤ 2 * n + 1 then
    altRat (k - 1) * ((risingNat k n * risingNat k n : Nat) : Rat) / (fact (2 * n + 1 - k) : Rat)
  else 0

/-- Exact rational sequences `(dualGamma, dualDeltaNeg, dualConst)` for `{1, e, -Ein(-1)}`. -/
def dualGamma (n : Nat) : Rat :=
  sumUpto (2 * n) (fun m => dualTerm n (m + 1))

def dualDeltaNeg (n : Nat) : Rat :=
  sumUpto (2 * n) (fun m => dualTerm n (m + 1) * ePartial m)

def dualConst (n : Nat) : Rat :=
  sumUpto (2 * n) (fun m => dualTerm n (m + 1) * posEinTailSum m)

private theorem fact_ne_zero_q (m : Nat) : (fact m : Rat) ≠ 0 :=
  rat_natCast_ne_zero (fact_pos m)

private theorem inv_fact_nonneg (m : Nat) : (0 : Rat) ≤ (fact m : Rat)⁻¹ := by
  have h := Rat.inv_pos.mpr (rat_natCast_pos (fact_pos m))
  grind

private theorem signPow_eq_altRat (m : Nat) : signPow m = altRat m := by
  unfold signPow altRat
  by_cases h : m % 2 = 0 <;> simp [h]

private theorem altRat_add (a b : Nat) : altRat (a + b) = altRat a * altRat b := by
  rw [← signPow_eq_altRat, ← signPow_eq_altRat, ← signPow_eq_altRat]
  exact signPow_add a b

private theorem altRat_mul_self (m : Nat) : altRat m * altRat m = 1 := by
  rw [← signPow_eq_altRat]
  exact signPow_mul_self m

private theorem ratAbs_altRat (m : Nat) : ratAbs (altRat m) = 1 := by
  rw [← signPow_eq_altRat]
  exact ratAbs_signPow m

private theorem signInt_cast_q (m : Nat) : (signInt m : Rat) = altRat m := by
  unfold signInt altRat
  by_cases h : m % 2 = 0 <;> simp [h]

private theorem intCast_natCast_q (m : Nat) : ((m : Int) : Rat) = (m : Rat) := rfl

private def sumUptoInt : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | k + 1, f => sumUptoInt k f + f (k + 1)

private theorem sumUptoInt_cast (N : Nat) (f : Nat → Int) :
    (sumUptoInt N f : Rat) = sumUpto N (fun m => (f m : Rat)) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sumUptoInt, sumUpto, Rat.intCast_add, ih]

private theorem sumUpto_mul_left_q (N : Nat) (c : Rat) (f : Nat → Rat) :
    c * sumUpto N f = sumUpto N (fun k => c * f k) := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumUpto]; rw [Rat.mul_add, ih]

private theorem sumUpto_add_q (N : Nat) (f g : Nat → Rat) :
    sumUpto N f + sumUpto N g = sumUpto N (fun k => f k + g k) := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumUpto]; rw [← ih]; grind

private theorem sumUpto_sub_q (N : Nat) (f g : Nat → Rat) :
    sumUpto N f - sumUpto N g = sumUpto N (fun k => f k - g k) := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumUpto]; rw [← ih]; grind

private theorem sumUpto_congr_q {N : Nat} {f g : Nat → Rat} (h : ∀ k, k ≤ N → f k = g k) :
    sumUpto N f = sumUpto N g := by
  induction N with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumUpto]
    rw [ih (fun j hj => h j (Nat.le_trans hj (Nat.le_succ k))), h (k + 1) (Nat.le_refl _)]

private theorem sumUpto_zero_q (N : Nat) : sumUpto N (fun _ => (0 : Rat)) = 0 := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumUpto, ih]; grind

private theorem sumUpto_le_q {N : Nat} {f g : Nat → Rat} (h : ∀ k, k ≤ N → f k ≤ g k) :
    sumUpto N f ≤ sumUpto N g := by
  induction N with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumUpto]
    have h1 := ih (fun j hj => h j (Nat.le_trans hj (Nat.le_succ k)))
    have h2 := h (k + 1) (Nat.le_refl _)
    grind

private theorem sumUpto_split_add_q (a b : Nat) (f : Nat → Rat) :
    sumUpto (a + 1 + b) f = sumUpto a f + sumUpto b (fun j => f (a + 1 + j)) := by
  induction b with
  | zero =>
    have h1 : a + 1 + 0 = a + 1 := by omega
    rw [h1]; simp [sumUpto]
  | succ b ih =>
    have h1 : a + 1 + (b + 1) = (a + 1 + b) + 1 := by omega
    rw [h1]; simp only [sumUpto]; rw [ih]; grind

private theorem sumUpto_swap_q (A B : Nat) (f : Nat → Nat → Rat) :
    sumUpto A (fun a => sumUpto B (fun b => f a b)) =
    sumUpto B (fun b => sumUpto A (fun a => f a b)) := by
  induction A with
  | zero => simp [sumUpto]
  | succ A ih =>
    simp only [sumUpto]
    rw [ih, ← sumUpto_add_q]

private theorem sumUpto_shift_zero_q (N : Nat) (f : Nat → Rat) :
    sumUpto (N + 1) f = f 0 + sumUpto N (fun m => f (m + 1)) := by
  induction N with
  | zero => simp [sumUpto]
  | succ k ih =>
    change sumUpto (k + 1) f + f (k + 2) = f 0 + (sumUpto k (fun m => f (m + 1)) + f (k + 2))
    rw [ih]; grind

private theorem ratAbs_sumUpto_le_q (N : Nat) (f : Nat → Rat) :
    ratAbs (sumUpto N f) ≤ sumUpto N (fun k => ratAbs (f k)) := by
  induction N with
  | zero => exact Rat.le_refl
  | succ k ih =>
    simp only [sumUpto]
    have htri := ratAbs_add_le (sumUpto k f) (f (k + 1))
    grind

/-- Exact integer formula for `C(2n, n) * dualGamma n ∈ ℤ`. -/
def dualBinomGamma (n : Nat) : Int :=
  sumUptoInt (2 * n) (fun m =>
    signInt m * ((choose (m + n) n * choose (m + n) n * (fact (2 * n) / fact (2 * n - m)) : Nat) : Int))

/-- Exact integer formula for `C(2n, n) * dualDeltaNeg n ∈ ℤ`. -/
def dualBinomDeltaNeg (n : Nat) : Int :=
  sumUptoInt (2 * n) (fun m =>
    sumUptoInt m (fun j =>
      signInt m * ((choose (m + n) n * choose (m + n) n *
        choose (2 * n) (2 * n - m + j) *
        choose (2 * n - m + j) j *
        fact (m - j) : Nat) : Int)))

/-- Exact integer formula for `C(2n, n) * d_{2n} * dualConst n ∈ ℤ`. -/
def dualIntA (n : Nat) : Int :=
  sumUptoInt (2 * n) (fun m =>
    match m with
    | 0 => 0
    | m' + 1 =>
      sumUptoInt m' (fun j =>
        signInt (m' + 1) * ((choose (m' + 1 + n) n * choose (m' + 1 + n) n *
          choose (2 * n) (2 * n - (m' + 1) + (j + 1)) *
          choose (2 * n - (m' + 1) + (j + 1)) (j + 1) *
          fact (m' - j) *
          (lcmUpTo (2 * n) / (j + 1)) : Nat) : Int)))

/-- Exact scaled integer forms `B⁻_n = d_{2n} C(2n, n) dualGamma n`, `C⁻_n = d_{2n} C(2n, n) dualDeltaNeg n`. -/
def dualIntB (n : Nat) : Int := (lcmUpTo (2 * n) : Int) * dualBinomGamma n
def dualIntC (n : Nat) : Int := (lcmUpTo (2 * n) : Int) * dualBinomDeltaNeg n

private theorem term_mul_choose_eq (n m : Nat) (hm : m ≤ 2 * n) :
    (choose (2 * n) n : Rat) * (((risingNat (m + 1) n * risingNat (m + 1) n : Nat) : Rat) /
      (fact (2 * n - m) : Rat)) =
    ((choose (m + n) n * choose (m + n) n * (fact (2 * n) / fact (2 * n - m)) : Nat) : Rat) := by
  have hris := risingNat_eq_fact_mul_choose (m + 1) n (by omega)
  have hsub1 : m + 1 + n - 1 = m + n := by omega
  rw [hsub1] at hris
  have hch := choose_mul_fact (n := 2 * n) (k := n) (by omega)
  have hsub2 : 2 * n - n = n := by omega
  rw [hsub2] at hch
  have hdvd : fact (2 * n - m) ∣ fact (2 * n) := fact_dvd_fact (by omega)
  have hdiv : fact (2 * n - m) * (fact (2 * n) / fact (2 * n - m)) = fact (2 * n) :=
    Nat.mul_div_cancel' hdvd
  have hnat : choose (2 * n) n * (risingNat (m + 1) n * risingNat (m + 1) n) =
      choose (m + n) n * choose (m + n) n * (fact (2 * n) / fact (2 * n - m)) * fact (2 * n - m) := by
    rw [hris]
    calc choose (2 * n) n * (fact n * choose (m + n) n * (fact n * choose (m + n) n))
        = (choose (2 * n) n * fact n * fact n) * (choose (m + n) n * choose (m + n) n) := by ac_rfl
      _ = fact (2 * n) * (choose (m + n) n * choose (m + n) n) := by rw [hch]
      _ = (fact (2 * n - m) * (fact (2 * n) / fact (2 * n - m))) *
          (choose (m + n) n * choose (m + n) n) := by rw [hdiv]
      _ = choose (m + n) n * choose (m + n) n * (fact (2 * n) / fact (2 * n - m)) *
          fact (2 * n - m) := by ac_rfl
  have hq : (choose (2 * n) n : Rat) * ((risingNat (m + 1) n * risingNat (m + 1) n : Nat) : Rat) =
      ((choose (m + n) n * choose (m + n) n * (fact (2 * n) / fact (2 * n - m)) : Nat) : Rat) *
      (fact (2 * n - m) : Rat) := by exact_mod_cast hnat
  have hf_ne : (fact (2 * n - m) : Rat) ≠ 0 := fact_ne_zero_q (2 * n - m)
  grind

private theorem fact_ratio_choose (n m j : Nat) (hm : m ≤ 2 * n) (hj : j ≤ m) :
    ((choose (2 * n) (2 * n - m + j) * choose (2 * n - m + j) j * fact (m - j) : Nat) : Rat) *
      ((fact (2 * n - m) : Rat) * (fact j : Rat)) = (fact (2 * n) : Rat) := by
  have h1 := choose_mul_fact (n := 2 * n) (k := 2 * n - m + j) (by omega)
  have hsub1 : 2 * n - (2 * n - m + j) = m - j := by omega
  rw [hsub1] at h1
  have h2 := choose_mul_fact (n := 2 * n - m + j) (k := j) (by omega)
  have hsub2 : 2 * n - m + j - j = 2 * n - m := by omega
  rw [hsub2] at h2
  have hnat : choose (2 * n) (2 * n - m + j) * choose (2 * n - m + j) j * fact (m - j) *
      (fact (2 * n - m) * fact j) = fact (2 * n) := by
    calc choose (2 * n) (2 * n - m + j) * choose (2 * n - m + j) j * fact (m - j) *
          (fact (2 * n - m) * fact j)
        = choose (2 * n) (2 * n - m + j) * (choose (2 * n - m + j) j * fact j * fact (2 * n - m)) *
          fact (m - j) := by ac_rfl
      _ = choose (2 * n) (2 * n - m + j) * fact (2 * n - m + j) * fact (m - j) := by rw [h2]
      _ = fact (2 * n) := h1
  exact_mod_cast hnat

/-- **Theorem 21.1a (Exact Binomial Integrality for `dualGamma`, `∀ n ∈ ℕ`)**:
    `C(2n, n) * dualGamma n = dualBinomGamma n ∈ ℤ`! -/
theorem dualGamma_eq_int (n : Nat) :
    (choose (2 * n) n : Rat) * dualGamma n = (dualBinomGamma n : Rat) := by
  unfold dualGamma dualBinomGamma
  rw [sumUpto_mul_left_q, sumUptoInt_cast]
  apply sumUpto_congr_q
  intro m hm
  unfold dualTerm
  have hc : 1 ≤ m + 1 ∧ m + 1 ≤ 2 * n + 1 := by omega
  simp only [hc, and_self, ↓reduceIte]
  have hsub1 : m + 1 - 1 = m := by omega
  have hsub2 : 2 * n + 1 - (m + 1) = 2 * n - m := by omega
  rw [hsub1, hsub2, Rat.intCast_mul, signInt_cast_q, intCast_natCast_q]
  have ht := term_mul_choose_eq n m hm
  grind

/-- **Theorem 21.1b (Exact Binomial Integrality for `dualDeltaNeg`, `∀ n ∈ ℕ`)**:
    `C(2n, n) * dualDeltaNeg n = dualBinomDeltaNeg n ∈ ℤ`! -/
theorem dualDeltaNeg_eq_int (n : Nat) :
    (choose (2 * n) n : Rat) * dualDeltaNeg n = (dualBinomDeltaNeg n : Rat) := by
  unfold dualDeltaNeg dualBinomDeltaNeg
  rw [sumUpto_mul_left_q, sumUptoInt_cast]
  apply sumUpto_congr_q
  intro m hm
  rw [sumUptoInt_cast]
  unfold dualTerm ePartial
  have hc : 1 ≤ m + 1 ∧ m + 1 ≤ 2 * n + 1 := by omega
  simp only [hc, and_self, ↓reduceIte]
  have hsub1 : m + 1 - 1 = m := by omega
  have hsub2 : 2 * n + 1 - (m + 1) = 2 * n - m := by omega
  rw [hsub1, hsub2]
  have hmul : (choose (2 * n) n : Rat) *
      (altRat m * ((risingNat (m + 1) n * risingNat (m + 1) n : Nat) : Rat) / (fact (2 * n - m) : Rat) *
        sumUpto m (fun j => (1 : Rat) / (fact j : Rat))) =
      sumUpto m (fun j =>
        (choose (2 * n) n : Rat) *
          (altRat m * ((risingNat (m + 1) n * risingNat (m + 1) n : Nat) : Rat) / (fact (2 * n - m) : Rat)) *
          ((1 : Rat) / (fact j : Rat))) := by
    rw [← Rat.mul_assoc, sumUpto_mul_left_q]
  rw [hmul]
  apply sumUpto_congr_q
  intro j hj
  rw [Rat.intCast_mul, signInt_cast_q, intCast_natCast_q]
  have hris := risingNat_eq_fact_mul_choose (m + 1) n (by omega)
  have hsubr : m + 1 + n - 1 = m + n := by omega
  rw [hsubr] at hris
  have hch := choose_mul_fact (n := 2 * n) (k := n) (by omega)
  have hsubc : 2 * n - n = n := by omega
  rw [hsubc] at hch
  have hnat : choose (2 * n) n * (risingNat (m + 1) n * risingNat (m + 1) n) =
      choose (m + n) n * choose (m + n) n * fact (2 * n) := by
    rw [hris]
    calc choose (2 * n) n * (fact n * choose (m + n) n * (fact n * choose (m + n) n))
        = choose (m + n) n * choose (m + n) n * (choose (2 * n) n * fact n * fact n) := by ac_rfl
      _ = choose (m + n) n * choose (m + n) n * fact (2 * n) := by rw [hch]
  have hq : (choose (2 * n) n : Rat) * ((risingNat (m + 1) n * risingNat (m + 1) n : Nat) : Rat) =
      ((choose (m + n) n * choose (m + n) n : Nat) : Rat) * (fact (2 * n) : Rat) := by
    have : (choose (2 * n) n : Rat) * ((risingNat (m + 1) n * risingNat (m + 1) n : Nat) : Rat) =
        ((choose (m + n) n * choose (m + n) n * fact (2 * n) : Nat) : Rat) := by exact_mod_cast hnat
    rw [this]; push_cast; rfl
  have hfr := fact_ratio_choose n m j hm hj
  have hf1 : (fact (2 * n - m) : Rat) ≠ 0 := fact_ne_zero_q (2 * n - m)
  have hf2 : (fact j : Rat) ≠ 0 := fact_ne_zero_q j
  push_cast at hq hfr ⊢
  grind

private theorem posEinTailSum_eq_sumUpto (m' : Nat) :
    posEinTailSum (m' + 1) =
      sumUpto m' (fun j => (1 : Rat) / (((j + 1 : Nat) : Rat) * (fact (j + 1) : Rat))) := by
  induction m' with
  | zero => simp [posEinTailSum, sumUpto]; grind
  | succ k ih =>
    change posEinTailSum (k + 1) + (1 : Rat) / (((k + 2 : Nat) : Rat) * (fact (k + 2) : Rat)) =
      sumUpto k (fun j => (1 : Rat) / (((j + 1 : Nat) : Rat) * (fact (j + 1) : Rat))) +
        (1 : Rat) / (((k + 2 : Nat) : Rat) * (fact (k + 2) : Rat))
    rw [ih]

/-- **Theorem 21.1c (Exact Binomial + `d_{2n}` Integrality for `dualConst`, `∀ n ∈ ℕ`)**:
    `d_{2n} * C(2n, n) * dualConst n = dualIntA n ∈ ℤ`! -/
theorem dualConst_eq_int (n : Nat) :
    (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * dualConst n) = (dualIntA n : Rat) := by
  unfold dualConst dualIntA
  rw [sumUpto_mul_left_q, sumUpto_mul_left_q, sumUptoInt_cast]
  apply sumUpto_congr_q
  intro m hm
  cases m with
  | zero => simp [posEinTailSum]
  | succ m' =>
    rw [sumUptoInt_cast, posEinTailSum_eq_sumUpto]
    unfold dualTerm
    have hc : 1 ≤ m' + 1 + 1 ∧ m' + 1 + 1 ≤ 2 * n + 1 := by omega
    simp only [hc, and_self, ↓reduceIte]
    have hsub1 : m' + 1 + 1 - 1 = m' + 1 := by omega
    have hsub2 : 2 * n + 1 - (m' + 1 + 1) = 2 * n - (m' + 1) := by omega
    rw [hsub1, hsub2]
    have hmul : (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) *
        (altRat (m' + 1) * ((risingNat (m' + 1 + 1) n * risingNat (m' + 1 + 1) n : Nat) : Rat) /
          (fact (2 * n - (m' + 1)) : Rat) *
          sumUpto m' (fun j => (1 : Rat) / (((j + 1 : Nat) : Rat) * (fact (j + 1) : Rat))))) =
        sumUpto m' (fun j =>
          (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) *
            (altRat (m' + 1) * ((risingNat (m' + 1 + 1) n * risingNat (m' + 1 + 1) n : Nat) : Rat) /
              (fact (2 * n - (m' + 1)) : Rat))) *
            ((1 : Rat) / (((j + 1 : Nat) : Rat) * (fact (j + 1) : Rat)))) := by
      rw [← Rat.mul_assoc, ← Rat.mul_assoc, sumUpto_mul_left_q]
      apply sumUpto_congr_q; intro j _; grind
    rw [hmul]
    apply sumUpto_congr_q
    intro j hj
    rw [Rat.intCast_mul, signInt_cast_q, intCast_natCast_q]
    have hris := risingNat_eq_fact_mul_choose (m' + 1 + 1) n (by omega)
    have hsubr : m' + 1 + 1 + n - 1 = m' + 1 + n := by omega
    rw [hsubr] at hris
    have hch := choose_mul_fact (n := 2 * n) (k := n) (by omega)
    have hsubc : 2 * n - n = n := by omega
    rw [hsubc] at hch
    have hnat : choose (2 * n) n * (risingNat (m' + 1 + 1) n * risingNat (m' + 1 + 1) n) =
        choose (m' + 1 + n) n * choose (m' + 1 + n) n * fact (2 * n) := by
      rw [hris]
      calc choose (2 * n) n * (fact n * choose (m' + 1 + n) n * (fact n * choose (m' + 1 + n) n))
          = choose (m' + 1 + n) n * choose (m' + 1 + n) n * (choose (2 * n) n * fact n * fact n) := by ac_rfl
        _ = choose (m' + 1 + n) n * choose (m' + 1 + n) n * fact (2 * n) := by rw [hch]
    have hq : (choose (2 * n) n : Rat) *
        ((risingNat (m' + 1 + 1) n * risingNat (m' + 1 + 1) n : Nat) : Rat) =
        ((choose (m' + 1 + n) n * choose (m' + 1 + n) n : Nat) : Rat) * (fact (2 * n) : Rat) := by
      have : (choose (2 * n) n : Rat) *
          ((risingNat (m' + 1 + 1) n * risingNat (m' + 1 + 1) n : Nat) : Rat) =
          ((choose (m' + 1 + n) n * choose (m' + 1 + n) n * fact (2 * n) : Nat) : Rat) := by
        exact_mod_cast hnat
      rw [this]; push_cast; rfl
    have hfr := fact_ratio_choose n (m' + 1) (j + 1) hm (by omega)
    have hsubm : m' + 1 - (j + 1) = m' - j := by omega
    rw [hsubm] at hfr
    have hdvd : (j + 1) ∣ lcmUpTo (2 * n) := dvd_lcmUpTo (2 * n) (j + 1) (Nat.succ_pos j) (by omega)
    have hmul_lcm : (j + 1) * (lcmUpTo (2 * n) / (j + 1)) = lcmUpTo (2 * n) :=
      Nat.mul_div_cancel' hdvd
    have hlcm_q : ((j + 1 : Nat) : Rat) * ((lcmUpTo (2 * n) / (j + 1) : Nat) : Rat) =
        (lcmUpTo (2 * n) : Rat) := by exact_mod_cast hmul_lcm
    have hf1 : (fact (2 * n - (m' + 1)) : Rat) ≠ 0 := fact_ne_zero_q (2 * n - (m' + 1))
    have hf2 : (fact (j + 1) : Rat) ≠ 0 := fact_ne_zero_q (j + 1)
    have hj_ne : ((j + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos j)
    push_cast at hq hfr ⊢
    grind

/-- Instant triangle-inequality height bound: `|dualIntB n| ≤ critIntB n ≤ (2n + 1) · 960^n · (2n)!`! -/
theorem dual_height_bound (n : Nat) :
    (dualIntB n).natAbs ≤ (2 * n + 1) * 960 ^ n * fact (2 * n) := by
  have hle_crit : (dualIntB n).natAbs ≤ (critIntB n).natAbs := by
    have hB_eq : (dualIntB n : Rat) = (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * dualGamma n) := by
      unfold dualIntB; rw [dualGamma_eq_int]; push_cast; grind
    have hcB_eq : (critIntB n : Rat) = (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * critGamma n) := by
      unfold critIntB; rw [critGamma_eq_int]; push_cast; grind
    have htri : ratAbs (dualGamma n) ≤ critGamma n := by
      unfold dualGamma critGamma
      refine Rat.le_trans (ratAbs_sumUpto_le_q (2 * n) _) (sumUpto_le_q fun m hm => ?_)
      unfold dualTerm critTerm
      have hc : 1 ≤ m + 1 ∧ m + 1 ≤ 2 * n + 1 := by omega
      simp only [hc, and_self, ↓reduceIte]
      have hsub1 : m + 1 - 1 = m := by omega
      rw [hsub1, ratAbs_div (rat_natCast_pos (fact_pos _)), ratAbs_mul, ratAbs_altRat,
          ratAbs_of_nonneg (rat_natCast_nonneg _), Rat.one_mul]
      exact Rat.le_refl
    have hrat_le : ratAbs (dualIntB n : Rat) ≤ (critIntB n : Rat) := by
      rw [hB_eq, hcB_eq, ratAbs_mul, ratAbs_mul,
          ratAbs_of_nonneg (rat_natCast_nonneg _), ratAbs_of_nonneg (rat_natCast_nonneg _)]
      exact Rat.mul_le_mul_of_nonneg_left
        (Rat.mul_le_mul_of_nonneg_left htri (rat_natCast_nonneg _))
        (rat_natCast_nonneg _)
    have h1 : ratAbs (dualIntB n : Rat) = (((dualIntB n).natAbs : Nat) : Rat) := by
      unfold ratAbs
      cases h : dualIntB n with
      | ofNat k =>
        have hnn : (0 : Rat) ≤ ((k : Int) : Rat) := by
          have : ((k : Int) : Rat) = (k : Rat) := rfl
          rw [this]; exact rat_natCast_nonneg k
        simp only [Int.ofNat_eq_natCast, hnn, ↓reduceIte, Int.natAbs_natCast]; rfl
      | negSucc k =>
        have hlt : (Int.negSucc k : Rat) < 0 := by
          have : (Int.negSucc k : Int) < 0 := by omega
          exact_mod_cast this
        have hnot : ¬ (0 ≤ (Int.negSucc k : Rat)) := by grind
        simp only [hnot, ↓reduceIte]
        have heq : -(Int.negSucc k : Int) = ((k + 1 : Nat) : Int) := by omega
        have hq : -((Int.negSucc k : Int) : Rat) = ((k + 1 : Nat) : Rat) := by exact_mod_cast heq
        simpa [Int.natAbs] using hq
    have h2 : (critIntB n : Rat) = (((critIntB n).natAbs : Nat) : Rat) := by
      unfold critIntB
      have hna : ((lcmUpTo (2 * n) * critBinomGamma n : Nat) : Int).natAbs =
          lcmUpTo (2 * n) * critBinomGamma n := Int.natAbs_natCast _
      rw [hna]; rfl
    rw [h1, h2] at hrat_le
    exact (rat_natCast_le _ _).mp hrat_le
  exact Nat.le_trans hle_crit (crit_height_bound n).1


/-! ### Section 2: Creative-Telescoping Certificate `B⁻(n, s)` & Universal Order-3 Recurrence (`∀ n ∈ ℕ`) -/

/-- Strictly positive degree-4 Casoratian polynomial `Q⁻(n) = 2187n⁴ + 11772n³ + 22824n² + 18528n + 5099`. -/
def dualQ (n : Int) : Int :=
  2187 * n^4 + 11772 * n^3 + 22824 * n^2 + 18528 * n + 5099

theorem dualQ_pos (n : Nat) : 0 < dualQ (n : Int) := by
  unfold dualQ
  have h0 : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  have h2 : 0 ≤ (n : Int)^2 := by
    have : (n : Int)^2 = (n : Int) * (n : Int) := by grind
    rw [this]; exact Int.mul_nonneg h0 h0
  have h3 : 0 ≤ (n : Int)^3 := by
    have : (n : Int)^3 = (n : Int)^2 * (n : Int) := by grind
    rw [this]; exact Int.mul_nonneg h2 h0
  have h4 : 0 ≤ (n : Int)^4 := by
    have : (n : Int)^4 = (n : Int)^2 * (n : Int)^2 := by grind
    rw [this]; exact Int.mul_nonneg h2 h2
  omega

/-- Minimal order-3 recurrence polynomials `P⁻_0, P⁻_1, P⁻_2, P⁻_3 ∈ ℤ[n]` for `{1, e, -Ein(-1)}`. -/
def dualP0 (n : Int) : Int :=
  -(n + 1)^2 * dualQ (n + 1)

def dualP1 (n : Int) : Int :=
  -118098 * n^7 - 1501740 * n^6 - 7964568 * n^5 - 22769667 * n^4 -
  37760112 * n^3 - 36143151 * n^2 - 18337380 * n - 3745440

def dualP2 (n : Int) : Int :=
  -1594323 * n^8 - 24525018 * n^7 - 162207603 * n^6 - 601007688 * n^5 -
  1360029825 * n^4 - 1916163270 * n^3 - 1630703655 * n^2 - 758426580 * n - 144886710

def dualP3 (n : Int) : Int :=
  4 * (2 * n + 5)^2 * dualQ n

theorem dualP3_pos (n : Nat) : 0 < dualP3 (n : Int) := by
  unfold dualP3
  have hq := dualQ_pos n
  have h1 : (0 : Int) < (2 * (n : Int) + 5)^2 := by
    have hpos : (0 : Int) < 2 * (n : Int) + 5 := by omega
    have : (2 * (n : Int) + 5)^2 = (2 * (n : Int) + 5) * (2 * (n : Int) + 5) := by grind
    rw [this]; exact Int.mul_pos hpos hpos
  exact Int.mul_pos (Int.mul_pos (by omega) h1) hq

/-- Exact degree-3 integer creative-telescoping certificate `B⁻(n, s) ∈ ℤ[n, s]`. -/
def dualCertC0 (n : Int) : Int :=
  -3188646 * n^11 - 61155081 * n^10 - 516659796 * n^9 - 2529870813 * n^8 -
  7949806560 * n^7 - 16778318967 * n^6 - 24226194942 * n^5 - 23999935395 * n^4 -
  16209856332 * n^3 - 7353945780 * n^2 - 2124405360 * n - 304466400

def dualCertC1 (n : Int) : Int :=
  -4782969 * n^10 - 94478400 * n^9 - 809432757 * n^8 - 3949138800 * n^7 -
  12089229588 * n^6 - 24065446032 * n^5 - 31133216322 * n^4 - 25261484778 * n^3 -
  11768959134 * n^2 - 2552870040 * n - 123961320

def dualCertC2 (n : Int) : Int :=
  -10274526 * n^8 - 158404410 * n^7 - 1049474232 * n^6 - 3893133618 * n^5 -
  8816177619 * n^4 - 12425279094 * n^3 - 10574960625 * n^2 - 4918459140 * n - 939930660

def dualCertC3 (n : Int) : Int :=
  1594323 * n^8 + 24643116 * n^7 + 163676538 * n^6 + 608633838 * n^5 +
  1381388337 * n^4 + 1950895098 * n^3 + 1663348734 * n^2 + 774732300 * n + 148182660

def dualCertB (n s : Int) : Int :=
  dualCertC0 n + dualCertC1 n * s + dualCertC2 n * s^2 + dualCertC3 n * s^3

def dualLPoly (n s : Int) : Int :=
  dualP0 n * (2*n + 7 - s) * (2*n + 6 - s) * (2*n + 5 - s) * (2*n + 4 - s) * (2*n + 3 - s) * (2*n + 2 - s) +
  dualP1 n * (s + n)^2 * (2*n + 7 - s) * (2*n + 6 - s) * (2*n + 5 - s) * (2*n + 4 - s) +
  dualP2 n * (s + n)^2 * (s + n + 1)^2 * (2*n + 7 - s) * (2*n + 6 - s) +
  dualP3 n * (s + n)^2 * (s + n + 1)^2 * (s + n + 2)^2

/-- **Theorem 21.2a (Exact Polynomial Creative-Telescoping Certificate Identity, `∀ n, s ∈ ℤ`)**:
    `B⁻(n, s) (s - 1)² + B⁻(n, s + 1) (s + n)² (2n + 7 - s) = L_poly⁻(n, s)` IDENTICALLY! -/
theorem dual_certificate_poly_identity (n s : Int) :
    dualCertB n s * (s - 1)^2 + dualCertB n (s + 1) * (s + n)^2 * (2 * n + 7 - s) = dualLPoly n s := by
  unfold dualCertB dualCertC0 dualCertC1 dualCertC2 dualCertC3
         dualLPoly dualP0 dualP1 dualP2 dualP3 dualQ
  grind

/-- Exact telescoping rational function `G⁻(n, k)` (`1 ≤ k ≤ 2n + 7`). -/
def dualW (n k : Nat) : Rat :=
  if 1 ≤ k ∧ k ≤ 2 * n + 7 then
    altRat (k - 1) * (dualCertB (n : Int) (k : Int) : Rat) *
      (((k : Int) - 1 : Int) : Rat)^2 *
      ((risingNat k n * risingNat k n : Nat) : Rat) / (fact (2 * n + 7 - k) : Rat)
  else 0

private theorem fact_add2_int (a : Nat) :
    (fact (a + 2) : Int) = ((a : Int) + 1) * ((a : Int) + 2) * (fact a : Int) := by
  have h : fact (a + 2) = (a + 2) * ((a + 1) * fact a) := rfl
  rw [h]; push_cast; grind

private theorem fact_add4_int (a : Nat) :
    (fact (a + 4) : Int) =
      ((a : Int) + 1) * ((a : Int) + 2) * ((a : Int) + 3) * ((a : Int) + 4) * (fact a : Int) := by
  have h : fact (a + 4) = (a + 4) * ((a + 3) * ((a + 2) * ((a + 1) * fact a))) := rfl
  rw [h]; push_cast; grind

private theorem fact_add6_int (a : Nat) :
    (fact (a + 6) : Int) =
      ((a : Int) + 1) * ((a : Int) + 2) * ((a : Int) + 3) * ((a : Int) + 4) *
      ((a : Int) + 5) * ((a : Int) + 6) * (fact a : Int) := by
  have h : fact (a + 6) = (a + 6) * ((a + 5) * ((a + 4) * ((a + 3) * ((a + 2) * ((a + 1) * fact a))))) := rfl
  rw [h]; push_cast; grind

/-- Pointwise creative-telescoping identity `∑_j P⁻_j(n) F⁻(n+j, k) = G⁻(n, k) - G⁻(n, k+1)` for `1 ≤ k ≤ 2n + 7`! -/
private theorem dual_pointwise_telescope (n k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n + 7) :
    (dualP0 (n : Int) : Rat) * dualTerm n k +
    (dualP1 (n : Int) : Rat) * dualTerm (n + 1) k +
    (dualP2 (n : Int) : Rat) * dualTerm (n + 2) k +
    (dualP3 (n : Int) : Rat) * dualTerm (n + 3) k =
    dualW n k - dualW n (k + 1) := by
  have hf27 : (fact (2 * n + 7 - k) : Rat) ≠ 0 := fact_ne_zero_q (2 * n + 7 - k)
  let base : Rat := altRat (k - 1) * ((risingNat k n * risingNat k n : Nat) : Rat) / (fact (2 * n + 7 - k) : Rat)
  have ht0 : dualTerm n k =
      (((2 * (n : Int) + 7 - (k : Int)) * (2 * (n : Int) + 6 - (k : Int)) *
        (2 * (n : Int) + 5 - (k : Int)) * (2 * (n : Int) + 4 - (k : Int)) *
        (2 * (n : Int) + 3 - (k : Int)) * (2 * (n : Int) + 2 - (k : Int)) : Int) : Rat) * base := by
    unfold dualTerm; dsimp only [base]
    by_cases hle : k ≤ 2 * n + 1
    · have hc : 1 ≤ k ∧ k ≤ 2 * n + 1 := ⟨hk1, hle⟩
      simp only [hc, and_self, ↓reduceIte]
      have ha : 2 * n + 7 - k = (2 * n + 1 - k) + 6 := by omega
      have hcast : (fact (2 * n + 7 - k) : Int) =
          (2 * (n : Int) + 2 - (k : Int)) * (2 * (n : Int) + 3 - (k : Int)) *
          (2 * (n : Int) + 4 - (k : Int)) * (2 * (n : Int) + 5 - (k : Int)) *
          (2 * (n : Int) + 6 - (k : Int)) * (2 * (n : Int) + 7 - (k : Int)) *
          (fact (2 * n + 1 - k) : Int) := by
        rw [ha, fact_add6_int]
        have hs : ((2 * n + 1 - k : Nat) : Int) = 2 * (n : Int) + 1 - (k : Int) := by omega
        rw [hs]; grind
      have hf6 : (fact (2 * n + 7 - k) : Rat) =
          (((2 * (n : Int) + 2 - (k : Int)) * (2 * (n : Int) + 3 - (k : Int)) *
            (2 * (n : Int) + 4 - (k : Int)) * (2 * (n : Int) + 5 - (k : Int)) *
            (2 * (n : Int) + 6 - (k : Int)) * (2 * (n : Int) + 7 - (k : Int)) : Int) : Rat) *
          (fact (2 * n + 1 - k) : Rat) := by
        rw [← intCast_natCast_q (fact (2 * n + 7 - k)), hcast, ← intCast_natCast_q (fact (2 * n + 1 - k))]
        grind
      have hfk1 : (fact (2 * n + 1 - k) : Rat) ≠ 0 := fact_ne_zero_q (2 * n + 1 - k)
      rw [hf6]; grind
    · have hc : ¬ (1 ≤ k ∧ k ≤ 2 * n + 1) := by omega
      simp only [hc, ↓reduceIte]
      have hz : ((2 * (n : Int) + 7 - (k : Int)) * (2 * (n : Int) + 6 - (k : Int)) *
         (2 * (n : Int) + 5 - (k : Int)) * (2 * (n : Int) + 4 - (k : Int)) *
         (2 * (n : Int) + 3 - (k : Int)) * (2 * (n : Int) + 2 - (k : Int)) : Int) = 0 := by
        have hcases : k = 2 * n + 2 ∨ k = 2 * n + 3 ∨ k = 2 * n + 4 ∨
                      k = 2 * n + 5 ∨ k = 2 * n + 6 ∨ k = 2 * n + 7 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> grind
      rw [hz]; grind
  have ht1 : dualTerm (n + 1) k =
      (((((k : Int) + (n : Int))^2 *
         (2 * (n : Int) + 7 - (k : Int)) * (2 * (n : Int) + 6 - (k : Int)) *
         (2 * (n : Int) + 5 - (k : Int)) * (2 * (n : Int) + 4 - (k : Int)) : Int) : Rat) * base) := by
    unfold dualTerm; dsimp only [base]
    by_cases hle : k ≤ 2 * (n + 1) + 1
    · have hc : 1 ≤ k ∧ k ≤ 2 * (n + 1) + 1 := ⟨hk1, hle⟩
      simp only [hc, and_self, ↓reduceIte]
      have ha : 2 * n + 7 - k = (2 * (n + 1) + 1 - k) + 4 := by omega
      have hcast : (fact (2 * n + 7 - k) : Int) =
          (2 * (n : Int) + 4 - (k : Int)) * (2 * (n : Int) + 5 - (k : Int)) *
          (2 * (n : Int) + 6 - (k : Int)) * (2 * (n : Int) + 7 - (k : Int)) *
          (fact (2 * (n + 1) + 1 - k) : Int) := by
        rw [ha, fact_add4_int]
        have hs : ((2 * (n + 1) + 1 - k : Nat) : Int) = 2 * (n : Int) + 3 - (k : Int) := by omega
        rw [hs]; grind
      have hf4 : (fact (2 * n + 7 - k) : Rat) =
          (((2 * (n : Int) + 4 - (k : Int)) * (2 * (n : Int) + 5 - (k : Int)) *
            (2 * (n : Int) + 6 - (k : Int)) * (2 * (n : Int) + 7 - (k : Int)) : Int) : Rat) *
          (fact (2 * (n + 1) + 1 - k) : Rat) := by
        rw [← intCast_natCast_q (fact (2 * n + 7 - k)), hcast, ← intCast_natCast_q (fact (2 * (n + 1) + 1 - k))]
        grind
      have hr : ((risingNat k (n + 1) * risingNat k (n + 1) : Nat) : Rat) =
          ((((k : Int) + (n : Int))^2 : Int) : Rat) * ((risingNat k n * risingNat k n : Nat) : Rat) := by
        simp only [risingNat]
        have h : (risingNat k n * (k + n)) * (risingNat k n * (k + n)) =
            ((k + n) * (k + n)) * (risingNat k n * risingNat k n) := by ac_rfl
        rw [h]; push_cast; grind
      have hfk : (fact (2 * (n + 1) + 1 - k) : Rat) ≠ 0 := fact_ne_zero_q (2 * (n + 1) + 1 - k)
      rw [hf4, hr]; grind
    · have hc : ¬ (1 ≤ k ∧ k ≤ 2 * (n + 1) + 1) := by omega
      simp only [hc, ↓reduceIte]
      have hz : ((((k : Int) + (n : Int))^2 *
         (2 * (n : Int) + 7 - (k : Int)) * (2 * (n : Int) + 6 - (k : Int)) *
         (2 * (n : Int) + 5 - (k : Int)) * (2 * (n : Int) + 4 - (k : Int))) : Int) = 0 := by
        have hcases : k = 2 * n + 4 ∨ k = 2 * n + 5 ∨ k = 2 * n + 6 ∨ k = 2 * n + 7 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> grind
      rw [hz]; grind
  have ht2 : dualTerm (n + 2) k =
      (((((k : Int) + (n : Int))^2 * ((k : Int) + (n : Int) + 1)^2 *
         (2 * (n : Int) + 7 - (k : Int)) * (2 * (n : Int) + 6 - (k : Int)) : Int) : Rat) * base) := by
    unfold dualTerm; dsimp only [base]
    by_cases hle : k ≤ 2 * (n + 2) + 1
    · have hc : 1 ≤ k ∧ k ≤ 2 * (n + 2) + 1 := ⟨hk1, hle⟩
      simp only [hc, and_self, ↓reduceIte]
      have ha : 2 * n + 7 - k = (2 * (n + 2) + 1 - k) + 2 := by omega
      have hcast : (fact (2 * n + 7 - k) : Int) =
          (2 * (n : Int) + 6 - (k : Int)) * (2 * (n : Int) + 7 - (k : Int)) *
          (fact (2 * (n + 2) + 1 - k) : Int) := by
        rw [ha, fact_add2_int]
        have hs : ((2 * (n + 2) + 1 - k : Nat) : Int) = 2 * (n : Int) + 5 - (k : Int) := by omega
        rw [hs]; grind
      have hf2 : (fact (2 * n + 7 - k) : Rat) =
          (((2 * (n : Int) + 6 - (k : Int)) * (2 * (n : Int) + 7 - (k : Int)) : Int) : Rat) *
          (fact (2 * (n + 2) + 1 - k) : Rat) := by
        rw [← intCast_natCast_q (fact (2 * n + 7 - k)), hcast, ← intCast_natCast_q (fact (2 * (n + 2) + 1 - k))]
        grind
      have hr : ((risingNat k (n + 2) * risingNat k (n + 2) : Nat) : Rat) =
          ((((k : Int) + (n : Int))^2 * ((k : Int) + (n : Int) + 1)^2 : Int) : Rat) *
          ((risingNat k n * risingNat k n : Nat) : Rat) := by
        simp only [risingNat]
        have h : (risingNat k n * (k + n) * (k + (n + 1))) * (risingNat k n * (k + n) * (k + (n + 1))) =
            ((k + n) * (k + n) * ((k + (n + 1)) * (k + (n + 1)))) * (risingNat k n * risingNat k n) := by ac_rfl
        rw [h]; push_cast; grind
      have hfk : (fact (2 * (n + 2) + 1 - k) : Rat) ≠ 0 := fact_ne_zero_q (2 * (n + 2) + 1 - k)
      rw [hf2, hr]; grind
    · have hc : ¬ (1 ≤ k ∧ k ≤ 2 * (n + 2) + 1) := by omega
      simp only [hc, ↓reduceIte]
      have hz : ((((k : Int) + (n : Int))^2 * ((k : Int) + (n : Int) + 1)^2 *
         (2 * (n : Int) + 7 - (k : Int)) * (2 * (n : Int) + 6 - (k : Int))) : Int) = 0 := by
        have hcases : k = 2 * n + 6 ∨ k = 2 * n + 7 := by omega
        rcases hcases with rfl | rfl <;> grind
      rw [hz]; grind
  have ht3 : dualTerm (n + 3) k =
      (((((k : Int) + (n : Int))^2 * ((k : Int) + (n : Int) + 1)^2 *
         ((k : Int) + (n : Int) + 2)^2 : Int) : Rat) * base) := by
    unfold dualTerm; dsimp only [base]
    have hc : 1 ≤ k ∧ k ≤ 2 * (n + 3) + 1 := by omega
    simp only [hc, and_self, ↓reduceIte]
    have ha : 2 * (n + 3) + 1 - k = 2 * n + 7 - k := by omega
    rw [ha]
    have hr : ((risingNat k (n + 3) * risingNat k (n + 3) : Nat) : Rat) =
        ((((k : Int) + (n : Int))^2 * ((k : Int) + (n : Int) + 1)^2 *
          ((k : Int) + (n : Int) + 2)^2 : Int) : Rat) *
        ((risingNat k n * risingNat k n : Nat) : Rat) := by
      simp only [risingNat]
      have h : (risingNat k n * (k + n) * (k + (n + 1)) * (k + (n + 2))) *
               (risingNat k n * (k + n) * (k + (n + 1)) * (k + (n + 2))) =
          ((k + n) * (k + n) * ((k + (n + 1)) * (k + (n + 1))) * ((k + (n + 2)) * (k + (n + 2)))) *
          (risingNat k n * risingNat k n) := by ac_rfl
      rw [h]; push_cast; grind
    rw [hr]; grind
  have hw0 : dualW n k =
      (((dualCertB (n : Int) (k : Int) * ((k : Int) - 1)^2 : Int) : Rat) * base) := by
    unfold dualW; dsimp only [base]
    have hc : 1 ≤ k ∧ k ≤ 2 * n + 7 := ⟨hk1, hk2⟩
    simp only [hc, and_self, ↓reduceIte]
    push_cast; grind
  have hw1 : dualW n (k + 1) =
      (-(((dualCertB (n : Int) ((k : Int) + 1) * ((k : Int) + (n : Int))^2 *
           (2 * (n : Int) + 7 - (k : Int)) : Int) : Rat) * base)) := by
    unfold dualW; dsimp only [base]
    by_cases hle : k + 1 ≤ 2 * n + 7
    · have hc : 1 ≤ k + 1 ∧ k + 1 ≤ 2 * n + 7 := ⟨by omega, hle⟩
      simp only [hc, and_self, ↓reduceIte]
      have hsub1 : k + 1 - 1 = k := by omega
      have hsign : altRat k = -altRat (k - 1) := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv => lhs; rw [hk_eq, altRat_succ]
      have hfac : 2 * n + 7 - k = (2 * n + 7 - (k + 1)) + 1 := by omega
      have hfk_eq : (fact (2 * n + 7 - k) : Rat) =
          (((2 * (n : Int) + 7 - (k : Int)) : Int) : Rat) * (fact (2 * n + 7 - (k + 1)) : Rat) := by
        have hf : fact (2 * n + 7 - k) = (2 * n + 7 - k) * fact (2 * n + 7 - (k + 1)) := by
          conv => lhs; rw [hfac]
          simp only [fact]; rw [← hfac]
        have hq : (fact (2 * n + 7 - k) : Rat) =
            ((2 * n + 7 - k : Nat) : Rat) * (fact (2 * n + 7 - (k + 1)) : Rat) := by exact_mod_cast hf
        have hcast : ((2 * n + 7 - k : Nat) : Int) = 2 * (n : Int) + 7 - (k : Int) := by omega
        rw [hq, ← intCast_natCast_q (2 * n + 7 - k), hcast]
      have hr : (k : Nat) * risingNat (k + 1) n = (k + n) * risingNat k n := risingNat_succ_k k n
      have hr2 : (k * k) * (risingNat (k + 1) n * risingNat (k + 1) n) =
          ((k + n) * (k + n)) * (risingNat k n * risingNat k n) := by
        calc (k * k) * (risingNat (k + 1) n * risingNat (k + 1) n)
            = (k * risingNat (k + 1) n) * (k * risingNat (k + 1) n) := by ac_rfl
          _ = ((k + n) * risingNat k n) * ((k + n) * risingNat k n) := by rw [hr]
          _ = ((k + n) * (k + n)) * (risingNat k n * risingNat k n) := by ac_rfl
      have hr2_q : ((k : Int) : Rat)^2 * ((risingNat (k + 1) n * risingNat (k + 1) n : Nat) : Rat) =
          (((k : Int) + (n : Int) : Int) : Rat)^2 * ((risingNat k n * risingNat k n : Nat) : Rat) := by
        have h : ((k * k : Nat) : Rat) * ((risingNat (k + 1) n * risingNat (k + 1) n : Nat) : Rat) =
            (((k + n) * (k + n) : Nat) : Rat) * ((risingNat k n * risingNat k n : Nat) : Rat) := by
          exact_mod_cast hr2
        push_cast at h ⊢; grind
      clear ht0 ht1 ht2 ht3 hw0
      have h26 : 2 * n + 7 - (k + 1) = 2 * n + 6 - k := by omega
      rw [h26] at hfk_eq
      have hf2' : (fact (2 * n + 6 - k) : Rat) ≠ 0 := fact_ne_zero_q (2 * n + 6 - k)
      have h27_ne : (2 * (n : Rat) + 7 - (k : Rat)) ≠ 0 := by
        have h : (2 * (n : Int) + 7 - (k : Int) : Int) ≠ 0 := by omega
        have h' : ((2 * (n : Int) + 7 - (k : Int) : Int) : Rat) ≠ 0 := by exact_mod_cast h
        push_cast at h'; exact h'
      have hprod_ne : (2 * (n : Rat) + 7 - (k : Rat)) * (fact (2 * n + 6 - k) : Rat) ≠ 0 := by grind
      have hk1_cast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      have hk_sub : ((k : Int) + 1) - 1 = (k : Int) := by omega
      rw [hsub1, hsign, hk1_cast, hk_sub, hfk_eq, h26]
      push_cast at hr2_q ⊢
      grind
    · have hc : ¬ (1 ≤ k + 1 ∧ k + 1 ≤ 2 * n + 7) := by omega
      simp only [hc, ↓reduceIte]
      have hk_eq : k = 2 * n + 7 := by omega
      have hz : 2 * (n : Int) + 7 - (k : Int) = 0 := by omega
      rw [hz]; grind
  have hcert := dual_certificate_poly_identity (n : Int) (k : Int)
  have hcert_q : ((dualCertB (n : Int) (k : Int) * ((k : Int) - 1)^2 +
      dualCertB (n : Int) ((k : Int) + 1) * ((k : Int) + (n : Int))^2 * (2 * (n : Int) + 7 - (k : Int)) : Int) : Rat) =
      (dualLPoly (n : Int) (k : Int) : Rat) := by exact_mod_cast hcert
  unfold dualLPoly at hcert_q
  rw [ht0, ht1, ht2, ht3, hw0, hw1]
  push_cast at hcert_q ⊢
  grind

private theorem dualTerm_zero_of_gt (n k : Nat) (h : 2 * n + 1 < k) : dualTerm n k = 0 := by
  unfold dualTerm
  have hc : ¬ (1 ≤ k ∧ k ≤ 2 * n + 1) := by omega
  simp [hc]

private theorem sumUpto_dualTerm_extend (n M : Nat) (hM : 2 * n ≤ M) (a : Nat → Rat) :
    sumUpto M (fun m => dualTerm n (m + 1) * a m) =
    sumUpto (2 * n) (fun m => dualTerm n (m + 1) * a m) := by
  induction M with
  | zero =>
    have hn : n = 0 := by omega
    rw [hn]
  | succ M' ih =>
    by_cases heq : M' + 1 = 2 * n
    · rw [heq]
    · simp only [sumUpto]
      rw [ih (by omega), dualTerm_zero_of_gt n (M' + 1 + 1) (by omega)]
      grind

private theorem dual_weighted_recurrence_eq (n : Nat) (a : Nat → Rat) :
    (dualP0 (n : Int) : Rat) * sumUpto (2 * n) (fun m => dualTerm n (m + 1) * a m) +
    (dualP1 (n : Int) : Rat) * sumUpto (2 * (n + 1)) (fun m => dualTerm (n + 1) (m + 1) * a m) +
    (dualP2 (n : Int) : Rat) * sumUpto (2 * (n + 2)) (fun m => dualTerm (n + 2) (m + 1) * a m) +
    (dualP3 (n : Int) : Rat) * sumUpto (2 * (n + 3)) (fun m => dualTerm (n + 3) (m + 1) * a m) =
    sumUpto (2 * n + 5) (fun m => dualW n (m + 2) * (a (m + 1) - a m)) := by
  have he0 := (sumUpto_dualTerm_extend n (2 * n + 6) (by omega) a).symm
  have he1 := (sumUpto_dualTerm_extend (n + 1) (2 * n + 6) (by omega) a).symm
  have he2 := (sumUpto_dualTerm_extend (n + 2) (2 * n + 6) (by omega) a).symm
  have he3 : sumUpto (2 * (n + 3)) (fun m => dualTerm (n + 3) (m + 1) * a m) =
      sumUpto (2 * n + 6) (fun m => dualTerm (n + 3) (m + 1) * a m) := by
    have : 2 * (n + 3) = 2 * n + 6 := by omega
    rw [this]
  rw [he0, he1, he2, he3, sumUpto_mul_left_q, sumUpto_mul_left_q, sumUpto_mul_left_q, sumUpto_mul_left_q,
      sumUpto_add_q, sumUpto_add_q, sumUpto_add_q]
  have htel : sumUpto (2 * n + 6) (fun m =>
        (dualP0 (n : Int) : Rat) * (dualTerm n (m + 1) * a m) +
        (dualP1 (n : Int) : Rat) * (dualTerm (n + 1) (m + 1) * a m) +
        (dualP2 (n : Int) : Rat) * (dualTerm (n + 2) (m + 1) * a m) +
        (dualP3 (n : Int) : Rat) * (dualTerm (n + 3) (m + 1) * a m)) =
      sumUpto (2 * n + 6) (fun m => (dualW n (m + 1) - dualW n (m + 2)) * a m) := by
    apply sumUpto_congr_q; intro m hm
    have hp := dual_pointwise_telescope n (m + 1) (by omega) (by omega)
    grind
  rw [htel]
  -- Summation by parts with `dualW n 1 = 0` and `dualW n (2n + 8) = 0`!
  have hw1 : dualW n 1 = 0 := by
    unfold dualW
    split
    · simp; grind
    · rfl
  have hw28 : dualW n (2 * n + 8) = 0 := by
    unfold dualW
    have hc : ¬ (1 ≤ 2 * n + 8 ∧ 2 * n + 8 ≤ 2 * n + 7) := by omega
    simp only [hc, ↓reduceIte]
  have hsbp : ∀ N : Nat,
      sumUpto (N + 1) (fun m => (dualW n (m + 1) - dualW n (m + 2)) * a m) =
      dualW n 1 * a 0 - dualW n (N + 3) * a (N + 1) +
      sumUpto N (fun m => dualW n (m + 2) * (a (m + 1) - a m)) := by
    intro N
    induction N with
    | zero => simp [sumUpto]; grind
    | succ k ih =>
      change sumUpto (k + 1) (fun m => (dualW n (m + 1) - dualW n (m + 2)) * a m) +
          (dualW n (k + 3) - dualW n (k + 4)) * a (k + 2) =
        dualW n 1 * a 0 - dualW n (k + 4) * a (k + 2) +
          (sumUpto k (fun m => dualW n (m + 2) * (a (m + 1) - a m)) +
            dualW n (k + 3) * (a (k + 2) - a (k + 1)))
      rw [ih]; grind
  have h25 := hsbp (2 * n + 5)
  have hidx1 : 2 * n + 5 + 1 = 2 * n + 6 := by omega
  have hidx2 : 2 * n + 5 + 3 = 2 * n + 8 := by omega
  rw [hidx1, hidx2, hw1, hw28] at h25
  rw [h25]; grind

/-- **Theorem 21.2b (Universal Order-3 Recurrence for `dualGamma`, `∀ n ∈ ℕ`)**! -/
theorem dual_order3_recurrence_gamma (n : Nat) :
    (dualP0 n : Rat) * dualGamma n +
    (dualP1 n : Rat) * dualGamma (n + 1) +
    (dualP2 n : Rat) * dualGamma (n + 2) +
    (dualP3 n : Rat) * dualGamma (n + 3) = 0 := by
  have h := dual_weighted_recurrence_eq n (fun _ => (1 : Rat))
  have hg : ∀ k, sumUpto (2 * k) (fun m => dualTerm k (m + 1) * (1 : Rat)) = dualGamma k := by
    intro k; unfold dualGamma; apply sumUpto_congr_q; intro m _; grind
  rw [hg n, hg (n + 1), hg (n + 2), hg (n + 3)] at h
  rw [h, sumUpto_congr_q (g := fun _ => (0 : Rat)) (fun m _ => by grind), sumUpto_zero_q]

private theorem hasDegLe_rising_local (n : Nat) :
    HasDegLe n (fun k : Nat => (risingNat (k + 1) n : Rat)) := by
  induction n with
  | zero => exact hasDegLe_const 1
  | succ m ih =>
    have hlin : HasDegLe 1 (fun k : Nat => (k : Rat) + ((m + 1 : Nat) : Rat)) := by
      have h := hasDegLe_linear 1 ((m + 1 : Nat) : Rat)
      have heq : (fun k : Nat => (k : Rat) + ((m + 1 : Nat) : Rat)) =
          (fun k : Nat => (1 : Rat) * (k : Rat) + ((m + 1 : Nat) : Rat)) := by funext k; grind
      rw [heq]; exact h
    have hprod := hasDegLe_mul m 1 _ _ ih hlin
    have heq : (fun k : Nat => (risingNat (k + 1) (m + 1) : Rat)) =
        (fun k : Nat => (risingNat (k + 1) m : Rat) * ((k : Rat) + ((m + 1 : Nat) : Rat))) := by
      funext k; simp only [risingNat]; push_cast; grind
    rw [heq]; exact hprod

private theorem hasDegLe_dualCertB_shift (n : Nat) :
    HasDegLe 3 (fun k : Nat => (dualCertB (n : Int) ((k + 1 : Nat) : Int) : Rat)) := by
  have hk1 : HasDegLe 1 (fun k : Nat => ((k + 1 : Nat) : Rat)) := by
    have h := hasDegLe_linear 1 1
    have heq : (fun k : Nat => ((k + 1 : Nat) : Rat)) = (fun k : Nat => (1 : Rat) * (k : Rat) + 1) := by
      funext k; push_cast; grind
    rw [heq]; exact h
  have hk2 : HasDegLe 2 (fun k : Nat => ((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)) :=
    hasDegLe_mul 1 1 _ _ hk1 hk1
  have hk3 : HasDegLe 3 (fun k : Nat => (((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)) * ((k + 1 : Nat) : Rat)) :=
    hasDegLe_mul 2 1 _ _ hk2 hk1
  have t0 := hasDegLe_of_le (show 0 ≤ 3 by omega) (hasDegLe_const (dualCertC0 (n : Int) : Rat))
  have t1 := hasDegLe_of_le (show 1 ≤ 3 by omega)
    (hasDegLe_mul 0 1 _ _ (hasDegLe_const (dualCertC1 (n : Int) : Rat)) hk1)
  have t2 := hasDegLe_of_le (show 2 ≤ 3 by omega)
    (hasDegLe_mul 0 2 _ _ (hasDegLe_const (dualCertC2 (n : Int) : Rat)) hk2)
  have t3 := hasDegLe_mul 0 3 _ _ (hasDegLe_const (dualCertC3 (n : Int) : Rat)) hk3
  have hsum := hasDegLe_add (hasDegLe_add (hasDegLe_add t0 t1) t2) t3
  have heq : (fun k : Nat => (dualCertB (n : Int) ((k + 1 : Nat) : Int) : Rat)) =
      (fun k : Nat =>
        ((dualCertC0 (n : Int) : Rat) +
          (dualCertC1 (n : Int) : Rat) * ((k + 1 : Nat) : Rat)) +
          (dualCertC2 (n : Int) : Rat) * (((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)) +
          (dualCertC3 (n : Int) : Rat) * ((((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)) * ((k + 1 : Nat) : Rat))) := by
    funext k; unfold dualCertB; push_cast; grind
  rw [heq]; exact hsum

/-- **Theorem 21.2c (Universal Order-3 Recurrence for `dualDeltaNeg`, `∀ n ∈ ℕ`)**! -/
theorem dual_order3_recurrence_deltaNeg (n : Nat) :
    (dualP0 n : Rat) * dualDeltaNeg n +
    (dualP1 n : Rat) * dualDeltaNeg (n + 1) +
    (dualP2 n : Rat) * dualDeltaNeg (n + 2) +
    (dualP3 n : Rat) * dualDeltaNeg (n + 3) = 0 := by
  have h := dual_weighted_recurrence_eq n ePartial
  unfold dualDeltaNeg; rw [h]
  let P : Nat → Rat := fun k =>
    (dualCertB (n : Int) ((k + 1 : Nat) : Int) : Rat) * ((k : Rat) * (k : Rat)) *
    ((risingNat (k + 1) n : Rat) * (risingNat (k + 1) n : Rat))
  have hdegP : HasDegLe (2 * n + 5) P := by
    have hb := hasDegLe_dualCertB_shift n
    have hk1 : HasDegLe 1 (fun k : Nat => (k : Rat)) := by
      have hl := hasDegLe_linear 1 0
      have heq : (fun k : Nat => (k : Rat)) = (fun k : Nat => (1 : Rat) * (k : Rat) + 0) := by funext k; grind
      rw [heq]; exact hl
    have hk2 : HasDegLe 2 (fun k : Nat => (k : Rat) * (k : Rat)) := hasDegLe_mul 1 1 _ _ hk1 hk1
    have hr := hasDegLe_rising_local n
    have hr2 := hasDegLe_mul n n _ _ hr hr
    have hprod := hasDegLe_mul (3 + 2) (n + n) _ _ (hasDegLe_mul 3 2 _ _ hb hk2) hr2
    have hdeq : 3 + 2 + (n + n) = 2 * n + 5 := by omega
    rw [hdeq] at hprod; exact hprod
  have hfd0 : finDiffAlt (2 * n + 6) P = 0 :=
    finDiffAlt_eq_zero_of_hasDegLe (2 * n + 5) (2 * n + 6) P (by omega) hdegP
  have hshift : finDiffAlt (2 * n + 6) P =
      altRat 0 * (choose (2 * n + 6) 0 : Rat) * P 0 +
      sumUpto (2 * n + 5) (fun m => altRat (m + 1) * (choose (2 * n + 6) (m + 1) : Rat) * P (m + 1)) := by
    unfold finDiffAlt
    exact sumUpto_shift_zero_q (2 * n + 5) (fun k => altRat k * (choose (2 * n + 6) k : Rat) * P k)
  have hP0 : P 0 = 0 := by simp [P]
  rw [hP0] at hshift
  have hsum_zero : sumUpto (2 * n + 5)
      (fun m => altRat (m + 1) * (choose (2 * n + 6) (m + 1) : Rat) * P (m + 1)) = 0 := by grind
  have hf26 : (fact (2 * n + 6) : Rat) ≠ 0 := fact_ne_zero_q (2 * n + 6)
  have hmul : (fact (2 * n + 6) : Rat) *
      sumUpto (2 * n + 5) (fun m => dualW n (m + 2) * (ePartial (m + 1) - ePartial m)) = 0 := by
    rw [sumUpto_mul_left_q]
    have hcongr : sumUpto (2 * n + 5) (fun m =>
          (fact (2 * n + 6) : Rat) * (dualW n (m + 2) * (ePartial (m + 1) - ePartial m))) =
        sumUpto (2 * n + 5) (fun m => altRat (m + 1) * (choose (2 * n + 6) (m + 1) : Rat) * P (m + 1)) := by
      apply sumUpto_congr_q; intro m hm
      have hdiff : ePartial (m + 1) - ePartial m = (1 : Rat) / (fact (m + 1) : Rat) := by
        simp [ePartial, sumUpto]; grind
      rw [hdiff]; unfold dualW
      have hc : 1 ≤ m + 2 ∧ m + 2 ≤ 2 * n + 7 := by omega
      simp only [hc, and_self, ↓reduceIte]
      have hch := choose_mul_fact (n := 2 * n + 6) (k := m + 1) (by omega)
      have hsub1 : 2 * n + 7 - (m + 2) = 2 * n + 6 - (m + 1) := by omega
      have hsub2 : m + 2 - 1 = m + 1 := by omega
      rw [hsub1, hsub2]
      have hch_q : (choose (2 * n + 6) (m + 1) : Rat) * (fact (m + 1) : Rat) *
          (fact (2 * n + 6 - (m + 1)) : Rat) = (fact (2 * n + 6) : Rat) := by exact_mod_cast hch
      have hf1 : (fact (m + 1) : Rat) ≠ 0 := fact_ne_zero_q (m + 1)
      have hf2 : (fact (2 * n + 6 - (m + 1)) : Rat) ≠ 0 := fact_ne_zero_q (2 * n + 6 - (m + 1))
      have hm1 : (((m + 2 : Nat) : Int) - 1 : Int) = ((m + 1 : Nat) : Int) := by omega
      have hPm1 : P (m + 1) = (dualCertB (n : Int) ((m + 2 : Nat) : Int) : Rat) *
          (((m + 1 : Nat) : Rat) * ((m + 1 : Nat) : Rat)) *
          ((risingNat (m + 2) n * risingNat (m + 2) n : Nat) : Rat) := by
        dsimp only [P]
        have heq : (m + 1) + 1 = m + 2 := by omega
        rw [heq]; push_cast; rfl
      rw [hm1, hPm1, intCast_natCast_q (m + 1)]; grind
    rw [hcongr, hsum_zero]
  grind

/-- **Theorem 21.2d (Universal Order-3 Recurrence for `dualConst`, `∀ n ∈ ℕ`)**! -/
theorem dual_order3_recurrence_const (n : Nat) :
    (dualP0 n : Rat) * dualConst n +
    (dualP1 n : Rat) * dualConst (n + 1) +
    (dualP2 n : Rat) * dualConst (n + 2) +
    (dualP3 n : Rat) * dualConst (n + 3) = 0 := by
  have h := dual_weighted_recurrence_eq n posEinTailSum
  unfold dualConst; rw [h]
  let Qp : Nat → Rat := fun k =>
    (dualCertB (n : Int) ((k + 1 : Nat) : Int) : Rat) * (k : Rat) *
    ((risingNat (k + 1) n : Rat) * (risingNat (k + 1) n : Rat))
  have hdegQ : HasDegLe (2 * n + 4) Qp := by
    have hb := hasDegLe_dualCertB_shift n
    have hk1 : HasDegLe 1 (fun k : Nat => (k : Rat)) := by
      have hl := hasDegLe_linear 1 0
      have heq : (fun k : Nat => (k : Rat)) = (fun k : Nat => (1 : Rat) * (k : Rat) + 0) := by funext k; grind
      rw [heq]; exact hl
    have hr := hasDegLe_rising_local n
    have hr2 := hasDegLe_mul n n _ _ hr hr
    have hprod := hasDegLe_mul (3 + 1) (n + n) _ _ (hasDegLe_mul 3 1 _ _ hb hk1) hr2
    have hdeq : 3 + 1 + (n + n) = 2 * n + 4 := by omega
    rw [hdeq] at hprod; exact hprod
  have hfd0 : finDiffAlt (2 * n + 6) Qp = 0 :=
    finDiffAlt_eq_zero_of_hasDegLe (2 * n + 4) (2 * n + 6) Qp (by omega) hdegQ
  have hshift : finDiffAlt (2 * n + 6) Qp =
      altRat 0 * (choose (2 * n + 6) 0 : Rat) * Qp 0 +
      sumUpto (2 * n + 5) (fun m => altRat (m + 1) * (choose (2 * n + 6) (m + 1) : Rat) * Qp (m + 1)) := by
    unfold finDiffAlt
    exact sumUpto_shift_zero_q (2 * n + 5) (fun k => altRat k * (choose (2 * n + 6) k : Rat) * Qp k)
  have hQ0 : Qp 0 = 0 := by simp [Qp]
  rw [hQ0] at hshift
  have hsum_zero : sumUpto (2 * n + 5)
      (fun m => altRat (m + 1) * (choose (2 * n + 6) (m + 1) : Rat) * Qp (m + 1)) = 0 := by grind
  have hf26 : (fact (2 * n + 6) : Rat) ≠ 0 := fact_ne_zero_q (2 * n + 6)
  have hmul : (fact (2 * n + 6) : Rat) *
      sumUpto (2 * n + 5) (fun m => dualW n (m + 2) * (posEinTailSum (m + 1) - posEinTailSum m)) = 0 := by
    rw [sumUpto_mul_left_q]
    have hcongr : sumUpto (2 * n + 5) (fun m =>
          (fact (2 * n + 6) : Rat) * (dualW n (m + 2) * (posEinTailSum (m + 1) - posEinTailSum m))) =
        sumUpto (2 * n + 5) (fun m => altRat (m + 1) * (choose (2 * n + 6) (m + 1) : Rat) * Qp (m + 1)) := by
      apply sumUpto_congr_q; intro m hm
      have hdiff : posEinTailSum (m + 1) - posEinTailSum m =
          (1 : Rat) / (((m + 1 : Nat) : Rat) * (fact (m + 1) : Rat)) := by
        simp [posEinTailSum]; grind
      rw [hdiff]; unfold dualW
      have hc : 1 ≤ m + 2 ∧ m + 2 ≤ 2 * n + 7 := by omega
      simp only [hc, and_self, ↓reduceIte]
      have hch := choose_mul_fact (n := 2 * n + 6) (k := m + 1) (by omega)
      have hsub1 : 2 * n + 7 - (m + 2) = 2 * n + 6 - (m + 1) := by omega
      have hsub2 : m + 2 - 1 = m + 1 := by omega
      rw [hsub1, hsub2]
      have hch_q : (choose (2 * n + 6) (m + 1) : Rat) * (fact (m + 1) : Rat) *
          (fact (2 * n + 6 - (m + 1)) : Rat) = (fact (2 * n + 6) : Rat) := by exact_mod_cast hch
      have hm_ne : ((m + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos m)
      have hf1 : (fact (m + 1) : Rat) ≠ 0 := fact_ne_zero_q (m + 1)
      have hf2 : (fact (2 * n + 6 - (m + 1)) : Rat) ≠ 0 := fact_ne_zero_q (2 * n + 6 - (m + 1))
      have hm1 : (((m + 2 : Nat) : Int) - 1 : Int) = ((m + 1 : Nat) : Int) := by omega
      have hQm1 : Qp (m + 1) = (dualCertB (n : Int) ((m + 2 : Nat) : Int) : Rat) *
          ((m + 1 : Nat) : Rat) *
          ((risingNat (m + 2) n * risingNat (m + 2) n : Nat) : Rat) := by
        dsimp only [Qp]
        have heq : (m + 1) + 1 = m + 2 := by omega
        rw [heq]; push_cast; rfl
      rw [hm1, hQm1, intCast_natCast_q (m + 1)]; grind
    rw [hcongr, hsum_zero]
  grind


/-! ### Section 3: Exact Closed-Form Positive `3 × 3` Casoratian Theorem (`∀ n ∈ ℕ`) -/

/-- Exact `3 × 3` Casoratian determinant `Δ⁻_n = det[(dualConst, dualGamma, dualDeltaNeg)_{n, n+1, n+2}]`. -/
def dualCasoratian (n : Nat) : Rat :=
  det3Rat
    (dualConst n) (dualGamma n) (dualDeltaNeg n)
    (dualConst (n + 1)) (dualGamma (n + 1)) (dualDeltaNeg (n + 1))
    (dualConst (n + 2)) (dualGamma (n + 2)) (dualDeltaNeg (n + 2))

private theorem dual_casoratian_step (n : Nat) :
    (dualP3 n : Rat) * dualCasoratian (n + 1) = -(dualP0 n : Rat) * dualCasoratian n := by
  have hc := dual_order3_recurrence_const n
  have hg := dual_order3_recurrence_gamma n
  have hd := dual_order3_recurrence_deltaNeg n
  unfold dualCasoratian det3Rat
  grind

private theorem dual_casoratian_zero :
    dualCasoratian 0 = (5099 : Rat) / 144 := by
  unfold dualCasoratian det3Rat dualConst dualGamma dualDeltaNeg dualTerm
  simp [sumUpto, risingNat, fact, ePartial, posEinTailSum, altRat]
  grind

private theorem dual_casoratian_alg_step (C q0 q1 f0 F0 a b d : Rat)
    (hq0 : q0 ≠ 0) (hF0 : F0 ≠ 0) (hd : d ≠ 0) (hb : b ≠ 0)
    (h : 4 * d ^ 2 * q0 * C = -(-a ^ 2 * q1) * ((q0 * f0 ^ 2 * (a * f0) ^ 2) / (4 * F0 ^ 2))) :
    C = (q1 * (a * f0) ^ 2 * (b * (a * f0)) ^ 2) / (4 * (d * (2 * b) * F0) ^ 2) := by
  have hF2 : 4 * F0 ^ 2 ≠ 0 := by grind
  have hD2 : 4 * (d * (2 * b) * F0) ^ 2 ≠ 0 := by
    have : d * (2 * b) * F0 ≠ 0 := by grind
    grind
  have hcoef : 4 * d ^ 2 * q0 ≠ 0 := by grind
  grind

/-- **Theorem 21.3a (Exact Closed-Form Positive `3 × 3` Casoratian Theorem, `∀ n ∈ ℕ`)**:
    For EVERY `n ∈ ℕ`:
    `Δ⁻_n = + Q⁻(n) * (n!)² * ((n + 1)!)² / (4 * ((2n + 3)!)²) > 0`! -/
theorem dual_casoratian_closed_form (n : Nat) :
    dualCasoratian n =
      ((dualQ (n : Int) : Rat) * ((fact n : Rat)^2) * ((fact (n + 1) : Rat)^2)) /
        (4 * ((fact (2 * n + 3) : Rat)^2)) := by
  induction n with
  | zero =>
    rw [dual_casoratian_zero]
    simp [dualQ, fact]
    grind
  | succ n ih =>
    have hstep := dual_casoratian_step n
    have hq_ne : (dualQ (n : Int) : Rat) ≠ 0 := by
      have hq := dualQ_pos n
      intro h0
      have hi : dualQ (n : Int) = 0 := by exact_mod_cast h0
      omega
    have hf1 : (fact (2 * n + 3) : Rat) ≠ 0 := fact_ne_zero_q (2 * n + 3)
    have hfn1 : (fact (n + 1) : Rat) = ((n + 1 : Nat) : Rat) * (fact n : Rat) := by
      have h : fact (n + 1) = (n + 1) * fact n := rfl; exact_mod_cast h
    have hfn2 : (fact (n + 2) : Rat) = ((n + 2 : Nat) : Rat) * (fact (n + 1) : Rat) := by
      have h : fact (n + 2) = (n + 2) * fact (n + 1) := rfl; exact_mod_cast h
    have hf2n5 : (fact (2 * (n + 1) + 3) : Rat) =
        ((2 * n + 5 : Nat) : Rat) * (2 * ((n + 2 : Nat) : Rat)) * (fact (2 * n + 3) : Rat) := by
      have h : fact (2 * (n + 1) + 3) = (2 * n + 5) * (2 * (n + 2)) * fact (2 * n + 3) := by
        have h4 : fact (2 * n + 5) = (2 * n + 5) * fact (2 * n + 4) := rfl
        have h3 : fact (2 * n + 4) = (2 * n + 4) * fact (2 * n + 3) := rfl
        rw [show 2 * (n + 1) + 3 = 2 * n + 5 by omega, h4, h3, show 2 * n + 4 = 2 * (n + 2) by omega]
        ac_rfl
      have hq : (fact (2 * (n + 1) + 3) : Rat) =
          ((2 * n + 5 : Nat) : Rat) * ((2 * (n + 2) : Nat) : Rat) * (fact (2 * n + 3) : Rat) := by
        exact_mod_cast h
      rw [hq]; push_cast; grind
    have hp3_eq : (dualP3 (n : Int) : Rat) = 4 * ((2 * n + 5 : Nat) : Rat)^2 * (dualQ (n : Int) : Rat) := by
      unfold dualP3; push_cast; grind
    have hp0_eq : (dualP0 (n : Int) : Rat) = -((n + 1 : Nat) : Rat)^2 * (dualQ ((n + 1 : Nat) : Int) : Rat) := by
      unfold dualP0; push_cast; grind
    have hd_ne : ((2 * n + 5 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hb_ne : ((n + 2 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    rw [ih, hp3_eq, hp0_eq, hfn1] at hstep
    have hres := dual_casoratian_alg_step
      (dualCasoratian (n + 1)) (dualQ (n : Int) : Rat) (dualQ ((n + 1 : Nat) : Int) : Rat)
      (fact n : Rat) (fact (2 * n + 3) : Rat) ((n + 1 : Nat) : Rat) ((n + 2 : Nat) : Rat)
      ((2 * n + 5 : Nat) : Rat) hq_ne hf1 hd_ne hb_ne hstep
    rw [hfn2, hfn1, hf2n5]
    exact hres

/-- **Theorem 21.3b (Nonvanishing of the Scaled Integer `3 × 3` Casoratian, `∀ n ∈ ℕ`)**! -/
theorem dual_int_casoratian_ne_zero (n : Nat) :
    det3Int
      (dualIntA n) (dualIntB n) (dualIntC n)
      (dualIntA (n + 1)) (dualIntB (n + 1)) (dualIntC (n + 1))
      (dualIntA (n + 2)) (dualIntB (n + 2)) (dualIntC (n + 2)) ≠ 0 := by
  intro h0
  have hq0 : (det3Int
      (dualIntA n) (dualIntB n) (dualIntC n)
      (dualIntA (n + 1)) (dualIntB (n + 1)) (dualIntC (n + 1))
      (dualIntA (n + 2)) (dualIntB (n + 2)) (dualIntC (n + 2)) : Rat) = 0 := by
    rw [h0]; rfl
  let s : Nat → Rat := fun k => (lcmUpTo (2 * k) : Rat) * (choose (2 * k) k : Rat)
  have hA : ∀ k, (dualIntA k : Rat) = s k * dualConst k := fun k => by
    dsimp only [s]; rw [← dualConst_eq_int k]; grind
  have hB : ∀ k, (dualIntB k : Rat) = s k * dualGamma k := fun k => by
    dsimp only [s]; unfold dualIntB; push_cast; rw [← dualGamma_eq_int k]; grind
  have hC : ∀ k, (dualIntC k : Rat) = s k * dualDeltaNeg k := fun k => by
    dsimp only [s]; unfold dualIntC; push_cast; rw [← dualDeltaNeg_eq_int k]; grind
  have hdet_scale : (det3Int
      (dualIntA n) (dualIntB n) (dualIntC n)
      (dualIntA (n + 1)) (dualIntB (n + 1)) (dualIntC (n + 1))
      (dualIntA (n + 2)) (dualIntB (n + 2)) (dualIntC (n + 2)) : Rat) =
      s n * s (n + 1) * s (n + 2) * dualCasoratian n := by
    unfold det3Int dualCasoratian det3Rat
    push_cast
    rw [hA n, hB n, hC n, hA (n + 1), hB (n + 1), hC (n + 1), hA (n + 2), hB (n + 2), hC (n + 2)]
    grind
  have hs_ne : ∀ k, s k ≠ 0 := fun k => by
    dsimp only [s]
    have h1 : (lcmUpTo (2 * k) : Rat) ≠ 0 := rat_natCast_ne_zero (lcmUpTo_pos (2 * k))
    have hch_pos : 0 < choose (2 * k) k := by
      have h := choose_mul_fact (n := 2 * k) (k := k) (by omega)
      have hf := fact_pos (2 * k)
      by_cases hc : choose (2 * k) k = 0
      · rw [hc, Nat.zero_mul, Nat.zero_mul] at h; omega
      · omega
    have h2 : (choose (2 * k) k : Rat) ≠ 0 := rat_natCast_ne_zero hch_pos
    grind
  have hcas_ne : dualCasoratian n ≠ 0 := by
    rw [dual_casoratian_closed_form n]
    have hq : (0 : Rat) < (dualQ (n : Int) : Rat) := by
      have := dualQ_pos n; exact_mod_cast this
    have hf0 : (0 : Rat) < (fact n : Rat) := rat_natCast_pos (fact_pos n)
    have hf1 : (0 : Rat) < (fact (n + 1) : Rat) := rat_natCast_pos (fact_pos (n + 1))
    have hf3 : (0 : Rat) < (fact (2 * n + 3) : Rat) := rat_natCast_pos (fact_pos (2 * n + 3))
    have hnum : (0 : Rat) < (dualQ (n : Int) : Rat) * ((fact n : Rat)^2) * ((fact (n + 1) : Rat)^2) := by
      have hs1 : (0 : Rat) < (fact n : Rat)^2 := by
        have : (fact n : Rat)^2 = (fact n : Rat) * (fact n : Rat) := by grind
        rw [this]; exact Rat.mul_pos hf0 hf0
      have hs2 : (0 : Rat) < (fact (n + 1) : Rat)^2 := by
        have : (fact (n + 1) : Rat)^2 = (fact (n + 1) : Rat) * (fact (n + 1) : Rat) := by grind
        rw [this]; exact Rat.mul_pos hf1 hf1
      exact Rat.mul_pos (Rat.mul_pos hq hs1) hs2
    have hden : (0 : Rat) < 4 * ((fact (2 * n + 3) : Rat)^2) := by
      have hs3 : (0 : Rat) < (fact (2 * n + 3) : Rat)^2 := by
        have : (fact (2 * n + 3) : Rat)^2 = (fact (2 * n + 3) : Rat) * (fact (2 * n + 3) : Rat) := by grind
        rw [this]; exact Rat.mul_pos hf3 hf3
      exact Rat.mul_pos (by decide) hs3
    have hpos : (0 : Rat) < ((dualQ (n : Int) : Rat) * ((fact n : Rat)^2) * ((fact (n + 1) : Rat)^2)) /
        (4 * ((fact (2 * n + 3) : Rat)^2)) := by
      rw [Rat.div_def]; exact Rat.mul_pos hnum (Rat.inv_pos.mpr hden)
    grind
  rw [hdet_scale] at hq0
  have := hs_ne n; have := hs_ne (n + 1); have := hs_ne (n + 2)
  grind

/-- Generalized `3 × 3` integer Casoratian nonvanishing for ANY `(q, p, r) ≠ (0, 0, 0)`. -/
theorem dual_exists_nonzero_linear_form_any (n : Nat) (q p r : Int)
    (hne : q ≠ 0 ∨ p ≠ 0 ∨ r ≠ 0) :
    (q * dualIntA n + p * dualIntB n + r * dualIntC n ≠ 0) ∨
    (q * dualIntA (n + 1) + p * dualIntB (n + 1) + r * dualIntC (n + 1) ≠ 0) ∨
    (q * dualIntA (n + 2) + p * dualIntB (n + 2) + r * dualIntC (n + 2) ≠ 0) := by
  by_cases h0 : q * dualIntA n + p * dualIntB n + r * dualIntC n ≠ 0
  · exact Or.inl h0
  · by_cases h1 : q * dualIntA (n + 1) + p * dualIntB (n + 1) + r * dualIntC (n + 1) ≠ 0
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : q * dualIntA (n + 2) + p * dualIntB (n + 2) + r * dualIntC (n + 2) ≠ 0
      · exact Or.inr (Or.inr h2)
      · exfalso
        have e0 : q * dualIntA n + p * dualIntB n + r * dualIntC n = 0 := by omega
        have e1 : q * dualIntA (n + 1) + p * dualIntB (n + 1) + r * dualIntC (n + 1) = 0 := by omega
        have e2 : q * dualIntA (n + 2) + p * dualIntB (n + 2) + r * dualIntC (n + 2) = 0 := by omega
        have hdet := dual_int_casoratian_ne_zero n
        let D := det3Int
          (dualIntA n) (dualIntB n) (dualIntC n)
          (dualIntA (n + 1)) (dualIntB (n + 1)) (dualIntC (n + 1))
          (dualIntA (n + 2)) (dualIntB (n + 2)) (dualIntC (n + 2))
        have hqD : q * D = 0 := by dsimp only [D]; unfold det3Int; grind
        have hpD : p * D = 0 := by dsimp only [D]; unfold det3Int; grind
        have hrD : r * D = 0 := by dsimp only [D]; unfold det3Int; grind
        have hD0 : D = 0 := by
          rcases hne with hq | hp | hr
          · rcases Int.mul_eq_zero.mp hqD with h | h; exact False.elim (hq h); exact h
          · rcases Int.mul_eq_zero.mp hpD with h | h; exact False.elim (hp h); exact h
          · rcases Int.mul_eq_zero.mp hrD with h | h; exact False.elim (hr h); exact h
        exact hdet hD0


/-! ### Section 4: Zero-Work Tail Transfer from Stage 11 (`dualInnerE = (-1)^r innerE`, `dualInnerF = (-1)^r innerF`) -/

private theorem choose_pos_of_le {n k : Nat} (h : k ≤ n) : 1 ≤ choose n k := by
  have h1 := choose_mul_fact h; have hfn := fact_pos n
  by_cases hc : choose n k = 0
  · rw [hc, Nat.zero_mul, Nat.zero_mul] at h1; omega
  · omega

private theorem fact_three_n_ge (n v : Nat) :
    fact (2 * n) * fact n * fact v ≤ fact (3 * n + 1 + v) := by
  have h1 : fact (2 * n) * fact n ≤ fact (3 * n) := by
    have hch := choose_mul_fact (n := 3 * n) (k := n) (by omega)
    have hsub : 3 * n - n = 2 * n := by omega
    rw [hsub] at hch
    have hle := Nat.mul_le_mul_right (fact (2 * n)) (Nat.mul_le_mul_right (fact n) (choose_pos_of_le (n := 3 * n) (k := n) (by omega)))
    rw [hch, Nat.one_mul] at hle; rw [Nat.mul_comm]; exact hle
  have h2 : fact (3 * n) * fact v ≤ fact (3 * n + v) := by
    have hch := choose_mul_fact (n := 3 * n + v) (k := v) (by omega)
    have hsub : 3 * n + v - v = 3 * n := by omega
    rw [hsub] at hch
    have hle := Nat.mul_le_mul_right (fact (3 * n)) (Nat.mul_le_mul_right (fact v) (choose_pos_of_le (n := 3 * n + v) (k := v) (by omega)))
    rw [hch, Nat.one_mul] at hle; rw [Nat.mul_comm]; exact hle
  have h3 : fact (3 * n + v) ≤ fact (3 * n + 1 + v) := by
    have : 3 * n + 1 + v = (3 * n + v) + 1 := by omega
    rw [this]; simp only [fact]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.le_trans h2 h3)

private theorem termS_le (n v : Nat) :
    (choose (2 * n) n : Rat) *
      (((risingNat (v + 1) n * risingNat (v + 1) n : Nat) : Rat) / (fact (3 * n + 1 + v) : Rat)) ≤
    ((4 ^ n : Nat) : Rat) / (fact n : Rat) * (((4 ^ v : Nat) : Rat) / (fact v : Rat)) := by
  have hris := risingNat_eq_fact_mul_choose (v + 1) n (by omega)
  have hsub : v + 1 + n - 1 = v + n := by omega
  rw [hsub] at hris
  have hch_le : choose (v + n) n ≤ 2 ^ (v + n) := choose_le_pow_two (v + n) n
  have hch_sq : choose (v + n) n * choose (v + n) n ≤ 4 ^ n * 4 ^ v := by
    have h1 := Nat.mul_le_mul hch_le hch_le
    have h2 : 2 ^ (v + n) * 2 ^ (v + n) = 4 ^ n * 4 ^ v := by
      rw [Nat.pow_add, show 4 ^ n = 2 ^ n * 2 ^ n by rw [← Nat.mul_pow],
          show 4 ^ v = 2 ^ v * 2 ^ v by rw [← Nat.mul_pow]]; ac_rfl
    omega
  have hch2n := choose_mul_fact (n := 2 * n) (k := n) (by omega)
  have hsub2 : 2 * n - n = n := by omega
  rw [hsub2] at hch2n
  have hnat : choose (2 * n) n * (risingNat (v + 1) n * risingNat (v + 1) n) * (fact n * fact v) ≤
      (4 ^ n * 4 ^ v) * fact (3 * n + 1 + v) := by
    rw [hris]
    have hrew : choose (2 * n) n * (fact n * choose (v + n) n * (fact n * choose (v + n) n)) * (fact n * fact v) =
        (choose (v + n) n * choose (v + n) n) * (fact (2 * n) * fact n * fact v) := by
      calc choose (2 * n) n * (fact n * choose (v + n) n * (fact n * choose (v + n) n)) * (fact n * fact v)
          = (choose (v + n) n * choose (v + n) n) * ((choose (2 * n) n * fact n * fact n) * fact n * fact v) := by ac_rfl
        _ = (choose (v + n) n * choose (v + n) n) * (fact (2 * n) * fact n * fact v) := by rw [hch2n]
    rw [hrew]
    exact Nat.mul_le_mul hch_sq (fact_three_n_ge n v)
  have hq : ((choose (2 * n) n * (risingNat (v + 1) n * risingNat (v + 1) n) * (fact n * fact v) : Nat) : Rat) ≤
      (((4 ^ n * 4 ^ v) * fact (3 * n + 1 + v) : Nat) : Rat) := (rat_natCast_le _ _).mpr hnat
  have hden_pos : (0 : Rat) < (fact (3 * n + 1 + v) : Rat) * ((fact n : Rat) * (fact v : Rat)) :=
    Rat.mul_pos (rat_natCast_pos (fact_pos _)) (Rat.mul_pos (rat_natCast_pos (fact_pos _)) (rat_natCast_pos (fact_pos _)))
  have hdiv := rat_div_le_div_of_pos_right hq hden_pos
  have hf1 : (fact (3 * n + 1 + v) : Rat) ≠ 0 := fact_ne_zero_q _
  have hf2 : (fact n : Rat) ≠ 0 := fact_ne_zero_q _
  have hf3 : (fact v : Rat) ≠ 0 := fact_ne_zero_q _
  push_cast at hdiv; grind

private theorem cauchy_prod_sumUpto_le (S : Nat) (a b : Nat → Rat)
    (ha : ∀ u, 0 ≤ a u) (hb : ∀ v, 0 ≤ b v) :
    sumUpto S (fun s => sumUpto s (fun u => a u * b (s - u))) ≤ sumUpto S a * sumUpto S b := by
  -- Clean double-sum proof: `∑_{u=0}^S ∑_{v=0}^{S-u} a u * b v ≤ ∑_{u=0}^S a u * (∑_{v=0}^S b v)`!
  have hrew : ∀ N : Nat,
      sumUpto N (fun s => sumUpto s (fun u => a u * b (s - u))) =
      sumUpto N (fun u => sumUpto (N - u) (fun v => a u * b v)) := by
    intro N
    induction N with
    | zero => simp [sumUpto]
    | succ N ih =>
      simp only [sumUpto] at ih ⊢
      rw [ih]
      have hsplit : sumUpto N (fun u => sumUpto (N + 1 - u) (fun v => a u * b v)) =
          sumUpto N (fun u => sumUpto (N - u) (fun v => a u * b v)) +
          sumUpto N (fun u => a u * b (N + 1 - u)) := by
        rw [sumUpto_add_q]
        apply sumUpto_congr_q; intro u hu
        have hidx : N + 1 - u = (N - u) + 1 := by omega
        rw [hidx]; simp only [sumUpto]
      have h0 : N + 1 - (N + 1) = 0 := by omega
      rw [hsplit, h0]; simp only [sumUpto]
      grind
  rw [hrew S]
  have hmono : ∀ u, u ≤ S → sumUpto (S - u) (fun v => a u * b v) ≤ sumUpto S (fun v => a u * b v) := by
    intro u hu
    have hgen : ∀ k1 k2 : Nat, k1 ≤ k2 →
        sumUpto k1 (fun v => a u * b v) ≤ sumUpto k2 (fun v => a u * b v) := by
      intro k1 k2 hle
      induction hle with
      | refl => exact Rat.le_refl
      | @step m _ ihm =>
        simp only [sumUpto]
        have hnn : 0 ≤ a u * b (m + 1) := Rat.mul_nonneg (ha u) (hb (m + 1))
        grind
    exact hgen (S - u) S (by omega)
  have h1 := sumUpto_le_q (N := S) (fun u hu => hmono u hu)
  have h2 : sumUpto S (fun u => sumUpto S (fun v => a u * b v)) = sumUpto S a * sumUpto S b := by
    have hcon : sumUpto S (fun u => sumUpto S (fun v => a u * b v)) =
        sumUpto S (fun u => a u * sumUpto S b) := by
      apply sumUpto_congr_q; intro u _; exact (sumUpto_mul_left_q S (a u) b).symm
    rw [hcon]
    have hrc : sumUpto S (fun u => a u * sumUpto S b) = sumUpto S b * sumUpto S a := by
      rw [sumUpto_mul_left_q]; apply sumUpto_congr_q; intro u _; grind
    rw [hrc]; grind
  rw [← h2]; exact h1

private theorem exp_partial_le_pow_three (c : Nat) : ∀ M : Nat,
    sumUpto M (fun m => ((c ^ m : Nat) : Rat) / (fact m : Rat)) ≤ ((3 ^ c : Nat) : Rat) := by
  induction c with
  | zero =>
    intro M
    induction M with
    | zero => simp [sumUpto, fact]; grind
    | succ M ih => simp only [sumUpto, Nat.zero_pow (Nat.succ_pos M)]; grind
  | succ c ih =>
    intro M
    have hbinom : ∀ m : Nat,
        (((c + 1) ^ m : Nat) : Rat) / (fact m : Rat) =
        sumUpto m (fun u => (((c ^ u : Nat) : Rat) / (fact u : Rat)) * ((1 : Rat) / (fact (m - u) : Rat))) := by
      intro m
      -- Direct binomial identity in `Rat`: `((c + 1)^m) / m! = ∑_{u=0}^m (c^u / u!) * (1 / (m - u)!)`!
      induction m with
      | zero => simp [sumUpto, fact]; grind
      | succ m ihm =>
        have hstep : (((c + 1) ^ (m + 1) : Nat) : Rat) / (fact (m + 1) : Rat) =
            ((c : Rat) + 1) / ((m + 1 : Nat) : Rat) * ((((c + 1) ^ m : Nat) : Rat) / (fact m : Rat)) := by
          have hp : (c + 1) ^ (m + 1) = (c + 1) ^ m * (c + 1) := Nat.pow_succ (c + 1) m
          have hf : fact (m + 1) = (m + 1) * fact m := rfl
          have hf_ne : (fact m : Rat) ≠ 0 := fact_ne_zero_q m
          have hm_ne : ((m + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos m)
          rw [hp, hf]; push_cast; grind
        rw [hstep, ihm]
        -- Multiply through by `m + 1` and verify `sumUpto (m+1) ...` via Pascal identity!
        have hm_ne : ((m + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos m)
        have hmul_eq : ((m + 1 : Nat) : Rat) *
            sumUpto (m + 1) (fun u => (((c ^ u : Nat) : Rat) / (fact u : Rat)) * ((1 : Rat) / (fact (m + 1 - u) : Rat))) =
            ((c : Rat) + 1) * sumUpto m (fun u => (((c ^ u : Nat) : Rat) / (fact u : Rat)) * ((1 : Rat) / (fact (m - u) : Rat))) := by
          rw [sumUpto_mul_left_q, Rat.add_mul, Rat.one_mul, sumUpto_mul_left_q]
          -- Split `m + 1 = u + (m + 1 - u)` inside LHS!
          have hsplit : sumUpto (m + 1) (fun u =>
                ((m + 1 : Nat) : Rat) * ((((c ^ u : Nat) : Rat) / (fact u : Rat)) * ((1 : Rat) / (fact (m + 1 - u) : Rat)))) =
              sumUpto (m + 1) (fun u =>
                ((u : Rat) * ((((c ^ u : Nat) : Rat) / (fact u : Rat)) * ((1 : Rat) / (fact (m + 1 - u) : Rat)))) +
                (((m + 1 - u : Nat) : Rat) * ((((c ^ u : Nat) : Rat) / (fact u : Rat)) * ((1 : Rat) / (fact (m + 1 - u) : Rat))))) := by
            apply sumUpto_congr_q; intro u hu
            have hu_sum : u + (m + 1 - u) = m + 1 := by omega
            have hu_q : (u : Rat) + ((m + 1 - u : Nat) : Rat) = ((m + 1 : Nat) : Rat) := by exact_mod_cast hu_sum
            grind
          rw [hsplit, ← sumUpto_add_q]
          have hA : sumUpto (m + 1) (fun u =>
                (u : Rat) * ((((c ^ u : Nat) : Rat) / (fact u : Rat)) * ((1 : Rat) / (fact (m + 1 - u) : Rat)))) =
              sumUpto m (fun u => (c : Rat) * ((((c ^ u : Nat) : Rat) / (fact u : Rat)) * ((1 : Rat) / (fact (m - u) : Rat)))) := by
            rw [sumUpto_shift_zero_q]
            have h0 : ((0 : Nat) : Rat) * ((((c ^ 0 : Nat) : Rat) / (fact 0 : Rat)) * ((1 : Rat) / (fact (m + 1 - 0) : Rat))) = 0 := by grind
            rw [h0, Rat.zero_add]
            apply sumUpto_congr_q; intro u hu
            have hp : c ^ (u + 1) = c ^ u * c := Nat.pow_succ c u
            have hf : fact (u + 1) = (u + 1) * fact u := rfl
            have hsub : m + 1 - (u + 1) = m - u := by omega
            have hu_ne : ((u + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos u)
            have hf1 : (fact u : Rat) ≠ 0 := fact_ne_zero_q u
            have hf2 : (fact (m - u) : Rat) ≠ 0 := fact_ne_zero_q (m - u)
            rw [hp, hf, hsub]; push_cast; grind
          have hB : sumUpto (m + 1) (fun u =>
                ((m + 1 - u : Nat) : Rat) * ((((c ^ u : Nat) : Rat) / (fact u : Rat)) * ((1 : Rat) / (fact (m + 1 - u) : Rat)))) =
              sumUpto m (fun u => (((c ^ u : Nat) : Rat) / (fact u : Rat)) * ((1 : Rat) / (fact (m - u) : Rat))) := by
            simp only [sumUpto]
            have hlast : ((m + 1 - (m + 1) : Nat) : Rat) = 0 := by
              have : m + 1 - (m + 1) = 0 := by omega
              rw [this]; rfl
            rw [hlast]
            have h0 : (0 : Rat) * ((((c ^ (m + 1) : Nat) : Rat) / (fact (m + 1) : Rat)) * ((1 : Rat) / (fact (m + 1 - (m + 1)) : Rat))) = 0 := by grind
            rw [h0, Rat.add_zero]
            apply sumUpto_congr_q; intro u hu
            have hsub : m + 1 - u = (m - u) + 1 := by omega
            have hf : fact (m + 1 - u) = (m + 1 - u) * fact (m - u) := by
              conv => lhs; rw [hsub]; simp only [fact]; rw [← hsub]
            have hne1 : ((m + 1 - u : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
            have hf1 : (fact u : Rat) ≠ 0 := fact_ne_zero_q u
            have hf2 : (fact (m - u) : Rat) ≠ 0 := fact_ne_zero_q (m - u)
            rw [hf]; push_cast; grind
          rw [hA, hB]
        grind
    have hcon : sumUpto M (fun m => (((c + 1) ^ m : Nat) : Rat) / (fact m : Rat)) =
        sumUpto M (fun m => sumUpto m (fun u =>
          (((c ^ u : Nat) : Rat) / (fact u : Rat)) * ((1 : Rat) / (fact (m - u) : Rat)))) :=
      sumUpto_congr_q (fun m _ => hbinom m)
    rw [hcon]
    let a : Nat → Rat := fun u => ((c ^ u : Nat) : Rat) / (fact u : Rat)
    let b : Nat → Rat := fun v => (1 : Rat) / (fact v : Rat)
    have ha : ∀ u, 0 ≤ a u := fun u => by
      dsimp only [a]; rw [Rat.div_def]; exact Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg u)
    have hb : ∀ v, 0 ≤ b v := fun v => by
      dsimp only [b]; rw [Rat.div_def, Rat.one_mul]; exact inv_fact_nonneg v
    have hcauchy := cauchy_prod_sumUpto_le M a b ha hb
    have hA : sumUpto M a ≤ ((3 ^ c : Nat) : Rat) := ih M
    -- Prove `sumUpto M b ≤ 3` by `1/k! ≤ 1/2^{k-1}` (`k ≥ 1`)!
    have hB : sumUpto M b ≤ (3 : Rat) := by
      have hinv2 : ∀ k : Nat, (2 ^ k : Nat) ≤ fact (k + 1) := by
        intro k
        induction k with
        | zero => decide
        | succ k ihk =>
          rw [Nat.pow_succ]; simp only [fact]
          calc 2 ^ k * 2 = 2 * 2 ^ k := by ac_rfl
            _ ≤ (k + 2) * fact (k + 1) := Nat.mul_le_mul (by omega) ihk
      have hgeom' : ∀ N : Nat, 1 ≤ N → sumUpto N b ≤ 3 - (1 : Rat) / ((2 ^ (N - 1) : Nat) : Rat) := by
        intro N hN
        induction N with
        | zero => omega
        | succ k ihk =>
          cases k with
          | zero => simp [b, sumUpto, fact]; grind
          | succ k' =>
            change sumUpto (k' + 1) b + b (k' + 2) ≤ 3 - (1 : Rat) / ((2 ^ (k' + 1 + 1 - 1) : Nat) : Rat)
            have ih1 := ihk (by omega)
            have hsub1 : k' + 1 - 1 = k' := by omega
            have hsub2 : k' + 1 + 1 - 1 = k' + 1 := by omega
            rw [hsub1] at ih1; rw [hsub2]
            have hstep : b (k' + 2) ≤ (1 : Rat) / ((2 ^ k' : Nat) : Rat) - (1 : Rat) / ((2 ^ (k' + 1) : Nat) : Rat) := by
              dsimp only [b]
              have hpow : (2 ^ (k' + 1) : Nat) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
              have hp_pos : (0 : Rat) < ((2 ^ k' : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by omega))
              have hdiff : (1 : Rat) / ((2 ^ k' : Nat) : Rat) - (1 : Rat) / ((2 ^ (k' + 1) : Nat) : Rat) =
                  (1 : Rat) / ((2 ^ (k' + 1) : Nat) : Rat) := by rw [hpow]; push_cast; grind
              rw [hdiff]
              exact rat_div_le_div_of_nonneg_left (by decide)
                (rat_natCast_pos (Nat.pow_pos (by omega))) ((rat_natCast_le _ _).mpr (hinv2 (k' + 1)))
            grind
      cases M with
      | zero => simp [b, sumUpto, fact]; grind
      | succ M' =>
        have h1 := hgeom' (M' + 1) (by omega)
        have hp : (0 : Rat) < (1 : Rat) / ((2 ^ M' : Nat) : Rat) := by
          rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (rat_natCast_pos (Nat.pow_pos (by omega)))
        grind
    have hB_nn : 0 ≤ sumUpto M b := by
      have := sumUpto_le_q (N := M) (f := fun _ => (0 : Rat)) (g := b) (fun v _ => hb v)
      rw [sumUpto_zero_q] at this; exact this
    have hprod := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hA hB_nn)
      (Rat.mul_le_mul_of_nonneg_left hB (rat_natCast_nonneg (3 ^ c)))
    have h3 : ((3 ^ c : Nat) : Rat) * (3 : Rat) = ((3 ^ (c + 1) : Nat) : Rat) := by
      rw [Nat.pow_succ]; push_cast; rfl
    rw [h3] at hprod
    exact Rat.le_trans hcauchy hprod

private theorem nat_le_pow_two (k : Nat) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Tail sum bound for `∑_{r=1}^{R+1} (-1)^r innerE n r` (IDENTICAL to Stage 11's `243 * 4^n / n!`). -/
private theorem ratAbs_dualInnerE_sum_le (n R : Nat) :
    (choose (2 * n) n : Rat) * ratAbs (sumUpto R (fun r => altRat (r + 1) * innerE n (r + 1))) ≤
      ((243 * 4 ^ n : Nat) : Rat) / (fact n : Rat) := by
  by_cases hRn : R < n
  · have hz : sumUpto R (fun r => altRat (r + 1) * innerE n (r + 1)) = 0 := by
      rw [sumUpto_congr_q (g := fun _ => 0) (fun r hr => by
        rw [innerE_eq_zero_of_le n (r + 1) (by omega) (by omega)]; grind)]
      exact sumUpto_zero_q R
    rw [hz, show ratAbs 0 = 0 by unfold ratAbs; grind, Rat.mul_zero, Rat.div_def]
    exact Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg n)
  · let S := R - n
    have hsum_eq : sumUpto R (fun r => altRat (r + 1) * innerE n (r + 1)) =
        sumUpto S (fun s => altRat (n + 1 + s) * innerE n (n + 1 + s)) := by
      cases n with
      | zero =>
        have hS : S = R := by dsimp only [S]; omega
        rw [hS]; apply sumUpto_congr_q; intro r _
        have : 0 + 1 + r = r + 1 := by omega
        rw [this]
      | succ n' =>
        have hidx : R = n' + 1 + S := by dsimp only [S]; omega
        conv => lhs; rw [hidx]
        rw [sumUpto_split_add_q n' S (fun r => altRat (r + 1) * innerE (n' + 1) (r + 1))]
        have hz : sumUpto n' (fun r => altRat (r + 1) * innerE (n' + 1) (r + 1)) = 0 := by
          rw [sumUpto_congr_q (g := fun _ => 0) (fun r hr => by
            rw [innerE_eq_zero_of_le (n' + 1) (r + 1) (by omega) (by omega)]; grind)]
          exact sumUpto_zero_q n'
        rw [hz, Rat.zero_add]
        apply sumUpto_congr_q; intro s _
        have : n' + 1 + s + 1 = n' + 1 + 1 + s := by omega
        rw [this]
    rw [hsum_eq]
    let a : Nat → Rat := fun u => (1 : Rat) / (fact u : Rat)
    let b : Nat → Rat := fun v =>
      (choose (2 * n) n : Rat) *
        (((risingNat (v + 1) n * risingNat (v + 1) n : Nat) : Rat) / (fact (3 * n + 1 + v) : Rat))
    have ha_nn : ∀ u, 0 ≤ a u := fun u => by
      dsimp only [a]; rw [Rat.div_def, Rat.one_mul]; exact inv_fact_nonneg u
    have hb_nn : ∀ v, 0 ≤ b v := fun v => by
      dsimp only [b]; rw [Rat.div_def]
      exact Rat.mul_nonneg (rat_natCast_nonneg _) (Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg _))
    have htri : (choose (2 * n) n : Rat) * ratAbs (sumUpto S (fun s => altRat (n + 1 + s) * innerE n (n + 1 + s))) ≤
        sumUpto S (fun s => sumUpto s (fun u => a u * b (s - u))) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left
        (ratAbs_sumUpto_le_q S (fun s => altRat (n + 1 + s) * innerE n (n + 1 + s)))
        (rat_natCast_nonneg (choose (2 * n) n))
      rw [sumUpto_mul_left_q] at h1
      refine Rat.le_trans h1 (sumUpto_le_q fun s _ => ?_)
      rw [ratAbs_mul, ratAbs_altRat, Rat.one_mul, innerE_eq_sum_of_gt n s, ratAbs_neg]
      have h2 := Rat.mul_le_mul_of_nonneg_left
        (ratAbs_sumUpto_le_q s (fun u =>
          (altRat u / (fact u : Rat)) *
          (((risingNat (s + 1 - u) n * risingNat (s + 1 - u) n : Nat) : Rat) /
            (fact (3 * n + 1 + s - u) : Rat))))
        (rat_natCast_nonneg (choose (2 * n) n))
      rw [sumUpto_mul_left_q] at h2
      refine Rat.le_trans h2 (sumUpto_le_q fun u hu => ?_)
      dsimp only [a, b]
      rw [ratAbs_mul, ratAbs_div (rat_natCast_pos (fact_pos u)),
          ratAbs_div (rat_natCast_pos (fact_pos (3 * n + 1 + s - u))), ratAbs_altRat,
          ratAbs_of_nonneg (rat_natCast_nonneg _)]
      have hsub1 : s + 1 - u = (s - u) + 1 := by omega
      have hsub2 : 3 * n + 1 + s - u = 3 * n + 1 + (s - u) := by omega
      rw [hsub1, hsub2]; grind
    have hcauchy := cauchy_prod_sumUpto_le S a b ha_nn hb_nn
    have hA_le : sumUpto S a ≤ (3 : Rat) := by
      have h := exp_partial_le_pow_three 1 S
      have hcon : sumUpto S a = sumUpto S (fun m => ((1 ^ m : Nat) : Rat) / (fact m : Rat)) := by
        apply sumUpto_congr_q; intro m _; simp [a]
      rw [hcon]; simpa using h
    have hB_le : sumUpto S b ≤ ((4 ^ n : Nat) : Rat) / (fact n : Rat) * (81 : Rat) := by
      have h1 : sumUpto S b ≤ sumUpto S (fun v => ((4 ^ n : Nat) : Rat) / (fact n : Rat) * (((4 ^ v : Nat) : Rat) / (fact v : Rat))) :=
        sumUpto_le_q (fun v _ => termS_le n v)
      conv at h1 => rhs; rw [← sumUpto_mul_left_q]
      have h2 := exp_partial_le_pow_three 4 S
      have h34 : ((3 ^ 4 : Nat) : Rat) = (81 : Rat) := by decide
      rw [h34] at h2
      have hnn : (0 : Rat) ≤ ((4 ^ n : Nat) : Rat) / (fact n : Rat) := by
        rw [Rat.div_def]; exact Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg n)
      exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left h2 hnn)
    have hB_nn : 0 ≤ sumUpto S b := by
      have := sumUpto_le_q (N := S) (f := fun _ => (0 : Rat)) (g := b) (fun v _ => hb_nn v)
      rw [sumUpto_zero_q] at this; exact this
    have hprod := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hA_le hB_nn)
      (Rat.mul_le_mul_of_nonneg_left hB_le (by decide : (0 : Rat) ≤ 3))
    have h243 : (3 : Rat) * (((4 ^ n : Nat) : Rat) / (fact n : Rat) * (81 : Rat)) =
        ((243 * 4 ^ n : Nat) : Rat) / (fact n : Rat) := by rw [Rat.natCast_mul]; grind
    rw [h243] at hprod
    exact Rat.le_trans htri (Rat.le_trans hcauchy hprod)

private theorem harmonicRat_le_nat (m : Nat) : harmonicRat m ≤ (m : Rat) := by
  induction m with
  | zero => simp [harmonicRat]
  | succ k ih =>
    simp only [harmonicRat]
    have h1 : (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ (1 : Rat) := by
      have hk : (1 : Rat) ≤ ((k + 1 : Nat) : Rat) := (rat_natCast_le 1 (k + 1)).mpr (by omega)
      have := rat_div_le_div_of_nonneg_left (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 1) hk
      grind
    push_cast; grind

private theorem harmonicRat_nonneg (m : Nat) : (0 : Rat) ≤ harmonicRat m := by
  induction m with
  | zero => simp [harmonicRat]
  | succ k ih =>
    simp only [harmonicRat]
    have hp : (0 : Rat) < (1 : Rat) / ((k + 1 : Nat) : Rat) := by
      rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (rat_natCast_pos (Nat.succ_pos k))
    grind

/-- Tail sum bound for `∑_{r=1}^{R+1} (-1)^r innerF n r` (IDENTICAL to Stage 11's `33048 * 8^n / n!`). -/
private theorem ratAbs_dualInnerF_sum_le (n R : Nat) :
    (choose (2 * n) n : Rat) * ratAbs (sumUpto R (fun r => altRat (r + 1) * innerF n (r + 1))) ≤
      ((33048 * 8 ^ n : Nat) : Rat) / (fact n : Rat) := by
  by_cases hRn : R < n
  · have hz : sumUpto R (fun r => altRat (r + 1) * innerF n (r + 1)) = 0 := by
      rw [sumUpto_congr_q (g := fun _ => 0) (fun r hr => by
        rw [innerF_eq_zero_of_le n (r + 1) (by omega) (by omega)]; grind)]
      exact sumUpto_zero_q R
    rw [hz, show ratAbs 0 = 0 by unfold ratAbs; grind, Rat.mul_zero, Rat.div_def]
    exact Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg n)
  · let S := R - n
    have hsum_eq : sumUpto R (fun r => altRat (r + 1) * innerF n (r + 1)) =
        sumUpto S (fun s => altRat (n + 1 + s) * innerF n (n + 1 + s)) := by
      cases n with
      | zero =>
        have hS : S = R := by dsimp only [S]; omega
        rw [hS]; apply sumUpto_congr_q; intro r _
        have : 0 + 1 + r = r + 1 := by omega
        rw [this]
      | succ n' =>
        have hidx : R = n' + 1 + S := by dsimp only [S]; omega
        conv => lhs; rw [hidx]
        rw [sumUpto_split_add_q n' S (fun r => altRat (r + 1) * innerF (n' + 1) (r + 1))]
        have hz : sumUpto n' (fun r => altRat (r + 1) * innerF (n' + 1) (r + 1)) = 0 := by
          rw [sumUpto_congr_q (g := fun _ => 0) (fun r hr => by
            rw [innerF_eq_zero_of_le (n' + 1) (r + 1) (by omega) (by omega)]; grind)]
          exact sumUpto_zero_q n'
        rw [hz, Rat.zero_add]
        apply sumUpto_congr_q; intro s _
        have : n' + 1 + s + 1 = n' + 1 + 1 + s := by omega
        rw [this]
    rw [hsum_eq]
    let a : Nat → Rat := fun u => (1 : Rat) / (fact u : Rat)
    let b : Nat → Rat := fun v =>
      (choose (2 * n) n : Rat) *
        (((risingNat (v + 1) n * risingNat (v + 1) n : Nat) : Rat) / (fact (3 * n + 1 + v) : Rat))
    have ha_nn : ∀ u, 0 ≤ a u := fun u => by
      dsimp only [a]; rw [Rat.div_def, Rat.one_mul]; exact inv_fact_nonneg u
    have hb_nn : ∀ v, 0 ≤ b v := fun v => by
      dsimp only [b]; rw [Rat.div_def]
      exact Rat.mul_nonneg (rat_natCast_nonneg _) (Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg _))
    have htri : (choose (2 * n) n : Rat) * ratAbs (sumUpto S (fun s => altRat (n + 1 + s) * innerF n (n + 1 + s))) ≤
        sumUpto S (fun s => ((5 * 2 ^ (n + s) : Nat) : Rat) * b s) +
        sumUpto S (fun s => sumUpto s (fun u => a u * b (s - u))) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left
        (ratAbs_sumUpto_le_q S (fun s => altRat (n + 1 + s) * innerF n (n + 1 + s)))
        (rat_natCast_nonneg (choose (2 * n) n))
      rw [sumUpto_mul_left_q] at h1
      rw [sumUpto_add_q]
      refine Rat.le_trans h1 (sumUpto_le_q fun s _ => ?_)
      rw [ratAbs_mul, ratAbs_altRat, Rat.one_mul, innerF_eq_sum_of_gt n s]
      have hsplit := ratAbs_add_le
        ((((risingNat (s + 1) n * risingNat (s + 1) n : Nat) : Rat) / (fact (3 * n + 1 + s) : Rat)) *
          (2 * harmonicRat (n + s) - 2 * harmonicRat s - harmonicRat (3 * n + 1 + s)))
        (-(match s with
           | 0 => 0
           | s' + 1 =>
             sumUpto s' (fun u' =>
               (altRat (u' + 1) / (((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat))) *
               (((risingNat (s' - u' + 1) n * risingNat (s' - u' + 1) n : Nat) : Rat) /
                 (fact (3 * n + 1 + (s' - u')) : Rat)))))
      have hsub_eq : ∀ x y : Rat, x - y = x + -y := fun x y => by grind
      rw [hsub_eq]
      have hmul_sp := Rat.mul_le_mul_of_nonneg_left hsplit (rat_natCast_nonneg (choose (2 * n) n))
      -- Term 1: `|2 H_{n+s} - 2 H_s - H_{3n+1+s}| ≤ 5 * 2^(n+s)`
      have hH_le : ratAbs (2 * harmonicRat (n + s) - 2 * harmonicRat s - harmonicRat (3 * n + 1 + s)) ≤
          ((5 * 2 ^ (n + s) : Nat) : Rat) := by
        have h1' := harmonicRat_nonneg (n + s)
        have h2' := harmonicRat_nonneg s
        have h3' := harmonicRat_nonneg (3 * n + 1 + s)
        have u1 := harmonicRat_le_nat (n + s)
        have u2 := harmonicRat_le_nat s
        have u3 := harmonicRat_le_nat (3 * n + 1 + s)
        have hnat : 5 * (n + s + 1) ≤ 5 * 2 ^ (n + s) := Nat.mul_le_mul_left 5 (nat_le_pow_two (n + s))
        have hq : ((5 * (n + s + 1) : Nat) : Rat) ≤ ((5 * 2 ^ (n + s) : Nat) : Rat) := (rat_natCast_le _ _).mpr hnat
        unfold ratAbs; push_cast at hq u1 u2 u3 ⊢; grind
      have ht1 : (choose (2 * n) n : Rat) *
          ratAbs ((((risingNat (s + 1) n * risingNat (s + 1) n : Nat) : Rat) / (fact (3 * n + 1 + s) : Rat)) *
            (2 * harmonicRat (n + s) - 2 * harmonicRat s - harmonicRat (3 * n + 1 + s))) ≤
          ((5 * 2 ^ (n + s) : Nat) : Rat) * b s := by
        dsimp only [b]
        rw [ratAbs_mul, ratAbs_div (rat_natCast_pos (fact_pos _)), ratAbs_of_nonneg (rat_natCast_nonneg _)]
        have hnn : 0 ≤ (choose (2 * n) n : Rat) *
            (((risingNat (s + 1) n * risingNat (s + 1) n : Nat) : Rat) / (fact (3 * n + 1 + s) : Rat)) := hb_nn s
        have hm := Rat.mul_le_mul_of_nonneg_left hH_le hnn
        grind
      have ht2 : (choose (2 * n) n : Rat) *
          ratAbs (-(match s with
            | 0 => 0
            | s' + 1 =>
              sumUpto s' (fun u' =>
                (altRat (u' + 1) / (((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat))) *
                (((risingNat (s' - u' + 1) n * risingNat (s' - u' + 1) n : Nat) : Rat) /
                  (fact (3 * n + 1 + (s' - u')) : Rat))))) ≤
          sumUpto s (fun u => a u * b (s - u)) := by
        rw [ratAbs_neg]
        cases s with
        | zero =>
          simp only [show ratAbs 0 = 0 by unfold ratAbs; grind, Rat.mul_zero, sumUpto, Nat.sub_zero]
          exact Rat.mul_nonneg (ha_nn 0) (hb_nn 0)
        | succ s' =>
          have h2 := Rat.mul_le_mul_of_nonneg_left
            (ratAbs_sumUpto_le_q s' (fun u' =>
              (altRat (u' + 1) / (((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat))) *
              (((risingNat (s' - u' + 1) n * risingNat (s' - u' + 1) n : Nat) : Rat) /
                (fact (3 * n + 1 + (s' - u')) : Rat))))
            (rat_natCast_nonneg (choose (2 * n) n))
          rw [sumUpto_mul_left_q] at h2
          rw [sumUpto_shift_zero_q s' (fun u => a u * b (s' + 1 - u))]
          have h0_nn : 0 ≤ a 0 * b (s' + 1 - 0) := Rat.mul_nonneg (ha_nn 0) (hb_nn _)
          have hterm : sumUpto s' (fun u' =>
                (choose (2 * n) n : Rat) * ratAbs
                  ((altRat (u' + 1) / (((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat))) *
                   (((risingNat (s' - u' + 1) n * risingNat (s' - u' + 1) n : Nat) : Rat) /
                     (fact (3 * n + 1 + (s' - u')) : Rat)))) ≤
              sumUpto s' (fun u' => a (u' + 1) * b (s' + 1 - (u' + 1))) := by
            apply sumUpto_le_q; intro u' hu'
            dsimp only [a, b]
            have hp1' : (0 : Rat) < ((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat) :=
              Rat.mul_pos (rat_natCast_pos (Nat.succ_pos u')) (rat_natCast_pos (fact_pos _))
            rw [ratAbs_mul, ratAbs_div hp1', ratAbs_div (rat_natCast_pos (fact_pos _)),
                ratAbs_altRat, ratAbs_of_nonneg (rat_natCast_nonneg _)]
            have hsub : s' + 1 - (u' + 1) = s' - u' := by omega
            rw [hsub]
            have hge : (fact (u' + 1) : Rat) ≤ ((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat) := by
              have h1' : (1 : Rat) ≤ ((u' + 1 : Nat) : Rat) := (rat_natCast_le 1 (u' + 1)).mpr (by omega)
              have h2' := Rat.mul_le_mul_of_nonneg_right h1' (rat_natCast_nonneg (fact (u' + 1)))
              grind
            have hdiv_le := rat_div_le_div_of_nonneg_left (by decide : (0 : Rat) ≤ 1) (rat_natCast_pos (fact_pos _)) hge
            have hmul_le := Rat.mul_le_mul_of_nonneg_right hdiv_le (hb_nn (s' - u'))
            grind
          grind
      grind
    have hP1_le : sumUpto S (fun s => ((5 * 2 ^ (n + s) : Nat) : Rat) * b s) ≤
        ((32805 * 8 ^ n : Nat) : Rat) / (fact n : Rat) := by
      have h1 : sumUpto S (fun s => ((5 * 2 ^ (n + s) : Nat) : Rat) * b s) ≤
          sumUpto S (fun s => (((5 * 8 ^ n : Nat) : Rat) / (fact n : Rat)) * (((8 ^ s : Nat) : Rat) / (fact s : Rat))) := by
        apply sumUpto_le_q; intro s _
        have hmul := Rat.mul_le_mul_of_nonneg_left (termS_le n s) (rat_natCast_nonneg (5 * 2 ^ (n + s)))
        have hl : ((5 * 2 ^ (n + s) : Nat) : Rat) * (((4 ^ n : Nat) : Rat) / (fact n : Rat) * (((4 ^ s : Nat) : Rat) / (fact s : Rat))) =
            (((5 * 8 ^ n : Nat) : Rat) / (fact n : Rat)) * (((8 ^ s : Nat) : Rat) / (fact s : Rat)) := by
          have h8n : 2 ^ n * 4 ^ n = 8 ^ n := by rw [← Nat.mul_pow]
          have h8s : 2 ^ s * 4 ^ s = 8 ^ s := by rw [← Nat.mul_pow]
          have h2ns : 2 ^ (n + s) = 2 ^ n * 2 ^ s := Nat.pow_add 2 n s
          rw [h2ns]
          have hq8n : ((2 ^ n : Nat) : Rat) * ((4 ^ n : Nat) : Rat) = ((8 ^ n : Nat) : Rat) := by exact_mod_cast h8n
          have hq8s : ((2 ^ s : Nat) : Rat) * ((4 ^ s : Nat) : Rat) = ((8 ^ s : Nat) : Rat) := by exact_mod_cast h8s
          push_cast; grind
        rw [hl] at hmul; exact hmul
      rw [← sumUpto_mul_left_q] at h1
      have h2 := exp_partial_le_pow_three 8 S
      have h38 : ((3 ^ 8 : Nat) : Rat) = (6561 : Rat) := by decide
      rw [h38] at h2
      have hnn : (0 : Rat) ≤ ((5 * 8 ^ n : Nat) : Rat) / (fact n : Rat) := by
        rw [Rat.div_def]; exact Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg n)
      have h3 := Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left h2 hnn)
      have h32805 : ((5 * 8 ^ n : Nat) : Rat) / (fact n : Rat) * (6561 : Rat) =
          ((32805 * 8 ^ n : Nat) : Rat) / (fact n : Rat) := by push_cast; grind
      rw [h32805] at h3; exact h3
    have hP2_le : sumUpto S (fun s => sumUpto s (fun u => a u * b (s - u))) ≤
        ((243 * 8 ^ n : Nat) : Rat) / (fact n : Rat) := by
      have hcauchy := cauchy_prod_sumUpto_le S a b ha_nn hb_nn
      have hA_le : sumUpto S a ≤ (3 : Rat) := by
        have h := exp_partial_le_pow_three 1 S
        have hcon : sumUpto S a = sumUpto S (fun m => ((1 ^ m : Nat) : Rat) / (fact m : Rat)) := by
          apply sumUpto_congr_q; intro m _; simp [a]
        rw [hcon]; simpa using h
      have hB_le : sumUpto S b ≤ ((4 ^ n : Nat) : Rat) / (fact n : Rat) * (81 : Rat) := by
        have h1 : sumUpto S b ≤ sumUpto S (fun v => ((4 ^ n : Nat) : Rat) / (fact n : Rat) * (((4 ^ v : Nat) : Rat) / (fact v : Rat))) :=
          sumUpto_le_q (fun v _ => termS_le n v)
        conv at h1 => rhs; rw [← sumUpto_mul_left_q]
        have h2 := exp_partial_le_pow_three 4 S
        have h34 : ((3 ^ 4 : Nat) : Rat) = (81 : Rat) := by decide
        rw [h34] at h2
        have hnn : (0 : Rat) ≤ ((4 ^ n : Nat) : Rat) / (fact n : Rat) := by
          rw [Rat.div_def]; exact Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg n)
        exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left h2 hnn)
      have hB_nn : 0 ≤ sumUpto S b := by
        have := sumUpto_le_q (N := S) (f := fun _ => (0 : Rat)) (g := b) (fun v _ => hb_nn v)
        rw [sumUpto_zero_q] at this; exact this
      have hprod := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hA_le hB_nn)
        (Rat.mul_le_mul_of_nonneg_left hB_le (by decide : (0 : Rat) ≤ 3))
      have h48_q : ((4 ^ n : Nat) : Rat) ≤ ((8 ^ n : Nat) : Rat) :=
        (rat_natCast_le _ _).mpr (Nat.pow_le_pow_left (by omega) n)
      have hd := rat_div_le_div_of_pos_right h48_q (rat_natCast_pos (fact_pos n))
      have h243 : (3 : Rat) * (((4 ^ n : Nat) : Rat) / (fact n : Rat) * (81 : Rat)) ≤
          ((243 * 8 ^ n : Nat) : Rat) / (fact n : Rat) := by push_cast; grind
      exact Rat.le_trans hcauchy (Rat.le_trans hprod h243)
    have hsum_33048 : ((32805 * 8 ^ n : Nat) : Rat) / (fact n : Rat) +
        ((243 * 8 ^ n : Nat) : Rat) / (fact n : Rat) =
        ((33048 * 8 ^ n : Nat) : Rat) / (fact n : Rat) := by push_cast; grind
    grind

private theorem tail_e_diff (m M : Nat) (hm : m < M) :
    ePartial M - ePartial m =
      sumUpto (M - m - 1) (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat)) := by
  have hgen : ∀ k : Nat, ePartial (m + 1 + k) - ePartial m =
      sumUpto k (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat)) := by
    intro k
    induction k with
    | zero => simp [ePartial, sumUpto]; grind
    | succ k ih =>
      have h1 : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
      rw [h1]; simp only [ePartial, sumUpto] at ih ⊢
      have h2 : m + (k + 1 + 1) = m + 1 + k + 1 := by omega
      rw [h2]; grind
  have hM : M = m + 1 + (M - m - 1) := by omega
  conv => lhs; rw [hM]
  exact hgen (M - m - 1)

private theorem tail_einNeg_diff (m M : Nat) (hm : m ≤ M) :
    einNegPartial M - posEinTailSum m =
      sumUpto (M - m) (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) := by
  unfold einNegPartial
  have hgen : ∀ k : Nat, posEinTailSum (m + 1 + k) - posEinTailSum m =
      sumUpto k (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) := by
    intro k
    induction k with
    | zero => simp [posEinTailSum, sumUpto]; grind
    | succ k ih =>
      have h1 : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
      rw [h1]; simp only [posEinTailSum, sumUpto] at ih ⊢
      have h2 : m + (k + 1 + 1) = m + 1 + k + 1 := by omega
      rw [h2]; grind
  have hM : M + 1 = m + 1 + (M - m) := by omega
  rw [hM]; exact hgen (M - m)

private theorem ratAbs_partial_tail_e (m R M : Nat) (h1 : m + R + 1 ≤ M) :
    ratAbs (sumUpto (M - m - 1) (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat)) -
            sumUpto R (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat))) ≤
      ((M : Nat) : Rat) / (fact (R + 2) : Rat) := by
  by_cases heq : M - m - 1 = R
  · rw [heq, Rat.sub_self, show ratAbs 0 = 0 by unfold ratAbs; grind, Rat.div_def]
    exact Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg _)
  · let K := M - m - 1 - R - 1
    have hsp := sumUpto_split_add_q R K (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat))
    have hidx : R + 1 + K = M - m - 1 := by dsimp only [K]; omega
    rw [hidx] at hsp
    have hdiff : sumUpto (M - m - 1) (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat)) -
        sumUpto R (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat)) =
        sumUpto K (fun j => (1 : Rat) / (fact (m + (R + 1 + j + 1)) : Rat)) := by rw [hsp]; grind
    rw [hdiff]
    have htri := ratAbs_sumUpto_le_q K (fun j => (1 : Rat) / (fact (m + (R + 1 + j + 1)) : Rat))
    have hle : sumUpto K (fun j => ratAbs ((1 : Rat) / (fact (m + (R + 1 + j + 1)) : Rat))) ≤
        sumUpto K (fun _ => (1 : Rat) / (fact (R + 2) : Rat)) := by
      apply sumUpto_le_q; intro j _
      rw [ratAbs_div (rat_natCast_pos (fact_pos _)), show ratAbs 1 = 1 by unfold ratAbs; decide]
      have hfm : fact (R + 2) ≤ fact (m + (R + 1 + j + 1)) := by
        have hmono : ∀ {a b : Nat}, a ≤ b → fact a ≤ fact b := by
          intro a b hab; induction hab with
          | refl => exact Nat.le_refl _
          | @step b' _ ih => simp only [fact]; exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos b'))
        exact hmono (by omega)
      exact rat_div_le_div_of_nonneg_left (by decide) (rat_natCast_pos (fact_pos _)) ((rat_natCast_le _ _).mpr hfm)
    have hconst : ∀ (N : Nat) (c : Rat), sumUpto N (fun _ => c) = ((N + 1 : Nat) : Rat) * c := by
      intro N c; induction N with
      | zero => simp [sumUpto]
      | succ N ih => simp only [sumUpto]; rw [ih]; push_cast; grind
    rw [hconst K ((1 : Rat) / (fact (R + 2) : Rat))] at hle
    have hK_q : ((K + 1 : Nat) : Rat) ≤ (M : Rat) := (rat_natCast_le _ _).mpr (by dsimp only [K]; omega)
    have hpos : (0 : Rat) ≤ (1 : Rat) / (fact (R + 2) : Rat) := by
      rw [Rat.div_def, Rat.one_mul]; exact inv_fact_nonneg (R + 2)
    have hmul := Rat.mul_le_mul_of_nonneg_right hK_q hpos
    grind

private theorem ratAbs_partial_tail_einNeg (m R M : Nat) (h1 : m + R ≤ M) :
    ratAbs (sumUpto (M - m) (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
            sumUpto R (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat)))) ≤
      ((M + 1 : Nat) : Rat) / (fact (R + 2) : Rat) := by
  by_cases heq : M - m = R
  · rw [heq, Rat.sub_self, show ratAbs 0 = 0 by unfold ratAbs; grind, Rat.div_def]
    exact Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg _)
  · let K := M - m - R - 1
    have hsp := sumUpto_split_add_q R K (fun r =>
      (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat)))
    have hidx : R + 1 + K = M - m := by dsimp only [K]; omega
    rw [hidx] at hsp
    have hdiff : sumUpto (M - m) (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
        sumUpto R (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) =
        sumUpto K (fun j => (1 : Rat) / (((m + (R + 1 + j + 1) : Nat) : Rat) * (fact (m + (R + 1 + j + 1)) : Rat))) := by
      rw [hsp]; grind
    rw [hdiff]
    have htri := ratAbs_sumUpto_le_q K (fun j =>
      (1 : Rat) / (((m + (R + 1 + j + 1) : Nat) : Rat) * (fact (m + (R + 1 + j + 1)) : Rat)))
    have hle : sumUpto K (fun j => ratAbs ((1 : Rat) / (((m + (R + 1 + j + 1) : Nat) : Rat) * (fact (m + (R + 1 + j + 1)) : Rat)))) ≤
        sumUpto K (fun _ => (1 : Rat) / (fact (R + 2) : Rat)) := by
      apply sumUpto_le_q; intro j _
      have hdpos : (0 : Rat) < ((m + (R + 1 + j + 1) : Nat) : Rat) * (fact (m + (R + 1 + j + 1)) : Rat) :=
        Rat.mul_pos (rat_natCast_pos (by omega)) (rat_natCast_pos (fact_pos _))
      rw [ratAbs_div hdpos, show ratAbs 1 = 1 by unfold ratAbs; decide]
      have hfm : fact (R + 2) ≤ (m + (R + 1 + j + 1)) * fact (m + (R + 1 + j + 1)) := by
        have hmono : ∀ {a b : Nat}, a ≤ b → fact a ≤ fact b := by
          intro a b hab; induction hab with
          | refl => exact Nat.le_refl _
          | @step b' _ ih => simp only [fact]; exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos b'))
        exact Nat.le_trans (hmono (by omega)) (Nat.le_mul_of_pos_left _ (by omega))
      have hfm_q : (fact (R + 2) : Rat) ≤ ((m + (R + 1 + j + 1) : Nat) : Rat) * (fact (m + (R + 1 + j + 1)) : Rat) := by
        have := (rat_natCast_le _ _).mpr hfm; simpa only [Rat.natCast_mul] using this
      exact rat_div_le_div_of_nonneg_left (by decide) (rat_natCast_pos (fact_pos _)) hfm_q
    have hconst : ∀ (N : Nat) (c : Rat), sumUpto N (fun _ => c) = ((N + 1 : Nat) : Rat) * c := by
      intro N c; induction N with
      | zero => simp [sumUpto]
      | succ N ih => simp only [sumUpto]; rw [ih]; push_cast; grind
    rw [hconst K ((1 : Rat) / (fact (R + 2) : Rat))] at hle
    have hK_q : ((K + 1 : Nat) : Rat) ≤ ((M + 1 : Nat) : Rat) := (rat_natCast_le _ _).mpr (by dsimp only [K]; omega)
    have hpos : (0 : Rat) ≤ (1 : Rat) / (fact (R + 2) : Rat) := by
      rw [Rat.div_def, Rat.one_mul]; exact inv_fact_nonneg (R + 2)
    have hmul := Rat.mul_le_mul_of_nonneg_right hK_q hpos
    grind

private theorem ratAbs_dualTerm_eq_critTerm (n m : Nat) (hm : m ≤ 2 * n) :
    ratAbs (dualTerm n (m + 1)) = critTerm n (m + 1) := by
  unfold dualTerm critTerm
  have hc : 1 ≤ m + 1 ∧ m + 1 ≤ 2 * n + 1 := by omega
  simp only [hc, and_self, ↓reduceIte]
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub, ratAbs_div (rat_natCast_pos (fact_pos _)), ratAbs_mul, ratAbs_altRat,
      ratAbs_of_nonneg (rat_natCast_nonneg _), Rat.one_mul]

private theorem critTerm_nonneg_local (n k : Nat) : 0 ≤ critTerm n k := by
  unfold critTerm
  split
  · rw [Rat.div_def]; exact Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg _)
  · exact Rat.le_refl

/-- **Theorem 21.4a (Pure-`Rat` Asymptotic Bound for `B⁻_n * ePartial M - C⁻_n`)**:
    For every `n ∈ ℕ`, eventually `|B⁻_n ePartial M - C⁻_n| ≤ (243 · 60^n + 1/2) / n!`! -/
theorem dual_e_partial_bound (n : Nat) :
    ∃ M0 : Nat, ∀ M, M0 ≤ M →
      ratAbs ((dualIntB n : Rat) * ePartial M - (dualIntC n : Rat)) ≤
        (((243 * 60 ^ n : Nat) : Rat) + (1 : Rat) / 2) / (fact n : Rat) := by
  have hB_eq : (dualIntB n : Rat) = (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * dualGamma n) := by
    unfold dualIntB; rw [dualGamma_eq_int n]; push_cast; grind
  have hC_eq : (dualIntC n : Rat) = (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * dualDeltaNeg n) := by
    unfold dualIntC; rw [dualDeltaNeg_eq_int n]; push_cast; grind
  let K_scale : Rat := (lcmUpTo (2 * n) : Rat) * (choose (2 * n) n : Rat) * critGamma n
  have hK_nn : 0 ≤ K_scale := by
    dsimp only [K_scale]
    have hg_nn : 0 ≤ critGamma n := by
      unfold critGamma
      have := sumUpto_le_q (N := 2 * n) (f := fun _ => (0 : Rat)) (g := fun m => critTerm n (m + 1))
        (fun m _ => critTerm_nonneg_local n (m + 1))
      rw [sumUpto_zero_q] at this; exact this
    exact Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)) hg_nn
  have htz : RatTendstoZero (fun k => K_scale * (((2 * n + 2 : Nat) : Rat) * ((1 : Rat) / (fact k : Rat)))) :=
    ((RatTendstoZero.inv_fact.mul_left ((2 * n + 2 : Nat) : Rat)).mul_left K_scale)
  have hε_pos : (0 : Rat) < (1 : Rat) / (2 * (fact n : Rat)) := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (Rat.mul_pos (by decide) (rat_natCast_pos (fact_pos n)))
  obtain ⟨K0, hK0⟩ := htz ((1 : Rat) / (2 * (fact n : Rat))) hε_pos
  refine ⟨max (2 * n + 3) (K0 + 2 * n + 2), fun M hM => ?_⟩
  let R := M - 2 * n - 1
  have hraw : dualGamma n * ePartial M - dualDeltaNeg n =
      sumUpto R (fun r => altRat (r + 1) * innerE n (r + 1)) +
      sumUpto (2 * n) (fun m => dualTerm n (m + 1) *
        (sumUpto (M - m - 1) (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat)) -
         sumUpto R (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat)))) := by
    have hrect : sumUpto R (fun r => altRat (r + 1) * innerE n (r + 1)) =
        sumUpto (2 * n) (fun m => dualTerm n (m + 1) *
          sumUpto R (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat))) := by
      have h1 : sumUpto R (fun r => altRat (r + 1) * innerE n (r + 1)) =
          sumUpto R (fun r => sumUpto (2 * n) (fun m =>
            dualTerm n (m + 1) * ((1 : Rat) / (fact (m + (r + 1)) : Rat)))) := by
        apply sumUpto_congr_q; intro r _
        unfold innerE
        rw [← Rat.mul_assoc, altRat_mul_self (r + 1), Rat.one_mul]
        apply sumUpto_congr_q; intro m hm
        unfold dualTerm
        have hc : 1 ≤ m + 1 ∧ m + 1 ≤ 2 * n + 1 := by omega
        simp only [hc, and_self, ↓reduceIte]
        have hsub1 : m + 1 - 1 = m := by omega
        have hsub2 : 2 * n + 1 - (m + 1) = 2 * n - m := by omega
        rw [hsub1, hsub2]; grind
      rw [h1, sumUpto_swap_q]
      apply sumUpto_congr_q; intro m _
      exact (sumUpto_mul_left_q R (dualTerm n (m + 1)) _).symm
    rw [hrect, sumUpto_add_q]
    unfold dualGamma dualDeltaNeg
    rw [Rat.mul_comm _ (ePartial M), sumUpto_mul_left_q, sumUpto_sub_q]
    apply sumUpto_congr_q; intro m hm
    rw [← tail_e_diff m M (by omega)]; grind
  have hscaled : (dualIntB n : Rat) * ePartial M - (dualIntC n : Rat) =
      (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * (dualGamma n * ePartial M - dualDeltaNeg n)) := by
    rw [hB_eq, hC_eq]; grind
  rw [hscaled, hraw, Rat.mul_add, Rat.mul_add]
  have htri := ratAbs_add_le
    ((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * sumUpto R (fun r => altRat (r + 1) * innerE n (r + 1))))
    ((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * sumUpto (2 * n) (fun m => dualTerm n (m + 1) *
      (sumUpto (M - m - 1) (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat)) -
       sumUpto R (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat))))))
  have hp1 : ratAbs ((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) *
      sumUpto R (fun r => altRat (r + 1) * innerE n (r + 1)))) ≤ ((243 * 60 ^ n : Nat) : Rat) / (fact n : Rat) := by
    rw [ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg (rat_natCast_nonneg _), ratAbs_of_nonneg (rat_natCast_nonneg _)]
    have h1 := ratAbs_dualInnerE_sum_le n R
    have hlcm := (rat_natCast_le _ _).mpr (lcmUpTo_two_n_le n)
    have hnn1 : 0 ≤ (choose (2 * n) n : Rat) * ratAbs (sumUpto R (fun r => altRat (r + 1) * innerE n (r + 1))) :=
      Rat.mul_nonneg (rat_natCast_nonneg _) (ratAbs_nonneg _)
    have h2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hlcm hnn1)
      (Rat.mul_le_mul_of_nonneg_left h1 (rat_natCast_nonneg (15 ^ n)))
    have h60 : 15 ^ n * (243 * 4 ^ n) = 243 * 60 ^ n := by
      have : 15 ^ n * 4 ^ n = 60 ^ n := by rw [← Nat.mul_pow]
      calc 15 ^ n * (243 * 4 ^ n) = 243 * (15 ^ n * 4 ^ n) := by ac_rfl
        _ = 243 * 60 ^ n := by rw [this]
    have h60_q : ((15 ^ n : Nat) : Rat) * (((243 * 4 ^ n : Nat) : Rat) / (fact n : Rat)) =
        ((243 * 60 ^ n : Nat) : Rat) / (fact n : Rat) := by
      have h : ((15 ^ n : Nat) : Rat) * ((243 * 4 ^ n : Nat) : Rat) = ((243 * 60 ^ n : Nat) : Rat) := by exact_mod_cast h60
      grind
    rw [h60_q] at h2; exact h2
  have hp2 : ratAbs ((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) *
      sumUpto (2 * n) (fun m => dualTerm n (m + 1) *
        (sumUpto (M - m - 1) (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat)) -
         sumUpto R (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat)))))) ≤
      (1 : Rat) / (2 * (fact n : Rat)) := by
    rw [ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg (rat_natCast_nonneg _), ratAbs_of_nonneg (rat_natCast_nonneg _)]
    have hsum_le : ratAbs (sumUpto (2 * n) (fun m => dualTerm n (m + 1) *
        (sumUpto (M - m - 1) (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat)) -
         sumUpto R (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat))))) ≤
        critGamma n * ((M : Rat) / (fact (R + 2) : Rat)) := by
      refine Rat.le_trans (ratAbs_sumUpto_le_q (2 * n) _) ?_
      have h2 : sumUpto (2 * n) (fun m => ratAbs (dualTerm n (m + 1) *
          (sumUpto (M - m - 1) (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat)) -
           sumUpto R (fun r => (1 : Rat) / (fact (m + (r + 1)) : Rat))))) ≤
          sumUpto (2 * n) (fun m => critTerm n (m + 1) * ((M : Rat) / (fact (R + 2) : Rat))) := by
        apply sumUpto_le_q; intro m hm
        rw [ratAbs_mul, ratAbs_dualTerm_eq_critTerm n m hm]
        exact Rat.mul_le_mul_of_nonneg_left (ratAbs_partial_tail_e m R M (by dsimp only [R]; omega))
          (critTerm_nonneg_local n (m + 1))
      have hcomm : sumUpto (2 * n) (fun m => critTerm n (m + 1) * ((M : Rat) / (fact (R + 2) : Rat))) =
          ((M : Rat) / (fact (R + 2) : Rat)) * critGamma n := by
        unfold critGamma; rw [sumUpto_mul_left_q]; apply sumUpto_congr_q; intro m _; grind
      rw [hcomm] at h2; grind
    have hmul := Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left hsum_le (rat_natCast_nonneg (choose (2 * n) n)))
      (rat_natCast_nonneg (lcmUpTo (2 * n)))
    have hMR : (M : Rat) / (fact (R + 2) : Rat) ≤ ((2 * n + 2 : Nat) : Rat) * ((1 : Rat) / (fact (R + 1) : Rat)) := by
      have hfac : fact (R + 2) = (R + 2) * fact (R + 1) := rfl
      have hM_le : M ≤ (2 * n + 2) * (R + 2) := by
        have h1 : 1 ≤ R + 2 := by omega
        have h2 : M ≤ (R + 2) + 2 * n := by dsimp only [R]; omega
        have h3 : (2 * n + 2) * (R + 2) = (R + 2) + (2 * n + 1) * (R + 2) := by grind
        have h4 : 2 * n ≤ (2 * n + 1) * (R + 2) :=
          Nat.le_trans (by omega : 2 * n ≤ (2 * n + 1) * 1) (Nat.mul_le_mul_left _ h1)
        omega
      have hM_q : (M : Rat) ≤ ((2 * n + 2 : Nat) : Rat) * ((R + 2 : Nat) : Rat) := by
        have := (rat_natCast_le _ _).mpr hM_le; simpa only [Rat.natCast_mul] using this
      have hdiv := rat_div_le_div_of_pos_right hM_q (rat_natCast_pos (fact_pos (R + 2)))
      have hf_q : (fact (R + 2) : Rat) = ((R + 2 : Nat) : Rat) * (fact (R + 1) : Rat) := by exact_mod_cast hfac
      have hr2_ne : ((R + 2 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
      have hf1_ne : (fact (R + 1) : Rat) ≠ 0 := fact_ne_zero_q (R + 1)
      rw [hf_q] at hdiv; grind
    have hK_step := Rat.mul_le_mul_of_nonneg_left hMR hK_nn
    have hR1_ge : K0 ≤ R + 1 := by dsimp only [R]; omega
    have hK0_at := hK0 (R + 1) hR1_ge
    have hnn_term : 0 ≤ K_scale * (((2 * n + 2 : Nat) : Rat) * ((1 : Rat) / (fact (R + 1) : Rat))) :=
      Rat.mul_nonneg hK_nn (Rat.mul_nonneg (rat_natCast_nonneg _) (by rw [Rat.div_def, Rat.one_mul]; exact inv_fact_nonneg _))
    rw [ratAbs_of_nonneg hnn_term] at hK0_at
    have hrew : (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * (critGamma n * ((M : Rat) / (fact (R + 2) : Rat)))) =
        K_scale * ((M : Rat) / (fact (R + 2) : Rat)) := by dsimp only [K_scale]; grind
    rw [hrew] at hmul
    exact Rat.le_trans hmul (Rat.le_trans hK_step (by grind))
  have hfn_ne : (fact n : Rat) ≠ 0 := fact_ne_zero_q n
  have hsum : ((243 * 60 ^ n : Nat) : Rat) / (fact n : Rat) + (1 : Rat) / (2 * (fact n : Rat)) =
      (((243 * 60 ^ n : Nat) : Rat) + (1 : Rat) / 2) / (fact n : Rat) := by grind
  grind

/-- **Theorem 21.4b (Pure-`Rat` Asymptotic Bound for `B⁻_n * einNegPartial M - A⁻_n`)**:
    For every `n ∈ ℕ`, eventually `|B⁻_n einNegPartial M - A⁻_n| ≤ (33048 · 120^n + 1/2) / n!`! -/
theorem dual_einNeg_partial_bound (n : Nat) :
    ∃ M0 : Nat, ∀ M, M0 ≤ M →
      ratAbs ((dualIntB n : Rat) * einNegPartial M - (dualIntA n : Rat)) ≤
        (((33048 * 120 ^ n : Nat) : Rat) + (1 : Rat) / 2) / (fact n : Rat) := by
  have hB_eq : (dualIntB n : Rat) = (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * dualGamma n) := by
    unfold dualIntB; rw [dualGamma_eq_int n]; push_cast; grind
  have hA_eq : (dualIntA n : Rat) = (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * dualConst n) := by
    rw [dualConst_eq_int n]
  let K_scale : Rat := (lcmUpTo (2 * n) : Rat) * (choose (2 * n) n : Rat) * critGamma n
  have hK_nn : 0 ≤ K_scale := by
    dsimp only [K_scale]
    have hg_nn : 0 ≤ critGamma n := by
      unfold critGamma
      have := sumUpto_le_q (N := 2 * n) (f := fun _ => (0 : Rat)) (g := fun m => critTerm n (m + 1))
        (fun m _ => critTerm_nonneg_local n (m + 1))
      rw [sumUpto_zero_q] at this; exact this
    exact Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)) hg_nn
  have htz : RatTendstoZero (fun k => K_scale * (((2 * n + 3 : Nat) : Rat) * ((1 : Rat) / (fact k : Rat)))) :=
    ((RatTendstoZero.inv_fact.mul_left ((2 * n + 3 : Nat) : Rat)).mul_left K_scale)
  have hε_pos : (0 : Rat) < (1 : Rat) / (2 * (fact n : Rat)) := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (Rat.mul_pos (by decide) (rat_natCast_pos (fact_pos n)))
  obtain ⟨K0, hK0⟩ := htz ((1 : Rat) / (2 * (fact n : Rat))) hε_pos
  refine ⟨max (2 * n + 3) (K0 + 2 * n + 2), fun M hM => ?_⟩
  let R := M - 2 * n - 1
  have hraw : dualGamma n * einNegPartial M - dualConst n =
      sumUpto R (fun r => altRat (r + 1) * innerF n (r + 1)) +
      sumUpto (2 * n) (fun m => dualTerm n (m + 1) *
        (sumUpto (M - m) (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
         sumUpto R (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))))) := by
    have hrect : sumUpto R (fun r => altRat (r + 1) * innerF n (r + 1)) =
        sumUpto (2 * n) (fun m => dualTerm n (m + 1) *
          sumUpto R (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat)))) := by
      have h1 : sumUpto R (fun r => altRat (r + 1) * innerF n (r + 1)) =
          sumUpto R (fun r => sumUpto (2 * n) (fun m =>
            dualTerm n (m + 1) * ((1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))))) := by
        apply sumUpto_congr_q; intro r _
        unfold innerF
        rw [← Rat.mul_assoc, altRat_mul_self (r + 1), Rat.one_mul]
        apply sumUpto_congr_q; intro m hm
        unfold dualTerm
        have hc : 1 ≤ m + 1 ∧ m + 1 ≤ 2 * n + 1 := by omega
        simp only [hc, and_self, ↓reduceIte]
        have hsub1 : m + 1 - 1 = m := by omega
        have hsub2 : 2 * n + 1 - (m + 1) = 2 * n - m := by omega
        rw [hsub1, hsub2]; grind
      rw [h1, sumUpto_swap_q]
      apply sumUpto_congr_q; intro m _
      exact (sumUpto_mul_left_q R (dualTerm n (m + 1)) _).symm
    rw [hrect, sumUpto_add_q]
    unfold dualGamma dualConst
    rw [Rat.mul_comm _ (einNegPartial M), sumUpto_mul_left_q, sumUpto_sub_q]
    apply sumUpto_congr_q; intro m hm
    rw [← tail_einNeg_diff m M (by omega)]; grind
  have hscaled : (dualIntB n : Rat) * einNegPartial M - (dualIntA n : Rat) =
      (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * (dualGamma n * einNegPartial M - dualConst n)) := by
    rw [hB_eq, hA_eq]; grind
  rw [hscaled, hraw, Rat.mul_add, Rat.mul_add]
  have htri := ratAbs_add_le
    ((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * sumUpto R (fun r => altRat (r + 1) * innerF n (r + 1))))
    ((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * sumUpto (2 * n) (fun m => dualTerm n (m + 1) *
      (sumUpto (M - m) (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
       sumUpto R (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat)))))))
  have hp1 : ratAbs ((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) *
      sumUpto R (fun r => altRat (r + 1) * innerF n (r + 1)))) ≤ ((33048 * 120 ^ n : Nat) : Rat) / (fact n : Rat) := by
    rw [ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg (rat_natCast_nonneg _), ratAbs_of_nonneg (rat_natCast_nonneg _)]
    have h1 := ratAbs_dualInnerF_sum_le n R
    have hlcm := (rat_natCast_le _ _).mpr (lcmUpTo_two_n_le n)
    have hnn1 : 0 ≤ (choose (2 * n) n : Rat) * ratAbs (sumUpto R (fun r => altRat (r + 1) * innerF n (r + 1))) :=
      Rat.mul_nonneg (rat_natCast_nonneg _) (ratAbs_nonneg _)
    have h2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hlcm hnn1)
      (Rat.mul_le_mul_of_nonneg_left h1 (rat_natCast_nonneg (15 ^ n)))
    have h120 : 15 ^ n * (33048 * 8 ^ n) = 33048 * 120 ^ n := by
      have : 15 ^ n * 8 ^ n = 120 ^ n := by rw [← Nat.mul_pow]
      calc 15 ^ n * (33048 * 8 ^ n) = 33048 * (15 ^ n * 8 ^ n) := by ac_rfl
        _ = 33048 * 120 ^ n := by rw [this]
    have h120_q : ((15 ^ n : Nat) : Rat) * (((33048 * 8 ^ n : Nat) : Rat) / (fact n : Rat)) =
        ((33048 * 120 ^ n : Nat) : Rat) / (fact n : Rat) := by
      have h : ((15 ^ n : Nat) : Rat) * ((33048 * 8 ^ n : Nat) : Rat) = ((33048 * 120 ^ n : Nat) : Rat) := by exact_mod_cast h120
      grind
    rw [h120_q] at h2; exact h2
  have hp2 : ratAbs ((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) *
      sumUpto (2 * n) (fun m => dualTerm n (m + 1) *
        (sumUpto (M - m) (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
         sumUpto R (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))))))) ≤
      (1 : Rat) / (2 * (fact n : Rat)) := by
    rw [ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg (rat_natCast_nonneg _), ratAbs_of_nonneg (rat_natCast_nonneg _)]
    have hsum_le : ratAbs (sumUpto (2 * n) (fun m => dualTerm n (m + 1) *
        (sumUpto (M - m) (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
         sumUpto R (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat)))))) ≤
        critGamma n * (((M + 1 : Nat) : Rat) / (fact (R + 2) : Rat)) := by
      refine Rat.le_trans (ratAbs_sumUpto_le_q (2 * n) _) ?_
      have h2 : sumUpto (2 * n) (fun m => ratAbs (dualTerm n (m + 1) *
          (sumUpto (M - m) (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
           sumUpto R (fun r => (1 : Rat) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat)))))) ≤
          sumUpto (2 * n) (fun m => critTerm n (m + 1) * (((M + 1 : Nat) : Rat) / (fact (R + 2) : Rat))) := by
        apply sumUpto_le_q; intro m hm
        rw [ratAbs_mul, ratAbs_dualTerm_eq_critTerm n m hm]
        exact Rat.mul_le_mul_of_nonneg_left (ratAbs_partial_tail_einNeg m R M (by dsimp only [R]; omega))
          (critTerm_nonneg_local n (m + 1))
      have hcomm : sumUpto (2 * n) (fun m => critTerm n (m + 1) * (((M + 1 : Nat) : Rat) / (fact (R + 2) : Rat))) =
          (((M + 1 : Nat) : Rat) / (fact (R + 2) : Rat)) * critGamma n := by
        unfold critGamma; rw [sumUpto_mul_left_q]; apply sumUpto_congr_q; intro m _; grind
      rw [hcomm] at h2; grind
    have hmul := Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left hsum_le (rat_natCast_nonneg (choose (2 * n) n)))
      (rat_natCast_nonneg (lcmUpTo (2 * n)))
    have hMR : ((M + 1 : Nat) : Rat) / (fact (R + 2) : Rat) ≤ ((2 * n + 3 : Nat) : Rat) * ((1 : Rat) / (fact (R + 1) : Rat)) := by
      have hfac : fact (R + 2) = (R + 2) * fact (R + 1) := rfl
      have hM_le : M + 1 ≤ (2 * n + 3) * (R + 2) := by
        have h1 : 1 ≤ R + 2 := by omega
        have h2 : M + 1 ≤ (R + 2) + (2 * n + 1) := by dsimp only [R]; omega
        have h3 : (2 * n + 3) * (R + 2) = (R + 2) + (2 * n + 2) * (R + 2) := by grind
        have h4 : 2 * n + 1 ≤ (2 * n + 2) * (R + 2) :=
          Nat.le_trans (by omega : 2 * n + 1 ≤ (2 * n + 2) * 1) (Nat.mul_le_mul_left _ h1)
        omega
      have hM_q : ((M + 1 : Nat) : Rat) ≤ ((2 * n + 3 : Nat) : Rat) * ((R + 2 : Nat) : Rat) := by
        have := (rat_natCast_le _ _).mpr hM_le; simpa only [Rat.natCast_mul] using this
      have hdiv := rat_div_le_div_of_pos_right hM_q (rat_natCast_pos (fact_pos (R + 2)))
      have hf_q : (fact (R + 2) : Rat) = ((R + 2 : Nat) : Rat) * (fact (R + 1) : Rat) := by exact_mod_cast hfac
      have hr2_ne : ((R + 2 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
      have hf1_ne : (fact (R + 1) : Rat) ≠ 0 := fact_ne_zero_q (R + 1)
      rw [hf_q] at hdiv; grind
    have hK_step := Rat.mul_le_mul_of_nonneg_left hMR hK_nn
    have hR1_ge : K0 ≤ R + 1 := by dsimp only [R]; omega
    have hK0_at := hK0 (R + 1) hR1_ge
    have hnn_term : 0 ≤ K_scale * (((2 * n + 3 : Nat) : Rat) * ((1 : Rat) / (fact (R + 1) : Rat))) :=
      Rat.mul_nonneg hK_nn (Rat.mul_nonneg (rat_natCast_nonneg _) (by rw [Rat.div_def, Rat.one_mul]; exact inv_fact_nonneg _))
    rw [ratAbs_of_nonneg hnn_term] at hK0_at
    have hrew : (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * (critGamma n * (((M + 1 : Nat) : Rat) / (fact (R + 2) : Rat)))) =
        K_scale * (((M + 1 : Nat) : Rat) / (fact (R + 2) : Rat)) := by dsimp only [K_scale]; grind
    rw [hrew] at hmul
    exact Rat.le_trans hmul (Rat.le_trans hK_step (by grind))
  have hfn_ne : (fact n : Rat) ≠ 0 := fact_ne_zero_q n
  have hsum : ((33048 * 120 ^ n : Nat) : Rat) / (fact n : Rat) + (1 : Rat) / (2 * (fact n : Rat)) =
      (((33048 * 120 ^ n : Nat) : Rat) + (1 : Rat) / 2) / (fact n : Rat) := by grind
  grind

/-! ### Section 5: Unconditional `OrderedNatInvRing F` Form Bounds & Dirichlet-Optimal Measures (`μ_lin = 2`, `μ_sim = 3/2`) -/

section UnconditionalDualMeasures

variable {F : Type u} [OrderedNatInvRing F]

private theorem add_lt_add_ring {a b c d : F} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have t1 : a + c < a + d := OrderedIntRing.add_lt_add_left h2
  have t2 : a + d < b + d := by
    rw [OrderedIntRing.add_comm a d, OrderedIntRing.add_comm b d]
    exact OrderedIntRing.add_lt_add_left h1
  exact OrderedIntRing.lt_trans t1 t2

private theorem neg_lt_ring {a b : F} (h : a < b) : -b < -a := by
  have h1 : a + (-a + -b) < b + (-a + -b) := by
    rw [OrderedIntRing.add_comm a, OrderedIntRing.add_comm b]
    exact OrderedIntRing.add_lt_add_left h
  have hL : a + (-a + -b) = -b := by
    rw [← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
  have hR : b + (-a + -b) = -a := by
    rw [OrderedIntRing.add_comm (-a) (-b), ← OrderedIntRing.add_assoc,
        OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
  rw [hL, hR] at h1; exact h1

private theorem neg_neg_ring (a : F) : -(-a) = a := by
  have h : a + (-a + -(-a)) = a + 0 := by rw [OrderedIntRing.add_neg_cancel]
  rw [← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add, add_zero] at h
  exact h

private theorem neg_add_ring (a b : F) : -(a + b) = -a + -b := by
  have h1 : (a + b) + (-a + -b) = 0 := by
    rw [OrderedIntRing.add_assoc a b (-a + -b), OrderedIntRing.add_comm b (-a + -b),
        OrderedIntRing.add_assoc (-a) (-b) b, OrderedIntRing.add_comm (-b) b,
        OrderedIntRing.add_neg_cancel, add_zero, OrderedIntRing.add_neg_cancel]
  have h2 := congrArg (-(a + b) + ·) h1
  rw [← OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-(a + b)) (a + b),
      OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add, add_zero] at h2
  exact h2.symm

private theorem sub_mul_ring (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.left_distrib, mul_neg]

private theorem invNat_pos_ring {n : Nat} (hn : 0 < n) : (0 : F) < OrderedNatInvRing.invNat n := by
  rcases OrderedIntRing.lt_trichotomy (OrderedNatInvRing.invNat n : F) 0 with hneg | hzero | hpos
  · have hp : (0 : F) < -(OrderedNatInvRing.invNat n) := OrderedIntRing.neg_pos_of_neg hneg
    have hmul : (0 : F) < ofNat n * -(OrderedNatInvRing.invNat n) := OrderedIntRing.mul_pos (ofNat_pos hn) hp
    rw [mul_neg, OrderedNatInvRing.mul_invNat n hn] at hmul
    have h1 : (0 : F) < (1 : F) := by
      rw [← OrderedIntRing.ofInt_zero, ← OrderedIntRing.ofInt_one, OrderedIntRing.ofInt_lt_iff]; omega
    have h2 : (0 : F) < (1 : F) + (-1 : F) := by
      have := add_lt_add_ring h1 hmul; rwa [OrderedIntRing.zero_add] at this
    rw [OrderedIntRing.add_neg_cancel] at h2
    exact absurd h2 (OrderedIntRing.lt_irrefl 0)
  · have hm : (ofNat n : F) * OrderedNatInvRing.invNat n = 0 := by rw [hzero, mul_zero]
    rw [OrderedNatInvRing.mul_invNat n hn] at hm
    have h1 : (0 : F) < (1 : F) := by
      rw [← OrderedIntRing.ofInt_zero, ← OrderedIntRing.ofInt_one, OrderedIntRing.ofInt_lt_iff]; omega
    rw [hm] at h1; exact absurd h1 (OrderedIntRing.lt_irrefl 0)
  · exact hpos

private theorem ofRat_lt {p q : Rat} (h : p < q) : (ofRat p : F) < ofRat q :=
  (ofRat_lt_iff p q).mpr h

private theorem ofRat_int_eq (z : Int) : (ofRat (z : Rat) : F) = OrderedIntRing.ofInt z := by
  unfold ofRat
  have hn1 : ((z : Rat).num) = z := by simp
  have hd1 : ((z : Rat).den) = 1 := by simp
  rw [hn1, hd1, show OrderedNatInvRing.invNat 1 = (1 : F) from by
    have h := OrderedNatInvRing.mul_invNat (F := F) 1 (by omega)
    have ho : (ofNat 1 : F) = 1 := OrderedIntRing.ofInt_one
    rw [ho, OrderedIntRing.one_mul] at h; exact h, mul_one]

private theorem ofRat_zero : (ofRat (0 : Rat) : F) = 0 := by
  simpa [OrderedIntRing.ofInt_zero] using ofRat_int_eq (F := F) 0

private theorem ofRat_div_nat_nat (a b : Nat) (hb : 0 < b) :
    (ofRat ((a : Rat) / (b : Rat)) : F) = ofNat a * OrderedNatInvRing.invNat b := by
  have h1 : (a : Rat) / (b : Rat) = (a : Rat) * ((1 : Rat) / (b : Rat)) := by grind
  rw [h1, ofRat_mul, ofRat_invNat b hb]
  congr 1; exact ofRat_int_eq (a : Int)

private theorem form_bound_from_limit {seq : Nat → Rat} {L : F} (hL : IsLimitF seq L)
    (B C : Int) (N D : Nat) (hD : 0 < D)
    (hpart : ∃ M0, ∀ M, M0 ≤ M →
      ratAbs ((B : Rat) * seq M - (C : Rat)) ≤ ((N : Rat) + (1 : Rat) / 2) / (D : Rat)) :
    -(ofNat (N + 1) * OrderedNatInvRing.invNat D) < OrderedIntRing.ofInt B * L - OrderedIntRing.ofInt C ∧
    OrderedIntRing.ofInt B * L - OrderedIntRing.ofInt C < ofNat (N + 1) * OrderedNatInvRing.invNat D := by
  obtain ⟨M0, hM0⟩ := hpart
  let K := 2 * D * (B.natAbs + 1)
  have hK_pos : 0 < K + 1 := Nat.succ_pos K
  obtain ⟨M1, hM1⟩ := hL K
  let M := max M0 M1
  have h1 := hM0 M (Nat.le_max_left M0 M1)
  have h2_raw := hM1 M (Nat.le_max_right M0 M1)
  have hneg_diff : L - ofRat (seq M) = -(ofRat (seq M) - L) := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        neg_add_ring, neg_neg_ring, OrderedIntRing.add_comm]
  have h2 : -(OrderedNatInvRing.invNat (K + 1)) < L - ofRat (seq M) ∧
      L - ofRat (seq M) < OrderedNatInvRing.invNat (K + 1) := by
    rw [hneg_diff]
    exact ⟨neg_lt_ring h2_raw.2, by have := neg_lt_ring h2_raw.1; rwa [neg_neg_ring] at this⟩
  -- `|B * (L - seq M)| < 1 / (2 D)`!
  have hBdiff : -(ofRat ((1 : Rat) / ((2 * D : Nat) : Rat)) : F) <
      OrderedIntRing.ofInt B * (L - ofRat (seq M)) ∧
      OrderedIntRing.ofInt B * (L - ofRat (seq M)) <
      ofRat ((1 : Rat) / ((2 * D : Nat) : Rat)) := by
    have hstep : ∀ k : Nat, k ≤ B.natAbs →
        -(ofRat ((1 : Rat) / ((2 * D : Nat) : Rat)) : F) < ofNat k * (L - ofRat (seq M)) ∧
        ofNat k * (L - ofRat (seq M)) < ofRat ((1 : Rat) / ((2 * D : Nat) : Rat)) := by
      intro k hk
      cases k with
      | zero =>
        have h0 : (ofNat 0 : F) = 0 := OrderedIntRing.ofInt_zero
        rw [h0, zero_mul]
        have hp : (0 : F) < ofRat ((1 : Rat) / ((2 * D : Nat) : Rat)) := by
          rw [ofRat_invNat (2 * D) (by omega)]; exact invNat_pos_ring (by omega)
        have hneg0 : -(0 : F) = 0 := by have := OrderedIntRing.add_neg_cancel (0 : F); rwa [OrderedIntRing.zero_add] at this
        exact ⟨by have h := neg_lt_ring hp; rwa [hneg0] at h, hp⟩
      | succ k' =>
        have hpos : (0 : F) < ofNat (k' + 1) := ofNat_pos (Nat.succ_pos k')
        have ha := OrderedIntRing.mul_lt_mul_of_pos_left h2.2 hpos
        have hb := OrderedIntRing.mul_lt_mul_of_pos_left h2.1 hpos
        rw [mul_neg] at hb
        have hlt_q : ((k' + 1 : Nat) : Rat) / ((K + 1 : Nat) : Rat) < (1 : Rat) / ((2 * D : Nat) : Rat) := by
          have hkK : (k' + 1) * (2 * D) < K + 1 := by
            dsimp only [K]
            have hle : (k' + 1) * (2 * D) < 2 * D * (B.natAbs + 1) := by
              calc (k' + 1) * (2 * D) = 2 * D * (k' + 1) := by ac_rfl
                _ < 2 * D * (B.natAbs + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            omega
          have hq1 : ((k' + 1 : Nat) : Rat) * ((2 * D : Nat) : Rat) < ((K + 1 : Nat) : Rat) := by exact_mod_cast hkK
          have hKp : (0 : Rat) < ((K + 1 : Nat) : Rat) := rat_natCast_pos hK_pos
          have h2Dp : (0 : Rat) < ((2 * D : Nat) : Rat) := rat_natCast_pos (by omega)
          have hprod_pos : (0 : Rat) < ((K + 1 : Nat) : Rat) * ((2 * D : Nat) : Rat) := Rat.mul_pos hKp h2Dp
          have hdiv := rat_div_lt_div_of_pos_right hq1 hprod_pos
          have hK_ne : ((K + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero hK_pos
          have h2D_ne : ((2 * D : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
          grind
        have hlt_F : (ofNat (k' + 1) : F) * OrderedNatInvRing.invNat (K + 1) < ofRat ((1 : Rat) / ((2 * D : Nat) : Rat)) := by
          rw [← ofRat_div_nat_nat (k' + 1) (K + 1) hK_pos]; exact ofRat_lt hlt_q
        exact ⟨OrderedIntRing.lt_trans (neg_lt_ring hlt_F) hb, OrderedIntRing.lt_trans ha hlt_F⟩
    cases hB : B with
    | ofNat k =>
      have hk : k ≤ B.natAbs := by rw [hB]; simp
      exact hstep k hk
    | negSucc k =>
      have hnc : OrderedIntRing.ofInt (Int.negSucc k) = -(ofNat (k + 1) : F) := by
        have h : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
        rw [h, OrderedIntRing.ofInt_neg]; rfl
      rw [hnc, neg_mul]
      have hs := hstep (k + 1) (by rw [hB]; simp)
      have hlo := neg_lt_ring hs.2; have hhi := neg_lt_ring hs.1
      rw [neg_neg_ring] at hhi; exact ⟨hlo, hhi⟩
  -- Combine `B * seq M - C` with `B * (L - seq M)`!
  have h1_pair := ratAbs_le_iff.mp h1
  have hle_F : ∀ x y : Rat, x ≤ y → (ofRat x : F) = ofRat y ∨ (ofRat x : F) < ofRat y := by
    intro x y hxy
    by_cases heq : x = y
    · exact Or.inl (by rw [heq])
    · exact Or.inr (ofRat_lt (by grind))
  have hsum_q : ((N : Rat) + (1 : Rat) / 2) / (D : Rat) + (1 : Rat) / ((2 * D : Nat) : Rat) =
      ((N + 1 : Nat) : Rat) / (D : Rat) := by
    have hD_ne : (D : Rat) ≠ 0 := rat_natCast_ne_zero hD
    push_cast; grind
  have hsum_F : (ofRat (((N : Rat) + (1 : Rat) / 2) / (D : Rat)) : F) +
      ofRat ((1 : Rat) / ((2 * D : Nat) : Rat)) = ofNat (N + 1) * OrderedNatInvRing.invNat D := by
    rw [← ofRat_add, hsum_q, ofRat_div_nat_nat (N + 1) D hD]
  have hdecomp : OrderedIntRing.ofInt B * L - OrderedIntRing.ofInt C =
      (OrderedIntRing.ofInt B * ofRat (seq M) - OrderedIntRing.ofInt C) +
      OrderedIntRing.ofInt B * (L - ofRat (seq M)) := by
    rw [sub_mul_ring]
    let X : F := OrderedIntRing.ofInt B * ofRat (seq M)
    let Y : F := OrderedIntRing.ofInt C
    let Z : F := OrderedIntRing.ofInt B * L
    change Z - Y = (X - Y) + (Z - X)
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.add_comm X (-Y), OrderedIntRing.add_assoc (-Y) X (Z + -X),
        OrderedIntRing.add_comm Z (-X), ← OrderedIntRing.add_assoc X (-X) Z,
        OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add, OrderedIntRing.add_comm]
  have hBC_eq : (OrderedIntRing.ofInt B : F) * ofRat (seq M) - OrderedIntRing.ofInt C =
      ofRat ((B : Rat) * seq M - (C : Rat)) := by
    rw [ofRat_sub, ofRat_mul, ofRat_int_eq, ofRat_int_eq]
  rw [hdecomp, hBC_eq]
  constructor
  · rcases hle_F _ _ h1_pair.1 with heq | hlt
    · rw [← hsum_F, neg_add_ring, ← ofRat_neg, heq]
      exact OrderedIntRing.add_lt_add_left hBdiff.1
    · rw [← hsum_F, neg_add_ring, ← ofRat_neg]
      exact add_lt_add_ring hlt hBdiff.1
  · rcases hle_F _ _ h1_pair.2 with heq | hlt
    · rw [← hsum_F, heq]
      exact OrderedIntRing.add_lt_add_left hBdiff.2
    · rw [← hsum_F]
      exact add_lt_add_ring hlt hBdiff.2

/-- **Theorem 21.4c (Unconditional `|B⁻_n e - C⁻_n| < 244 · 60^n / n!` in ANY `[OrderedNatInvRing F]`)**! -/
theorem dual_e_form_bound_unconditional {eVal : F} (he : IsLimitF ePartial eVal) (n : Nat) :
    -(ofNat (244 * 60 ^ n) * OrderedNatInvRing.invNat (fact n)) <
      OrderedIntRing.ofInt (dualIntB n) * eVal - OrderedIntRing.ofInt (dualIntC n) ∧
    OrderedIntRing.ofInt (dualIntB n) * eVal - OrderedIntRing.ofInt (dualIntC n) <
      ofNat (244 * 60 ^ n) * OrderedNatInvRing.invNat (fact n) := by
  have h := form_bound_from_limit he (dualIntB n) (dualIntC n) (243 * 60 ^ n) (fact n) (fact_pos n)
    (dual_e_partial_bound n)
  have hle : 243 * 60 ^ n + 1 ≤ 244 * 60 ^ n := by
    have : 1 ≤ 60 ^ n := Nat.pow_pos (by omega)
    omega
  by_cases heq : 243 * 60 ^ n + 1 = 244 * 60 ^ n
  · rw [heq] at h; exact h
  · have hlt : (ofNat (243 * 60 ^ n + 1) : F) < ofNat (244 * 60 ^ n) :=
      (OrderedIntRing.ofInt_lt_iff _ _).mpr (by omega)
    have hmul := OrderedIntRing.mul_lt_mul_of_pos_left hlt (invNat_pos_ring (fact_pos n))
    rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (fact n)),
        OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (fact n))] at hmul
    exact ⟨OrderedIntRing.lt_trans (neg_lt_ring hmul) h.1, OrderedIntRing.lt_trans h.2 hmul⟩

/-- **Theorem 21.4d (Unconditional `|B⁻_n Ein⁻(1) - A⁻_n| < 33050 · 120^n / n!` in ANY `[OrderedNatInvRing F]`)**! -/
theorem dual_einNeg_form_bound_unconditional {einNegVal : F} (hE : IsLimitF einNegPartial einNegVal) (n : Nat) :
    -(ofNat (33050 * 120 ^ n) * OrderedNatInvRing.invNat (fact n)) <
      OrderedIntRing.ofInt (dualIntB n) * einNegVal - OrderedIntRing.ofInt (dualIntA n) ∧
    OrderedIntRing.ofInt (dualIntB n) * einNegVal - OrderedIntRing.ofInt (dualIntA n) <
      ofNat (33050 * 120 ^ n) * OrderedNatInvRing.invNat (fact n) := by
  have h := form_bound_from_limit hE (dualIntB n) (dualIntA n) (33048 * 120 ^ n) (fact n) (fact_pos n)
    (dual_einNeg_partial_bound n)
  have hlt : (ofNat (33048 * 120 ^ n + 1) : F) < ofNat (33050 * 120 ^ n) := by
    have : 1 ≤ 120 ^ n := Nat.pow_pos (by omega)
    exact (OrderedIntRing.ofInt_lt_iff _ _).mpr (by omega)
  have hmul := OrderedIntRing.mul_lt_mul_of_pos_left hlt (invNat_pos_ring (fact_pos n))
  rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (fact n)),
      OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (fact n))] at hmul
  exact ⟨OrderedIntRing.lt_trans (neg_lt_ring hmul) h.1, OrderedIntRing.lt_trans h.2 hmul⟩

private theorem dirichletLinDenom_pos_local (n : Nat) : 0 < dirichletLinDenom n := by
  unfold dirichletLinDenom
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (by omega))) (fact_pos _)

/-- **Theorem 21.5a (100% UNCONDITIONAL DIRICHLET-OPTIMAL LINEAR-INDEPENDENCE MEASURE `μ_lin(1, e, Ein(-1)) = 2`)**:
    In ANY `[OrderedNatInvRing F]` with ONLY `IsLimitF ePartial eVal` and `IsLimitF einNegPartial einNegVal`
    (ZERO integrals, ZERO Mathlib!), for EVERY `(u0, u1, u2) ∈ ℤ³` with `u1 ≠ 0 ∨ u2 ≠ 0`,
    and EVERY `n : Nat` with `133200 * 120^(n + 2) * max u1.natAbs u2.natAbs < fact n`:
    **`|u0 + u1 · e + u2 · Ein⁻(1)| ≥ 1 / dirichletLinDenom n`**
    (certifying EXACT Dirichlet optimum `μ_lin(1, e, Ein(-1)) = 2` via `dirichletLinDenom_quadratic_bound`!) -/
theorem dirichlet_optimal_linear_independence_measure_one_e_einNeg
    {eVal einNegVal : F}
    (he : IsLimitF ePartial eVal) (hE : IsLimitF einNegPartial einNegVal)
    (u0 u1 u2 : Int) (hne : u1 ≠ 0 ∨ u2 ≠ 0) (n : Nat)
    (hwin : 133200 * 120 ^ (n + 2) * max u1.natAbs u2.natAbs < fact n) :
    let D := dirichletLinDenom n
    ¬ (-(OrderedNatInvRing.invNat D) < OrderedIntRing.ofInt u0 + OrderedIntRing.ofInt u1 * eVal + OrderedIntRing.ofInt u2 * einNegVal ∧
       OrderedIntRing.ofInt u0 + OrderedIntRing.ofInt u1 * eVal + OrderedIntRing.ofInt u2 * einNegVal < OrderedNatInvRing.invNat D) := by
  intro D ⟨hlo, hhi⟩
  have hne3 : u2 ≠ 0 ∨ u0 ≠ 0 ∨ u1 ≠ 0 := by
    rcases hne with h1 | h2
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h2
  have hor := dual_exists_nonzero_linear_form_any n u2 u0 u1 hne3
  have hex : ∃ m : Nat, n ≤ m ∧ m ≤ n + 2 ∧
      u2 * dualIntA m + u0 * dualIntB m + u1 * dualIntC m ≠ 0 := by
    rcases hor with h0 | h1 | h2
    · exact ⟨n, by omega, by omega, h0⟩
    · exact ⟨n + 1, by omega, by omega, h1⟩
    · exact ⟨n + 2, by omega, by omega, h2⟩
  rcases hex with ⟨m, hnm, hmn2, hnz⟩
  let Z : Int := u2 * dualIntA m + u0 * dualIntB m + u1 * dualIntC m
  let Λ : F := OrderedIntRing.ofInt u0 + OrderedIntRing.ofInt u1 * eVal + OrderedIntRing.ofInt u2 * einNegVal
  let Em : F := OrderedIntRing.ofInt (dualIntB m) * eVal - OrderedIntRing.ofInt (dualIntC m)
  let Fm : F := OrderedIntRing.ofInt (dualIntB m) * einNegVal - OrderedIntRing.ofInt (dualIntA m)
  have hZ_eq : OrderedIntRing.ofInt Z =
      OrderedIntRing.ofInt (dualIntB m) * Λ - (OrderedIntRing.ofInt u1 * Em + OrderedIntRing.ofInt u2 * Fm) := by
    dsimp only [Z, Λ, Em, Fm]
    rw [OrderedIntRing.ofInt_add, OrderedIntRing.ofInt_add, OrderedIntRing.ofInt_mul,
        OrderedIntRing.ofInt_mul, OrderedIntRing.ofInt_mul]
    rw [OrderedIntRing.left_distrib, OrderedIntRing.left_distrib,
        sub_mul_ring, sub_mul_ring,
        OrderedIntRing.sub_eq_add_neg, neg_add_ring,
        OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        neg_add_ring, neg_add_ring, neg_neg_ring, neg_neg_ring]
    let t0 : F := OrderedIntRing.ofInt (dualIntB m) * OrderedIntRing.ofInt u0
    let t1 : F := OrderedIntRing.ofInt (dualIntB m) * (OrderedIntRing.ofInt u1 * eVal)
    let t2 : F := OrderedIntRing.ofInt (dualIntB m) * (OrderedIntRing.ofInt u2 * einNegVal)
    let tA : F := OrderedIntRing.ofInt u2 * OrderedIntRing.ofInt (dualIntA m)
    let tC : F := OrderedIntRing.ofInt u1 * OrderedIntRing.ofInt (dualIntC m)
    have h0c : OrderedIntRing.ofInt u0 * OrderedIntRing.ofInt (dualIntB m) = t0 := OrderedIntRing.mul_comm _ _
    have h1c : OrderedIntRing.ofInt u1 * (OrderedIntRing.ofInt (dualIntB m) * eVal) = t1 := by
      dsimp only [t1]
      rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (OrderedIntRing.ofInt u1), OrderedIntRing.mul_assoc]
    have h2c : OrderedIntRing.ofInt u2 * (OrderedIntRing.ofInt (dualIntB m) * einNegVal) = t2 := by
      dsimp only [t2]
      rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (OrderedIntRing.ofInt u2), OrderedIntRing.mul_assoc]
    rw [h0c, h1c, h2c]
    change tA + t0 + tC = (t0 + t1 + t2) + ((-t1 + tC) + (-t2 + tA))
    have hcancel : ∀ a b c : F, (a + b) + (-b + c) = a + c := fun a b c => by
      rw [OrderedIntRing.add_assoc a b (-b + c), ← OrderedIntRing.add_assoc b (-b) c,
          OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
    symm
    calc (t0 + t1 + t2) + ((-t1 + tC) + (-t2 + tA))
        = ((t0 + t1) + t2) + ((-t2 + tA) + (-t1 + tC)) := by rw [OrderedIntRing.add_comm (-t1 + tC)]
      _ = (((t0 + t1) + t2) + (-t2 + tA)) + (-t1 + tC) := (OrderedIntRing.add_assoc _ _ _).symm
      _ = ((t0 + t1) + tA) + (-t1 + tC) := by rw [hcancel (t0 + t1) t2 tA]
      _ = ((tA + t0) + t1) + (-t1 + tC) := by
            rw [OrderedIntRing.add_comm (t0 + t1) tA, ← OrderedIntRing.add_assoc tA t0 t1]
      _ = (tA + t0) + tC := hcancel (tA + t0) t1 tC
  -- Bound `|2 * dualIntB m * Λ| < 1` (handles BOTH signs of `dualIntB m`!)
  have hB_le_D : 2 * (dualIntB m).natAbs ≤ D := by
    dsimp only [D]; unfold dirichletLinDenom
    have hhb := dual_height_bound m
    have h1 : 2 * m + 1 ≤ 2 * n + 5 := by omega
    have h2 : 960 ^ m ≤ 960 ^ (n + 2) := Nat.pow_le_pow_right (by omega) hmn2
    have h3 : fact (2 * m) ≤ fact (2 * n + 4) := by
      have hmono : ∀ {a b : Nat}, a ≤ b → fact a ≤ fact b := by
        intro a b hab; induction hab with
        | refl => exact Nat.le_refl _
        | @step b' _ ih => simp only [fact]; exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos b'))
      exact hmono (by omega)
    have hle := Nat.le_trans hhb (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
    have hmul := Nat.mul_le_mul_left 2 hle
    calc 2 * (dualIntB m).natAbs ≤ 2 * ((2 * n + 5) * 960 ^ (n + 2) * fact (2 * n + 4)) := hmul
      _ = 2 * (2 * n + 5) * 960 ^ (n + 2) * fact (2 * n + 4) := by ac_rfl
  have h2BΛ : -(1 : F) < ofNat 2 * (OrderedIntRing.ofInt (dualIntB m) * Λ) ∧
      ofNat 2 * (OrderedIntRing.ofInt (dualIntB m) * Λ) < (1 : F) := by
    have hnat_step : ∀ k : Nat, 2 * k ≤ D →
        -(1 : F) < ofNat 2 * (ofNat k * Λ) ∧ ofNat 2 * (ofNat k * Λ) < (1 : F) := by
      intro k hk
      cases k with
      | zero =>
        have h0 : (ofNat 0 : F) = 0 := OrderedIntRing.ofInt_zero
        rw [h0, zero_mul, mul_zero]
        have hp : (0 : F) < (1 : F) := by
          rw [← OrderedIntRing.ofInt_zero, ← OrderedIntRing.ofInt_one, OrderedIntRing.ofInt_lt_iff]; omega
        have hneg0 : -(0 : F) = 0 := by have := OrderedIntRing.add_neg_cancel (0 : F); rwa [OrderedIntRing.zero_add] at this
        exact ⟨by have h := neg_lt_ring hp; rwa [hneg0] at h, hp⟩
      | succ k' =>
        rw [← OrderedIntRing.mul_assoc, ← ofNat_mul]
        have hpos : (0 : F) < ofNat (2 * (k' + 1)) := ofNat_pos (by omega)
        have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hhi hpos
        have h2 := OrderedIntRing.mul_lt_mul_of_pos_left hlo hpos
        rw [mul_neg] at h2
        have hDpos := dirichletLinDenom_pos_local n
        have hDinv_pos : (0 : F) < OrderedNatInvRing.invNat D := invNat_pos_ring hDpos
        by_cases heq : 2 * (k' + 1) = D
        · conv at h1 => rhs; rw [heq, OrderedNatInvRing.mul_invNat D hDpos]
          conv at h2 => lhs; rw [heq, OrderedNatInvRing.mul_invNat D hDpos]
          exact ⟨h2, h1⟩
        · have hlt : (ofNat (2 * (k' + 1)) : F) < ofNat D := (OrderedIntRing.ofInt_lt_iff _ _).mpr (by omega)
          have hm := OrderedIntRing.mul_lt_mul_of_pos_left hlt hDinv_pos
          rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat D),
              OrderedIntRing.mul_comm (OrderedNatInvRing.invNat D),
              OrderedNatInvRing.mul_invNat D hDpos] at hm
          exact ⟨OrderedIntRing.lt_trans (neg_lt_ring hm) h2, OrderedIntRing.lt_trans h1 hm⟩
    cases hBm : dualIntB m with
    | ofNat k =>
      have hk : 2 * k ≤ D := by rw [hBm] at hB_le_D; simpa using hB_le_D
      exact hnat_step k hk
    | negSucc k =>
      have hk : 2 * (k + 1) ≤ D := by rw [hBm] at hB_le_D; simpa using hB_le_D
      have hnc : OrderedIntRing.ofInt (Int.negSucc k) = -(ofNat (k + 1) : F) := by
        have h : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
        rw [h, OrderedIntRing.ofInt_neg]; rfl
      rw [hnc, neg_mul, mul_neg]
      have hs := hnat_step (k + 1) hk
      have hlo' := neg_lt_ring hs.2; have hhi' := neg_lt_ring hs.1
      rw [neg_neg_ring] at hhi'; exact ⟨hlo', hhi'⟩
  -- Bound `|2 * (u1 * Em + u2 * Fm)| < 1`!
  have hE_b := dual_e_form_bound_unconditional he m
  have hF_b := dual_einNeg_form_bound_unconditional hE m
  have hfm_pos : 0 < fact m := fact_pos m
  have hinv_m_pos : (0 : F) < OrderedNatInvRing.invNat (fact m) := invNat_pos_ring hfm_pos
  have hmul_int_bound : ∀ (c : Int) (N : Nat) (x : F),
      0 < N →
      -(ofNat N * OrderedNatInvRing.invNat (fact m)) < x →
      x < ofNat N * OrderedNatInvRing.invNat (fact m) →
      -(ofNat (c.natAbs * N + N) * OrderedNatInvRing.invNat (fact m)) < OrderedIntRing.ofInt c * x ∧
      OrderedIntRing.ofInt c * x < ofNat (c.natAbs * N + N) * OrderedNatInvRing.invNat (fact m) := by
    intro c N x hN hxlo hxhi
    have hstep : ∀ k : Nat,
        -(ofNat (k * N + N) * OrderedNatInvRing.invNat (fact m)) < ofNat k * x ∧
        ofNat k * x < ofNat (k * N + N) * OrderedNatInvRing.invNat (fact m) := by
      intro k
      cases k with
      | zero =>
        have h0 : (ofNat 0 : F) = 0 := OrderedIntRing.ofInt_zero
        rw [h0, zero_mul]
        have hp : (0 : F) < ofNat (0 * N + N) * OrderedNatInvRing.invNat (fact m) :=
          OrderedIntRing.mul_pos (ofNat_pos (by omega)) hinv_m_pos
        have hneg0 : -(0 : F) = 0 := by have := OrderedIntRing.add_neg_cancel (0 : F); rwa [OrderedIntRing.zero_add] at this
        exact ⟨by have h := neg_lt_ring hp; rwa [hneg0] at h, hp⟩
      | succ k' =>
        have hkpos : (0 : F) < ofNat (k' + 1) := ofNat_pos (Nat.succ_pos k')
        have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hxhi hkpos
        have h2 := OrderedIntRing.mul_lt_mul_of_pos_left hxlo hkpos
        rw [mul_neg, ← OrderedIntRing.mul_assoc, ← ofNat_mul] at h2
        rw [← OrderedIntRing.mul_assoc, ← ofNat_mul] at h1
        have hlt : (ofNat ((k' + 1) * N) : F) < ofNat ((k' + 1) * N + N) :=
          (OrderedIntRing.ofInt_lt_iff _ _).mpr (by omega)
        have hm := OrderedIntRing.mul_lt_mul_of_pos_left hlt hinv_m_pos
        rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (fact m)),
            OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (fact m))] at hm
        exact ⟨OrderedIntRing.lt_trans (neg_lt_ring hm) h2, OrderedIntRing.lt_trans h1 hm⟩
    cases c with
    | ofNat k => exact hstep k
    | negSucc k =>
      have hnc : OrderedIntRing.ofInt (Int.negSucc k) = -(ofNat (k + 1) : F) := by
        have h : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
        rw [h, OrderedIntRing.ofInt_neg]; rfl
      rw [hnc, neg_mul]
      have hs := hstep (k + 1)
      have hlo' := neg_lt_ring hs.2; have hhi' := neg_lt_ring hs.1
      rw [neg_neg_ring] at hhi'; exact ⟨hlo', hhi'⟩
  have hu1E := hmul_int_bound u1 (244 * 60 ^ m) Em (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hE_b.1 hE_b.2
  have hu2F := hmul_int_bound u2 (33050 * 120 ^ m) Fm (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hF_b.1 hF_b.2
  let H := max u1.natAbs u2.natAbs
  have hH_pos : 1 ≤ H := by dsimp only [H]; rcases hne with h1 | h2 <;> omega
  have hsum_nat : 2 * ((u1.natAbs * (244 * 60 ^ m) + 244 * 60 ^ m) +
      (u2.natAbs * (33050 * 120 ^ m) + 33050 * 120 ^ m)) < fact m := by
    have h60 : 60 ^ m ≤ 120 ^ m := Nat.pow_le_pow_left (by omega) m
    have h120 : 120 ^ m ≤ 120 ^ (n + 2) := Nat.pow_le_pow_right (by omega) hmn2
    have hfm : fact n ≤ fact m := by
      have hmono : ∀ {a b : Nat}, a ≤ b → fact a ≤ fact b := by
        intro a b hab; induction hab with
        | refl => exact Nat.le_refl _
        | @step b' _ ih => simp only [fact]; exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos b'))
      exact hmono hnm
    have hu1_le : u1.natAbs ≤ H := Nat.le_max_left _ _
    have hu2_le : u2.natAbs ≤ H := Nat.le_max_right _ _
    have h1 : u1.natAbs * (244 * 60 ^ m) + 244 * 60 ^ m ≤ 488 * 120 ^ (n + 2) * H := by
      have ha : u1.natAbs * (244 * 60 ^ m) ≤ H * (244 * 120 ^ (n + 2)) :=
        Nat.mul_le_mul hu1_le (Nat.mul_le_mul_left 244 (Nat.le_trans h60 h120))
      have hb : 244 * 60 ^ m ≤ H * (244 * 120 ^ (n + 2)) := by
        have hstep1 : 244 * 60 ^ m ≤ 244 * 120 ^ (n + 2) := Nat.mul_le_mul_left 244 (Nat.le_trans h60 h120)
        have hstep2 : 1 * (244 * 120 ^ (n + 2)) ≤ H * (244 * 120 ^ (n + 2)) := Nat.mul_le_mul_right _ hH_pos
        rw [Nat.one_mul] at hstep2; exact Nat.le_trans hstep1 hstep2
      have h488 : 488 * 120 ^ (n + 2) * H = H * (244 * 120 ^ (n + 2)) + H * (244 * 120 ^ (n + 2)) := by grind
      omega
    have h2 : u2.natAbs * (33050 * 120 ^ m) + 33050 * 120 ^ m ≤ 66100 * 120 ^ (n + 2) * H := by
      have ha : u2.natAbs * (33050 * 120 ^ m) ≤ H * (33050 * 120 ^ (n + 2)) :=
        Nat.mul_le_mul hu2_le (Nat.mul_le_mul_left 33050 h120)
      have hb : 33050 * 120 ^ m ≤ H * (33050 * 120 ^ (n + 2)) := by
        have hstep1 : 33050 * 120 ^ m ≤ 33050 * 120 ^ (n + 2) := Nat.mul_le_mul_left 33050 h120
        have hstep2 : 1 * (33050 * 120 ^ (n + 2)) ≤ H * (33050 * 120 ^ (n + 2)) := Nat.mul_le_mul_right _ hH_pos
        rw [Nat.one_mul] at hstep2; exact Nat.le_trans hstep1 hstep2
      have h66100 : 66100 * 120 ^ (n + 2) * H = H * (33050 * 120 ^ (n + 2)) + H * (33050 * 120 ^ (n + 2)) := by grind
      omega
    have hcomb : 2 * (488 * 120 ^ (n + 2) * H + 66100 * 120 ^ (n + 2) * H) = 133176 * 120 ^ (n + 2) * H := by grind
    have h133 : 133176 * 120 ^ (n + 2) * H ≤ 133200 * 120 ^ (n + 2) * H :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    change 133200 * 120 ^ (n + 2) * H < fact n at hwin
    omega
  have h2err : -(1 : F) < ofNat 2 * (OrderedIntRing.ofInt u1 * Em + OrderedIntRing.ofInt u2 * Fm) ∧
      ofNat 2 * (OrderedIntRing.ofInt u1 * Em + OrderedIntRing.ofInt u2 * Fm) < (1 : F) := by
    let N1 := u1.natAbs * (244 * 60 ^ m) + 244 * 60 ^ m
    let N2 := u2.natAbs * (33050 * 120 ^ m) + 33050 * 120 ^ m
    have hadd_hi := add_lt_add_ring hu1E.2 hu2F.2
    have hadd_lo := add_lt_add_ring hu1E.1 hu2F.1
    have hcomb_eq : (ofNat N1 : F) * OrderedNatInvRing.invNat (fact m) +
        (ofNat N2 : F) * OrderedNatInvRing.invNat (fact m) =
        ofNat (N1 + N2) * OrderedNatInvRing.invNat (fact m) := by
      rw [OrderedIntRing.mul_comm _ (OrderedNatInvRing.invNat (fact m)),
          OrderedIntRing.mul_comm _ (OrderedNatInvRing.invNat (fact m)),
          OrderedIntRing.mul_comm _ (OrderedNatInvRing.invNat (fact m)),
          ← OrderedIntRing.left_distrib]
      congr 1; unfold ofNat; rw [← OrderedIntRing.ofInt_add]; rfl
    rw [hcomb_eq] at hadd_hi
    rw [← neg_add_ring, hcomb_eq] at hadd_lo
    have h2pos : (0 : F) < ofNat 2 := ofNat_pos (by omega)
    have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hadd_hi h2pos
    have h2 := OrderedIntRing.mul_lt_mul_of_pos_left hadd_lo h2pos
    rw [← OrderedIntRing.mul_assoc, ← ofNat_mul] at h1
    rw [mul_neg, ← OrderedIntRing.mul_assoc, ← ofNat_mul] at h2
    have hlt_F : (ofNat (2 * (N1 + N2)) : F) < ofNat (fact m) := (OrderedIntRing.ofInt_lt_iff _ _).mpr (by omega)
    have hb := OrderedIntRing.mul_lt_mul_of_pos_left hlt_F hinv_m_pos
    rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (fact m)),
        OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (fact m)),
        OrderedNatInvRing.mul_invNat (fact m) hfm_pos] at hb
    exact ⟨OrderedIntRing.lt_trans (neg_lt_ring hb) h2, OrderedIntRing.lt_trans h1 hb⟩
  -- Combine `|2 * Z| < 2` contradicting nonzero integer `Z ≠ 0`!
  have h2Z_eq : OrderedIntRing.ofInt (2 * Z) =
      ofNat 2 * (OrderedIntRing.ofInt (dualIntB m) * Λ) +
      -(ofNat 2 * (OrderedIntRing.ofInt u1 * Em + OrderedIntRing.ofInt u2 * Fm)) := by
    rw [OrderedIntRing.ofInt_mul, hZ_eq]
    change ofNat 2 * _ = _
    rw [sub_mul_ring, OrderedIntRing.sub_eq_add_neg]
  have h2Z_hi : (OrderedIntRing.ofInt (2 * Z) : F) < OrderedIntRing.ofInt (2 : Int) := by
    rw [h2Z_eq]
    have hneg_lo : -(ofNat 2 * (OrderedIntRing.ofInt u1 * Em + OrderedIntRing.ofInt u2 * Fm)) < (1 : F) := by
      have := neg_lt_ring h2err.1; rwa [neg_neg_ring] at this
    have hsum := add_lt_add_ring h2BΛ.2 hneg_lo
    have h11 : (1 : F) + (1 : F) = OrderedIntRing.ofInt (2 : Int) := by
      rw [← OrderedIntRing.ofInt_one, ← OrderedIntRing.ofInt_add]; rfl
    rwa [h11] at hsum
  have h2Z_lo : (OrderedIntRing.ofInt (-2 : Int) : F) < OrderedIntRing.ofInt (2 * Z) := by
    rw [h2Z_eq]
    have hneg_hi : -(1 : F) < -(ofNat 2 * (OrderedIntRing.ofInt u1 * Em + OrderedIntRing.ofInt u2 * Fm)) :=
      neg_lt_ring h2err.2
    have hsum := add_lt_add_ring h2BΛ.1 hneg_hi
    have hm11 : -(1 : F) + -(1 : F) = OrderedIntRing.ofInt (-2 : Int) := by
      rw [← OrderedIntRing.ofInt_one, ← OrderedIntRing.ofInt_neg, ← OrderedIntRing.ofInt_add]; rfl
    rwa [hm11] at hsum
  have hhi_i : 2 * Z < 2 := (OrderedIntRing.ofInt_lt_iff (F := F) (2 * Z) 2).mp h2Z_hi
  have hlo_i : -2 < 2 * Z := (OrderedIntRing.ofInt_lt_iff (F := F) (-2) (2 * Z)).mp h2Z_lo
  omega

-- Elementary rational bounds on `ePartial` (`2 ≤ ePartial M ≤ 11/4` for `M ≥ 3`) and `einNegPartial` (`1 ≤ ≤ 7/4`)!

private theorem ePartial_bounds (M : Nat) (hM : 3 ≤ M) :
    (2 : Rat) ≤ ePartial M ∧ ePartial M ≤ (11 : Rat) / 4 := by
  have h12_le : ∀ k : Nat, 12 * 2 ^ (k + 1) ≤ fact (k + 4) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ]
      have hf : fact (k + 1 + 4) = (k + 5) * fact (k + 4) := rfl
      rw [hf]
      calc 12 * (2 ^ (k + 1) * 2) = 2 * (12 * 2 ^ (k + 1)) := by ac_rfl
        _ ≤ (k + 5) * fact (k + 4) := Nat.mul_le_mul (by omega) ih
  have hsharp : ∀ k : Nat, (2 : Rat) ≤ ePartial (k + 3) ∧
      ePartial (k + 3) ≤ (11 : Rat) / 4 - (1 : Rat) / ((12 * 2 ^ k : Nat) : Rat) := by
    intro k
    induction k with
    | zero =>
      have h3 : ePartial 3 = (8 : Rat) / 3 := by simp [ePartial, sumUpto, fact]; grind
      rw [h3]; constructor <;> grind
    | succ k ih =>
      have hidx : k + 1 + 3 = (k + 3) + 1 := by omega
      rw [hidx]; simp only [ePartial, sumUpto] at ih ⊢
      have hpos : (0 : Rat) < (1 : Rat) / (fact (k + 4) : Rat) := by
        rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (rat_natCast_pos (fact_pos _))
      have hstep : (1 : Rat) / (fact (k + 4) : Rat) ≤
          (1 : Rat) / ((12 * 2 ^ k : Nat) : Rat) - (1 : Rat) / ((12 * 2 ^ (k + 1) : Nat) : Rat) := by
        have hpow : 12 * 2 ^ (k + 1) = 2 * (12 * 2 ^ k) := by rw [Nat.pow_succ]; ac_rfl
        have hp_pos : (0 : Rat) < ((12 * 2 ^ k : Nat) : Rat) := rat_natCast_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
        have hdiff : (1 : Rat) / ((12 * 2 ^ k : Nat) : Rat) - (1 : Rat) / ((12 * 2 ^ (k + 1) : Nat) : Rat) =
            (1 : Rat) / ((12 * 2 ^ (k + 1) : Nat) : Rat) := by rw [hpow]; push_cast; grind
        rw [hdiff]
        exact rat_div_le_div_of_nonneg_left (by decide)
          (rat_natCast_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))) ((rat_natCast_le _ _).mpr (h12_le k))
      constructor <;> grind
  have hM' : M = (M - 3) + 3 := by omega
  rw [hM']
  have hs := hsharp (M - 3)
  have hpos : (0 : Rat) < (1 : Rat) / ((12 * 2 ^ (M - 3) : Nat) : Rat) := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (rat_natCast_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))))
  exact ⟨hs.1, by grind⟩

private theorem einNegPartial_bounds (M : Nat) :
    (1 : Rat) ≤ einNegPartial M ∧ einNegPartial M ≤ (7 : Rat) / 4 := by
  have hle_e : ∀ k : Nat, posEinTailSum (k + 1) ≤ ePartial (k + 1) - 1 := by
    intro k
    induction k with
    | zero => simp [posEinTailSum, ePartial, sumUpto, fact]; grind
    | succ k ih =>
      simp only [posEinTailSum, ePartial, sumUpto] at ih ⊢
      have hterm : (1 : Rat) / (((k + 2 : Nat) : Rat) * (fact (k + 2) : Rat)) ≤ (1 : Rat) / (fact (k + 2) : Rat) := by
        have h1 : (fact (k + 2) : Rat) ≤ ((k + 2 : Nat) : Rat) * (fact (k + 2) : Rat) := by
          have hk : (1 : Rat) ≤ ((k + 2 : Nat) : Rat) := (rat_natCast_le 1 (k + 2)).mpr (by omega)
          have := Rat.mul_le_mul_of_nonneg_right hk (rat_natCast_nonneg (fact (k + 2)))
          grind
        exact rat_div_le_div_of_nonneg_left (by decide) (rat_natCast_pos (fact_pos _)) h1
      grind
  have hge1 : ∀ k : Nat, (1 : Rat) ≤ posEinTailSum (k + 1) := by
    intro k
    induction k with
    | zero => simp [posEinTailSum, fact]; grind
    | succ k ih =>
      change (1 : Rat) ≤ posEinTailSum (k + 1) + (1 : Rat) / (((k + 2 : Nat) : Rat) * (fact (k + 2) : Rat))
      have hp : (0 : Rat) < (1 : Rat) / (((k + 2 : Nat) : Rat) * (fact (k + 2) : Rat)) := by
        rw [Rat.div_def, Rat.one_mul]
        exact Rat.inv_pos.mpr (Rat.mul_pos (rat_natCast_pos (by omega)) (rat_natCast_pos (fact_pos _)))
      grind
  have he_le : ∀ N : Nat, ePartial N ≤ (11 : Rat) / 4 := by
    intro N
    by_cases h3 : 3 ≤ N
    · exact (ePartial_bounds N h3).2
    · have hc : N = 0 ∨ N = 1 ∨ N = 2 := by omega
      rcases hc with rfl | rfl | rfl <;> (simp [ePartial, sumUpto, fact]; grind)
  unfold einNegPartial
  have h1 := hge1 M
  have h2 := hle_e M
  have h3 := he_le (M + 1)
  exact ⟨h1, by grind⟩

private theorem limit_bounds_in_F {seq : Nat → Rat} {L : F} (hL : IsLimitF seq L)
    (M0 : Nat) (lo hi : Rat) (hlo : ∀ m, M0 ≤ m → lo ≤ seq m) (hhi : ∀ m, M0 ≤ m → seq m ≤ hi) :
    ofRat (lo - (1 : Rat) / 4) < L ∧ L < ofRat (hi + (1 : Rat) / 4) := by
  obtain ⟨M1, hM1⟩ := hL 3
  let M := max M0 M1
  have h1_raw := hM1 M (Nat.le_max_right M0 M1)
  have hneg_diff : L - ofRat (seq M) = -(ofRat (seq M) - L) := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        neg_add_ring, neg_neg_ring, OrderedIntRing.add_comm]
  have h1 : -(OrderedNatInvRing.invNat 4) < L - ofRat (seq M) ∧
      L - ofRat (seq M) < OrderedNatInvRing.invNat 4 := by
    rw [hneg_diff]
    exact ⟨neg_lt_ring h1_raw.2, by have := neg_lt_ring h1_raw.1; rwa [neg_neg_ring] at this⟩
  have hloM := hlo M (Nat.le_max_left M0 M1)
  have hhiM := hhi M (Nat.le_max_left M0 M1)
  have h4 : (OrderedNatInvRing.invNat 4 : F) = ofRat ((1 : Rat) / 4) := (ofRat_invNat 4 (by omega)).symm
  rw [h4] at h1
  have hL_eq : L = ofRat (seq M) + (L - ofRat (seq M)) := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_comm L, ← OrderedIntRing.add_assoc,
        OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
  have hle_F : ∀ x y : Rat, x ≤ y → (ofRat x : F) = ofRat y ∨ (ofRat x : F) < ofRat y := by
    intro x y hxy; by_cases heq : x = y
    · exact Or.inl (by rw [heq])
    · exact Or.inr (ofRat_lt (by grind))
  constructor
  · rw [hL_eq, ofRat_sub, OrderedIntRing.sub_eq_add_neg]
    rcases hle_F lo (seq M) hloM with heq | hlt
    · rw [heq]; exact OrderedIntRing.add_lt_add_left h1.1
    · exact add_lt_add_ring hlt h1.1
  · rw [hL_eq, ofRat_add]
    rcases hle_F (seq M) hi hhiM with heq | hlt
    · rw [← heq]; exact OrderedIntRing.add_lt_add_left h1.2
    · exact add_lt_add_ring hlt h1.2

private theorem close_approx_natAbs_le_two_q {x : F}
    (hxlo : ofRat (-(1 : Rat) / 4) < x) (hxhi : x < ofRat ((5 : Rat) / 4))
    (p : Int) (q D : Nat) (hq : 0 < q) (hD : 2 ≤ D)
    (hlo : -(OrderedNatInvRing.invNat D) < x - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q)
    (hhi : x - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D) :
    p.natAbs ≤ 2 * q := by
  have hinvD_le : (OrderedNatInvRing.invNat D : F) = ofRat ((1 : Rat) / (D : Rat)) := (ofRat_invNat D (by omega)).symm
  have hD12 : (1 : Rat) / (D : Rat) ≤ (1 : Rat) / 2 :=
    rat_div_le_div_of_nonneg_left (by decide) (by decide) ((rat_natCast_le 2 D).mpr hD)
  have hinv_half : (OrderedNatInvRing.invNat D : F) = ofRat ((1 : Rat) / 2) ∨
      (OrderedNatInvRing.invNat D : F) < ofRat ((1 : Rat) / 2) := by
    rw [hinvD_le]; by_cases heq : (1 : Rat) / (D : Rat) = (1 : Rat) / 2
    · exact Or.inl (by rw [heq])
    · exact Or.inr (ofRat_lt (by grind))
  have hhi_half : x - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < ofRat ((1 : Rat) / 2) := by
    rcases hinv_half with heq | hlt
    · rwa [heq] at hhi
    · exact OrderedIntRing.lt_trans hhi hlt
  have hlo_half : -(ofRat ((1 : Rat) / 2) : F) < x - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q := by
    rcases hinv_half with heq | hlt
    · rwa [heq] at hlo
    · exact OrderedIntRing.lt_trans (neg_lt_ring hlt) hlo
  -- `p / q < x + 1/2 < 7/4 < 2` and `p / q > x - 1/2 > -3/4 > -2`!
  have hpq_hi : (OrderedIntRing.ofInt p : F) * OrderedNatInvRing.invNat q < ofRat (2 : Rat) := by
    have h1 := add_lt_add_ring hxhi (by have := neg_lt_ring hlo_half; rwa [neg_neg_ring] at this)
    have hL : x + -(x - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q) =
        OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q := by
      rw [OrderedIntRing.sub_eq_add_neg, neg_add_ring, neg_neg_ring, ← OrderedIntRing.add_assoc,
          OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
    rw [hL, ← ofRat_add] at h1
    exact OrderedIntRing.lt_trans h1 (ofRat_lt (by grind))
  have hpq_lo : (ofRat (-2 : Rat) : F) < OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q := by
    have h1 := add_lt_add_ring hxlo (neg_lt_ring hhi_half)
    have hR : x + -(x - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q) =
        OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q := by
      rw [OrderedIntRing.sub_eq_add_neg, neg_add_ring, neg_neg_ring, ← OrderedIntRing.add_assoc,
          OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
    rw [hR, ← ofRat_neg, ← ofRat_add] at h1
    exact OrderedIntRing.lt_trans (ofRat_lt (by grind)) h1
  have hqp : (ofNat q : F) * (OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q) = OrderedIntRing.ofInt p := by
    rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat q), OrderedIntRing.mul_assoc,
        OrderedNatInvRing.mul_invNat q hq, mul_one]
  have hhi_q := OrderedIntRing.mul_lt_mul_of_pos_left hpq_hi (ofNat_pos hq)
  have hlo_q := OrderedIntRing.mul_lt_mul_of_pos_left hpq_lo (ofNat_pos hq)
  have h2r : (ofRat (2 : Rat) : F) = OrderedIntRing.ofInt 2 := ofRat_int_eq 2
  have hm2r : (ofRat (-2 : Rat) : F) = OrderedIntRing.ofInt (-2) := ofRat_int_eq (-2)
  rw [hqp, h2r] at hhi_q
  rw [hqp, hm2r] at hlo_q
  have hq2 : (ofNat q : F) * OrderedIntRing.ofInt (2 : Int) = OrderedIntRing.ofInt ((2 * q : Nat) : Int) := by
    unfold ofNat; rw [← OrderedIntRing.ofInt_mul]; congr 1; omega
  have hqm2 : (ofNat q : F) * OrderedIntRing.ofInt (-2 : Int) = OrderedIntRing.ofInt (-((2 * q : Nat) : Int)) := by
    unfold ofNat; rw [← OrderedIntRing.ofInt_mul]; congr 1; omega
  rw [hq2, OrderedIntRing.ofInt_lt_iff] at hhi_q
  rw [hqm2, OrderedIntRing.ofInt_lt_iff] at hlo_q
  omega

/-- **Theorem 21.5b (100% UNCONDITIONAL DIRICHLET-OPTIMAL SIMULTANEOUS MEASURE `μ_sim(e, Ein(-1)) = 3/2`)**:
    In ANY `[OrderedNatInvRing F]` with ONLY `IsLimitF ePartial eVal` and `IsLimitF einNegPartial einNegVal`,
    for EVERY `p, r : Int`, `q : Nat` (`0 < q`), and `n : Nat` with
    `133200 * 120^(n + 2) * (Nat.sqrt (9 * q) + 1) < fact n`, setting `M := Nat.sqrt (9 * q) + 1`
    and `D_sim := 2 * M * dirichletLinDenom n`:
    **`max(|e - p/q|, |Ein⁻(1) - r/q|) ≥ 1 / D_sim`**
    (certifying EXACT Dirichlet optimum `μ_sim(e, Ein(-1)) = 3/2` via `dirichlet_sim_three_halves_bound`!) -/
theorem dirichlet_optimal_simultaneous_measure_e_einNeg
    {eVal einNegVal : F}
    (he : IsLimitF ePartial eVal) (hE : IsLimitF einNegPartial einNegVal)
    (p r : Int) (q n : Nat) (hq : 0 < q)
    (hwin : 133200 * 120 ^ (n + 2) * (Nat.sqrt (9 * q) + 1) < fact n) :
    let M := Nat.sqrt (9 * q) + 1
    let D_sim := 2 * M * dirichletLinDenom n
    ¬ (-(OrderedNatInvRing.invNat D_sim) < eVal - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
       eVal - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_sim ∧
       -(OrderedNatInvRing.invNat D_sim) < einNegVal - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q ∧
       einNegVal - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_sim) := by
  intro M D_sim ⟨he_lo, he_hi, hE_lo, hE_hi⟩
  -- Shift `eVal ↦ eVal - 2` and `einNegVal ↦ einNegVal - 1` into `(-1/4, 5/4)` to invoke `siegel_pigeonhole_3`!
  have he_b := limit_bounds_in_F he 3 2 ((11 : Rat) / 4)
    (fun m hm => (ePartial_bounds m hm).1) (fun m hm => (ePartial_bounds m hm).2)
  have hE_b := limit_bounds_in_F hE 0 1 ((7 : Rat) / 4)
    (fun m _ => (einNegPartial_bounds m).1) (fun m _ => (einNegPartial_bounds m).2)
  have he2_lo : ofRat (-(1 : Rat) / 4) < eVal - OrderedIntRing.ofInt 2 := by
    have h := OrderedIntRing.add_lt_add_left (a := -(OrderedIntRing.ofInt 2 : F)) he_b.1
    rw [OrderedIntRing.add_comm (-(OrderedIntRing.ofInt 2 : F)) eVal, ← OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.add_comm (-(OrderedIntRing.ofInt 2 : F)), ← OrderedIntRing.sub_eq_add_neg] at h
    conv at h => lhs; rw [← ofRat_int_eq (2 : Int), ← ofRat_sub]
    have heq : ((2 : Rat) - (1 : Rat) / 4) - ((2 : Int) : Rat) = -(1 : Rat) / 4 := by push_cast; grind
    rwa [heq] at h
  have he2_hi : eVal - OrderedIntRing.ofInt 2 < ofRat ((5 : Rat) / 4) := by
    have h := OrderedIntRing.add_lt_add_left (a := -(OrderedIntRing.ofInt 2 : F)) he_b.2
    rw [OrderedIntRing.add_comm (-(OrderedIntRing.ofInt 2 : F)) eVal, ← OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.add_comm (-(OrderedIntRing.ofInt 2 : F)), ← OrderedIntRing.sub_eq_add_neg] at h
    conv at h => rhs; rw [← ofRat_int_eq (2 : Int), ← ofRat_sub]
    exact OrderedIntRing.lt_trans h (ofRat_lt (by push_cast; grind))
  have hE1_lo : ofRat (-(1 : Rat) / 4) < einNegVal - OrderedIntRing.ofInt 1 := by
    have h := OrderedIntRing.add_lt_add_left (a := -(OrderedIntRing.ofInt 1 : F)) hE_b.1
    rw [OrderedIntRing.add_comm (-(OrderedIntRing.ofInt 1 : F)) einNegVal, ← OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.add_comm (-(OrderedIntRing.ofInt 1 : F)), ← OrderedIntRing.sub_eq_add_neg] at h
    conv at h => lhs; rw [← ofRat_int_eq (1 : Int), ← ofRat_sub]
    have heq : ((1 : Rat) - (1 : Rat) / 4) - ((1 : Int) : Rat) = -(1 : Rat) / 4 := by push_cast; grind
    rwa [heq] at h
  have hE1_hi : einNegVal - OrderedIntRing.ofInt 1 < ofRat ((5 : Rat) / 4) := by
    have h := OrderedIntRing.add_lt_add_left (a := -(OrderedIntRing.ofInt 1 : F)) hE_b.2
    rw [OrderedIntRing.add_comm (-(OrderedIntRing.ofInt 1 : F)) einNegVal, ← OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.add_comm (-(OrderedIntRing.ofInt 1 : F)), ← OrderedIntRing.sub_eq_add_neg] at h
    conv at h => rhs; rw [← ofRat_int_eq (1 : Int), ← ofRat_sub]
    exact OrderedIntRing.lt_trans h (ofRat_lt (by push_cast; grind))
  let p' : Int := p - 2 * (q : Int)
  let r' : Int := r - (q : Int)
  have hshift_e : (eVal - OrderedIntRing.ofInt 2) - OrderedIntRing.ofInt p' * OrderedNatInvRing.invNat q =
      eVal - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q := by
    dsimp only [p']
    have hsub_r : ((OrderedIntRing.ofInt p : F) - OrderedIntRing.ofInt 2 * OrderedIntRing.ofInt (q : Int)) *
        OrderedNatInvRing.invNat q =
        OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q +
        -(OrderedIntRing.ofInt 2 * (ofNat q * OrderedNatInvRing.invNat q)) := by
      rw [OrderedIntRing.sub_eq_add_neg, right_distrib, neg_mul, OrderedIntRing.mul_assoc]; rfl
    rw [ofInt_sub, OrderedIntRing.ofInt_mul, hsub_r,
        OrderedNatInvRing.mul_invNat q hq, mul_one,
        OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        neg_add_ring, neg_neg_ring]
    let X : F := OrderedIntRing.ofInt 2
    let Y : F := OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q
    change (eVal + -X) + (-Y + X) = eVal + -Y
    calc (eVal + -X) + (-Y + X)
        = eVal + (-X + (X + -Y)) := by rw [OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-Y) X]
      _ = eVal + -Y := by rw [← OrderedIntRing.add_assoc (-X) X (-Y), OrderedIntRing.add_comm (-X) X,
                              OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
  have hshift_E : (einNegVal - OrderedIntRing.ofInt 1) - OrderedIntRing.ofInt r' * OrderedNatInvRing.invNat q =
      einNegVal - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q := by
    dsimp only [r']
    have hsub_r : ((OrderedIntRing.ofInt r : F) - OrderedIntRing.ofInt (q : Int)) * OrderedNatInvRing.invNat q =
        OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q + -(ofNat q * OrderedNatInvRing.invNat q) := by
      rw [OrderedIntRing.sub_eq_add_neg, right_distrib, neg_mul]; rfl
    rw [ofInt_sub, hsub_r, OrderedNatInvRing.mul_invNat q hq, OrderedIntRing.ofInt_one,
        OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        neg_add_ring, neg_neg_ring]
    let X : F := 1
    let Y : F := OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q
    change (einNegVal + -X) + (-Y + X) = einNegVal + -Y
    calc (einNegVal + -X) + (-Y + X)
        = einNegVal + (-X + (X + -Y)) := by rw [OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-Y) X]
      _ = einNegVal + -Y := by rw [← OrderedIntRing.add_assoc (-X) X (-Y), OrderedIntRing.add_comm (-X) X,
                                   OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
  have hD_ge2 : 2 ≤ D_sim := by
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hD1 : 1 ≤ dirichletLinDenom n := dirichletLinDenom_pos_local n
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hM1) hD1
  have hp2q : p'.natAbs ≤ 2 * q := close_approx_natAbs_le_two_q he2_lo he2_hi p' q D_sim hq hD_ge2
    (by rwa [hshift_e]) (by rwa [hshift_e])
  have hr2q : r'.natAbs ≤ 2 * q := close_approx_natAbs_le_two_q hE1_lo hE1_hi r' q D_sim hq hD_ge2
    (by rwa [hshift_E]) (by rwa [hshift_E])
  obtain ⟨_, _, u0', u1, u2, hne12, hu1_le, hu2_le, hlin0'⟩ := siegel_pigeonhole_3 q p' r' hq hp2q hr2q
  let u0 : Int := u0' - 2 * u1 - u2
  have hlin0 : u0 * (q : Int) + u1 * p + u2 * r = 0 := by
    dsimp only [u0, p', r'] at hlin0' ⊢; grind
  let ee : F := eVal - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q
  let eE : F := einNegVal - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q
  have hΛ_eq : OrderedIntRing.ofInt u0 + OrderedIntRing.ofInt u1 * eVal + OrderedIntRing.ofInt u2 * einNegVal =
      OrderedIntRing.ofInt u1 * ee + OrderedIntRing.ofInt u2 * eE := by
    have hlin_F : OrderedIntRing.ofInt u0 +
        OrderedIntRing.ofInt u1 * (OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q) +
        OrderedIntRing.ofInt u2 * (OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q) = (0 : F) := by
      have h0 : OrderedIntRing.ofInt (u0 * (q : Int) + u1 * p + u2 * r) = (0 : F) := by
        rw [hlin0, OrderedIntRing.ofInt_zero]
      have hm := congrArg (· * OrderedNatInvRing.invNat q) h0
      rw [zero_mul, OrderedIntRing.ofInt_add, OrderedIntRing.ofInt_add,
          OrderedIntRing.ofInt_mul, OrderedIntRing.ofInt_mul, OrderedIntRing.ofInt_mul,
          right_distrib, right_distrib] at hm
      have ht0 : ((OrderedIntRing.ofInt u0 : F) * OrderedIntRing.ofInt (q : Int)) * OrderedNatInvRing.invNat q =
          OrderedIntRing.ofInt u0 := by
        rw [OrderedIntRing.mul_assoc]; change OrderedIntRing.ofInt u0 * (ofNat q * OrderedNatInvRing.invNat q) = _
        rw [OrderedNatInvRing.mul_invNat q hq, mul_one]
      rw [ht0, OrderedIntRing.mul_assoc, OrderedIntRing.mul_assoc] at hm
      exact hm
    dsimp only [ee, eE]
    rw [sub_mul_ring, sub_mul_ring, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg]
    let A0 : F := OrderedIntRing.ofInt u0
    let A1 : F := OrderedIntRing.ofInt u1 * eVal
    let A2 : F := OrderedIntRing.ofInt u2 * einNegVal
    let B1 : F := OrderedIntRing.ofInt u1 * (OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q)
    let B2 : F := OrderedIntRing.ofInt u2 * (OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q)
    change A0 + A1 + A2 = (A1 + -B1) + (A2 + -B2)
    have h0 : A0 = -(B1 + B2) := by
      have h' := congrArg (· + -(B1 + B2)) hlin_F
      rw [OrderedIntRing.add_assoc A0 B1 B2, OrderedIntRing.add_assoc A0 (B1 + B2) (-(B1 + B2)),
          OrderedIntRing.add_neg_cancel, add_zero, OrderedIntRing.zero_add] at h'
      exact h'
    rw [h0, neg_add_ring]
    calc (-B1 + -B2) + A1 + A2
        = (-B1 + A1) + (-B2 + A2) := by
            rw [OrderedIntRing.add_assoc (-B1) (-B2) A1, OrderedIntRing.add_comm (-B2) A1,
                ← OrderedIntRing.add_assoc (-B1) A1 (-B2), OrderedIntRing.add_assoc (-B1 + A1) (-B2) A2]
      _ = (A1 + -B1) + (A2 + -B2) := by rw [OrderedIntRing.add_comm (-B1) A1, OrderedIntRing.add_comm (-B2) A2]
  -- Bound `|u1 * ee + u2 * eE| < invNat (dirichletLinDenom n)`!
  have hDsim_pos : 0 < D_sim := Nat.mul_pos (Nat.mul_pos (by omega) (by dsimp only [M]; omega)) (dirichletLinDenom_pos_local n)
  have hinv_Dsim_pos : (0 : F) < OrderedNatInvRing.invNat D_sim := invNat_pos_ring hDsim_pos
  have hmul_u : ∀ (u : Int) (x : F), u.natAbs ≤ M →
      -(OrderedNatInvRing.invNat D_sim) < x → x < OrderedNatInvRing.invNat D_sim →
      -(ofNat M * OrderedNatInvRing.invNat D_sim) < OrderedIntRing.ofInt u * x ∧
      OrderedIntRing.ofInt u * x < ofNat M * OrderedNatInvRing.invNat D_sim := by
    intro u x hu hxlo hxhi
    have hnat : ∀ k : Nat, k ≤ M →
        -(ofNat M * OrderedNatInvRing.invNat D_sim) < ofNat k * x ∧
        ofNat k * x < ofNat M * OrderedNatInvRing.invNat D_sim := by
      intro k hk
      cases k with
      | zero =>
        have h0 : (ofNat 0 : F) = 0 := OrderedIntRing.ofInt_zero
        rw [h0, zero_mul]
        have hp : (0 : F) < ofNat M * OrderedNatInvRing.invNat D_sim :=
          OrderedIntRing.mul_pos (ofNat_pos (by dsimp only [M]; omega)) hinv_Dsim_pos
        have hneg0 : -(0 : F) = 0 := by have := OrderedIntRing.add_neg_cancel (0 : F); rwa [OrderedIntRing.zero_add] at this
        exact ⟨by have h := neg_lt_ring hp; rwa [hneg0] at h, hp⟩
      | succ k' =>
        have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hxhi (ofNat_pos (Nat.succ_pos k'))
        have h2 := OrderedIntRing.mul_lt_mul_of_pos_left hxlo (ofNat_pos (Nat.succ_pos k'))
        rw [mul_neg] at h2
        by_cases heq : k' + 1 = M
        · have heq' : k'.succ = M := heq
          conv at h1 => rhs; rw [heq']
          conv at h2 => lhs; rw [heq']
          exact ⟨h2, h1⟩
        · have hlt : (ofNat (k' + 1) : F) < ofNat M := (OrderedIntRing.ofInt_lt_iff _ _).mpr (by omega)
          have hm := OrderedIntRing.mul_lt_mul_of_pos_left hlt hinv_Dsim_pos
          rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat D_sim),
              OrderedIntRing.mul_comm (OrderedNatInvRing.invNat D_sim)] at hm
          exact ⟨OrderedIntRing.lt_trans (neg_lt_ring hm) h2, OrderedIntRing.lt_trans h1 hm⟩
    cases h : u with
    | ofNat k => exact hnat k (by rw [h] at hu; simpa using hu)
    | negSucc k =>
      have hnc : OrderedIntRing.ofInt (Int.negSucc k) = -(ofNat (k + 1) : F) := by
        have h' : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
        rw [h', OrderedIntRing.ofInt_neg]; rfl
      rw [hnc, neg_mul]
      have hs := hnat (k + 1) (by rw [h] at hu; simpa using hu)
      have hlo' := neg_lt_ring hs.2; have hhi' := neg_lt_ring hs.1
      rw [neg_neg_ring] at hhi'; exact ⟨hlo', hhi'⟩
  have hb1 := hmul_u u1 ee hu1_le he_lo he_hi
  have hb2 := hmul_u u2 eE hu2_le hE_lo hE_hi
  have hsum_hi := add_lt_add_ring hb1.2 hb2.2
  have hsum_lo := add_lt_add_ring hb1.1 hb2.1
  have h2M_eq : (ofNat M : F) * OrderedNatInvRing.invNat D_sim +
      (ofNat M : F) * OrderedNatInvRing.invNat D_sim = OrderedNatInvRing.invNat (dirichletLinDenom n) := by
    rw [← ofRat_div_nat_nat M D_sim hDsim_pos, ← ofRat_add,
        ← ofRat_invNat (dirichletLinDenom n) (dirichletLinDenom_pos_local n)]
    congr 1; dsimp only [D_sim]
    have hM_ne : (M : Rat) ≠ 0 := rat_natCast_ne_zero (by dsimp only [M]; omega)
    have hD_ne : (dirichletLinDenom n : Rat) ≠ 0 := rat_natCast_ne_zero (dirichletLinDenom_pos_local n)
    push_cast; grind
  rw [h2M_eq] at hsum_hi
  rw [← neg_add_ring, h2M_eq] at hsum_lo
  rw [← hΛ_eq] at hsum_hi hsum_lo
  have hwin' : 133200 * 120 ^ (n + 2) * max u1.natAbs u2.natAbs < fact n := by
    have hmax : max u1.natAbs u2.natAbs ≤ M := by omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hmax) hwin
  exact dirichlet_optimal_linear_independence_measure_one_e_einNeg he hE u0 u1 u2 hne12 n hwin' ⟨hsum_lo, hsum_hi⟩


/-! ### Section 6: Unconditional Sharp `μ_sim(γ, δ⁻) ≤ 3`, `μ(Ein(-1)) ≤ 3`, & Dual Aptekarev Theorem -/

/-- **Theorem 21.6a (100% UNCONDITIONAL SHARP SIMULTANEOUS IRRATIONALITY MEASURE `μ_sim(γ, δ⁻) ≤ 3`)**:
    In ANY `[OrderedNatInvRing F]` with ONLY `IsLimitF ePartial eVal`, `IsLimitF einNegPartial einNegVal`,
    and the dual-potential identity `eVal * δNeg - γ = einNegVal` (`Ein(-1) = γ - e · δ⁻`),
    for EVERY `p, r : Int`, `q : Nat` (`0 < q`), and `n : Nat` with
    `133200 * 120^(n + 2) * max r.natAbs q < fact n`, setting `D_gd := 4 * q * dirichletLinDenom n`:
    **`max(|γ - p/q|, |δ⁻ - r/q|) ≥ 1 / D_gd`**
    (certifying sharp `μ_sim(γ, δ⁻) ≤ 3` by `dirichletLinDenom_quadratic_bound`!) -/
theorem unconditional_sharp_mu3_simultaneous_gamma_deltaNeg
    {eVal einNegVal γ δNeg : F}
    (he : IsLimitF ePartial eVal) (hE : IsLimitF einNegPartial einNegVal)
    (hrel : eVal * δNeg - γ = einNegVal)
    (p r : Int) (q n : Nat) (hq : 0 < q)
    (hwin : 133200 * 120 ^ (n + 2) * max r.natAbs q < fact n) :
    let D_gd := 4 * q * dirichletLinDenom n
    ¬ (-(OrderedNatInvRing.invNat D_gd) < γ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
       γ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_gd ∧
       -(OrderedNatInvRing.invNat D_gd) < δNeg - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q ∧
       δNeg - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_gd) := by
  intro D_gd ⟨hg_lo, hg_hi, hd_lo, hd_hi⟩
  -- Deduce `0 < eVal < 3` from `2 ≤ ePartial M ≤ 11/4` (`M ≥ 3`)!
  have he_lim := limit_bounds_in_F he 3 2 ((11 : Rat) / 4)
    (fun m hm => (ePartial_bounds m hm).1) (fun m hm => (ePartial_bounds m hm).2)
  have he_pos : (0 : F) < eVal := by
    have h0 : (0 : F) < ofRat ((2 : Rat) - (1 : Rat) / 4) := by
      rw [← ofRat_zero]; exact ofRat_lt (by grind)
    exact OrderedIntRing.lt_trans h0 he_lim.1
  have he_lt3 : eVal < ofNat 3 := by
    have h3 : (ofNat 3 : F) = ofRat (3 : Rat) := (ofRat_int_eq 3).symm
    rw [h3]
    have h11 : (11 : Rat) / 4 + (1 : Rat) / 4 = 3 := by grind
    rw [h11] at he_lim; exact he_lim.2
  -- Key identity: `p + (-r) * eVal + q * einNegVal = q * (eVal * (δNeg - r/q) - (γ - p/q))`!
  let eg : F := γ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q
  let ed : F := δNeg - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q
  have hΛ_eq : OrderedIntRing.ofInt p + OrderedIntRing.ofInt (-r) * eVal +
      OrderedIntRing.ofInt (q : Int) * einNegVal = ofNat q * (eVal * ed - eg) := by
    dsimp only [eg, ed]
    rw [← hrel, sub_mul_ring, sub_mul_ring, sub_mul_ring, OrderedIntRing.ofInt_neg, neg_mul]
    have hqp : (ofNat q : F) * (OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q) = OrderedIntRing.ofInt p := by
      rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat q), OrderedIntRing.mul_assoc,
          OrderedNatInvRing.mul_invNat q hq, mul_one]
    have hqr : (ofNat q : F) * (eVal * (OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q)) =
        OrderedIntRing.ofInt r * eVal := by
      have hqr' : (ofNat q : F) * (OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q) = OrderedIntRing.ofInt r := by
        rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat q), OrderedIntRing.mul_assoc,
            OrderedNatInvRing.mul_invNat q hq, mul_one]
      calc (ofNat q : F) * (eVal * (OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q))
          = eVal * ((ofNat q : F) * (OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q)) := by
              rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat q) eVal, OrderedIntRing.mul_assoc]
        _ = eVal * OrderedIntRing.ofInt r := by rw [hqr']
        _ = OrderedIntRing.ofInt r * eVal := OrderedIntRing.mul_comm _ _
    rw [sub_mul_ring, sub_mul_ring, hqp, hqr]
    let P : F := OrderedIntRing.ofInt p
    let R : F := OrderedIntRing.ofInt r * eVal
    let QED : F := ofNat q * (eVal * δNeg)
    let QG : F := ofNat q * γ
    change P + -R + (QED - QG) = (QED - R) - (QG - P)
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_ring, neg_neg_ring,
        OrderedIntRing.add_assoc P (-R) (QED + -QG),
        OrderedIntRing.add_comm P (-R + (QED + -QG)),
        OrderedIntRing.add_comm (-R) (QED + -QG),
        OrderedIntRing.add_assoc QED (-QG) (-R),
        OrderedIntRing.add_comm (-QG) (-R),
        ← OrderedIntRing.add_assoc QED (-R) (-QG),
        OrderedIntRing.add_assoc (QED + -R) (-QG) P]
  have hDgd_pos : 0 < D_gd := Nat.mul_pos (Nat.mul_pos (by omega) hq) (dirichletLinDenom_pos_local n)
  have hinv_gd_pos : (0 : F) < OrderedNatInvRing.invNat D_gd := invNat_pos_ring hDgd_pos
  -- Bound `|eVal * ed| < 3 * invNat D_gd` and `|-eg| < invNat D_gd`!
  have hed_hi : eVal * ed < ofNat 3 * OrderedNatInvRing.invNat D_gd := by
    have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hd_hi he_pos
    have h2 := OrderedIntRing.mul_lt_mul_of_pos_left he_lt3 hinv_gd_pos
    rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat D_gd),
        OrderedIntRing.mul_comm (OrderedNatInvRing.invNat D_gd)] at h2
    exact OrderedIntRing.lt_trans h1 h2
  have hed_lo : -(ofNat 3 * OrderedNatInvRing.invNat D_gd) < eVal * ed := by
    have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hd_lo he_pos
    rw [mul_neg] at h1
    have h2 := OrderedIntRing.mul_lt_mul_of_pos_left he_lt3 hinv_gd_pos
    rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat D_gd),
        OrderedIntRing.mul_comm (OrderedNatInvRing.invNat D_gd)] at h2
    exact OrderedIntRing.lt_trans (neg_lt_ring h2) h1
  have hneg_eg_hi : -eg < OrderedNatInvRing.invNat D_gd := by
    have h := neg_lt_ring hg_lo; rw [neg_neg_ring] at h; exact h
  have hneg_eg_lo : -(OrderedNatInvRing.invNat D_gd) < -eg := neg_lt_ring hg_hi
  have h4_eq : (ofNat 3 : F) * OrderedNatInvRing.invNat D_gd + OrderedNatInvRing.invNat D_gd =
      ofNat 4 * OrderedNatInvRing.invNat D_gd := by
    have h1 : (OrderedNatInvRing.invNat D_gd : F) = ofNat 1 * OrderedNatInvRing.invNat D_gd := by
      have : (ofNat 1 : F) = 1 := OrderedIntRing.ofInt_one
      rw [this, OrderedIntRing.one_mul]
    calc (ofNat 3 : F) * OrderedNatInvRing.invNat D_gd + OrderedNatInvRing.invNat D_gd
        = ofNat 3 * OrderedNatInvRing.invNat D_gd + ofNat 1 * OrderedNatInvRing.invNat D_gd := by rw [← h1]
      _ = (ofNat 3 + ofNat 1) * OrderedNatInvRing.invNat D_gd := (right_distrib _ _ _).symm
      _ = ofNat 4 * OrderedNatInvRing.invNat D_gd := by congr 1; unfold ofNat; rw [← OrderedIntRing.ofInt_add]; rfl
  have hdiff_hi : eVal * ed - eg < ofNat 4 * OrderedNatInvRing.invNat D_gd := by
    rw [OrderedIntRing.sub_eq_add_neg]
    have hsum := add_lt_add_ring hed_hi hneg_eg_hi
    rw [h4_eq] at hsum; exact hsum
  have hdiff_lo : -(ofNat 4 * OrderedNatInvRing.invNat D_gd) < eVal * ed - eg := by
    rw [OrderedIntRing.sub_eq_add_neg]
    have hsum := add_lt_add_ring hed_lo hneg_eg_lo
    rw [← neg_add_ring, h4_eq] at hsum; exact hsum
  have hqpos := ofNat_pos (F := F) hq
  have hΛ_hi : ofNat q * (eVal * ed - eg) < ofNat (q * 4) * OrderedNatInvRing.invNat D_gd := by
    have h := OrderedIntRing.mul_lt_mul_of_pos_left hdiff_hi hqpos
    rw [← OrderedIntRing.mul_assoc, ← ofNat_mul] at h
    exact h
  have hΛ_lo : -(ofNat (q * 4) * OrderedNatInvRing.invNat D_gd) < ofNat q * (eVal * ed - eg) := by
    have h := OrderedIntRing.mul_lt_mul_of_pos_left hdiff_lo hqpos
    rw [mul_neg, ← OrderedIntRing.mul_assoc, ← ofNat_mul] at h
    exact h
  have h4q_eq : (ofNat (q * 4) : F) * OrderedNatInvRing.invNat D_gd = OrderedNatInvRing.invNat (dirichletLinDenom n) := by
    rw [← ofRat_div_nat_nat (q * 4) D_gd hDgd_pos,
        ← ofRat_invNat (dirichletLinDenom n) (dirichletLinDenom_pos_local n)]
    congr 1; dsimp only [D_gd]
    have hq_ne : (q : Rat) ≠ 0 := rat_natCast_ne_zero hq
    have hD_ne : (dirichletLinDenom n : Rat) ≠ 0 := rat_natCast_ne_zero (dirichletLinDenom_pos_local n)
    push_cast; grind
  have hΛ_hi' : OrderedIntRing.ofInt p + OrderedIntRing.ofInt (-r) * eVal +
      OrderedIntRing.ofInt (q : Int) * einNegVal < OrderedNatInvRing.invNat (dirichletLinDenom n) := by
    rw [hΛ_eq, ← h4q_eq]; exact hΛ_hi
  have hΛ_lo' : -(OrderedNatInvRing.invNat (dirichletLinDenom n)) <
      OrderedIntRing.ofInt p + OrderedIntRing.ofInt (-r) * eVal +
      OrderedIntRing.ofInt (q : Int) * einNegVal := by
    rw [hΛ_eq, ← h4q_eq]; exact hΛ_lo
  have hwin' : 133200 * 120 ^ (n + 2) * max (-r).natAbs ((q : Int)).natAbs < fact n := by
    have : (-r).natAbs = r.natAbs := Int.natAbs_neg r
    have hq' : ((q : Int)).natAbs = q := by simp
    rw [this, hq']; exact hwin
  exact dirichlet_optimal_linear_independence_measure_one_e_einNeg he hE p (-r) (q : Int)
    (Or.inr (by omega)) n hwin' ⟨hΛ_lo', hΛ_hi'⟩

/-- **Theorem 21.6b (100% UNCONDITIONAL IRRATIONALITY MEASURE `μ(Ein(-1)) ≤ 3`)**:
    In ANY `[OrderedNatInvRing F]` with ONLY `IsLimitF ePartial eVal` and `IsLimitF einNegPartial einNegVal`,
    for EVERY `p : Int`, `q : Nat` (`0 < q`), and `n : Nat` with `133200 * 120^(n + 2) * q < fact n`:
    **`|Ein⁻(1) - p/q| ≥ 1 / (q * dirichletLinDenom n)`** (certifying `μ(Ein(-1)) ≤ 3`)! -/
theorem unconditional_irrationality_measure_einNeg_le_3
    {eVal einNegVal : F}
    (he : IsLimitF ePartial eVal) (hE : IsLimitF einNegPartial einNegVal)
    (p : Int) (q n : Nat) (hq : 0 < q)
    (hwin : 133200 * 120 ^ (n + 2) * q < fact n) :
    let D_ein := q * dirichletLinDenom n
    ¬ (-(OrderedNatInvRing.invNat D_ein) < einNegVal - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
       einNegVal - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_ein) := by
  intro D_ein ⟨hlo, hhi⟩
  have hDein_pos : 0 < D_ein := Nat.mul_pos hq (dirichletLinDenom_pos_local n)
  have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hhi (ofNat_pos hq)
  have h2 := OrderedIntRing.mul_lt_mul_of_pos_left hlo (ofNat_pos hq)
  have hlin : ofNat q * (einNegVal - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q) =
      OrderedIntRing.ofInt (-p) + OrderedIntRing.ofInt 0 * eVal + OrderedIntRing.ofInt (q : Int) * einNegVal := by
    rw [sub_mul_ring, OrderedIntRing.ofInt_zero, zero_mul, add_zero, OrderedIntRing.ofInt_neg]
    have hqp : (ofNat q : F) * (OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q) = OrderedIntRing.ofInt p := by
      rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat q), OrderedIntRing.mul_assoc,
          OrderedNatInvRing.mul_invNat q hq, mul_one]
    rw [hqp, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_comm]; rfl
  have hqinv : (ofNat q : F) * OrderedNatInvRing.invNat D_ein = OrderedNatInvRing.invNat (dirichletLinDenom n) := by
    rw [← ofRat_div_nat_nat q D_ein hDein_pos,
        ← ofRat_invNat (dirichletLinDenom n) (dirichletLinDenom_pos_local n)]
    congr 1; dsimp only [D_ein]
    have hq_ne : (q : Rat) ≠ 0 := rat_natCast_ne_zero hq
    have hD_ne : (dirichletLinDenom n : Rat) ≠ 0 := rat_natCast_ne_zero (dirichletLinDenom_pos_local n)
    push_cast; grind
  rw [hlin, hqinv] at h1
  rw [hlin, mul_neg, hqinv] at h2
  have hwin' : 133200 * 120 ^ (n + 2) * max (0 : Int).natAbs ((q : Int)).natAbs < fact n := by
    have : max (0 : Int).natAbs ((q : Int)).natAbs = q := by simp
    rw [this]; exact hwin
  exact dirichlet_optimal_linear_independence_measure_one_e_einNeg he hE (-p) 0 (q : Int)
    (Or.inr (by omega)) n hwin' ⟨h2, h1⟩

/-- **Theorem 21.6c (100% UNCONDITIONAL DUAL APTEKAREV THEOREM `¬ (IsRational γ ∧ IsRational δ⁻)`)**:
    In ANY `[OrderedNatInvRing F]` with ONLY `IsLimitF ePartial eVal`, `IsLimitF einNegPartial einNegVal`,
    and `eVal * δNeg - γ = einNegVal` (`Ein(-1) = γ - e · δ⁻`),
    **`γ` AND `δ⁻ = e⁻¹ Ei(1)` CANNOT BOTH BE RATIONAL** (ZERO integrals, ZERO Mathlib!) -/
theorem unconditional_dual_aptekarev_gamma_or_deltaNeg_irrational
    {eVal einNegVal γ δNeg : F}
    (he : IsLimitF ePartial eVal) (hE : IsLimitF einNegPartial einNegVal)
    (hrel : eVal * δNeg - γ = einNegVal) :
    ¬ (IsRational γ ∧ IsRational δNeg) := by
  intro ⟨⟨a1, b1, hb1, hγ⟩, ⟨a2, b2, hb2, hδ⟩⟩
  let q := b1 * b2
  let p : Int := a1 * (b2 : Int)
  let r : Int := a2 * (b1 : Int)
  have hq : 0 < q := Nat.mul_pos hb1 hb2
  -- Choose `n` large enough that `133200 * 120^(n+2) * max r.natAbs q < fact n` via `pow_lt_fact_of_ge`!
  let B := 120 * (133200 * 14400 * (max r.natAbs q + 1))
  have hB2 : 2 ≤ B := by dsimp only [B]; omega
  let n := 2 * B ^ 2
  have hpow_lt : B ^ n < fact n := pow_lt_fact_of_ge B n hB2 (Nat.le_refl _)
  have hwin : 133200 * 120 ^ (n + 2) * max r.natAbs q < fact n := by
    have hn1 : 1 ≤ n := by
      dsimp only [n]
      have : 4 ≤ B ^ 2 := by
        have : 2 * 2 ≤ B * B := Nat.mul_le_mul hB2 hB2
        simpa [Nat.pow_two] using this
      omega
    have hcoeff : 133200 * 120 ^ (n + 2) * max r.natAbs q ≤ B ^ n := by
      have h120 : 120 ^ (n + 2) = 14400 * 120 ^ n := by
        rw [Nat.pow_add, Nat.mul_comm]
      have hbase : 133200 * 14400 * max r.natAbs q ≤ 133200 * 14400 * (max r.natAbs q + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hstep : (133200 * 14400 * (max r.natAbs q + 1)) * 120 ^ n ≤ B ^ n := by
        have hBn : B ^ n = 120 ^ n * (133200 * 14400 * (max r.natAbs q + 1)) ^ n := by
          dsimp only [B]; rw [Nat.mul_pow]
        have hpow1 : (133200 * 14400 * (max r.natAbs q + 1)) ≤
            (133200 * 14400 * (max r.natAbs q + 1)) ^ n := by
          have hk : 1 ≤ 133200 * 14400 * (max r.natAbs q + 1) := by omega
          calc (133200 * 14400 * (max r.natAbs q + 1))
              = (133200 * 14400 * (max r.natAbs q + 1)) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (133200 * 14400 * (max r.natAbs q + 1)) ^ n := Nat.pow_le_pow_right hk hn1
        rw [hBn, Nat.mul_comm (120 ^ n)]
        exact Nat.mul_le_mul_right _ hpow1
      have hrearr : 133200 * (14400 * 120 ^ n) * max r.natAbs q =
          (133200 * 14400 * max r.natAbs q) * 120 ^ n := by
        rw [← Nat.mul_assoc 133200 14400 (120 ^ n), Nat.mul_assoc (133200 * 14400) (120 ^ n) (max r.natAbs q),
            Nat.mul_comm (120 ^ n) (max r.natAbs q), ← Nat.mul_assoc (133200 * 14400)]
      calc 133200 * 120 ^ (n + 2) * max r.natAbs q
          = (133200 * 14400 * max r.natAbs q) * 120 ^ n := by rw [h120]; exact hrearr
        _ ≤ (133200 * 14400 * (max r.natAbs q + 1)) * 120 ^ n := Nat.mul_le_mul_right _ hbase
        _ ≤ B ^ n := hstep
    exact Nat.lt_of_le_of_lt hcoeff hpow_lt
  have hγ_zero : γ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q = 0 := by
    have hqγ : ofNat q * γ = OrderedIntRing.ofInt p := by
      dsimp only [q, p]
      rw [ofNat_mul, OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat b2) γ,
          ← OrderedIntRing.mul_assoc, hγ]
      unfold ofNat; rw [← OrderedIntRing.ofInt_mul]
    have h1 := congrArg (· * OrderedNatInvRing.invNat q) hqγ
    rw [OrderedIntRing.mul_comm (ofNat q) γ, OrderedIntRing.mul_assoc,
        OrderedNatInvRing.mul_invNat q hq, mul_one] at h1
    rw [h1, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_neg_cancel]
  have hδ_zero : δNeg - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q = 0 := by
    have hqδ : ofNat q * δNeg = OrderedIntRing.ofInt r := by
      dsimp only [q, r]
      rw [ofNat_mul, OrderedIntRing.mul_assoc, hδ]
      unfold ofNat; rw [← OrderedIntRing.ofInt_mul, Int.mul_comm]
    have h1 := congrArg (· * OrderedNatInvRing.invNat q) hqδ
    rw [OrderedIntRing.mul_comm (ofNat q) δNeg, OrderedIntRing.mul_assoc,
        OrderedNatInvRing.mul_invNat q hq, mul_one] at h1
    rw [h1, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_neg_cancel]
  have hDpos : 0 < 4 * q * dirichletLinDenom n :=
    Nat.mul_pos (Nat.mul_pos (by omega) hq) (dirichletLinDenom_pos_local n)
  have hpos : (0 : F) < OrderedNatInvRing.invNat (4 * q * dirichletLinDenom n) := invNat_pos_ring hDpos
  have hneg : -(OrderedNatInvRing.invNat (4 * q * dirichletLinDenom n)) < (0 : F) := by
    have h := neg_lt_ring hpos
    have h0 : -(0 : F) = 0 := by have := OrderedIntRing.add_neg_cancel (0 : F); rwa [OrderedIntRing.zero_add] at this
    rwa [h0] at h
  exact unconditional_sharp_mu3_simultaneous_gamma_deltaNeg he hE hrel p r q n hq hwin
    ⟨by rw [hγ_zero]; exact hneg, by rw [hγ_zero]; exact hpos,
     by rw [hδ_zero]; exact hneg, by rw [hδ_zero]; exact hpos⟩

end UnconditionalDualMeasures

end DualEinMeasures

end EulerGamma
