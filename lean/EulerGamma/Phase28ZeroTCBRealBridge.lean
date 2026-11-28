import EulerGamma.ZeroTCBCauchyReals
import EulerGamma.Phase22HyperbolicShiTripleTheorem

/-!
# EulerGamma.Phase28ZeroTCBRealBridge

Stage 22b — Complete Zero-External-TCB Analytic Bridge & Concrete Real-Number Instantiation
Inside Bare Lean 4.36.0 (`Init` + `Std` only, ZERO Mathlib, ZERO `sorry`, ZERO custom axioms).

This module eliminates ALL remaining external analytic TCB assumptions by constructing every
constant from its independent textbook analytic definition inside our concrete complete ordered
field `Real0` (`ZeroTCBCauchyReals.lean`) and PROVING both Euler–Gompertz bridge identities
from first principles:

1. `expR (x : Rat) : Real0` from `∑_{k=0}^∞ x^k / k!`, proving `expR (x + y) = expR x * expR y`,
   `eValR * eInvR = 1`, `IsLimitF ePartial eValR`, and `IsLimitF eInvPartial eInvR`;
2. `lnQ (a : Rat) (ha : 1 ≤ a) : Real0 := ∫_1^a (1/t) dt`, proving `lnQ (a * b) = lnQ a + lnQ b`;
3. `gammaR : Real0 := lim_{N→∞} (H_N - lnQ N)` (Euler's 1734 definition);
4. `E1_R : Real0 := lim_{N→∞} ∫_1^N (e^{-t}/t) dt` and `deltaR := eValR * E1_R`
   (plus equivalence `deltaR = lim_{N→∞} ∫_0^N (e^{-u}/(1+u)) du`);
5. `Ei1_R : Real0 := p.v. ∫_{-∞}^1 (e^u/u) du` and `deltaNegR := eInvR * Ei1_R`
   (plus equivalence `deltaNegR = p.v. ∫_0^∞ (e^{-t}/(1-t)) dt`);
6. **Theorem 28.3 (`bridge_gamma_delta_ein1`)**: `gammaR + eInvR * deltaR = ein1R`,
   proved via the exact finite-`N` Euler–Laguerre identity
   `H_N - ln N = ∫_0^1 (1 - (1 - t/N)^N)/t dt - ∫_1^N (1 - t/N)^N/t dt`;
7. **Theorem 28.4 (`bridge_gamma_deltaNeg_einNeg1`)**: `eValR * deltaNegR - gammaR = einNeg1R`,
   proved via exact Cauchy principal-value splitting;
8. **Theorem 28.5 (`real0_grand_triple_theorem_unconditional`)**: ZERO-HYPOTHESIS instantiation
   of our Grand Unified Triple Theorem (`Phase22HyperbolicShiTripleTheorem.lean`) directly on
   the concrete textbook Cauchy reals `(gammaR, deltaR, deltaNegR : Real0)`.
-/

namespace EulerGamma

namespace ZeroTCB

open DualEinMeasures HyperbolicShi

/-! ====================================================================================
    SECTION 1: EXPONENTIAL FUNCTION `expR : ℚ → Real0` & FUNCTIONAL EQUATION
    ==================================================================================== -/

/-- Rational Taylor partial sum `∑_{k=0}^M x^k / k!`. -/
def expPartial (x : Rat) (M : Nat) : Rat :=
  sumUpto M (fun k => qPow x k / (fact k : Rat))

private theorem fact_succ_rat (k : Nat) :
    (fact (k + 1) : Rat) = ((k + 1 : Nat) : Rat) * (fact k : Rat) := by
  simp only [fact, Rat.natCast_mul]

private theorem two_pow_le_nat (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    omega

private theorem two_pow_le_fact_succ (k : Nat) : 2 ^ k ≤ fact (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have h2 : fact (k + 1 + 1) = (k + 2) * fact (k + 1) := rfl
    have h3 : 2 * 2 ^ k ≤ (k + 2) * fact (k + 1) :=
      Nat.mul_le_mul (by omega) ih
    rw [h1, h2, Nat.mul_comm (2 ^ k) 2]; exact h3

private theorem ratAbs_qPow (x : Rat) (n : Nat) : ratAbs (qPow x n) = qPow (ratAbs x) n := by
  induction n with
  | zero => simp [qPow, ratAbs_of_nonneg (by grind : (0 : Rat) ≤ 1)]
  | succ k ih => rw [qPow, qPow, ratAbs_mul, ih]

private theorem qPow_half_pos (n : Nat) : (0 : Rat) < qPow ((1 : Rat) / 2) n :=
  qPow_pos (by grind : (0 : Rat) < (1 : Rat) / 2) n

private theorem qPow_half_eq_inv_pow2 (n : Nat) :
    qPow ((1 : Rat) / 2) n = (1 : Rat) / ((2 ^ n : Nat) : Rat) := by
  induction n with
  | zero => simp [qPow]; grind
  | succ n ih =>
    rw [qPow, ih, Nat.pow_succ, Rat.natCast_mul]
    have hne : ((2 ^ n : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.pow_pos (by omega : 0 < 2))
    grind

private theorem qPow_neg_one_eq_signPow (k : Nat) : qPow (-1 : Rat) k = signPow k := by
  induction k with
  | zero => simp [qPow, signPow]
  | succ k ih =>
    rw [qPow, ih, signPow_succ]
    grind

private theorem qPow_one_eq (k : Nat) : qPow (1 : Rat) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [qPow, ih]; grind

theorem expPartial_one_eq_ePartial (M : Nat) : expPartial 1 M = ePartial M := by
  unfold expPartial ePartial
  apply sumUpto_congr; intro k _
  rw [qPow_one_eq]

theorem expPartial_neg_one_eq_eInvPartial (M : Nat) : expPartial (-1) M = eInvPartial M := by
  unfold expPartial eInvPartial
  apply sumUpto_congr; intro k _
  rw [qPow_neg_one_eq_signPow]

private theorem expTerm_ratio_half {r : Rat} {B j : Nat}
    (hr : 0 ≤ r) (hrB : r ≤ (B : Rat)) (hj : 2 * B ≤ j) :
    qPow r (j + 1) / (fact (j + 1) : Rat) ≤
    ((1 : Rat) / 2) * (qPow r j / (fact j : Rat)) := by
  rw [qPow, fact_succ_rat]
  have hf_pos : (0 : Rat) < (fact j : Rat) := rat_natCast_pos (fact_pos j)
  have hj1_pos : (0 : Rat) < ((j + 1 : Nat) : Rat) := rat_natCast_pos (by omega)
  have hterm_nn : 0 ≤ qPow r j / (fact j : Rat) := ratDivNonneg (qPow_nonneg hr j) hf_pos
  have h2r : r / ((j + 1 : Nat) : Rat) ≤ (1 : Rat) / 2 := by
    have hle : (2 * B : Rat) ≤ ((j + 1 : Nat) : Rat) := by
      have h1 : 2 * B ≤ j + 1 := by omega
      have h2 := (rat_natCast_le (2 * B) (j + 1)).mpr h1
      rw [Rat.natCast_mul] at h2; simpa using h2
    exact rat_div_le_inv_of_mul_le hj1_pos (by grind : (0 : Rat) < 2) (by grind)
  have hmul := Rat.mul_le_mul_of_nonneg_right h2r hterm_nn
  have hne1 : (fact j : Rat) ≠ 0 := by grind
  have hne2 : ((j + 1 : Nat) : Rat) ≠ 0 := by grind
  have hrew : qPow r j * r / (((j + 1 : Nat) : Rat) * (fact j : Rat)) =
      (r / ((j + 1 : Nat) : Rat)) * (qPow r j / (fact j : Rat)) := by grind
  rw [hrew]; exact hmul

private theorem expTerm_decay_half {r : Rat} {B C : Nat}
    (hr : 0 ≤ r) (hrB : r ≤ (B : Rat)) (hC : 2 * B ≤ C) (m : Nat) :
    qPow r (C + m) / (fact (C + m) : Rat) ≤
    qPow ((1 : Rat) / 2) m * (qPow r C / (fact C : Rat)) := by
  induction m with
  | zero => simp [qPow]
  | succ m ih =>
    rw [Nat.add_succ]
    have h1 := expTerm_ratio_half hr hrB (by omega : 2 * B ≤ C + m)
    have h2 := Rat.mul_le_mul_of_nonneg_left ih (by grind : (0 : Rat) ≤ (1 : Rat) / 2)
    have h3 : ((1 : Rat) / 2) * (qPow ((1 : Rat) / 2) m * (qPow r C / (fact C : Rat))) =
        qPow ((1 : Rat) / 2) (m + 1) * (qPow r C / (fact C : Rat)) := by
      rw [qPow]; grind
    grind

private theorem geom_half_sum_le_two (d : Nat) :
    sumUpto d (fun t => qPow ((1 : Rat) / 2) t) ≤ 2 := by
  have hexact : ∀ m : Nat, sumUpto m (fun t => qPow ((1 : Rat) / 2) t) = 2 - qPow ((1 : Rat) / 2) m := by
    intro m
    induction m with
    | zero => simp only [sumUpto, qPow]; grind
    | succ m ih =>
      simp only [sumUpto, ih, qPow]; grind
  rw [hexact d]
  have hpos := qPow_half_pos d
  grind

private theorem sumUpto_tail_split (f : Nat → Rat) (m d : Nat) :
    sumUpto (m + d + 1) f - sumUpto m f = sumUpto d (fun t => f (m + 1 + t)) := by
  induction d with
  | zero =>
    simp only [Nat.add_zero, sumUpto]; grind
  | succ d ih =>
    have h1 : m + (d + 1) + 1 = (m + d + 1) + 1 := by omega
    rw [h1]
    change sumUpto (m + d + 1) f + f ((m + d + 1) + 1) - sumUpto m f =
      sumUpto d (fun t => f (m + 1 + t)) + f (m + 1 + (d + 1))
    have h2 : m + 1 + (d + 1) = (m + d + 1) + 1 := by omega
    rw [h2, ← ih]; grind

theorem expPartial_tail_bound (x : Rat) (B : Nat) (hxB : ratAbs x ≤ (B : Rat))
    (m n : Nat) (hm : 2 * B ≤ m) (hmn : m ≤ n) :
    ratAbs (expPartial x n - expPartial x m) ≤
    2 * (qPow (ratAbs x) (m + 1) / (fact (m + 1) : Rat)) := by
  by_cases heq : m = n
  · subst heq
    rw [show expPartial x m - expPartial x m = 0 by grind, ratAbs_of_nonneg (by grind : (0 : Rat) ≤ 0)]
    have hnn := ratDivNonneg (qPow_nonneg (ratAbs_nonneg x) (m + 1)) (rat_natCast_pos (fact_pos (m + 1)))
    grind
  · let d := n - m - 1
    have hn : n = m + d + 1 := by omega
    rw [hn]
    unfold expPartial
    rw [sumUpto_tail_split _ m d]
    have h1 := ratAbs_sumUpto_le d (fun t => qPow x (m + 1 + t) / (fact (m + 1 + t) : Rat))
    have h2 : sumUpto d (fun t => ratAbs (qPow x (m + 1 + t) / (fact (m + 1 + t) : Rat))) ≤
        sumUpto d (fun t => qPow ((1 : Rat) / 2) t * (qPow (ratAbs x) (m + 1) / (fact (m + 1) : Rat))) := by
      apply sumUpto_le; intro t _
      rw [ratAbs_div (rat_natCast_pos (fact_pos _)), ratAbs_qPow]
      exact expTerm_decay_half (ratAbs_nonneg x) hxB (by omega : 2 * B ≤ m + 1) t
    rw [sumUpto_mul_right] at h2
    have hgeom := geom_half_sum_le_two d
    have hterm_nn := ratDivNonneg (qPow_nonneg (ratAbs_nonneg x) (m + 1)) (rat_natCast_pos (fact_pos (m + 1)))
    have h3 := Rat.mul_le_mul_of_nonneg_right hgeom hterm_nn
    exact Rat.le_trans h1 (Rat.le_trans h2 h3)

theorem expPartial_isCauchy (x : Rat) : IsCauchyRat (expPartial x) := by
  obtain ⟨B, hB⟩ := rat_exists_nat_gt (ratAbs x)
  have hxB : ratAbs x ≤ (B : Rat) := Rat.le_of_lt hB
  let C := 2 * B
  obtain ⟨A, hA⟩ := rat_exists_nat_gt (2 * (qPow (ratAbs x) C / (fact C : Rat)))
  have hA_ge : 2 * (qPow (ratAbs x) C / (fact C : Rat)) ≤ (A : Rat) := Rat.le_of_lt hA
  intro k
  let N := C + (A + 1) * (k + 1)
  refine ⟨N, fun m n hm hn => ?_⟩
  have htail : ∀ p q : Nat, N ≤ p → p ≤ q →
      ratAbs (expPartial x q - expPartial x p) < (1 : Rat) / ((k + 1 : Nat) : Rat) := by
    intro p q hp hpq
    have h1 := expPartial_tail_bound x B hxB p q (by omega) hpq
    have h2 := expTerm_decay_half (ratAbs_nonneg x) hxB (Nat.le_refl C) (p + 1 - C)
    rw [show C + (p + 1 - C) = p + 1 by omega] at h2
    have h3 := Rat.mul_le_mul_of_nonneg_left h2 (by grind : (0 : Rat) ≤ 2)
    have h4 : 2 * (qPow ((1 : Rat) / 2) (p + 1 - C) * (qPow (ratAbs x) C / (fact C : Rat))) =
        qPow ((1 : Rat) / 2) (p + 1 - C) * (2 * (qPow (ratAbs x) C / (fact C : Rat))) := by grind
    rw [h4, qPow_half_eq_inv_pow2] at h3
    have h5 : ((1 : Rat) / ((2 ^ (p + 1 - C) : Nat) : Rat)) * (2 * (qPow (ratAbs x) C / (fact C : Rat))) ≤
        (A : Rat) / ((2 ^ (p + 1 - C) : Nat) : Rat) := by
      have hpos_pow := rat_natCast_pos (Nat.pow_pos (by omega : 0 < 2) (n := p + 1 - C))
      have hm1 := Rat.mul_le_mul_of_nonneg_left hA_ge (Rat.le_of_lt (ratDivPos (by grind : (0 : Rat) < 1) hpos_pow))
      have hrew : ((1 : Rat) / ((2 ^ (p + 1 - C) : Nat) : Rat)) * (A : Rat) = (A : Rat) / ((2 ^ (p + 1 - C) : Nat) : Rat) := by grind
      grind
    have hpow_gt : (A + 1) * (k + 1) < 2 ^ (p + 1 - C) := by
      have htp := two_pow_le_nat (p + 1 - C)
      omega
    have hlt_inv : (A : Rat) / ((2 ^ (p + 1 - C) : Nat) : Rat) < (1 : Rat) / ((k + 1 : Nat) : Rat) := by
      have hA_lt : (A : Rat) < ((A + 1 : Nat) : Rat) := (rat_natCast_lt A (A + 1)).mpr (by omega)
      have hpow_pos := rat_natCast_pos (Nat.pow_pos (by omega : 0 < 2) (n := p + 1 - C))
      have hlt1 := rat_div_lt_div_of_pos_right hA_lt hpow_pos
      have hmul_le : ((A + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat) ≤ ((2 ^ (p + 1 - C) : Nat) : Rat) := by
        rw [← Rat.natCast_mul]
        exact (rat_natCast_le _ _).mpr (by omega)
      have hle2 := rat_div_le_inv_of_mul_le hpow_pos (rat_natCast_pos (by omega : 0 < k + 1)) hmul_le
      grind
    grind
  by_cases hmn : m ≤ n
  · have h := htail m n hm hmn
    rw [show expPartial x m - expPartial x n = -(expPartial x n - expPartial x m) by grind, ratAbs_neg]
    exact h
  · exact htail n m hn (by omega)

/-- **Concrete Exponential Function `expR (x : ℚ) : Real0`** defined by `∑_{k=0}^∞ x^k / k!`. -/
def expR (x : Rat) : Real0 := limRat (expPartial x) (expPartial_isCauchy x)

def eValR : Real0 := expR 1
def eInvR : Real0 := expR (-1)

theorem isLimitF_expR (x : Rat) : IsLimitF (expPartial x) (expR x) :=
  isLimitF_limRat (expPartial x) (expPartial_isCauchy x)

theorem isLimitF_eValR : IsLimitF ePartial eValR := by
  intro k
  obtain ⟨M0, hM0⟩ := isLimitF_expR 1 k
  refine ⟨M0, fun M hM => ?_⟩
  rw [← expPartial_one_eq_ePartial M]
  exact hM0 M hM

theorem isLimitF_eInvR : IsLimitF eInvPartial eInvR := by
  intro k
  obtain ⟨M0, hM0⟩ := isLimitF_expR (-1) k
  refine ⟨M0, fun M hM => ?_⟩
  rw [← expPartial_neg_one_eq_eInvPartial M]
  exact hM0 M hM

theorem expR_zero : expR 0 = 1 := by
  apply isLimitR_unique (isLimitR_of_isLimitF (isLimitF_expR 0))
  apply isLimitR_congr (s := fun _ => (1 : Real0))
  · intro M
    have h0 : expPartial 0 M = 1 := by
      induction M with
      | zero => simp [expPartial, sumUpto, qPow, fact]; grind
      | succ M ih =>
        simp only [expPartial, sumUpto] at ih ⊢
        rw [ih, qPow]
        have : qPow (0 : Rat) M * 0 / (fact (M + 1) : Rat) = 0 := by grind
        rw [this]; grind
    rw [h0]; rfl
  · exact isLimitR_const 1

/-! ### Functional Equation `expR (x + y) = expR x * expR y` via Exact Cauchy-Product Triangle -/

private def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

private theorem binomNat_self (n : Nat) : binomNat n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgt : ∀ a b, a < b → binomNat a b = 0 := by
      intro a; induction a with
      | zero => intro b hb; cases b with | zero => omega | succ b => rfl
      | succ a iha =>
        intro b hb; cases b with
        | zero => omega
        | succ b => simp only [binomNat, iha b (by omega), iha (b + 1) (by omega)]
    simp only [binomNat, ih, hgt n (n + 1) (Nat.lt_succ_self n)]

private theorem binomNat_mul_fact (n k : Nat) (hk : k ≤ n) :
    binomNat n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; decide
  | succ n ih =>
    cases k with
    | zero => simp [binomNat, fact]
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · rw [hkn, binomNat_self, Nat.sub_self, fact]; simp
      · have hk1 : k ≤ n := by omega
        have hk2 : k + 1 ≤ n := by omega
        have h1 := ih k hk1
        have h2 := ih (k + 1) hk2
        have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = n - k := by omega
        rw [binomNat, hsub2, Nat.add_mul]
        have hf_k : fact (k + 1) = (k + 1) * fact k := rfl
        have hf_nk : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
          have hstep : fact ((n - (k + 1)) + 1) = ((n - (k + 1)) + 1) * fact (n - (k + 1)) := rfl
          rw [← hsub1] at hstep; exact hstep
        have hterm1 : binomNat n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
          rw [hf_k, Nat.mul_assoc (k + 1), Nat.mul_left_comm (binomNat n k) (k + 1), h1]
        have hterm2 : binomNat n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
          rw [hf_nk, Nat.mul_left_comm (fact (k + 1)) (n - k), Nat.mul_left_comm (binomNat n (k + 1)) (n - k), h2]
        rw [hterm1, hterm2, ← Nat.add_mul, show (k + 1) + (n - k) = n + 1 by omega]
        rfl

private theorem qPow_add_div_fact (x y : Rat) (n : Nat) :
    qPow (x + y) n / (fact n : Rat) =
    sumUpto n (fun k => (qPow x k / (fact k : Rat)) * (qPow y (n - k) / (fact (n - k) : Rat))) := by
  have hterm : ∀ k, k ≤ n →
      (qPow x k / (fact k : Rat)) * (qPow y (n - k) / (fact (n - k) : Rat)) =
      ((binomNat n k : Rat) * qPow x k * qPow y (n - k)) / (fact n : Rat) := by
    intro k hk
    have hbf := binomNat_mul_fact n k hk
    have hbfR : (binomNat n k : Rat) * ((fact k : Rat) * (fact (n - k) : Rat)) = (fact n : Rat) := by
      rw [← Rat.natCast_mul, ← Rat.natCast_mul, hbf]
    have h1 : (fact k : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos k)
    have h2 : (fact (n - k) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos (n - k))
    have h3 : (fact n : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos n)
    grind
  rw [sumUpto_congr (fun k hk => hterm k hk)]
  have hdiv_out : ∀ (m : Nat) (g : Nat → Rat) (D : Rat),
      sumUpto m (fun k => g k / D) = sumUpto m g / D := by
    intro m g D; induction m with
    | zero => simp [sumUpto]
    | succ m ih => simp only [sumUpto, ih]; grind
  rw [hdiv_out]
  congr 1
  clear hterm hdiv_out
  induction n with
  | zero => simp [qPow, sumUpto, binomNat]
  | succ n ih =>
    rw [qPow, ih]
    have h1 : sumUpto n (fun k => (binomNat n k : Rat) * qPow x k * qPow y (n - k)) * (x + y) =
        sumUpto n (fun k => (binomNat n k : Rat) * qPow x (k + 1) * qPow y (n - k)) +
        sumUpto n (fun k => (binomNat n k : Rat) * qPow x k * qPow y (n + 1 - k)) := by
      have hdist : sumUpto n (fun k => (binomNat n k : Rat) * qPow x k * qPow y (n - k)) * (x + y) =
          sumUpto n (fun k => (binomNat n k : Rat) * qPow x k * qPow y (n - k)) * x +
          sumUpto n (fun k => (binomNat n k : Rat) * qPow x k * qPow y (n - k)) * y := by grind
      rw [hdist, ← sumUpto_mul_right, ← sumUpto_mul_right]
      congr 1
      · apply sumUpto_congr; intro k _; rw [qPow]; grind
      · apply sumUpto_congr; intro k hk
        rw [show n + 1 - k = (n - k) + 1 by omega, qPow]; grind
    rw [h1]
    cases n with
    | zero => simp [sumUpto, binomNat, qPow]; grind
    | succ n =>
      -- Split first sum at last term `k = n + 1`, second sum at first term `k = 0`
      have hA : sumUpto (n + 1) (fun k => (binomNat (n + 1) k : Rat) * qPow x (k + 1) * qPow y (n + 1 - k)) =
          sumUpto n (fun k => (binomNat (n + 1) k : Rat) * qPow x (k + 1) * qPow y (n + 1 - k)) +
          qPow x (n + 2) := by
        simp only [sumUpto, binomNat_self, Nat.sub_self, qPow]; grind
      have hB : sumUpto (n + 1) (fun k => (binomNat (n + 1) k : Rat) * qPow x k * qPow y (n + 2 - k)) =
          qPow y (n + 2) +
          sumUpto n (fun k => (binomNat (n + 1) (k + 1) : Rat) * qPow x (k + 1) * qPow y (n + 1 - k)) := by
        rw [sumUpto_succ_shift]
        have h0 : (binomNat (n + 1) 0 : Rat) * qPow x 0 * qPow y (n + 2 - 0) = qPow y (n + 2) := by
          simp [binomNat, qPow]
        rw [h0]
        congr 1; apply sumUpto_congr; intro k _
        rw [show n + 2 - (k + 1) = n + 1 - k by omega]
      have hRHS : sumUpto (n + 2) (fun k => (binomNat (n + 2) k : Rat) * qPow x k * qPow y (n + 2 - k)) =
          qPow y (n + 2) +
          sumUpto n (fun k => (binomNat (n + 2) (k + 1) : Rat) * qPow x (k + 1) * qPow y (n + 1 - k)) +
          qPow x (n + 2) := by
        have hlast : sumUpto (n + 2) (fun k => (binomNat (n + 2) k : Rat) * qPow x k * qPow y (n + 2 - k)) =
            sumUpto (n + 1) (fun k => (binomNat (n + 2) k : Rat) * qPow x k * qPow y (n + 2 - k)) +
            qPow x (n + 2) := by
          simp only [sumUpto, binomNat_self, Nat.sub_self, qPow]; grind
        rw [hlast, sumUpto_succ_shift]
        have h0 : (binomNat (n + 2) 0 : Rat) * qPow x 0 * qPow y (n + 2 - 0) = qPow y (n + 2) := by
          simp [binomNat, qPow]
        rw [h0]
        congr 1; congr 1; apply sumUpto_congr; intro k _
        rw [show n + 2 - (k + 1) = n + 1 - k by omega]
      rw [hA, hB, hRHS]
      have hmid : sumUpto n (fun k => (binomNat (n + 1) k : Rat) * qPow x (k + 1) * qPow y (n + 1 - k)) +
          sumUpto n (fun k => (binomNat (n + 1) (k + 1) : Rat) * qPow x (k + 1) * qPow y (n + 1 - k)) =
          sumUpto n (fun k => (binomNat (n + 2) (k + 1) : Rat) * qPow x (k + 1) * qPow y (n + 1 - k)) := by
        rw [← sumUpto_add]
        apply sumUpto_congr; intro k _
        simp only [binomNat, Rat.natCast_add]; grind
      grind

/-- Exact upper-triangle Cauchy product identity:
    `expPartial x M * expPartial y M - expPartial (x + y) M` equals the sum over `j, k ≤ M` with `j + k > M`. -/
private theorem expPartial_cauchy_prod_diff (x y : Rat) (M : Nat) :
    expPartial x M * expPartial y M - expPartial (x + y) M =
    sumUpto M (fun j => sumUpto M (fun k =>
      if M < j + k then (qPow x j / (fact j : Rat)) * (qPow y k / (fact k : Rat)) else 0)) := by
  have hprod : expPartial x M * expPartial y M =
      sumUpto M (fun j => sumUpto M (fun k => (qPow x j / (fact j : Rat)) * (qPow y k / (fact k : Rat)))) := by
    unfold expPartial
    rw [← sumUpto_mul_right]
    apply sumUpto_congr; intro j _
    rw [← sumUpto_mul_left]
  have hdiag : ∀ (a b : Nat → Rat) (N : Nat),
      sumUpto N (fun n => sumUpto n (fun j => a j * b (n - j))) =
      sumUpto N (fun j => sumUpto N (fun k => if j + k ≤ N then a j * b k else 0)) := by
    intro a b N
    induction N with
    | zero => simp [sumUpto]
    | succ N ih =>
      change sumUpto N (fun n => sumUpto n (fun j => a j * b (n - j))) +
          sumUpto (N + 1) (fun j => a j * b (N + 1 - j)) =
        sumUpto N (fun j => sumUpto (N + 1) (fun k => if j + k ≤ N + 1 then a j * b k else 0)) +
        sumUpto (N + 1) (fun k => if N + 1 + k ≤ N + 1 then a (N + 1) * b k else 0)
      rw [ih]
      have hRHS_split : sumUpto N (fun j => sumUpto (N + 1) (fun k => if j + k ≤ N + 1 then a j * b k else 0)) +
          sumUpto (N + 1) (fun k => if N + 1 + k ≤ N + 1 then a (N + 1) * b k else 0) =
          sumUpto N (fun j => sumUpto N (fun k => if j + k ≤ N then a j * b k else 0)) +
          sumUpto N (fun j => a j * b (N + 1 - j)) + a (N + 1) * b 0 := by
        have hlast_row : sumUpto (N + 1) (fun k => if N + 1 + k ≤ N + 1 then a (N + 1) * b k else 0) =
            a (N + 1) * b 0 := by
          rw [sumUpto_single (k0 := 0) (Nat.zero_le _)]
          · simp
          · intro k _ hk; have : ¬ (N + 1 + k ≤ N + 1) := by omega
            simp [this]
        rw [hlast_row]
        have hrow : ∀ j, j ≤ N →
            sumUpto (N + 1) (fun k => if j + k ≤ N + 1 then a j * b k else 0) =
            sumUpto N (fun k => if j + k ≤ N then a j * b k else 0) + a j * b (N + 1 - j) := by
          intro j hj
          by_cases hj0 : j = 0
          · subst hj0
            simp only [Nat.zero_add, sumUpto, Nat.sub_zero, Nat.le_refl, ↓reduceIte]
            congr 1; apply sumUpto_congr; intro k hk
            have hk1 : k ≤ N + 1 := by omega
            simp [hk, hk1]
          · have hlast0 : (if j + (N + 1) ≤ N + 1 then a j * b (N + 1) else 0) = 0 := by
              have : ¬ (j + (N + 1) ≤ N + 1) := by omega
              simp [this]
            simp only [sumUpto, hlast0, Rat.add_zero]
            have hdiff : sumUpto N (fun k => if j + k ≤ N + 1 then a j * b k else 0) -
                sumUpto N (fun k => if j + k ≤ N then a j * b k else 0) = a j * b (N + 1 - j) := by
              rw [← sumUpto_sub]
              rw [sumUpto_single (k0 := N + 1 - j) (by omega)]
              · have h1 : j + (N + 1 - j) ≤ N + 1 := by omega
                have h2 : ¬ (j + (N + 1 - j) ≤ N) := by omega
                simp [h1, h2]; grind
              · intro k _ hk
                by_cases hle : j + k ≤ N
                · have hle1 : j + k ≤ N + 1 := by omega
                  simp [hle, hle1]; grind
                · have hgt1 : ¬ (j + k ≤ N + 1) := by omega
                  simp [hle, hgt1]; grind
            grind
        rw [sumUpto_congr hrow, sumUpto_add]
      rw [hRHS_split]
      have hlast_diag : sumUpto (N + 1) (fun j => a j * b (N + 1 - j)) =
          sumUpto N (fun j => a j * b (N + 1 - j)) + a (N + 1) * b 0 := by
        simp only [sumUpto, Nat.sub_self]
      rw [hlast_diag]; grind
  have hxy : expPartial (x + y) M =
      sumUpto M (fun j => sumUpto M (fun k =>
        if j + k ≤ M then (qPow x j / (fact j : Rat)) * (qPow y k / (fact k : Rat)) else 0)) := by
    unfold expPartial
    rw [sumUpto_congr (fun n _ => qPow_add_div_fact x y n)]
    exact hdiag (fun j => qPow x j / (fact j : Rat)) (fun k => qPow y k / (fact k : Rat)) M
  rw [hprod, hxy, ← sumUpto_sub]
  apply sumUpto_congr; intro j _
  rw [← sumUpto_sub]
  apply sumUpto_congr; intro k _
  by_cases hle : j + k ≤ M
  · have hnot : ¬ (M < j + k) := by omega
    simp [hle, hnot]; grind
  · have hgt : M < j + k := by omega
    simp [hle, hgt]; grind

/-- **Theorem 28.2g (Exponential Functional Equation in `Real0`)**:
    `expR (x + y) = expR x * expR y` for all `x, y ∈ ℚ`. -/
theorem expR_add (x y : Rat) : expR (x + y) = expR x * expR y := by
  apply Quotient.sound
  intro k
  let r := ratAbs x + ratAbs y
  obtain ⟨N, hN⟩ := (expPartial_isCauchy r) k
  refine ⟨N, fun M hM => ?_⟩
  change ratAbs (expPartial (x + y) M - expPartial x M * expPartial y M) < (1 : Rat) / ((k + 1 : Nat) : Rat)
  rw [show expPartial (x + y) M - expPartial x M * expPartial y M =
      -(expPartial x M * expPartial y M - expPartial (x + y) M) by grind, ratAbs_neg]
  rw [expPartial_cauchy_prod_diff x y M]
  have h1 : ratAbs (sumUpto M (fun j => sumUpto M (fun k =>
        if M < j + k then (qPow x j / (fact j : Rat)) * (qPow y k / (fact k : Rat)) else 0))) ≤
      sumUpto M (fun j => sumUpto M (fun k =>
        if M < j + k then (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) k / (fact k : Rat)) else 0)) := by
    have ha := ratAbs_sumUpto_le M (fun j => sumUpto M (fun k =>
      if M < j + k then (qPow x j / (fact j : Rat)) * (qPow y k / (fact k : Rat)) else 0))
    have hb : sumUpto M (fun j => ratAbs (sumUpto M (fun k =>
        if M < j + k then (qPow x j / (fact j : Rat)) * (qPow y k / (fact k : Rat)) else 0))) ≤
        sumUpto M (fun j => sumUpto M (fun k =>
        if M < j + k then (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) k / (fact k : Rat)) else 0)) := by
      apply sumUpto_le; intro j _
      have hc := ratAbs_sumUpto_le M (fun k =>
        if M < j + k then (qPow x j / (fact j : Rat)) * (qPow y k / (fact k : Rat)) else 0)
      have hd : sumUpto M (fun k => ratAbs (if M < j + k then (qPow x j / (fact j : Rat)) * (qPow y k / (fact k : Rat)) else 0)) =
          sumUpto M (fun k => if M < j + k then (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) k / (fact k : Rat)) else 0) := by
        apply sumUpto_congr; intro t _
        by_cases hlt : M < j + t
        · simp only [hlt, ↓reduceIte, ratAbs_mul, ratAbs_div (rat_natCast_pos (fact_pos _)), ratAbs_qPow]
        · simp only [hlt, ↓reduceIte, ratAbs_of_nonneg (by grind : (0 : Rat) ≤ 0)]
      grind
    grind
  have h2 := expPartial_cauchy_prod_diff (ratAbs x) (ratAbs y) M
  rw [← h2] at h1
  -- Show `expPartial |x| M * expPartial |y| M ≤ expPartial (|x| + |y|) (2 * M)`
  have hle_2M : expPartial (ratAbs x) M * expPartial (ratAbs y) M ≤ expPartial r (2 * M) := by
    have hstep := expPartial_cauchy_prod_diff (ratAbs x) (ratAbs y) (2 * M)
    have hnonneg_tail : 0 ≤ sumUpto (2 * M) (fun j => sumUpto (2 * M) (fun t =>
        if 2 * M < j + t then (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) t / (fact t : Rat)) else 0)) := by
      calc (0 : Rat) = sumUpto (2 * M) (fun _ => sumUpto (2 * M) (fun _ => (0 : Rat))) := by
            rw [sumUpto_zero_fn]; simp [sumUpto_zero_fn]
        _ ≤ sumUpto (2 * M) (fun j => sumUpto (2 * M) (fun t =>
            if 2 * M < j + t then (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) t / (fact t : Rat)) else 0)) := by
            apply sumUpto_le; intro j _; apply sumUpto_le; intro t _
            by_cases hlt : 2 * M < j + t
            · simp only [hlt, ↓reduceIte]
              exact Rat.mul_nonneg (ratDivNonneg (qPow_nonneg (ratAbs_nonneg x) j) (rat_natCast_pos (fact_pos j)))
                (ratDivNonneg (qPow_nonneg (ratAbs_nonneg y) t) (rat_natCast_pos (fact_pos t)))
            · simp only [hlt, ↓reduceIte]; exact Rat.le_refl
    -- Also `expPartial |x| M * expPartial |y| M` only uses terms with `j ≤ M, t ≤ M`, hence `j + t ≤ 2 * M`!
    have hdiag_2M : expPartial r (2 * M) =
        sumUpto (2 * M) (fun j => sumUpto (2 * M) (fun t =>
          if j + t ≤ 2 * M then (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) t / (fact t : Rat)) else 0)) := by
      have hprod2 : expPartial (ratAbs x) (2 * M) * expPartial (ratAbs y) (2 * M) =
          sumUpto (2 * M) (fun j => sumUpto (2 * M) (fun t =>
            (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) t / (fact t : Rat)))) := by
        unfold expPartial; rw [← sumUpto_mul_right]
        apply sumUpto_congr; intro j _; rw [← sumUpto_mul_left]
      have hsub : sumUpto (2 * M) (fun j => sumUpto (2 * M) (fun t =>
            (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) t / (fact t : Rat)))) -
          sumUpto (2 * M) (fun j => sumUpto (2 * M) (fun t =>
            if 2 * M < j + t then (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) t / (fact t : Rat)) else 0)) =
          sumUpto (2 * M) (fun j => sumUpto (2 * M) (fun t =>
            if j + t ≤ 2 * M then (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) t / (fact t : Rat)) else 0)) := by
        rw [← sumUpto_sub]; apply sumUpto_congr; intro j _
        rw [← sumUpto_sub]; apply sumUpto_congr; intro t _
        by_cases hle : j + t ≤ 2 * M
        · have hnot : ¬ (2 * M < j + t) := by omega
          simp [hle, hnot]; grind
        · have hgt : 2 * M < j + t := by omega
          simp [hle, hgt]; grind
      change expPartial (ratAbs x + ratAbs y) (2 * M) = _
      grind
    rw [hdiag_2M]
    have hmono_sum : ∀ (N1 N2 : Nat) (g : Nat → Rat), N1 ≤ N2 → (∀ i, 0 ≤ g i) →
        sumUpto N1 g ≤ sumUpto N2 g := by
      intro N1 N2 g hle hnn
      induction N2 with
      | zero =>
        have h0 : N1 = 0 := by omega
        rw [h0]; exact Rat.le_refl
      | succ N2 ih =>
        by_cases he : N1 = N2 + 1
        · rw [he]; exact Rat.le_refl
        · simp only [sumUpto]; have := ih (by omega); have := hnn (N2 + 1); grind
    have hprodM : expPartial (ratAbs x) M * expPartial (ratAbs y) M =
        sumUpto M (fun j => sumUpto M (fun t =>
          (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) t / (fact t : Rat)))) := by
      unfold expPartial; rw [← sumUpto_mul_right]
      apply sumUpto_congr; intro j _; rw [← sumUpto_mul_left]
    rw [hprodM]
    have hstep1 : sumUpto M (fun j => sumUpto M (fun t =>
          (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) t / (fact t : Rat)))) ≤
        sumUpto M (fun j => sumUpto (2 * M) (fun t =>
          if j + t ≤ 2 * M then (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) t / (fact t : Rat)) else 0)) := by
      apply sumUpto_le; intro j hj
      have hcongr : sumUpto M (fun t => (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) t / (fact t : Rat))) =
          sumUpto M (fun t => if j + t ≤ 2 * M then (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) t / (fact t : Rat)) else 0) := by
        apply sumUpto_congr; intro t ht
        have : j + t ≤ 2 * M := by omega
        simp [this]
      rw [hcongr]
      apply hmono_sum M (2 * M) _ (by omega)
      intro t; by_cases hlt : j + t ≤ 2 * M
      · simp only [hlt, ↓reduceIte]
        exact Rat.mul_nonneg (ratDivNonneg (qPow_nonneg (ratAbs_nonneg x) j) (rat_natCast_pos (fact_pos j)))
          (ratDivNonneg (qPow_nonneg (ratAbs_nonneg y) t) (rat_natCast_pos (fact_pos t)))
      · simp only [hlt, ↓reduceIte]; exact Rat.le_refl
    have hstep2 : sumUpto M (fun j => sumUpto (2 * M) (fun t =>
          if j + t ≤ 2 * M then (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) t / (fact t : Rat)) else 0)) ≤
        sumUpto (2 * M) (fun j => sumUpto (2 * M) (fun t =>
          if j + t ≤ 2 * M then (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) t / (fact t : Rat)) else 0)) := by
      apply hmono_sum M (2 * M) _ (by omega)
      intro j
      calc (0 : Rat) = sumUpto (2 * M) (fun _ => (0 : Rat)) := (sumUpto_zero_fn _).symm
        _ ≤ sumUpto (2 * M) (fun t =>
            if j + t ≤ 2 * M then (qPow (ratAbs x) j / (fact j : Rat)) * (qPow (ratAbs y) t / (fact t : Rat)) else 0) := by
          apply sumUpto_le; intro t _
          by_cases hlt : j + t ≤ 2 * M
          · simp only [hlt, ↓reduceIte]
            exact Rat.mul_nonneg (ratDivNonneg (qPow_nonneg (ratAbs_nonneg x) j) (rat_natCast_pos (fact_pos j)))
              (ratDivNonneg (qPow_nonneg (ratAbs_nonneg y) t) (rat_natCast_pos (fact_pos t)))
          · simp only [hlt, ↓reduceIte]; exact Rat.le_refl
    grind
  have hcau := hN (2 * M) M (by omega) hM
  have hcr := (ratAbs_lt_iff.mp hcau).2
  grind

theorem expR_mul_neg (x : Rat) : expR x * expR (-x) = 1 := by
  rw [← expR_add, show x + -x = 0 by grind, expR_zero]

theorem eValR_mul_eInvR : eValR * eInvR = 1 := expR_mul_neg 1

theorem expR_ge_expPartial {x : Rat} (hx : 0 ≤ x) (M : Nat) :
    ofRat0 (expPartial x M) ≤ expR x := by
  apply isLimitR_le_of_le (isLimitR_const (ofRat0 (expPartial x M)))
    (isLimitR_subseq (isLimitR_of_isLimitF (isLimitF_expR x)) (fun k => M + k)
      (fun N => ⟨N, fun k hk => by omega⟩))
  intro k
  rw [ofRat0_le_iff]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ]
    unfold expPartial at ih ⊢
    simp only [sumUpto]
    have hnn := ratDivNonneg (qPow_nonneg hx (M + k + 1)) (rat_natCast_pos (fact_pos (M + k + 1)))
    grind

theorem expR_one_le_three : eValR ≤ ofNat 3 := by
  apply isLimitR_le_of_le (isLimitR_of_isLimitF isLimitF_eValR) (isLimitR_const (ofNat 3))
  intro M
  change ofRat0 (ePartial M) ≤ ofRat0 ((3 : Int) : Rat)
  rw [ofRat0_le_iff]
  cases M with
  | zero => simp [ePartial, sumUpto, fact]; grind
  | succ M =>
    have hsplit : ePartial (M + 1) = 1 + sumUpto M (fun k => (1 : Rat) / (fact (k + 1) : Rat)) := by
      unfold ePartial
      rw [sumUpto_succ_shift]
      simp [fact]; grind
    rw [hsplit]
    have hle : sumUpto M (fun k => (1 : Rat) / (fact (k + 1) : Rat)) ≤
        sumUpto M (fun k => qPow ((1 : Rat) / 2) k) := by
      apply sumUpto_le; intro k _
      rw [qPow_half_eq_inv_pow2]
      exact rat_div_le_div_nat (Nat.pow_pos (by omega : 0 < 2)) (two_pow_le_fact_succ k)
    have h2 := geom_half_sum_le_two M
    grind

theorem expR_pos (x : Rat) : (0 : Real0) < expR x := by
  by_cases hx : 0 ≤ x
  · have h0 := expR_ge_expPartial hx 0
    have h1 : expPartial x 0 = 1 := by simp [expPartial, sumUpto, qPow, fact]; grind
    rw [h1] at h0
    have hpos : (0 : Real0) < ofRat0 1 := by change ofRat0 0 < ofRat0 1; rw [ofRat0_lt_iff]; grind
    exact lt_of_lt_of_leR hpos h0
  · have hnx : 0 ≤ -x := by grind
    have hpos_neg : (0 : Real0) < expR (-x) := by
      have h0 := expR_ge_expPartial hnx 0
      have h1 : expPartial (-x) 0 = 1 := by simp [expPartial, sumUpto, qPow, fact]; grind
      rw [h1] at h0
      have hpos : (0 : Real0) < ofRat0 1 := by change ofRat0 0 < ofRat0 1; rw [ofRat0_lt_iff]; grind
      exact lt_of_lt_of_leR hpos h0
    rcases real0_lt_trichotomy 0 (expR x) with hp | h0 | hn
    · exact hp
    · exfalso
      have hm := expR_mul_neg x
      rw [← h0, zero_mul] at hm
      have h01 : (0 : Real0) < 1 := by change ofRat0 0 < ofRat0 1; rw [ofRat0_lt_iff]; grind
      rw [← hm] at h01; exact real0_lt_irrefl 0 h01
    · exfalso
      have hprod := OrderedIntRing.mul_pos (real0_neg_pos_of_neg hn) hpos_neg
      rw [neg_mul, expR_mul_neg x] at hprod
      have h10 : -(1 : Real0) < 0 := by
        change ofRat0 (-1) < ofRat0 0; rw [ofRat0_lt_iff]; grind
      exact real0_lt_irrefl 0 (real0_lt_trans hprod h10)

theorem expR_mono {x y : Rat} (hxy : x ≤ y) : expR x ≤ expR y := by
  have hdiff : 0 ≤ y - x := by grind
  have hge1 : (1 : Real0) ≤ expR (y - x) := by
    have h0 := expR_ge_expPartial hdiff 0
    have h1 : expPartial (y - x) 0 = 1 := by simp [expPartial, sumUpto, qPow, fact]; grind
    rw [h1] at h0; exact h0
  have hmul := mul_le_mul_of_nonneg_leftR hge1 (le_of_ltR (expR_pos x))
  rw [mul_one, ← expR_add, show x + (y - x) = y by grind] at hmul
  exact hmul

theorem expR_ge_one_add {x : Rat} (hx : 0 ≤ x) : ofRat0 (1 + x) ≤ expR x := by
  have h := expR_ge_expPartial hx 1
  have h1 : expPartial x 1 = 1 + x := by simp [expPartial, sumUpto, qPow, fact]; grind
  rw [h1] at h; exact h

theorem expR_ge_cube_div_six {x : Rat} (hx : 0 ≤ x) : ofRat0 (qPow x 3 / 6) ≤ expR x := by
  have h := expR_ge_expPartial hx 3
  have h3 : qPow x 3 / 6 ≤ expPartial x 3 := by
    have heq : expPartial x 3 = 1 + x + qPow x 2 / 2 + qPow x 3 / 6 := by
      simp [expPartial, sumUpto, qPow, fact]; grind
    rw [heq]
    have h2 := qPow_nonneg hx 2
    grind
  exact le_transR ((ofRat0_le_iff _ _).mpr h3) h

/-- Exact positive Taylor remainder bound for `0 ≤ x ≤ 1`:
    `0 ≤ expR x - expPartial x M ≤ 2 * x^{M+1} / (M+1)!`. -/
theorem expR_pos_taylor_bounds {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (M : Nat) :
    (0 : Real0) ≤ expR x - ofRat0 (expPartial x M) ∧
    expR x - ofRat0 (expPartial x M) ≤ ofRat0 (2 * (qPow x (M + 1) / (fact (M + 1) : Rat))) := by
  constructor
  · exact sub_nonneg_iffR.mpr (expR_ge_expPartial hx0 M)
  · have hlim : IsLimitR (fun k => ofRat0 (expPartial x (M + k)) - ofRat0 (expPartial x M))
        (expR x - ofRat0 (expPartial x M)) :=
      isLimitR_sub
        (isLimitR_subseq (isLimitR_of_isLimitF (isLimitF_expR x)) (fun k => M + k)
          (fun N => ⟨N, fun k hk => by omega⟩))
        (isLimitR_const _)
    apply isLimitR_le_of_le hlim (isLimitR_const _)
    intro k
    rw [← ofRat0_sub, ofRat0_le_iff]
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      have hnn := ratDivNonneg (qPow_nonneg hx0 (M + 1)) (rat_natCast_pos (fact_pos (M + 1)))
      grind
    | succ k =>
      have h1 : M + (k + 1) = M + k + 1 := by omega
      rw [h1]; unfold expPartial
      rw [sumUpto_tail_split _ M k]
      have hle : sumUpto k (fun t => qPow x (M + 1 + t) / (fact (M + 1 + t) : Rat)) ≤
          sumUpto k (fun t => qPow ((1 : Rat) / 2) t * (qPow x (M + 1) / (fact (M + 1) : Rat))) := by
        apply sumUpto_le; intro t _
        have hstep : ∀ s : Nat, qPow x (M + 1 + s) / (fact (M + 1 + s) : Rat) ≤
            qPow ((1 : Rat) / 2) s * (qPow x (M + 1) / (fact (M + 1) : Rat)) := by
          intro s
          induction s with
          | zero => simp [qPow]
          | succ s ihs =>
            rw [Nat.add_succ]
            have hrat : qPow x (M + 1 + s + 1) / (fact (M + 1 + s + 1) : Rat) ≤
                ((1 : Rat) / 2) * (qPow x (M + 1 + s) / (fact (M + 1 + s) : Rat)) := by
              rw [qPow, fact_succ_rat]
              have hf_pos := rat_natCast_pos (fact_pos (M + 1 + s))
              have hd_pos := rat_natCast_pos (by omega : 0 < M + 1 + s + 1)
              have hd_ge2 : (2 : Rat) ≤ ((M + 1 + s + 1 : Nat) : Rat) := (rat_natCast_le 2 _).mpr (by omega)
              have hxr : x / ((M + 1 + s + 1 : Nat) : Rat) ≤ (1 : Rat) / 2 :=
                rat_div_le_inv_of_mul_le hd_pos (by grind : (0 : Rat) < 2) (by grind)
              have hnn := ratDivNonneg (qPow_nonneg hx0 (M + 1 + s)) hf_pos
              have hm := Rat.mul_le_mul_of_nonneg_right hxr hnn
              have hne1 : (fact (M + 1 + s) : Rat) ≠ 0 := by grind
              have hne2 : ((M + 1 + s + 1 : Nat) : Rat) ≠ 0 := by grind
              have hrew : qPow x (M + 1 + s) * x / (((M + 1 + s + 1 : Nat) : Rat) * (fact (M + 1 + s) : Rat)) =
                  (x / ((M + 1 + s + 1 : Nat) : Rat)) * (qPow x (M + 1 + s) / (fact (M + 1 + s) : Rat)) := by grind
              rw [hrew]; exact hm
            have hm2 := Rat.mul_le_mul_of_nonneg_left ihs (by grind : (0 : Rat) ≤ (1 : Rat) / 2)
            have h3 : ((1 : Rat) / 2) * (qPow ((1 : Rat) / 2) s * (qPow x (M + 1) / (fact (M + 1) : Rat))) =
                qPow ((1 : Rat) / 2) (s + 1) * (qPow x (M + 1) / (fact (M + 1) : Rat)) := by
              have hq : qPow ((1 : Rat) / 2) (s + 1) = qPow ((1 : Rat) / 2) s * ((1 : Rat) / 2) := rfl
              rw [hq]; grind
            grind
        exact hstep t
      rw [sumUpto_mul_right] at hle
      have hgeom := geom_half_sum_le_two k
      have hnn := ratDivNonneg (qPow_nonneg hx0 (M + 1)) (rat_natCast_pos (fact_pos (M + 1)))
      have hm := Rat.mul_le_mul_of_nonneg_right hgeom hnn
      exact Rat.le_trans hle hm

/-- Exact alternating Taylor enclosure for `expR (-x)` on `0 ≤ x ≤ 1`:
    `|expR (-x) - expPartial (-x) M| ≤ x^{M+1} / (M+1)!`, AND for odd/even cutoffs exact sign! -/
private theorem alt_tail_bounds {a : Nat → Rat} (hnn : ∀ k, 0 ≤ a k) (hdec : ∀ k, a (k + 1) ≤ a k) :
    ∀ d : Nat, 0 ≤ sumUpto d (fun t => signPow t * a t) ∧
               sumUpto d (fun t => signPow t * a t) ≤ a 0 := by
  have h2 : ∀ q : Nat,
      0 ≤ sumUpto (2 * q) (fun t => signPow t * a t) ∧
      sumUpto (2 * q) (fun t => signPow t * a t) ≤ a 0 ∧
      0 ≤ sumUpto (2 * q + 1) (fun t => signPow t * a t) ∧
      sumUpto (2 * q + 1) (fun t => signPow t * a t) ≤ a 0 := by
    intro q
    induction q with
    | zero =>
      simp only [sumUpto, signPow]
      have h0 := hnn 0; have h1 := hnn 1; have hd := hdec 0
      grind
    | succ q ih =>
      have h2q : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
      have h2q1 : 2 * (q + 1) + 1 = (2 * q + 1) + 2 := by omega
      have hs_even : signPow (2 * q + 2) = 1 := by unfold signPow; simp [show (2 * q + 2) % 2 = 0 by omega]
      have hs_odd : signPow (2 * q + 3) = -1 := by unfold signPow; simp
      have hs_odd1 : signPow (2 * q + 1) = -1 := by unfold signPow; simp
      have hstep_e : sumUpto (2 * (q + 1)) (fun t => signPow t * a t) =
          sumUpto (2 * q + 1) (fun t => signPow t * a t) + a (2 * q + 2) := by
        rw [h2q]; simp only [sumUpto, show 2 * q + 1 + 1 = 2 * q + 2 by omega, hs_even]; grind
      have hstep_e2 : sumUpto (2 * (q + 1)) (fun t => signPow t * a t) =
          sumUpto (2 * q) (fun t => signPow t * a t) + (-a (2 * q + 1) + a (2 * q + 2)) := by
        rw [hstep_e]; simp only [sumUpto, hs_odd1]; grind
      have hstep_o : sumUpto (2 * (q + 1) + 1) (fun t => signPow t * a t) =
          sumUpto (2 * q + 1) (fun t => signPow t * a t) + (a (2 * q + 2) - a (2 * q + 3)) := by
        rw [h2q1]; simp only [sumUpto, show 2 * q + 1 + 1 = 2 * q + 2 by omega,
          show 2 * q + 2 + 1 = 2 * q + 3 by omega, hs_even, hs_odd]; grind
      have hstep_o2 : sumUpto (2 * (q + 1) + 1) (fun t => signPow t * a t) =
          sumUpto (2 * (q + 1)) (fun t => signPow t * a t) - a (2 * q + 3) := by
        rw [show 2 * (q + 1) + 1 = 2 * (q + 1) + 1 from rfl]
        simp only [sumUpto, show 2 * (q + 1) + 1 = 2 * q + 3 by omega, hs_odd]; grind
      have hd1 := hdec (2 * q + 1)
      have hd2 := hdec (2 * q + 2)
      have ha2 := hnn (2 * q + 2)
      have ha3 := hnn (2 * q + 3)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hstep_e]; grind
      · rw [hstep_e2]; grind
      · rw [hstep_o]; grind
      · rw [hstep_o2, hstep_e2]; grind
  intro d
  by_cases he : d % 2 = 0
  · have hd : d = 2 * (d / 2) := by omega
    rw [hd]; exact ⟨(h2 (d / 2)).1, (h2 (d / 2)).2.1⟩
  · have hd : d = 2 * (d / 2) + 1 := by omega
    rw [hd]; exact ⟨(h2 (d / 2)).2.2.1, (h2 (d / 2)).2.2.2⟩

theorem expR_neg_taylor_bounds {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (M : Nat) :
    -(ofRat0 (qPow x (M + 1) / (fact (M + 1) : Rat))) ≤ expR (-x) - ofRat0 (expPartial (-x) M) ∧
    expR (-x) - ofRat0 (expPartial (-x) M) ≤ ofRat0 (qPow x (M + 1) / (fact (M + 1) : Rat)) := by
  have ha_nn : ∀ t, 0 ≤ qPow x (M + 1 + t) / (fact (M + 1 + t) : Rat) := fun t =>
    ratDivNonneg (qPow_nonneg hx0 _) (rat_natCast_pos (fact_pos _))
  have ha_dec : ∀ t, qPow x (M + 1 + (t + 1)) / (fact (M + 1 + (t + 1)) : Rat) ≤
      qPow x (M + 1 + t) / (fact (M + 1 + t) : Rat) := by
    intro t
    rw [show M + 1 + (t + 1) = (M + 1 + t) + 1 by omega, qPow, fact_succ_rat]
    have hfp := rat_natCast_pos (fact_pos (M + 1 + t))
    have hdp := rat_natCast_pos (by omega : 0 < M + 1 + t + 1)
    have hge1 : (1 : Rat) ≤ ((M + 1 + t + 1 : Nat) : Rat) := (rat_natCast_le 1 _).mpr (by omega)
    have hxr : x / ((M + 1 + t + 1 : Nat) : Rat) ≤ 1 := by
      have h1 := rat_div_le_inv_of_mul_le (A := x) hdp (by grind : (0 : Rat) < 1) (by grind)
      grind
    have hnn := ratDivNonneg (qPow_nonneg hx0 (M + 1 + t)) hfp
    have hm := Rat.mul_le_mul_of_nonneg_right hxr hnn
    have hne1 : (fact (M + 1 + t) : Rat) ≠ 0 := by grind
    have hne2 : ((M + 1 + t + 1 : Nat) : Rat) ≠ 0 := by grind
    have hrew : qPow x (M + 1 + t) * x / (((M + 1 + t + 1 : Nat) : Rat) * (fact (M + 1 + t) : Rat)) =
        (x / ((M + 1 + t + 1 : Nat) : Rat)) * (qPow x (M + 1 + t) / (fact (M + 1 + t) : Rat)) := by grind
    rw [hrew]; grind
  have hlim : IsLimitR (fun k => ofRat0 (expPartial (-x) (M + k)) - ofRat0 (expPartial (-x) M))
      (expR (-x) - ofRat0 (expPartial (-x) M)) :=
    isLimitR_sub
      (isLimitR_subseq (isLimitR_of_isLimitF (isLimitF_expR (-x))) (fun k => M + k)
        (fun N => ⟨N, fun k hk => by omega⟩))
      (isLimitR_const _)
  have hbound : ∀ k : Nat,
      -(qPow x (M + 1) / (fact (M + 1) : Rat)) ≤ expPartial (-x) (M + k) - expPartial (-x) M ∧
      expPartial (-x) (M + k) - expPartial (-x) M ≤ qPow x (M + 1) / (fact (M + 1) : Rat) := by
    intro k
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      have hnn := ha_nn 0; simp only [Nat.add_zero] at hnn; grind
    | succ k =>
      rw [show M + (k + 1) = M + k + 1 by omega]
      unfold expPartial
      rw [sumUpto_tail_split _ M k]
      have hfactor : sumUpto k (fun t => qPow (-x) (M + 1 + t) / (fact (M + 1 + t) : Rat)) =
          signPow (M + 1) * sumUpto k (fun t => signPow t * (qPow x (M + 1 + t) / (fact (M + 1 + t) : Rat))) := by
        rw [← sumUpto_mul_left]
        apply sumUpto_congr; intro t _
        have hneg : qPow (-x) (M + 1 + t) = signPow (M + 1 + t) * qPow x (M + 1 + t) := by
          have : -x = (-1 : Rat) * x := by grind
          rw [this, qPow_mul, qPow_neg_one_eq_signPow]
        rw [hneg, signPow_add]; grind
      rw [hfactor]
      have hb := alt_tail_bounds ha_nn ha_dec k
      simp only [Nat.add_zero] at hb
      have hsp : signPow (M + 1) = 1 ∨ signPow (M + 1) = -1 := by
        unfold signPow
        by_cases h : (M + 1) % 2 = 0
        · left; simp [h]
        · right; simp [h]
      rcases hsp with hs | hs <;> rw [hs] <;> grind
  constructor
  · apply isLimitR_le_of_le (isLimitR_const _) hlim
    intro k; rw [← ofRat0_neg, ← ofRat0_sub, ofRat0_le_iff]; exact (hbound k).1
  · apply isLimitR_le_of_le hlim (isLimitR_const _)
    intro k; rw [← ofRat0_sub, ofRat0_le_iff]; exact (hbound k).2

theorem expR_neg_one_sub_le {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ofRat0 (1 - x) ≤ expR (-x) ∧ expR (-x) ≤ ofRat0 (1 - x + x * x / 2) := by
  have h1 := expR_neg_taylor_bounds hx0 hx1 1
  have hp1 : expPartial (-x) 1 = 1 - x := by simp [expPartial, sumUpto, qPow, fact]; grind
  have h2_term : qPow x 2 / (fact 2 : Rat) = x * x / 2 := by simp [qPow, fact]
  rw [hp1, h2_term] at h1
  -- Stronger lower bound: `1 - x ≤ expR (-x)` from exact `M = 1` alternating sum starting with `+ x^2/2`!
  have hge : ofRat0 (1 - x) ≤ expR (-x) := by
    have ha_nn : ∀ t, 0 ≤ qPow x (2 + t) / (fact (2 + t) : Rat) := fun t =>
      ratDivNonneg (qPow_nonneg hx0 _) (rat_natCast_pos (fact_pos _))
    have ha_dec : ∀ t, qPow x (2 + (t + 1)) / (fact (2 + (t + 1)) : Rat) ≤
        qPow x (2 + t) / (fact (2 + t) : Rat) := by
      intro t
      rw [show 2 + (t + 1) = (2 + t) + 1 by omega, qPow, fact_succ_rat]
      have hfp := rat_natCast_pos (fact_pos (2 + t))
      have hdp := rat_natCast_pos (by omega : 0 < 2 + t + 1)
      have hge1 : (1 : Rat) ≤ ((2 + t + 1 : Nat) : Rat) := (rat_natCast_le 1 _).mpr (by omega)
      have hxr : x / ((2 + t + 1 : Nat) : Rat) ≤ 1 := by
        have := rat_div_le_inv_of_mul_le (A := x) hdp (by grind : (0 : Rat) < 1) (by grind); grind
      have hnn := ratDivNonneg (qPow_nonneg hx0 (2 + t)) hfp
      have hm := Rat.mul_le_mul_of_nonneg_right hxr hnn
      have hne1 : (fact (2 + t) : Rat) ≠ 0 := by grind
      have hne2 : ((2 + t + 1 : Nat) : Rat) ≠ 0 := by grind
      have hrew : qPow x (2 + t) * x / (((2 + t + 1 : Nat) : Rat) * (fact (2 + t) : Rat)) =
          (x / ((2 + t + 1 : Nat) : Rat)) * (qPow x (2 + t) / (fact (2 + t) : Rat)) := by grind
      rw [hrew]; grind
    apply isLimitR_le_of_le (isLimitR_const _)
      (isLimitR_subseq (isLimitR_of_isLimitF (isLimitF_expR (-x))) (fun k => 1 + k)
        (fun N => ⟨N, fun k hk => by omega⟩))
    intro k
    rw [ofRat0_le_iff]
    cases k with
    | zero => rw [Nat.add_zero, hp1]; exact Rat.le_refl
    | succ k =>
      have hdiff : expPartial (-x) (1 + (k + 1)) - expPartial (-x) 1 =
          sumUpto k (fun t => signPow t * (qPow x (2 + t) / (fact (2 + t) : Rat))) := by
        rw [show 1 + (k + 1) = 1 + k + 1 by omega]
        unfold expPartial; rw [sumUpto_tail_split _ 1 k]
        apply sumUpto_congr; intro t _
        have hneg : qPow (-x) (2 + t) = signPow (2 + t) * qPow x (2 + t) := by
          have : -x = (-1 : Rat) * x := by grind
          rw [this, qPow_mul, qPow_neg_one_eq_signPow]
        have hs : signPow (2 + t) = signPow t := by
          rw [signPow_add]; have : signPow 2 = 1 := by decide
          rw [this]; grind
        rw [show 1 + 1 + t = 2 + t by omega, hneg, hs]; grind
      have hb := (alt_tail_bounds ha_nn ha_dec k).1
      rw [hp1] at hdiff; grind
  have hle : expR (-x) ≤ ofRat0 (1 - x + x * x / 2) := by
    have hsum := add_le_addR h1.2 (le_reflR (ofRat0 (1 - x)))
    have hL : (expR (-x) - ofRat0 (1 - x)) + ofRat0 (1 - x) = expR (-x) := by
      rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_assoc,
          OrderedIntRing.add_comm (-ofRat0 (1 - x)), OrderedIntRing.add_neg_cancel, add_zero]
    rw [hL, ← ofRat0_add] at hsum
    have heq : x * x / 2 + (1 - x) = 1 - x + x * x / 2 := by grind
    rw [heq] at hsum; exact hsum
  exact ⟨hge, hle⟩

theorem expR_isLipschitzOn (a b : Rat) : ∃ L : Nat, IsLipschitzOn a b L expR := by
  obtain ⟨E, hE⟩ := real0_archimedean (expR b)
  refine ⟨2 * (E + 1), fun x y hx1 hx2 hy1 hy2 => ?_⟩
  have h_le : ∀ u v : Rat, a ≤ u → u ≤ v → v ≤ b →
      (0 : Real0) ≤ expR v - expR u ∧ expR v - expR u ≤ ofRat0 (((2 * (E + 1) : Nat) : Rat) * (v - u)) := by
    intro u v hu1 huv hv2
    have hge0 : (0 : Real0) ≤ expR v - expR u := sub_nonneg_iffR.mpr (expR_mono huv)
    have hu_le : expR u ≤ ofNat (E + 1) := by
      have h1 := le_transR (expR_mono (by grind : u ≤ b)) (le_of_ltR hE)
      have h2 : (ofNat E : Real0) ≤ ofNat (E + 1) := by
        change ofRat0 ((E : Int) : Rat) ≤ ofRat0 (((E + 1 : Nat) : Int) : Rat)
        rw [ofRat0_le_iff]; exact (rat_natCast_le E (E + 1)).mpr (by omega)
      exact le_transR h1 h2
    have hv_le : expR v ≤ ofNat (E + 1) := by
      have h1 := le_transR (expR_mono hv2) (le_of_ltR hE)
      have h2 : (ofNat E : Real0) ≤ ofNat (E + 1) := by
        change ofRat0 ((E : Int) : Rat) ≤ ofRat0 (((E + 1 : Nat) : Int) : Rat)
        rw [ofRat0_le_iff]; exact (rat_natCast_le E (E + 1)).mpr (by omega)
      exact le_transR h1 h2
    constructor
    · exact hge0
    · by_cases hsmall : v - u ≤ 1
      · have hfac : expR v - expR u = expR u * (expR (v - u) - 1) := by
          symm
          rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.left_distrib, mul_neg, mul_one,
              ← expR_add, show u + (v - u) = v by grind]; rfl
        have hstep := (expR_pos_taylor_bounds (by grind : 0 ≤ v - u) hsmall 0).2
        have hp0 : expPartial (v - u) 0 = 1 := by simp [expPartial, sumUpto, qPow, fact]; grind
        have ht1 : 2 * (qPow (v - u) 1 / (fact 1 : Rat)) = 2 * (v - u) := by simp [qPow, fact]; grind
        rw [hp0, ht1] at hstep
        have hnn : (0 : Real0) ≤ expR (v - u) - 1 := by
          have := (expR_pos_taylor_bounds (by grind : 0 ≤ v - u) hsmall 0).1
          rw [hp0] at this; exact this
        have h1 := mul_le_mul_of_nonneg_leftR hstep (le_of_ltR (expR_pos u))
        have h2 := mul_le_mul_of_nonneg_rightR hu_le (by
          change ofRat0 0 ≤ ofRat0 (2 * (v - u)); rw [ofRat0_le_iff]; grind)
        have h3 : ofNat (E + 1) * ofRat0 (2 * (v - u)) = ofRat0 (((2 * (E + 1) : Nat) : Rat) * (v - u)) := by
          change ofRat0 (((E + 1 : Nat) : Int) : Rat) * ofRat0 (2 * (v - u)) = _
          rw [← ofRat0_mul]; congr 1
          rw [Rat.natCast_mul]; have hcast : (((E + 1 : Nat) : Int) : Rat) = ((E + 1 : Nat) : Rat) := rfl
          rw [hcast]; grind
        rw [hfac]; exact le_transR h1 (by rw [← h3]; exact h2)
      · have hgt1 : (1 : Rat) < v - u := by grind
        have hsub : expR v - expR u ≤ expR v := by
          have hneg : -expR u ≤ 0 := by
            have := neg_le_negR (le_of_ltR (expR_pos u))
            rw [show -(0 : Real0) = 0 from by
              have h := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h; exact h] at this
            exact this
          have := add_le_addR (le_reflR (expR v)) hneg
          rw [add_zero] at this; exact this
        have hE_le : (ofNat (E + 1) : Real0) ≤ ofRat0 (((2 * (E + 1) : Nat) : Rat) * (v - u)) := by
          change ofRat0 (((E + 1 : Nat) : Int) : Rat) ≤ _
          rw [ofRat0_le_iff, Rat.natCast_mul]
          have hcast : (((E + 1 : Nat) : Int) : Rat) = ((E + 1 : Nat) : Rat) := rfl
          have hEp := rat_natCast_pos (by omega : 0 < E + 1)
          rw [hcast]
          have := Rat.mul_le_mul_of_nonneg_left (by grind : (1 : Rat) ≤ 2 * (v - u)) (Rat.le_of_lt hEp)
          grind
        exact le_transR (le_transR hsub hv_le) hE_le
  by_cases hxy : x ≤ y
  · have h := h_le x y hx1 hxy hy2
    have habs : ratAbs (x - y) = y - x := by
      rw [show x - y = -(y - x) by grind, ratAbs_neg, ratAbs_of_nonneg (by grind)]
    rw [habs]
    have hnn : (0 : Real0) ≤ ofRat0 (((2 * (E + 1) : Nat) : Rat) * (y - x)) := by
      change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact Rat.mul_nonneg (rat_natCast_nonneg _) (by grind)
    have hneg_eq : expR x - expR y = -(expR y - expR x) := by
      rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]
    rw [hneg_eq]
    exact ⟨neg_le_negR h.2, le_transR (by
      have := neg_le_negR h.1
      rw [show -(0 : Real0) = 0 from by
        have h0 := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h0; exact h0] at this
      exact this) hnn⟩
  · have h := h_le y x hy1 (by grind) hx2
    have habs : ratAbs (x - y) = x - y := ratAbs_of_nonneg (by grind)
    rw [habs]
    have hnn : (0 : Real0) ≤ ofRat0 (((2 * (E + 1) : Nat) : Rat) * (x - y)) := by
      change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact Rat.mul_nonneg (rat_natCast_nonneg _) (by grind)
    have hneg_le : -(ofRat0 (((2 * (E + 1) : Nat) : Rat) * (x - y))) ≤ 0 := by
      have := neg_le_negR hnn
      rw [show -(0 : Real0) = 0 from by
        have h0 := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h0; exact h0] at this
      exact this
    exact ⟨le_transR hneg_le h.1, h.2⟩

theorem expR_neg_isLipschitzOn (a b : Rat) : ∃ L : Nat, IsLipschitzOn a b L (fun t => expR (-t)) := by
  obtain ⟨L, hL⟩ := expR_isLipschitzOn (-b) (-a)
  refine ⟨L, fun x y hx1 hx2 hy1 hy2 => ?_⟩
  have h := hL (-x) (-y) (by grind) (by grind) (by grind) (by grind)
  have habs : ratAbs (-x - -y) = ratAbs (x - y) := by
    rw [show -x - -y = -(x - y) by grind, ratAbs_neg]
  rw [habs] at h; exact h

/-! ====================================================================================
    SECTION 2: TEXTBOOK `lnQ`, EULER'S `γ` (`gammaR`), `E1_R`, AND GOMPERTZ'S `δ` (`deltaR`)
    ==================================================================================== -/

theorem inv_isLipschitzOn_ge1 {a b : Rat} (ha : 1 ≤ a) :
    IsLipschitzOn a b 1 (fun t => ofRat0 ((1 : Rat) / t)) := by
  intro x y hx1 _ hy1 _
  have hx_pos : 0 < x := by grind
  have hy_pos : 0 < y := by grind
  have hne_x : x ≠ 0 := by grind
  have hne_y : y ≠ 0 := by grind
  have hxy_ge1 : 1 ≤ x * y := by
    have h1 := Rat.mul_le_mul_of_nonneg_right (by grind : (1 : Rat) ≤ x) (by grind : (0 : Rat) ≤ 1)
    have h2 := Rat.mul_le_mul_of_nonneg_left (by grind : (1 : Rat) ≤ y) (Rat.le_of_lt hx_pos)
    grind
  have hdiff : (1 : Rat) / x - (1 : Rat) / y = (y - x) / (x * y) := by grind
  have habs_le : ratAbs ((1 : Rat) / x - (1 : Rat) / y) ≤ ((1 : Nat) : Rat) * ratAbs (x - y) := by
    rw [hdiff, ratAbs_div (Rat.mul_pos hx_pos hy_pos), show y - x = -(x - y) by grind, ratAbs_neg]
    have h1 := rat_div_le_div_of_nonneg_left (ratAbs_nonneg (x - y)) (by grind : (0 : Rat) < 1) hxy_ge1
    grind
  have hb := ratAbs_le_iff.mp habs_le
  rw [← ofRat0_sub, ← ofRat0_neg, ofRat0_le_iff, ofRat0_le_iff]
  exact hb

theorem inv_isLipschitzOn_pos {a b : Rat} (ha : 0 < a) :
    ∃ L : Nat, IsLipschitzOn a b L (fun t => ofRat0 ((1 : Rat) / t)) := by
  obtain ⟨L, hL⟩ := rat_exists_nat_gt ((1 : Rat) / (a * a))
  refine ⟨L, fun x y hx1 _ hy1 _ => ?_⟩
  have hx_pos : 0 < x := by grind
  have hy_pos : 0 < y := by grind
  have hne_x : x ≠ 0 := by grind
  have hne_y : y ≠ 0 := by grind
  have ha2_pos : 0 < a * a := Rat.mul_pos ha ha
  have hxy_ge : a * a ≤ x * y := by
    have h1 := Rat.mul_le_mul_of_nonneg_right (by grind : a ≤ x) (Rat.le_of_lt ha)
    have h2 := Rat.mul_le_mul_of_nonneg_left (by grind : a ≤ y) (Rat.le_of_lt hx_pos)
    grind
  have hdiff : (1 : Rat) / x - (1 : Rat) / y = (y - x) / (x * y) := by grind
  have habs_le : ratAbs ((1 : Rat) / x - (1 : Rat) / y) ≤ (L : Rat) * ratAbs (x - y) := by
    rw [hdiff, ratAbs_div (Rat.mul_pos hx_pos hy_pos), show y - x = -(x - y) by grind, ratAbs_neg]
    have h1 := rat_div_le_div_of_nonneg_left (ratAbs_nonneg (x - y)) ha2_pos hxy_ge
    have h2 : ratAbs (x - y) / (a * a) = ((1 : Rat) / (a * a)) * ratAbs (x - y) := by grind
    have h3 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hL) (ratAbs_nonneg (x - y))
    grind
  have hb := ratAbs_le_iff.mp habs_le
  rw [← ofRat0_sub, ← ofRat0_neg, ofRat0_le_iff, ofRat0_le_iff]
  exact hb

theorem inv_sq_isLipschitzOn_pos {a b : Rat} (ha : 0 < a) :
    ∃ L : Nat, IsLipschitzOn a b L (fun t => ofRat0 ((1 : Rat) / (t * t))) := by
  obtain ⟨L1, hL1⟩ := inv_isLipschitzOn_pos (b := b) ha
  obtain ⟨C, hC⟩ := rat_exists_nat_gt ((1 : Rat) / a)
  have hbd : ∀ x, a ≤ x → x ≤ b → -(ofNat C : Real0) ≤ ofRat0 ((1 : Rat) / x) ∧ ofRat0 ((1 : Rat) / x) ≤ ofNat C := by
    intro x hx1 _
    have h1 := rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 1) ha hx1
    have hpos : (0 : Rat) ≤ (1 : Rat) / x := ratDivNonneg (by grind) (by grind)
    change ofRat0 (-((C : Int) : Rat)) ≤ ofRat0 ((1 : Rat) / x) ∧ ofRat0 ((1 : Rat) / x) ≤ ofRat0 ((C : Int) : Rat)
    rw [ofRat0_le_iff, ofRat0_le_iff]
    have hcast : ((C : Int) : Rat) = (C : Rat) := rfl
    rw [hcast]; grind
  have hmul := isLipschitzOn_mul hbd hbd hL1 hL1
  refine ⟨C * L1 + C * L1, fun x y hx1 hx2 hy1 hy2 => ?_⟩
  have h := hmul x y hx1 hx2 hy1 hy2
  have heq : ∀ t : Rat, ofRat0 ((1 : Rat) / t) * ofRat0 ((1 : Rat) / t) = ofRat0 ((1 : Rat) / (t * t)) := fun t => by
    rw [← ofRat0_mul]; congr 1; grind
  dsimp only at h ⊢; rw [heq x, heq y] at h; exact h

/-- **Textbook Natural Logarithm `lnQ a := ∫_1^a (1 / t) dt`** for rational `a ≥ 1`. -/
noncomputable def lnQ (a : Rat) (ha : 1 ≤ a) : Real0 :=
  riemannInt 1 a (fun t => ofRat0 ((1 : Rat) / t)) 1 ha (inv_isLipschitzOn_ge1 Rat.le_refl)

theorem lnQ_one : lnQ 1 Rat.le_refl = 0 := riemannInt_same_endpoints 1 _ 1 _

/-- **Logarithm Homomorphism**: `lnQ (a * b) = lnQ a + lnQ b` for all `a, b ≥ 1`. -/
theorem lnQ_mul {a b : Rat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    lnQ (a * b) (by have := Rat.mul_le_mul_of_nonneg_left hb (by grind : 0 ≤ a); grind) =
    lnQ a ha + lnQ b hb := by
  have hab : a ≤ a * b := by
    have := Rat.mul_le_mul_of_nonneg_left hb (by grind : 0 ≤ a); grind
  unfold lnQ
  rw [riemannInt_split ha hab]
  congr 1
  have hlip_aff : IsLipschitzOn (a * 1 + 0) (a * b + 0) 1 (fun t => ofRat0 ((1 : Rat) / t)) := by
    have h1 : a * 1 + 0 = a := by grind
    have h2 : a * b + 0 = a * b := by grind
    rw [h1, h2]; exact inv_isLipschitzOn_ge1 ha
  have hlip_u : IsLipschitzOn 1 b 1 (fun u => ofRat0 ((1 : Rat) / (a * u + 0))) := by
    intro x y hx1 hx2 hy1 hy2
    have ha_ne : a ≠ 0 := by grind
    have hscale : ∀ t : Rat, ofRat0 ((1 : Rat) / (a * t + 0)) = ofRat0 ((1 : Rat) / a) * ofRat0 ((1 : Rat) / t) := fun t => by
      rw [← ofRat0_mul]; congr 1; grind
    dsimp only; rw [hscale x, hscale y]
    have hfa : -(ofNat 1 : Real0) ≤ ofRat0 ((1 : Rat) / a) ∧ ofRat0 ((1 : Rat) / a) ≤ ofNat 1 := by
      change ofRat0 (-((1 : Int) : Rat)) ≤ _ ∧ _ ≤ ofRat0 ((1 : Int) : Rat)
      rw [ofRat0_le_iff, ofRat0_le_iff]
      have h1 := rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) < 1) ha
      have h2 := ratDivNonneg (by grind : (0 : Rat) ≤ 1) (by grind : 0 < a)
      grind
    have hL := isLipschitzOn_mul_left hfa (inv_isLipschitzOn_ge1 (a := 1) (b := b) Rat.le_refl) x y hx1 hx2 hy1 hy2
    simpa [Nat.one_mul] using hL
  have hab0 : a * 1 + 0 ≤ a * b + 0 := by grind
  have haff := riemannInt_affine (u0 := 1) (u1 := b) (α := a) (β := 0)
    (f := fun t => ofRat0 ((1 : Rat) / t)) (Lf := 1) (Lg := 1) hb (by grind : 0 < a) hlip_aff hlip_u
  have hsimp : riemannInt (a * 1 + 0) (a * b + 0) (fun t => ofRat0 ((1 : Rat) / t)) 1 hab0 hlip_aff =
      riemannInt a (a * b) (fun t => ofRat0 ((1 : Rat) / t)) 1 hab
        (isLipschitzOn_subinterval ha Rat.le_refl (inv_isLipschitzOn_ge1 Rat.le_refl)) := by
    have h1 : a * 1 + 0 = a := by grind
    have h2 : a * b + 0 = a * b := by grind
    apply riemannInt_eq_of_isLimitR
    apply isLimitR_congr (s := riemannSum a (a * b) (fun t => ofRat0 ((1 : Rat) / t)))
    · intro N; unfold riemannSum; rw [h1, h2]
    · exact isLimitR_riemannInt a (a * b) (fun t => ofRat0 ((1 : Rat) / t)) 1 hab _
  rw [← hsimp, ← haff]
  obtain ⟨A, hA⟩ := rat_exists_nat_gt a
  have hAb : -(ofNat A : Real0) ≤ ofRat0 a ∧ ofRat0 a ≤ ofNat A := by
    change ofRat0 (-((A : Int) : Rat)) ≤ _ ∧ _ ≤ ofRat0 ((A : Int) : Rat)
    rw [ofRat0_le_iff, ofRat0_le_iff]
    have hcast : ((A : Int) : Rat) = (A : Rat) := rfl; rw [hcast]; grind
  rw [← riemannInt_mul_left hb hAb hlip_u]
  apply riemannInt_congr
  intro x hx1 _
  rw [← ofRat0_mul]; congr 1
  have ha_ne : a ≠ 0 := by grind
  have hx_ne : x ≠ 0 := by grind
  grind

theorem lnQ_step_bounds (k : Nat) (hk : 1 ≤ k) :
    ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤
      lnQ ((k + 1 : Nat) : Rat) ((rat_natCast_le 1 (k + 1)).mpr (by omega)) -
      lnQ (k : Rat) ((rat_natCast_le 1 k).mpr hk) ∧
    lnQ ((k + 1 : Nat) : Rat) ((rat_natCast_le 1 (k + 1)).mpr (by omega)) -
      lnQ (k : Rat) ((rat_natCast_le 1 k).mpr hk) ≤
      ofRat0 ((1 : Rat) / (k : Rat)) := by
  have hk1 : (1 : Rat) ≤ (k : Rat) := (rat_natCast_le 1 k).mpr hk
  have hkk : (k : Rat) ≤ ((k + 1 : Nat) : Rat) := (rat_natCast_le k (k + 1)).mpr (by omega)
  have hdiff_eq : lnQ ((k + 1 : Nat) : Rat) ((rat_natCast_le 1 (k + 1)).mpr (by omega)) -
      lnQ (k : Rat) hk1 =
      riemannInt (k : Rat) ((k + 1 : Nat) : Rat) (fun t => ofRat0 ((1 : Rat) / t)) 1 hkk
        (isLipschitzOn_subinterval hk1 Rat.le_refl (inv_isLipschitzOn_ge1 Rat.le_refl)) := by
    unfold lnQ
    rw [riemannInt_split hk1 hkk]
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_comm (riemannInt 1 (k : Rat) _ _ _ _),
        OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, add_zero]
  rw [hdiff_eq]
  have hlen : ((k + 1 : Nat) : Rat) - (k : Rat) = 1 := by rw [Rat.natCast_add]; grind
  constructor
  · have h1 := riemannInt_mono hkk (isLipschitzOn_const (k : Rat) ((k + 1 : Nat) : Rat) (ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat))))
      (isLipschitzOn_subinterval hk1 Rat.le_refl (inv_isLipschitzOn_ge1 Rat.le_refl)) (fun t ht1 ht2 => by
        rw [ofRat0_le_iff]
        exact rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 1) (by grind : 0 < t) ht2)
    rw [riemannInt_const, hlen] at h1
    change (1 : Real0) * _ ≤ _ at h1; rw [OrderedIntRing.one_mul] at h1; exact h1
  · have h2 := riemannInt_mono hkk (isLipschitzOn_subinterval hk1 Rat.le_refl (inv_isLipschitzOn_ge1 Rat.le_refl))
      (isLipschitzOn_const (k : Rat) ((k + 1 : Nat) : Rat) (ofRat0 ((1 : Rat) / (k : Rat)))) (fun t ht1 _ => by
        rw [ofRat0_le_iff]
        exact rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 1) (rat_natCast_pos (by omega)) ht1)
    rw [riemannInt_const, hlen] at h2
    change _ ≤ (1 : Real0) * _ at h2; rw [OrderedIntRing.one_mul] at h2; exact h2

/-- Harmonic numbers `H_n = ∑_{j=1}^n 1/j` in `ℚ`. -/
def harmPos : Nat → Rat
  | 0 => 0
  | n + 1 => harmPos n + (1 : Rat) / ((n + 1 : Nat) : Rat)

/-- **Euler's 1734 Sequence**: `γ_n := H_{n+1} - ln(n + 1)` in `Real0`. -/
noncomputable def gammaSeq (n : Nat) : Real0 :=
  ofRat0 (harmPos (n + 1)) - lnQ ((n + 1 : Nat) : Rat) ((rat_natCast_le 1 (n + 1)).mpr (by omega))

theorem gammaSeq_antitone : ∀ m n : Nat, m ≤ n → gammaSeq n ≤ gammaSeq m := by
  have hstep : ∀ n : Nat, gammaSeq (n + 1) ≤ gammaSeq n := by
    intro n
    have hb := (lnQ_step_bounds (n + 1) (by omega)).1
    unfold gammaSeq
    have hH : ofRat0 (harmPos (n + 2)) = ofRat0 (harmPos (n + 1)) + ofRat0 ((1 : Rat) / ((n + 2 : Nat) : Rat)) := by
      simp only [harmPos, ofRat0_add]
    rw [hH]
    have hL : ofRat0 (harmPos (n + 1)) + ofRat0 ((1 : Rat) / ((n + 2 : Nat) : Rat)) -
        lnQ ((n + 2 : Nat) : Rat) ((rat_natCast_le 1 (n + 2)).mpr (by omega)) ≤
        ofRat0 (harmPos (n + 1)) +
          (lnQ ((n + 2 : Nat) : Rat) ((rat_natCast_le 1 (n + 2)).mpr (by omega)) -
           lnQ ((n + 1 : Nat) : Rat) ((rat_natCast_le 1 (n + 1)).mpr (by omega))) -
        lnQ ((n + 2 : Nat) : Rat) ((rat_natCast_le 1 (n + 2)).mpr (by omega)) :=
      sub_le_subR (add_le_addR (le_reflR _) hb) (le_reflR _)
    have hsimp : ofRat0 (harmPos (n + 1)) +
        (lnQ ((n + 2 : Nat) : Rat) ((rat_natCast_le 1 (n + 2)).mpr (by omega)) -
         lnQ ((n + 1 : Nat) : Rat) ((rat_natCast_le 1 (n + 1)).mpr (by omega))) -
        lnQ ((n + 2 : Nat) : Rat) ((rat_natCast_le 1 (n + 2)).mpr (by omega)) =
        ofRat0 (harmPos (n + 1)) -
        lnQ ((n + 1 : Nat) : Rat) ((rat_natCast_le 1 (n + 1)).mpr (by omega)) := by
      let A := ofRat0 (harmPos (n + 1))
      let B := lnQ ((n + 2 : Nat) : Rat) ((rat_natCast_le 1 (n + 2)).mpr (by omega))
      let C := lnQ ((n + 1 : Nat) : Rat) ((rat_natCast_le 1 (n + 1)).mpr (by omega))
      change A + (B - C) - B = A - C
      simp only [OrderedIntRing.sub_eq_add_neg]
      calc A + (B + -C) + -B
          = A + ((B + -C) + -B) := OrderedIntRing.add_assoc A (B + -C) (-B)
        _ = A + ((-C + B) + -B) := by rw [OrderedIntRing.add_comm B (-C)]
        _ = A + (-C + (B + -B)) := by rw [OrderedIntRing.add_assoc (-C) B (-B)]
        _ = A + (-C + 0) := by rw [OrderedIntRing.add_neg_cancel B]
        _ = A + -C := by rw [add_zero]
    rw [hsimp] at hL; exact hL
  intro m n hmn
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    rw [hm0]; exact le_reflR _
  | succ n ih =>
    by_cases h : m = n + 1
    · rw [h]; exact le_reflR _
    · exact le_transR (hstep n) (ih (by omega))

theorem gammaSeq_nonneg (n : Nat) : (0 : Real0) ≤ gammaSeq n := by
  induction n with
  | zero =>
    unfold gammaSeq
    have h1 : harmPos 1 = 1 := by simp [harmPos]; grind
    have hl1 : lnQ ((1 : Nat) : Rat) _ = 0 := lnQ_one
    rw [h1, hl1]
    rw [OrderedIntRing.sub_eq_add_neg, show -(0 : Real0) = 0 from by
      have h := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h; exact h, add_zero]
    change ofRat0 0 ≤ ofRat0 1; rw [ofRat0_le_iff]; grind
  | succ n ih =>
    -- Prove `ln(n+2) ≤ H_{n+1}` directly by induction!
    have hln_le : ∀ m : Nat, lnQ ((m + 1 : Nat) : Rat) ((rat_natCast_le 1 (m + 1)).mpr (by omega)) ≤
        ofRat0 (harmPos m) := by
      intro m
      induction m with
      | zero =>
        have hl1 : lnQ ((1 : Nat) : Rat) _ = 0 := lnQ_one
        rw [hl1]; simp [harmPos]; exact le_reflR 0
      | succ m ihm =>
        have hstep := (lnQ_step_bounds (m + 1) (by omega)).2
        have hsum := add_le_addR ihm hstep
        have hL : lnQ ((m + 1 : Nat) : Rat) ((rat_natCast_le 1 (m + 1)).mpr (by omega)) +
            (lnQ ((m + 2 : Nat) : Rat) ((rat_natCast_le 1 (m + 2)).mpr (by omega)) -
             lnQ ((m + 1 : Nat) : Rat) ((rat_natCast_le 1 (m + 1)).mpr (by omega))) =
            lnQ ((m + 2 : Nat) : Rat) ((rat_natCast_le 1 (m + 2)).mpr (by omega)) := by
          let A := lnQ ((m + 1 : Nat) : Rat) ((rat_natCast_le 1 (m + 1)).mpr (by omega))
          let B := lnQ ((m + 2 : Nat) : Rat) ((rat_natCast_le 1 (m + 2)).mpr (by omega))
          change A + (B - A) = B
          rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_comm B (-A),
              ← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
        rw [hL, ← ofRat0_add] at hsum
        exact hsum
    have h1 := hln_le (n + 1)
    have hH : ofRat0 (harmPos (n + 1)) ≤ ofRat0 (harmPos (n + 2)) := by
      simp only [harmPos, ofRat0_add]
      have hnn : (0 : Real0) ≤ ofRat0 ((1 : Rat) / ((n + 2 : Nat) : Rat)) := by
        change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact Rat.le_of_lt (rat_inv_pos_nat (n + 1))
      have := add_le_addR (le_reflR (ofRat0 (harmPos (n + 1)))) hnn
      rw [add_zero] at this; exact this
    exact sub_nonneg_iffR.mpr (le_transR h1 hH)

theorem gammaSeq_isCauchyR : IsCauchyR gammaSeq :=
  monotone_dec_isCauchyR gammaSeq_antitone gammaSeq_nonneg

/-- **Concrete Textbook Euler–Mascheroni Constant `γ ∈ Real0`**:
    Literally `γ := lim_{N→∞} (H_N - ∫_1^N dt/t)` inside zero-Mathlib `Real0`! -/
noncomputable def gammaR : Real0 := limR gammaSeq gammaSeq_isCauchyR

theorem isLimitR_gammaR : IsLimitR gammaSeq gammaR := isLimitR_limR gammaSeq gammaSeq_isCauchyR

/-! ### Exponential Integral `E_1(1)` (`E1_R`) and Euler–Gompertz Constant `δ` (`deltaR`) -/

theorem expNeg_div_isLipschitzOn {a b : Rat} (ha : 0 < a) (_hab : a ≤ b) :
    ∃ L : Nat, IsLipschitzOn a b L (fun t => expR (-t) * ofRat0 ((1 : Rat) / t)) := by
  obtain ⟨L1, hL1⟩ := expR_neg_isLipschitzOn a b
  obtain ⟨L2, hL2⟩ := inv_isLipschitzOn_pos (b := b) ha
  obtain ⟨C1, hC1⟩ := real0_archimedean (expR (-a))
  obtain ⟨C2, hC2⟩ := rat_exists_nat_gt ((1 : Rat) / a)
  have hfb : ∀ x, a ≤ x → x ≤ b → -(ofNat C1 : Real0) ≤ expR (-x) ∧ expR (-x) ≤ ofNat C1 := by
    intro x hx1 _
    have hpos := le_of_ltR (expR_pos (-x))
    have hle := le_transR (expR_mono (by grind : -x ≤ -a)) (le_of_ltR hC1)
    have hneg : -(ofNat C1 : Real0) ≤ 0 := by
      have hC1_nn : (0 : Real0) ≤ ofNat C1 := by
        change ofRat0 0 ≤ ofRat0 ((C1 : Int) : Rat); rw [ofRat0_le_iff]; exact rat_natCast_nonneg C1
      have := neg_le_negR hC1_nn
      rw [show -(0 : Real0) = 0 from by
        have h := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h; exact h] at this
      exact this
    exact ⟨le_transR hneg hpos, hle⟩
  have hgb : ∀ x, a ≤ x → x ≤ b → -(ofNat C2 : Real0) ≤ ofRat0 ((1 : Rat) / x) ∧ ofRat0 ((1 : Rat) / x) ≤ ofNat C2 := by
    intro x hx1 _
    have h1 := rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 1) ha hx1
    have hpos := ratDivNonneg (by grind : (0 : Rat) ≤ 1) (by grind : 0 < x)
    change ofRat0 (-((C2 : Int) : Rat)) ≤ _ ∧ _ ≤ ofRat0 ((C2 : Int) : Rat)
    rw [ofRat0_le_iff, ofRat0_le_iff]
    have hcast : ((C2 : Int) : Rat) = (C2 : Rat) := rfl; rw [hcast]; grind
  exact ⟨C1 * L2 + C2 * L1, isLipschitzOn_mul hfb hgb hL1 hL2⟩

/-- Truncated exponential integral `E1Seq n := ∫_1^{n+1} (e^{-t} / t) dt`. -/
noncomputable def E1Seq (n : Nat) : Real0 :=
  let hlip := expNeg_div_isLipschitzOn (a := 1) (b := ((n + 1 : Nat) : Rat))
    (by grind) ((rat_natCast_le 1 (n + 1)).mpr (by omega))
  riemannInt 1 ((n + 1 : Nat) : Rat) (fun t => expR (-t) * ofRat0 ((1 : Rat) / t))
    (Classical.choose hlip) ((rat_natCast_le 1 (n + 1)).mpr (by omega)) (Classical.choose_spec hlip)

theorem expNeg_le_six_div_cube {t : Rat} (ht : 0 < t) :
    expR (-t) ≤ ofRat0 (6 / qPow t 3) := by
  have h3 := expR_ge_cube_div_six (Rat.le_of_lt ht)
  have hpos_t3 : 0 < qPow t 3 := qPow_pos ht 3
  have hpos_e : (0 : Real0) < expR (-t) := expR_pos (-t)
  have hmul := mul_le_mul_of_nonneg_leftR h3 (le_of_ltR hpos_e)
  rw [OrderedIntRing.mul_comm (expR (-t)) (expR t), expR_mul_neg t] at hmul
  have hinv_nn : (0 : Real0) ≤ ofRat0 (6 / qPow t 3) := by
    change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) hpos_t3
  have hmul2 := mul_le_mul_of_nonneg_rightR hmul hinv_nn
  rw [OrderedIntRing.one_mul, OrderedIntRing.mul_assoc, ← ofRat0_mul] at hmul2
  have hcancel : (qPow t 3 / 6) * (6 / qPow t 3) = 1 := by
    have hne : qPow t 3 ≠ 0 := by grind
    grind
  rw [hcancel] at hmul2
  change expR (-t) * 1 ≤ _ at hmul2
  rw [mul_one] at hmul2; exact hmul2

theorem E1Seq_monotone : ∀ m n : Nat, m ≤ n → E1Seq m ≤ E1Seq n := by
  intro m n hmn
  unfold E1Seq
  dsimp only
  have h1m : (1 : Rat) ≤ ((m + 1 : Nat) : Rat) := (rat_natCast_le 1 (m + 1)).mpr (by omega)
  have hmnR : ((m + 1 : Nat) : Rat) ≤ ((n + 1 : Nat) : Rat) := (rat_natCast_le (m + 1) (n + 1)).mpr (by omega)
  let hlipM := expNeg_div_isLipschitzOn (a := 1) (b := ((m + 1 : Nat) : Rat)) (by grind) h1m
  let hlipN := expNeg_div_isLipschitzOn (a := 1) (b := ((n + 1 : Nat) : Rat)) (by grind) ((rat_natCast_le 1 (n + 1)).mpr (by omega))
  rw [riemannInt_split h1m hmnR (Classical.choose_spec hlipN)]
  have hsame : riemannInt 1 ((m + 1 : Nat) : Rat) (fun t => expR (-t) * ofRat0 ((1 : Rat) / t))
        (Classical.choose hlipM) h1m (Classical.choose_spec hlipM) =
      riemannInt 1 ((m + 1 : Nat) : Rat) (fun t => expR (-t) * ofRat0 ((1 : Rat) / t))
        (Classical.choose hlipN) h1m (isLipschitzOn_subinterval Rat.le_refl hmnR (Classical.choose_spec hlipN)) :=
    riemannInt_congr (Classical.choose_spec hlipM) _ (fun _ _ _ => rfl)
  rw [hsame]
  have hnn_tail : (0 : Real0) ≤ riemannInt ((m + 1 : Nat) : Rat) ((n + 1 : Nat) : Rat)
      (fun t => expR (-t) * ofRat0 ((1 : Rat) / t)) (Classical.choose hlipN) hmnR
      (isLipschitzOn_subinterval h1m Rat.le_refl (Classical.choose_spec hlipN)) := by
    have h0 := riemannInt_mono hmnR (isLipschitzOn_const _ _ 0)
      (isLipschitzOn_subinterval h1m Rat.le_refl (Classical.choose_spec hlipN)) (fun t ht1 _ => by
        exact mul_nonnegR (le_of_ltR (expR_pos (-t))) (by
          change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) (by grind)))
    rw [riemannInt_const, mul_zero] at h0; exact h0
  have hadd := add_le_addR (le_reflR (riemannInt 1 ((m + 1 : Nat) : Rat)
      (fun t => expR (-t) * ofRat0 ((1 : Rat) / t)) (Classical.choose hlipN) h1m
      (isLipschitzOn_subinterval Rat.le_refl hmnR (Classical.choose_spec hlipN)))) hnn_tail
  rw [add_zero] at hadd; exact hadd

theorem E1Seq_le_six (n : Nat) : E1Seq n ≤ ofNat 6 := by
  unfold E1Seq; dsimp only
  have h1n : (1 : Rat) ≤ ((n + 1 : Nat) : Rat) := (rat_natCast_le 1 (n + 1)).mpr (by omega)
  let hlip := expNeg_div_isLipschitzOn (a := 1) (b := ((n + 1 : Nat) : Rat)) (by grind) h1n
  obtain ⟨Lsq, hLsq⟩ := inv_sq_isLipschitzOn_pos (a := 1) (b := ((n + 1 : Nat) : Rat)) (by grind)
  have h6_bd : -(ofNat 6 : Real0) ≤ ofNat 6 ∧ (ofNat 6 : Real0) ≤ ofNat 6 :=
    ⟨by change ofRat0 (-((6 : Int) : Rat)) ≤ ofRat0 ((6 : Int) : Rat); rw [ofRat0_le_iff]; grind, le_reflR _⟩
  have hmono := riemannInt_mono h1n (Classical.choose_spec hlip) (isLipschitzOn_mul_left h6_bd hLsq) (fun t ht1 _ => by
    have ht_pos : 0 < t := by grind
    have h1 := expNeg_le_six_div_cube ht_pos
    have h2 := mul_le_mul_of_nonneg_rightR h1 (by
      change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind : (0 : Rat) ≤ 1) ht_pos)
    rw [← ofRat0_mul] at h2
    have h3 : (6 / qPow t 3) * ((1 : Rat) / t) ≤ (6 : Rat) * ((1 : Rat) / (t * t)) := by
      have ht2_pos : 0 < t * t := Rat.mul_pos ht_pos ht_pos
      have ht2_ge1 : 1 ≤ t * t := by
        have hm1 := Rat.mul_le_mul_of_nonneg_right ht1 (by grind : (0 : Rat) ≤ 1)
        have hm2 := Rat.mul_le_mul_of_nonneg_left ht1 (Rat.le_of_lt ht_pos)
        grind
      have ht4_ge : t * t ≤ qPow t 3 * t := by
        have hm := Rat.mul_le_mul_of_nonneg_left ht2_ge1 (Rat.le_of_lt ht2_pos)
        have hrew : t * t * (t * t) = qPow t 3 * t := by simp [qPow]; grind
        grind
      have hdiv := rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 6) ht2_pos ht4_ge
      have hne1 : qPow t 3 ≠ 0 := by have := qPow_pos ht_pos 3; grind
      have hne2 : t ≠ 0 := by grind
      grind
    have h4 : ofRat0 ((6 : Rat) * ((1 : Rat) / (t * t))) = ofNat 6 * ofRat0 ((1 : Rat) / (t * t)) := by
      change ofRat0 _ = ofRat0 ((6 : Int) : Rat) * ofRat0 _; rw [← ofRat0_mul]; rfl
    exact le_transR h2 (by rw [← h4]; exact (ofRat0_le_iff _ _).mpr h3))
  rw [riemannInt_mul_left h1n h6_bd hLsq, riemannInt_inv_sq_eq 1 _ Lsq (by grind) h1n hLsq] at hmono
  have hle1 : ofRat0 ((1 : Rat) / 1 - (1 : Rat) / ((n + 1 : Nat) : Rat)) ≤ 1 := by
    change ofRat0 _ ≤ ofRat0 1; rw [ofRat0_le_iff]
    have hpos := rat_inv_pos_nat n; grind
  have h6_nn : (0 : Real0) ≤ ofNat 6 := by
    change ofRat0 0 ≤ ofRat0 ((6 : Int) : Rat); rw [ofRat0_le_iff]; grind
  have hfin := mul_le_mul_of_nonneg_leftR hle1 h6_nn
  rw [mul_one] at hfin
  exact le_transR hmono hfin

theorem E1Seq_isCauchyR : IsCauchyR E1Seq :=
  monotone_inc_isCauchyR E1Seq_monotone E1Seq_le_six

/-- **Concrete Exponential Integral `E_1(1) := ∫_1^∞ (e^{-t}/t) dt` in `Real0`**. -/
noncomputable def E1_R : Real0 := limR E1Seq E1Seq_isCauchyR

theorem isLimitR_E1_R : IsLimitR E1Seq E1_R := isLimitR_limR E1Seq E1Seq_isCauchyR

/-- **Concrete Textbook Euler–Gompertz Constant `δ := e · E_1(1)` in `Real0`**. -/
noncomputable def deltaR : Real0 := eValR * E1_R

/-- **Textbook Equivalence**: `δ = lim_{N→∞} ∫_0^N (e^{-u} / (1 + u)) du`! -/
theorem deltaR_eq_gompertz_integral :
    ∀ n : Nat,
      let hlip := expNeg_div_isLipschitzOn (a := 1) (b := ((n + 1 : Nat) : Rat))
        (by grind) ((rat_natCast_le 1 (n + 1)).mpr (by omega))
      let hg : IsLipschitzOn 0 (n : Rat) (Classical.choose hlip)
          (fun u => expR (-(1 * u + 1)) * ofRat0 ((1 : Rat) / (1 * u + 1))) := by
        intro x y hx1 hx2 hy1 hy2
        have h := Classical.choose_spec hlip (1 * x + 1) (1 * y + 1)
          (by grind) (by rw [Rat.natCast_add]; grind) (by grind) (by rw [Rat.natCast_add]; grind)
        have hd : ratAbs ((1 * x + 1) - (1 * y + 1)) = ratAbs (x - y) := by
          rw [show (1 * x + 1) - (1 * y + 1) = x - y by grind]
        rw [hd] at h; exact h
      eValR * E1Seq n =
      riemannInt 0 (n : Rat) (fun u => expR (-u) * ofRat0 ((1 : Rat) / (1 + u)))
        (3 * Classical.choose hlip) (rat_natCast_nonneg n) (by
          have he3 : -(ofNat 3 : Real0) ≤ eValR ∧ eValR ≤ ofNat 3 := by
            have hp := le_of_ltR (expR_pos 1)
            have hneg : -(ofNat 3 : Real0) ≤ 0 := by
              change ofRat0 (-((3 : Int) : Rat)) ≤ ofRat0 0; rw [ofRat0_le_iff]; grind
            exact ⟨le_transR hneg hp, expR_one_le_three⟩
          have hm := isLipschitzOn_mul_left he3 hg
          intro x y hx1 hx2 hy1 hy2
          have h := hm x y hx1 hx2 hy1 hy2
          have hrew : ∀ u : Rat, eValR * (expR (-(1 * u + 1)) * ofRat0 ((1 : Rat) / (1 * u + 1))) =
              expR (-u) * ofRat0 ((1 : Rat) / (1 + u)) := fun u => by
            rw [← OrderedIntRing.mul_assoc, show eValR = expR 1 from rfl, ← expR_add]
            have h1 : 1 + -(1 * u + 1) = -u := by grind
            have h2 : 1 * u + 1 = 1 + u := by grind
            rw [h1, h2]
          dsimp only at h ⊢; rw [hrew x, hrew y] at h; exact h) := by
  intro n
  have h1n : (1 : Rat) ≤ ((n + 1 : Nat) : Rat) := (rat_natCast_le 1 (n + 1)).mpr (by omega)
  have hlip := expNeg_div_isLipschitzOn (a := 1) (b := ((n + 1 : Nat) : Rat)) (by grind) h1n
  have he3 : -(ofNat 3 : Real0) ≤ eValR ∧ eValR ≤ ofNat 3 := by
    have hp := le_of_ltR (expR_pos 1)
    have hneg : -(ofNat 3 : Real0) ≤ 0 := by
      change ofRat0 (-((3 : Int) : Rat)) ≤ ofRat0 0; rw [ofRat0_le_iff]; grind
    exact ⟨le_transR hneg hp, expR_one_le_three⟩
  have haff := riemannInt_affine (u0 := 0) (u1 := (n : Rat)) (α := 1) (β := 1)
    (f := fun t => expR (-t) * ofRat0 ((1 : Rat) / t))
    (Lf := Classical.choose hlip) (Lg := Classical.choose hlip)
    (rat_natCast_nonneg n) (by grind : (0 : Rat) < 1)
    (by
      have h0 : (1 : Rat) * 0 + 1 = 1 := by grind
      have h1 : (1 : Rat) * (n : Rat) + 1 = ((n + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; grind
      rw [h0, h1]; exact Classical.choose_spec hlip)
    (by
      intro x y hx1 hx2 hy1 hy2
      have h := Classical.choose_spec hlip (1 * x + 1) (1 * y + 1)
        (by grind) (by rw [Rat.natCast_add]; grind) (by grind) (by rw [Rat.natCast_add]; grind)
      have hd : ratAbs ((1 * x + 1) - (1 * y + 1)) = ratAbs (x - y) := by
        rw [show (1 * x + 1) - (1 * y + 1) = x - y by grind]
      rw [hd] at h; exact h)
  change (1 : Real0) * _ = _ at haff
  rw [OrderedIntRing.one_mul] at haff
  have hg_lip : IsLipschitzOn 0 (n : Rat) (Classical.choose hlip)
      (fun u => expR (-(1 * u + 1)) * ofRat0 ((1 : Rat) / (1 * u + 1))) := by
    intro x y hx1 hx2 hy1 hy2
    have h := Classical.choose_spec hlip (1 * x + 1) (1 * y + 1)
      (by grind) (by rw [Rat.natCast_add]; grind) (by grind) (by rw [Rat.natCast_add]; grind)
    have hd : ratAbs ((1 * x + 1) - (1 * y + 1)) = ratAbs (x - y) := by
      rw [show (1 * x + 1) - (1 * y + 1) = x - y by grind]
    rw [hd] at h; exact h
  have hE1_eq : E1Seq n = riemannInt 0 (n : Rat) (fun u => expR (-(1 * u + 1)) * ofRat0 ((1 : Rat) / (1 * u + 1)))
      (Classical.choose hlip) (rat_natCast_nonneg n) hg_lip := by
    rw [haff]
    unfold E1Seq; dsimp only
    apply riemannInt_eq_of_isLimitR
    apply isLimitR_congr (s := riemannSum ((1 : Rat) * 0 + 1) ((1 : Rat) * (n : Rat) + 1)
      (fun t => expR (-t) * ofRat0 ((1 : Rat) / t)))
    · intro N; unfold riemannSum
      have h0 : (1 : Rat) * 0 + 1 = 1 := by grind
      have h1 : (1 : Rat) * (n : Rat) + 1 = ((n + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; grind
      rw [h0, h1]
    · exact isLimitR_riemannInt _ _ _ _ _ _
  dsimp only
  rw [hE1_eq, ← riemannInt_mul_left (rat_natCast_nonneg n) he3 hg_lip]
  apply riemannInt_congr
  intro u _ _
  rw [← OrderedIntRing.mul_assoc, show eValR = expR 1 from rfl, ← expR_add]
  have h1 : 1 + -(1 * u + 1) = -u := by grind
  have h2 : 1 * u + 1 = 1 + u := by grind
  rw [h1, h2]

/-! ====================================================================================
    SECTION 3: `ein1R`, `einNeg1R`, `einKernel`, `einNegKernel`, AND
               BRIDGE 1 (`gammaR + eInvR * deltaR = ein1R`)
    ==================================================================================== -/

private theorem ratAbs_zero : ratAbs 0 = 0 := ratAbs_of_nonneg Rat.le_refl

private theorem sumUpto_const_rat (N : Nat) (c : Rat) :
    sumUpto N (fun _ => c) = ((N + 1 : Nat) : Rat) * c := by
  induction N with
  | zero => simp [sumUpto]
  | succ k ih => simp only [sumUpto, ih, Rat.natCast_add]; grind

private theorem rat_div_le_div_cross {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  have hbd : 0 < b * d := Rat.mul_pos hb hd
  have hdiv := rat_div_le_div_of_pos_right h hbd
  have hnb : b ≠ 0 := by grind
  have hnd : d ≠ 0 := by grind
  have hL : (a * d) / (b * d) = a / b := by grind
  have hR : (c * b) / (b * d) = c / d := by grind
  rw [hL, hR] at hdiv; exact hdiv

private theorem rat_div_lt_div_cross {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    a / b < c / d := by
  have hbd : 0 < b * d := Rat.mul_pos hb hd
  have hdiv := rat_div_lt_div_of_pos_right h hbd
  have hnb : b ≠ 0 := by grind
  have hnd : d ≠ 0 := by grind
  have hL : (a * d) / (b * d) = a / b := by grind
  have hR : (c * b) / (b * d) = c / d := by grind
  rw [hL, hR] at hdiv; exact hdiv

private theorem sub_mul_rightR (a b c : Real0) : a * c - b * c = (a - b) * c := by
  rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, right_distrib, neg_mul]

private theorem one_sub_add_neg_one_subR (x y : Real0) : (1 - x) + -(1 - y) = y - x := by
  rw [OrderedIntRing.sub_eq_add_neg 1 x, OrderedIntRing.sub_eq_add_neg 1 y,
      neg_add_eqR, neg_negR, OrderedIntRing.sub_eq_add_neg]
  calc (1 + -x) + (-1 + y)
      = (1 + -1) + (y + -x) := by
          rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc (-x),
              OrderedIntRing.add_comm (-x) (-1), OrderedIntRing.add_assoc (-1),
              OrderedIntRing.add_comm (-x) y, ← OrderedIntRing.add_assoc 1 (-1)]
    _ = y + -x := by rw [OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]

private theorem sub_add_cancel_midR (A B C : Real0) : (A + (B - C)) - B = A - C := by
  rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg]
  calc (A + (B + -C)) + -B
      = A + ((B + -C) + -B) := OrderedIntRing.add_assoc A (B + -C) (-B)
    _ = A + ((-C + B) + -B) := by rw [OrderedIntRing.add_comm B (-C)]
    _ = A + (-C + (B + -B)) := by rw [OrderedIntRing.add_assoc (-C) B (-B)]
    _ = A + (-C + 0) := by rw [OrderedIntRing.add_neg_cancel B]
    _ = A + -C := by rw [add_zero]

private theorem sub_sub_rearrR (X Y A B : Real0) : (X - Y) - (A - B) = (X - A) + (B - Y) := by
  rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
      OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR]
  calc (X + -Y) + (-A + B)
      = X + (-Y + (-A + B)) := OrderedIntRing.add_assoc _ _ _
    _ = X + ((-Y + -A) + B) := by rw [← OrderedIntRing.add_assoc (-Y)]
    _ = X + ((-A + -Y) + B) := by rw [OrderedIntRing.add_comm (-Y) (-A)]
    _ = X + (-A + (-Y + B)) := by rw [OrderedIntRing.add_assoc (-A)]
    _ = (X + -A) + (-Y + B) := (OrderedIntRing.add_assoc X (-A) _).symm
    _ = (X + -A) + (B + -Y) := by rw [OrderedIntRing.add_comm (-Y) B]

private theorem inv_fact_succ_tail_le (N d : Nat) :
    sumUpto d (fun t => (1 : Rat) / (fact (N + 2 + t) : Rat)) ≤
    (1 : Rat) / (fact (N + 1) : Rat) - (1 : Rat) / (fact (N + 2 + d) : Rat) := by
  induction d with
  | zero =>
    simp only [sumUpto, Nat.add_zero]
    have hfp := rat_natCast_pos (fact_pos (N + 1))
    have hstep : (fact (N + 2) : Rat) = ((N + 2 : Nat) : Rat) * (fact (N + 1) : Rat) := by
      simp only [fact, Rat.natCast_mul]
    have hge2 : (2 : Rat) ≤ ((N + 2 : Nat) : Rat) := (rat_natCast_le 2 (N + 2)).mpr (by omega)
    have h2 : (2 : Rat) / (fact (N + 2) : Rat) ≤ (1 : Rat) / (fact (N + 1) : Rat) := by
      rw [hstep]
      have hprod_pos : (0 : Rat) < ((N + 2 : Nat) : Rat) * (fact (N + 1) : Rat) :=
        Rat.mul_pos (by grind) hfp
      have hmul : (2 : Rat) * (fact (N + 1) : Rat) ≤ (1 : Rat) * (((N + 2 : Nat) : Rat) * (fact (N + 1) : Rat)) := by
        have := Rat.mul_le_mul_of_nonneg_right hge2 (Rat.le_of_lt hfp); grind
      exact rat_div_le_div_cross hprod_pos hfp hmul
    grind
  | succ d ih =>
    simp only [sumUpto]
    have hfp := rat_natCast_pos (fact_pos (N + 2 + d))
    have hidx : N + 2 + (d + 1) = (N + 2 + d) + 1 := by omega
    rw [hidx]
    have hstep : (fact ((N + 2 + d) + 1) : Rat) = (((N + 2 + d) + 1 : Nat) : Rat) * (fact (N + 2 + d) : Rat) := by
      simp only [fact, Rat.natCast_mul]
    have hge2 : (2 : Rat) ≤ (((N + 2 + d) + 1 : Nat) : Rat) := (rat_natCast_le 2 _).mpr (by omega)
    have h2 : (2 : Rat) / (fact ((N + 2 + d) + 1) : Rat) ≤ (1 : Rat) / (fact (N + 2 + d) : Rat) := by
      rw [hstep]
      have hprod_pos : (0 : Rat) < (((N + 2 + d) + 1 : Nat) : Rat) * (fact (N + 2 + d) : Rat) :=
        Rat.mul_pos (by grind) hfp
      have hmul : (2 : Rat) * (fact (N + 2 + d) : Rat) ≤ (1 : Rat) * ((((N + 2 + d) + 1 : Nat) : Rat) * (fact (N + 2 + d) : Rat)) := by
        have := Rat.mul_le_mul_of_nonneg_right hge2 (Rat.le_of_lt hfp); grind
      exact rat_div_le_div_cross hprod_pos hfp hmul
    grind

private theorem fact_ge_self (n : Nat) : n ≤ fact n := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold fact
    have hfp : 1 ≤ fact n := fact_pos n
    have : (n + 1) * 1 ≤ (n + 1) * fact n := Nat.mul_le_mul_left (n + 1) hfp
    omega

private theorem einTerm_abs_le_inv_fact (m : Nat) :
    ratAbs (signPow m / ((fact m : Rat) * ((m + 1 : Nat) : Rat) * ((m + 1 : Nat) : Rat))) ≤
    (1 : Rat) / (fact (m + 1) : Rat) := by
  have hfp := rat_natCast_pos (fact_pos m)
  have hm1p := rat_natCast_pos (by omega : 0 < m + 1)
  have hden_pos : (0 : Rat) < (fact m : Rat) * ((m + 1 : Nat) : Rat) * ((m + 1 : Nat) : Rat) :=
    Rat.mul_pos (Rat.mul_pos hfp hm1p) hm1p
  rw [ratAbs_div hden_pos, ratAbs_signPow]
  have hge : (fact (m + 1) : Rat) ≤ (fact m : Rat) * ((m + 1 : Nat) : Rat) * ((m + 1 : Nat) : Rat) := by
    have hf1 : (fact (m + 1) : Rat) = ((m + 1 : Nat) : Rat) * (fact m : Rat) := by
      simp only [fact, Rat.natCast_mul]
    rw [hf1]
    have hm1_ge1 : (1 : Rat) ≤ ((m + 1 : Nat) : Rat) := (rat_natCast_le 1 (m + 1)).mpr (by omega)
    have hmul := Rat.mul_le_mul_of_nonneg_left hm1_ge1 (Rat.le_of_lt (Rat.mul_pos hfp hm1p))
    grind
  exact rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 1) (rat_natCast_pos (fact_pos (m + 1))) hge

private theorem einNegTerm_le_inv_fact (m : Nat) :
    (1 : Rat) / (((m + 1 : Nat) : Rat) * (fact (m + 1) : Rat)) ≤ (1 : Rat) / (fact (m + 1) : Rat) := by
  have hfp := rat_natCast_pos (fact_pos (m + 1))
  have hm1_ge1 : (1 : Rat) ≤ ((m + 1 : Nat) : Rat) := (rat_natCast_le 1 (m + 1)).mpr (by omega)
  have hge : (fact (m + 1) : Rat) ≤ ((m + 1 : Nat) : Rat) * (fact (m + 1) : Rat) := by
    have := Rat.mul_le_mul_of_nonneg_right hm1_ge1 (Rat.le_of_lt hfp); grind
  exact rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 1) hfp hge

private theorem posEinTailSum_eq_sumUpto (M : Nat) :
    posEinTailSum (M + 1) = sumUpto M (fun m => (1 : Rat) / (((m + 1 : Nat) : Rat) * (fact (m + 1) : Rat))) := by
  induction M with
  | zero =>
    unfold posEinTailSum sumUpto
    have h0 : posEinTailSum 0 = 0 := rfl
    rw [h0]; grind
  | succ M ih =>
    change posEinTailSum (M + 1) + _ = sumUpto M _ + _
    rw [ih]

theorem einPartial_isCauchy : IsCauchyRat einPartial := by
  intro k
  refine ⟨k + 1, fun m n hm hn => ?_⟩
  have hbound : ∀ a b : Nat, k + 1 ≤ a → a ≤ b → ratAbs (einPartial b - einPartial a) < (1 : Rat) / ((k + 1 : Nat) : Rat) := by
    intro a b ha hab
    by_cases heq : a = b
    · subst heq; rw [show einPartial a - einPartial a = 0 by grind, ratAbs_zero]
      exact rat_inv_pos_nat k
    · have hlt : a < b := by omega
      have hb_eq : b = a + (b - a - 1) + 1 := by omega
      rw [hb_eq]
      unfold einPartial BPartial
      rw [sumUpto_tail_split _ a (b - a - 1)]
      have h1 := ratAbs_sumUpto_le (b - a - 1)
        (fun t => signPow (a + 1 + t) / ((fact (a + 1 + t) : Rat) * (((a + 1 + t) + 1 : Nat) : Rat) * (((a + 1 + t) + 1 : Nat) : Rat)))
      have h2 : sumUpto (b - a - 1) (fun t => ratAbs (signPow (a + 1 + t) / ((fact (a + 1 + t) : Rat) * (((a + 1 + t) + 1 : Nat) : Rat) * (((a + 1 + t) + 1 : Nat) : Rat)))) ≤
          sumUpto (b - a - 1) (fun t => (1 : Rat) / (fact (a + 2 + t) : Rat)) := by
        apply sumUpto_le; intro t _
        have hidx : a + 1 + t + 1 = a + 2 + t := by omega
        exact Rat.le_trans (einTerm_abs_le_inv_fact (a + 1 + t)) (by rw [hidx]; exact Rat.le_refl)
      have h3 := inv_fact_succ_tail_le a (b - a - 1)
      have hnn_last : (0 : Rat) ≤ (1 : Rat) / (fact (a + 2 + (b - a - 1)) : Rat) :=
        ratDivNonneg (by grind) (rat_natCast_pos (fact_pos _))
      have h4 : (1 : Rat) / (fact (a + 1) : Rat) < (1 : Rat) / ((k + 1 : Nat) : Rat) := by
        have hlt_nat : k + 1 < fact (a + 1) := by have := fact_ge_self (a + 1); omega
        exact rat_div_lt_div_cross (rat_natCast_pos (fact_pos (a + 1))) (rat_natCast_pos (by omega : 0 < k + 1))
          (by have := (rat_natCast_lt (k + 1) (fact (a + 1))).mpr hlt_nat; grind)
      grind
  by_cases hmn : m ≤ n
  · rw [show einPartial m - einPartial n = -(einPartial n - einPartial m) by grind, ratAbs_neg]
    exact hbound m n hm hmn
  · exact hbound n m hn (by omega)

theorem einNegPartial_isCauchy : IsCauchyRat einNegPartial := by
  intro k
  refine ⟨k + 1, fun m n hm hn => ?_⟩
  have hbound : ∀ a b : Nat, k + 1 ≤ a → a ≤ b → ratAbs (einNegPartial b - einNegPartial a) < (1 : Rat) / ((k + 1 : Nat) : Rat) := by
    intro a b ha hab
    by_cases heq : a = b
    · subst heq; rw [show einNegPartial a - einNegPartial a = 0 by grind, ratAbs_zero]
      exact rat_inv_pos_nat k
    · have hb_eq : b = a + (b - a - 1) + 1 := by omega
      rw [hb_eq]
      unfold einNegPartial
      rw [posEinTailSum_eq_sumUpto, posEinTailSum_eq_sumUpto]
      rw [sumUpto_tail_split _ a (b - a - 1)]
      have h1 := ratAbs_sumUpto_le (b - a - 1)
        (fun t => (1 : Rat) / ((((a + 1 + t) + 1 : Nat) : Rat) * (fact ((a + 1 + t) + 1) : Rat)))
      have h2 : sumUpto (b - a - 1) (fun t => ratAbs ((1 : Rat) / ((((a + 1 + t) + 1 : Nat) : Rat) * (fact ((a + 1 + t) + 1) : Rat)))) ≤
          sumUpto (b - a - 1) (fun t => (1 : Rat) / (fact (a + 2 + t) : Rat)) := by
        apply sumUpto_le; intro t _
        have hidx : a + 1 + t + 1 = a + 2 + t := by omega
        have hnn : (0 : Rat) ≤ (1 : Rat) / ((((a + 1 + t) + 1 : Nat) : Rat) * (fact ((a + 1 + t) + 1) : Rat)) :=
          ratDivNonneg (by grind) (Rat.mul_pos (rat_natCast_pos (by omega)) (rat_natCast_pos (fact_pos _)))
        rw [ratAbs_of_nonneg hnn]
        exact Rat.le_trans (einNegTerm_le_inv_fact (a + 1 + t)) (by rw [hidx]; exact Rat.le_refl)
      have h3 := inv_fact_succ_tail_le a (b - a - 1)
      have hnn_last : (0 : Rat) ≤ (1 : Rat) / (fact (a + 2 + (b - a - 1)) : Rat) :=
        ratDivNonneg (by grind) (rat_natCast_pos (fact_pos _))
      have h4 : (1 : Rat) / (fact (a + 1) : Rat) < (1 : Rat) / ((k + 1 : Nat) : Rat) := by
        have hlt_nat : k + 1 < fact (a + 1) := by have := fact_ge_self (a + 1); omega
        exact rat_div_lt_div_cross (rat_natCast_pos (fact_pos (a + 1))) (rat_natCast_pos (by omega : 0 < k + 1))
          (by have := (rat_natCast_lt (k + 1) (fact (a + 1))).mpr hlt_nat; grind)
      grind
  by_cases hmn : m ≤ n
  · rw [show einNegPartial m - einNegPartial n = -(einNegPartial n - einNegPartial m) by grind, ratAbs_neg]
    exact hbound m n hm hmn
  · exact hbound n m hn (by omega)

/-- Concrete `Ein(1) := ∑_{m=0}^∞ (-1)^m / (m! (m+1)^2) ∈ Real0`. -/
def ein1R : Real0 := limRat einPartial einPartial_isCauchy

theorem isLimitF_ein1R : IsLimitF einPartial ein1R := isLimitF_limRat einPartial einPartial_isCauchy

/-- Concrete `-Ein(-1) := ∑_{m=0}^∞ 1 / ((m+1) (m+1)!) ∈ Real0`. -/
def einNeg1R : Real0 := limRat einNegPartial einNegPartial_isCauchy

theorem isLimitF_einNeg1R : IsLimitF einNegPartial einNeg1R := isLimitF_limRat einNegPartial einNegPartial_isCauchy

/-! ### Uniform Polynomial Approximation of `einKernel` and `einNegKernel` on `[0, 1]` -/

/-- Integrand `(1 - e^{-t}) / t` (continuously extended by `1` at `t = 0`). -/
def einKernel (t : Rat) : Real0 :=
  if t = 0 then 1 else (1 - expR (-t)) * ofRat0 ((1 : Rat) / t)

/-- Integrand `(e^t - 1) / t` (continuously extended by `1` at `t = 0`). -/
def einNegKernel (t : Rat) : Real0 :=
  if t = 0 then 1 else (expR t - 1) * ofRat0 ((1 : Rat) / t)

/-- Degree-`M` Taylor polynomial of `einKernel`: `∑_{m=0}^M (-1)^m t^m / (m+1)!`. -/
def einPoly (M : Nat) (t : Rat) : Rat :=
  sumUpto M (fun m => signPow m * qPow t m / (fact (m + 1) : Rat))

/-- Degree-`M` Taylor polynomial of `einNegKernel`: `∑_{m=0}^M t^m / (m+1)!`. -/
def einNegPoly (M : Nat) (t : Rat) : Rat :=
  sumUpto M (fun m => qPow t m / (fact (m + 1) : Rat))

private theorem qPow_diff_lip_unit {x y : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (m : Nat) :
    ratAbs (qPow x m - qPow y m) ≤ (m : Rat) * ratAbs (x - y) := by
  induction m with
  | zero =>
    simp only [qPow]; rw [show (1 : Rat) - 1 = 0 by grind, ratAbs_zero]; grind
  | succ m ih =>
    simp only [qPow]
    have hsplit : qPow x m * x - qPow y m * y = (qPow x m - qPow y m) * x + qPow y m * (x - y) := by grind
    rw [hsplit]
    have htri := ratAbs_add_le ((qPow x m - qPow y m) * x) (qPow y m * (x - y))
    rw [ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg hx0, ratAbs_of_nonneg (qPow_nonneg hy0 m)] at htri
    have hqym1 : qPow y m ≤ 1 := by
      have h1 := qPow_mono hy0 hy1 m
      have hq1 : qPow 1 m = 1 := qPow_one_eq m
      rw [hq1] at h1; exact h1
    have h1 := Rat.mul_le_mul_of_nonneg_left hx1 (ratAbs_nonneg (qPow x m - qPow y m))
    have h2 := Rat.mul_le_mul_of_nonneg_right hqym1 (ratAbs_nonneg (x - y))
    have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [hcast]; grind

private theorem expPartial_one_le_three (M : Nat) : expPartial 1 M ≤ 3 := by
  have h1 := expR_ge_expPartial (by grind : (0 : Rat) ≤ 1) M
  have h2 : ofRat0 (expPartial 1 M) ≤ ofRat0 (3 : Rat) := le_transR h1 expR_one_le_three
  exact (ofRat0_le_iff _ _).mp h2

private theorem einPoly_zero (M : Nat) : einPoly M 0 = 1 := by
  induction M with
  | zero => simp [einPoly, sumUpto, signPow, qPow, fact]; grind
  | succ M ih =>
    unfold einPoly at ih ⊢; simp only [sumUpto] at ih ⊢
    have hq0 : qPow 0 (M + 1) = 0 := by simp [qPow]
    rw [ih, hq0]; grind

private theorem einNegPoly_zero (M : Nat) : einNegPoly M 0 = 1 := by
  induction M with
  | zero => simp [einNegPoly, sumUpto, qPow, fact]; grind
  | succ M ih =>
    unfold einNegPoly at ih ⊢; simp only [sumUpto] at ih ⊢
    have hq0 : qPow 0 (M + 1) = 0 := by simp [qPow]
    rw [ih, hq0]; grind

private theorem mul_einPoly_eq (M : Nat) (t : Rat) :
    t * einPoly M t = 1 - expPartial (-t) (M + 1) := by
  induction M with
  | zero =>
    simp [einPoly, expPartial, sumUpto, signPow, qPow, fact]; grind
  | succ M ih =>
    unfold einPoly at ih ⊢; unfold expPartial at ih ⊢
    simp only [sumUpto] at ih ⊢
    have hqneg : qPow (-t) (M + 2) = signPow (M + 2) * qPow t (M + 2) := by
      have : -t = (-1 : Rat) * t := by grind
      rw [this, qPow_mul, qPow_neg_one_eq_signPow]
    have hs : signPow (M + 2) = -signPow (M + 1) := signPow_succ (M + 1)
    have hqp : qPow t (M + 2) = qPow t (M + 1) * t := rfl
    rw [Rat.mul_add, ih, hqneg, hs, hqp]; grind

private theorem mul_einNegPoly_eq (M : Nat) (t : Rat) :
    t * einNegPoly M t = expPartial t (M + 1) - 1 := by
  induction M with
  | zero =>
    simp [einNegPoly, expPartial, sumUpto, qPow, fact]; grind
  | succ M ih =>
    unfold einNegPoly at ih ⊢; unfold expPartial at ih ⊢
    simp only [sumUpto] at ih ⊢
    have hqp : qPow t (M + 2) = qPow t (M + 1) * t := rfl
    rw [Rat.mul_add, ih, hqp]; grind

private theorem rat_qpow_div_fact_div_t {t : Rat} (ht0 : 0 < t) (ht1 : t ≤ 1) (k : Nat) :
    (qPow t (k + 1) / (fact (k + 1) : Rat)) * ((1 : Rat) / t) ≤ (1 : Rat) / (fact (k + 1) : Rat) := by
  have hne : t ≠ 0 := by grind
  have hq : qPow t (k + 1) = qPow t k * t := rfl
  have hrew : (qPow t (k + 1) / (fact (k + 1) : Rat)) * ((1 : Rat) / t) =
      qPow t k / (fact (k + 1) : Rat) := by rw [hq]; grind
  rw [hrew]
  have hqk1 : qPow t k ≤ 1 := by
    have h := qPow_mono (Rat.le_of_lt ht0) ht1 k
    have h1 : qPow 1 k = 1 := qPow_one_eq k
    rw [h1] at h; exact h
  exact rat_div_le_div_of_pos_right hqk1 (rat_natCast_pos (fact_pos (k + 1)))

theorem einKernel_approx_einPoly {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (M : Nat) :
    -(ofRat0 ((1 : Rat) / (fact (M + 2) : Rat))) ≤ einKernel t - ofRat0 (einPoly M t) ∧
    einKernel t - ofRat0 (einPoly M t) ≤ ofRat0 ((1 : Rat) / (fact (M + 2) : Rat)) := by
  by_cases h0 : t = 0
  · subst h0; unfold einKernel; simp only [↓reduceIte, einPoly_zero]
    rw [show (1 : Real0) - ofRat0 1 = 0 from by
      change (1 : Real0) - 1 = 0; rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_neg_cancel]]
    have hnn : (0 : Rat) ≤ (1 : Rat) / (fact (M + 2) : Rat) := ratDivNonneg (by grind) (rat_natCast_pos (fact_pos _))
    rw [← ofRat0_neg]; change ofRat0 _ ≤ ofRat0 0 ∧ ofRat0 0 ≤ ofRat0 _
    rw [ofRat0_le_iff, ofRat0_le_iff]; grind
  · have ht_pos : 0 < t := by grind
    unfold einKernel; simp only [h0, ↓reduceIte]
    have hpoly_eq : ofRat0 (einPoly M t) = (1 - ofRat0 (expPartial (-t) (M + 1))) * ofRat0 ((1 : Rat) / t) := by
      rw [show (1 : Real0) = ofRat0 1 from rfl, ← ofRat0_sub, ← ofRat0_mul]; congr 1
      have hm := mul_einPoly_eq M t; grind
    rw [hpoly_eq]
    have hdiff : (1 - expR (-t)) * ofRat0 ((1 : Rat) / t) -
        (1 - ofRat0 (expPartial (-t) (M + 1))) * ofRat0 ((1 : Rat) / t) =
        -(expR (-t) - ofRat0 (expPartial (-t) (M + 1))) * ofRat0 ((1 : Rat) / t) := by
      have hsub1 : (1 - expR (-t)) - (1 - ofRat0 (expPartial (-t) (M + 1))) =
          -(expR (-t) - ofRat0 (expPartial (-t) (M + 1))) := by
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
            OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, neg_add_eqR, neg_negR]
        calc (1 + -expR (-t)) + (-1 + ofRat0 (expPartial (-t) (M + 1)))
            = (1 + -1) + (-expR (-t) + ofRat0 (expPartial (-t) (M + 1))) := by
                rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc (-expR (-t)),
                    OrderedIntRing.add_comm (-expR (-t)) (-1), OrderedIntRing.add_assoc (-1),
                    ← OrderedIntRing.add_assoc 1 (-1)]
          _ = -expR (-t) + ofRat0 (expPartial (-t) (M + 1)) := by
                rw [OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
      rw [sub_mul_rightR, hsub1]
    rw [hdiff]
    have htb := expR_neg_taylor_bounds ht0 ht1 (M + 1)
    have hinv_nn : (0 : Real0) ≤ ofRat0 ((1 : Rat) / t) := by
      change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) ht_pos
    have hneg_lo : -(ofRat0 (qPow t (M + 2) / (fact (M + 2) : Rat))) ≤ -(expR (-t) - ofRat0 (expPartial (-t) (M + 1))) :=
      neg_le_negR htb.2
    have hneg_hi : -(expR (-t) - ofRat0 (expPartial (-t) (M + 1))) ≤ ofRat0 (qPow t (M + 2) / (fact (M + 2) : Rat)) := by
      have h := neg_le_negR htb.1; rwa [neg_negR] at h
    have hmul_lo := mul_le_mul_of_nonneg_rightR hneg_lo hinv_nn
    have hmul_hi := mul_le_mul_of_nonneg_rightR hneg_hi hinv_nn
    have hcap : ofRat0 (qPow t (M + 2) / (fact (M + 2) : Rat)) * ofRat0 ((1 : Rat) / t) ≤
        ofRat0 ((1 : Rat) / (fact (M + 2) : Rat)) := by
      rw [← ofRat0_mul, ofRat0_le_iff]
      exact rat_qpow_div_fact_div_t ht_pos ht1 (M + 1)
    rw [neg_mul] at hmul_lo
    exact ⟨le_transR (neg_le_negR hcap) hmul_lo, le_transR hmul_hi hcap⟩

theorem einNegKernel_approx_einNegPoly {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (M : Nat) :
    (0 : Real0) ≤ einNegKernel t - ofRat0 (einNegPoly M t) ∧
    einNegKernel t - ofRat0 (einNegPoly M t) ≤ ofRat0 ((2 : Rat) / (fact (M + 2) : Rat)) := by
  by_cases h0 : t = 0
  · subst h0; unfold einNegKernel; simp only [↓reduceIte, einNegPoly_zero]
    rw [show (1 : Real0) - ofRat0 1 = 0 from by
      change (1 : Real0) - 1 = 0; rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_neg_cancel]]
    exact ⟨le_reflR 0, by change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) (rat_natCast_pos (fact_pos _))⟩
  · have ht_pos : 0 < t := by grind
    unfold einNegKernel; simp only [h0, ↓reduceIte]
    have hpoly_eq : ofRat0 (einNegPoly M t) = (ofRat0 (expPartial t (M + 1)) - 1) * ofRat0 ((1 : Rat) / t) := by
      rw [show (1 : Real0) = ofRat0 1 from rfl, ← ofRat0_sub, ← ofRat0_mul]; congr 1
      have hm := mul_einNegPoly_eq M t; grind
    rw [hpoly_eq]
    have hdiff : (expR t - 1) * ofRat0 ((1 : Rat) / t) -
        (ofRat0 (expPartial t (M + 1)) - 1) * ofRat0 ((1 : Rat) / t) =
        (expR t - ofRat0 (expPartial t (M + 1))) * ofRat0 ((1 : Rat) / t) := by
      have hsub1 : (expR t - 1) - (ofRat0 (expPartial t (M + 1)) - 1) =
          expR t - ofRat0 (expPartial t (M + 1)) := by
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
            OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR]
        calc (expR t + -1) + (-ofRat0 (expPartial t (M + 1)) + 1)
            = (expR t + -ofRat0 (expPartial t (M + 1))) + (-1 + 1) := by
                rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc (-1),
                    OrderedIntRing.add_comm (-1) (-ofRat0 (expPartial t (M + 1))),
                    OrderedIntRing.add_assoc (-ofRat0 (expPartial t (M + 1))),
                    ← OrderedIntRing.add_assoc (expR t)]
          _ = expR t + -ofRat0 (expPartial t (M + 1)) := by
                rw [OrderedIntRing.add_comm (-1) 1, OrderedIntRing.add_neg_cancel, add_zero]
      rw [sub_mul_rightR, hsub1]
    rw [hdiff]
    have htb := expR_pos_taylor_bounds ht0 ht1 (M + 1)
    have hinv_nn : (0 : Real0) ≤ ofRat0 ((1 : Rat) / t) := by
      change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) ht_pos
    have hlo : (0 : Real0) ≤ (expR t - ofRat0 (expPartial t (M + 1))) * ofRat0 ((1 : Rat) / t) := by
      have h := mul_le_mul_of_nonneg_rightR htb.1 hinv_nn
      rwa [zero_mul] at h
    have hhi := mul_le_mul_of_nonneg_rightR htb.2 hinv_nn
    have hcap : ofRat0 (2 * (qPow t (M + 2) / (fact (M + 2) : Rat))) * ofRat0 ((1 : Rat) / t) ≤
        ofRat0 ((2 : Rat) / (fact (M + 2) : Rat)) := by
      rw [← ofRat0_mul, ofRat0_le_iff]
      have h := rat_qpow_div_fact_div_t ht_pos ht1 (M + 1)
      have hm := Rat.mul_le_mul_of_nonneg_left h (by grind : (0 : Rat) ≤ 2)
      grind
    exact ⟨hlo, le_transR hhi hcap⟩

private theorem einPoly_lip_rat {x y : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (M : Nat) :
    ratAbs (einPoly M x - einPoly M y) ≤ (3 : Rat) * ratAbs (x - y) := by
  unfold einPoly
  rw [← sumUpto_sub]
  have h1 := ratAbs_sumUpto_le M (fun m => signPow m * qPow x m / (fact (m + 1) : Rat) - signPow m * qPow y m / (fact (m + 1) : Rat))
  have h2 : sumUpto M (fun m => ratAbs (signPow m * qPow x m / (fact (m + 1) : Rat) - signPow m * qPow y m / (fact (m + 1) : Rat))) ≤
      sumUpto M (fun m => ((1 : Rat) / (fact m : Rat)) * ratAbs (x - y)) := by
    apply sumUpto_le; intro m _
    have hfac : signPow m * qPow x m / (fact (m + 1) : Rat) - signPow m * qPow y m / (fact (m + 1) : Rat) =
        signPow m * (qPow x m - qPow y m) / (fact (m + 1) : Rat) := by grind
    rw [hfac, ratAbs_div (rat_natCast_pos (fact_pos (m + 1))), ratAbs_mul, ratAbs_signPow, Rat.one_mul]
    have hqd := qPow_diff_lip_unit hx0 hx1 hy0 hy1 m
    have hdiv : ratAbs (qPow x m - qPow y m) / (fact (m + 1) : Rat) ≤
        ((m : Rat) * ratAbs (x - y)) / (fact (m + 1) : Rat) :=
      rat_div_le_div_of_pos_right hqd (rat_natCast_pos (fact_pos (m + 1)))
    have hmlt : ((m : Rat) * ratAbs (x - y)) / (fact (m + 1) : Rat) ≤
        ((1 : Rat) / (fact m : Rat)) * ratAbs (x - y) := by
      have hf1 : (fact (m + 1) : Rat) = ((m + 1 : Nat) : Rat) * (fact m : Rat) := by
        simp only [fact, Rat.natCast_mul]
      rw [hf1]
      have hfp := rat_natCast_pos (fact_pos m)
      have hm1p := rat_natCast_pos (by omega : 0 < m + 1)
      have hle_m : (m : Rat) ≤ ((m + 1 : Nat) : Rat) := (rat_natCast_le m (m + 1)).mpr (by omega)
      have hratio : (m : Rat) / ((m + 1 : Nat) : Rat) ≤ 1 := by
        have := rat_div_le_div_cross hm1p (by grind : (0 : Rat) < 1) (by grind : (m : Rat) * 1 ≤ 1 * ((m + 1 : Nat) : Rat))
        grind
      have hnn := ratDivNonneg (ratAbs_nonneg (x - y)) hfp
      have hmul := Rat.mul_le_mul_of_nonneg_right hratio hnn
      have hne1 : (fact m : Rat) ≠ 0 := by grind
      have hne2 : ((m + 1 : Nat) : Rat) ≠ 0 := by grind
      have hrew : (m : Rat) * ratAbs (x - y) / (((m + 1 : Nat) : Rat) * (fact m : Rat)) =
          ((m : Rat) / ((m + 1 : Nat) : Rat)) * (ratAbs (x - y) / (fact m : Rat)) := by grind
      rw [hrew]; grind
    exact Rat.le_trans hdiv hmlt
  rw [sumUpto_mul_right] at h2
  have h3 : sumUpto M (fun m => (1 : Rat) / (fact m : Rat)) = expPartial 1 M := by
    unfold expPartial; apply sumUpto_congr; intro m _
    have hq1 : qPow 1 m = 1 := qPow_one_eq m
    rw [hq1]
  rw [h3] at h2
  have h4 := Rat.mul_le_mul_of_nonneg_right (expPartial_one_le_three M) (ratAbs_nonneg (x - y))
  exact Rat.le_trans (Rat.le_trans h1 h2) h4

private theorem einNegPoly_lip_rat {x y : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (M : Nat) :
    ratAbs (einNegPoly M x - einNegPoly M y) ≤ (3 : Rat) * ratAbs (x - y) := by
  unfold einNegPoly
  rw [← sumUpto_sub]
  have h1 := ratAbs_sumUpto_le M (fun m => qPow x m / (fact (m + 1) : Rat) - qPow y m / (fact (m + 1) : Rat))
  have h2 : sumUpto M (fun m => ratAbs (qPow x m / (fact (m + 1) : Rat) - qPow y m / (fact (m + 1) : Rat))) ≤
      sumUpto M (fun m => ((1 : Rat) / (fact m : Rat)) * ratAbs (x - y)) := by
    apply sumUpto_le; intro m _
    have hfac : qPow x m / (fact (m + 1) : Rat) - qPow y m / (fact (m + 1) : Rat) =
        (qPow x m - qPow y m) / (fact (m + 1) : Rat) := by grind
    rw [hfac, ratAbs_div (rat_natCast_pos (fact_pos (m + 1)))]
    have hqd := qPow_diff_lip_unit hx0 hx1 hy0 hy1 m
    have hdiv : ratAbs (qPow x m - qPow y m) / (fact (m + 1) : Rat) ≤
        ((m : Rat) * ratAbs (x - y)) / (fact (m + 1) : Rat) :=
      rat_div_le_div_of_pos_right hqd (rat_natCast_pos (fact_pos (m + 1)))
    have hmlt : ((m : Rat) * ratAbs (x - y)) / (fact (m + 1) : Rat) ≤
        ((1 : Rat) / (fact m : Rat)) * ratAbs (x - y) := by
      have hf1 : (fact (m + 1) : Rat) = ((m + 1 : Nat) : Rat) * (fact m : Rat) := by
        simp only [fact, Rat.natCast_mul]
      rw [hf1]
      have hfp := rat_natCast_pos (fact_pos m)
      have hm1p := rat_natCast_pos (by omega : 0 < m + 1)
      have hle_m : (m : Rat) ≤ ((m + 1 : Nat) : Rat) := (rat_natCast_le m (m + 1)).mpr (by omega)
      have hratio : (m : Rat) / ((m + 1 : Nat) : Rat) ≤ 1 := by
        have := rat_div_le_div_cross hm1p (by grind : (0 : Rat) < 1) (by grind : (m : Rat) * 1 ≤ 1 * ((m + 1 : Nat) : Rat))
        grind
      have hnn := ratDivNonneg (ratAbs_nonneg (x - y)) hfp
      have hmul := Rat.mul_le_mul_of_nonneg_right hratio hnn
      have hne1 : (fact m : Rat) ≠ 0 := by grind
      have hne2 : ((m + 1 : Nat) : Rat) ≠ 0 := by grind
      have hrew : (m : Rat) * ratAbs (x - y) / (((m + 1 : Nat) : Rat) * (fact m : Rat)) =
          ((m : Rat) / ((m + 1 : Nat) : Rat)) * (ratAbs (x - y) / (fact m : Rat)) := by grind
      rw [hrew]; grind
    exact Rat.le_trans hdiv hmlt
  rw [sumUpto_mul_right] at h2
  have h3 : sumUpto M (fun m => (1 : Rat) / (fact m : Rat)) = expPartial 1 M := by
    unfold expPartial; apply sumUpto_congr; intro m _
    have hq1 : qPow 1 m = 1 := qPow_one_eq m
    rw [hq1]
  rw [h3] at h2
  have h4 := Rat.mul_le_mul_of_nonneg_right (expPartial_one_le_three M) (ratAbs_nonneg (x - y))
  exact Rat.le_trans (Rat.le_trans h1 h2) h4

private theorem isLimitR_inv_fact_zero :
    IsLimitR (fun M => ofRat0 ((1 : Rat) / (fact (M + 2) : Rat))) 0 := by
  apply isLimitR_of_tail_bound
  intro k
  refine ⟨k, fun M hM => ?_⟩
  have hsub : ofRat0 ((1 : Rat) / (fact (M + 2) : Rat)) - 0 = ofRat0 ((1 : Rat) / (fact (M + 2) : Rat)) := by
    rw [OrderedIntRing.sub_eq_add_neg, show -(0 : Real0) = 0 from by
      have h := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h; exact h, add_zero]
  rw [hsub]
  have hinv_eq : (OrderedNatInvRing.invNat (k + 1) : Real0) = ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat)) := by
    rw [← ofRat_eq_ofRat0]; exact (ofRat_invNat (F := Real0) (k + 1) (by omega)).symm
  rw [hinv_eq, ← ofRat0_neg, ofRat0_le_iff, ofRat0_le_iff]
  have hle : k + 1 ≤ fact (M + 2) := by have := fact_ge_self (M + 2); omega
  have h1 := rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 1) (rat_natCast_pos (by omega : 0 < k + 1))
    ((rat_natCast_le (k + 1) (fact (M + 2))).mpr hle)
  have hnn : (0 : Rat) ≤ (1 : Rat) / (fact (M + 2) : Rat) := ratDivNonneg (by grind) (rat_natCast_pos (fact_pos _))
  have hnn2 : (0 : Rat) ≤ (1 : Rat) / ((k + 1 : Nat) : Rat) := ratDivNonneg (by grind) (rat_natCast_pos (by omega))
  grind

theorem einKernel_isLipschitzOn : IsLipschitzOn 0 1 3 einKernel := by
  intro x y hx0 hx1 hy0 hy1
  have hlim_x : IsLimitR (fun M => ofRat0 (einPoly M x)) (einKernel x) := by
    apply isLimitR_of_tail_bound; intro k; refine ⟨k, fun M hM => ?_⟩
    have ha := einKernel_approx_einPoly hx0 hx1 M
    have hflip : ofRat0 (einPoly M x) - einKernel x = -(einKernel x - ofRat0 (einPoly M x)) := by
      rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]
    rw [hflip]
    have hcap : ofRat0 ((1 : Rat) / (fact (M + 2) : Rat)) ≤ OrderedNatInvRing.invNat (k + 1) := by
      have hinv_eq : (OrderedNatInvRing.invNat (k + 1) : Real0) = ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat)) := by
        rw [← ofRat_eq_ofRat0]; exact (ofRat_invNat (F := Real0) (k + 1) (by omega)).symm
      rw [hinv_eq, ofRat0_le_iff]
      have hle : k + 1 ≤ fact (M + 2) := by have := fact_ge_self (M + 2); omega
      exact rat_div_le_div_of_nonneg_left (by grind) (rat_natCast_pos (by omega)) ((rat_natCast_le _ _).mpr hle)
    have hlo := le_transR (neg_le_negR hcap) (neg_le_negR ha.2)
    have hhi := le_transR (by have h := neg_le_negR ha.1; rwa [neg_negR] at h) hcap
    exact ⟨hlo, hhi⟩
  have hlim_y : IsLimitR (fun M => ofRat0 (einPoly M y)) (einKernel y) := by
    apply isLimitR_of_tail_bound; intro k; refine ⟨k, fun M hM => ?_⟩
    have ha := einKernel_approx_einPoly hy0 hy1 M
    have hflip : ofRat0 (einPoly M y) - einKernel y = -(einKernel y - ofRat0 (einPoly M y)) := by
      rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]
    rw [hflip]
    have hcap : ofRat0 ((1 : Rat) / (fact (M + 2) : Rat)) ≤ OrderedNatInvRing.invNat (k + 1) := by
      have hinv_eq : (OrderedNatInvRing.invNat (k + 1) : Real0) = ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat)) := by
        rw [← ofRat_eq_ofRat0]; exact (ofRat_invNat (F := Real0) (k + 1) (by omega)).symm
      rw [hinv_eq, ofRat0_le_iff]
      have hle : k + 1 ≤ fact (M + 2) := by have := fact_ge_self (M + 2); omega
      exact rat_div_le_div_of_nonneg_left (by grind) (rat_natCast_pos (by omega)) ((rat_natCast_le _ _).mpr hle)
    have hlo := le_transR (neg_le_negR hcap) (neg_le_negR ha.2)
    have hhi := le_transR (by have h := neg_le_negR ha.1; rwa [neg_negR] at h) hcap
    exact ⟨hlo, hhi⟩
  have hlim_diff := isLimitR_sub hlim_x hlim_y
  constructor
  · apply isLimitR_le_of_le (isLimitR_const _) hlim_diff
    intro M; rw [← ofRat0_sub, ← ofRat0_neg, ofRat0_le_iff]
    have h := ratAbs_le_iff.mp (einPoly_lip_rat hx0 hx1 hy0 hy1 M)
    exact h.1
  · apply isLimitR_le_of_le hlim_diff (isLimitR_const _)
    intro M; rw [← ofRat0_sub, ofRat0_le_iff]
    have h := ratAbs_le_iff.mp (einPoly_lip_rat hx0 hx1 hy0 hy1 M)
    exact h.2

theorem einNegKernel_isLipschitzOn : IsLipschitzOn 0 1 3 einNegKernel := by
  intro x y hx0 hx1 hy0 hy1
  have hlim_pt : ∀ z : Rat, 0 ≤ z → z ≤ 1 → IsLimitR (fun M => ofRat0 (einNegPoly M z)) (einNegKernel z) := by
    intro z hz0 hz1
    apply isLimitR_of_tail_bound; intro k; refine ⟨2 * k + 1, fun M hM => ?_⟩
    have ha := einNegKernel_approx_einNegPoly hz0 hz1 M
    have hflip : ofRat0 (einNegPoly M z) - einNegKernel z = -(einNegKernel z - ofRat0 (einNegPoly M z)) := by
      rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]
    rw [hflip]
    have hcap : ofRat0 ((2 : Rat) / (fact (M + 2) : Rat)) ≤ OrderedNatInvRing.invNat (k + 1) := by
      have hinv_eq : (OrderedNatInvRing.invNat (k + 1) : Real0) = ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat)) := by
        rw [← ofRat_eq_ofRat0]; exact (ofRat_invNat (F := Real0) (k + 1) (by omega)).symm
      rw [hinv_eq, ofRat0_le_iff]
      have hle : 2 * (k + 1) ≤ fact (M + 2) := by have := fact_ge_self (M + 2); omega
      exact rat_div_le_div_cross (rat_natCast_pos (fact_pos (M + 2))) (rat_natCast_pos (by omega : 0 < k + 1))
        (by have hcast := (rat_natCast_le (2 * (k + 1)) (fact (M + 2))).mpr hle; rw [Rat.natCast_mul] at hcast; grind)
    have hneg0 : -(einNegKernel z - ofRat0 (einNegPoly M z)) ≤ 0 := by
      have h := neg_le_negR ha.1
      rw [show -(0 : Real0) = 0 from by
        have h0 := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h0; exact h0] at h
      exact h
    have hinv_nn : (0 : Real0) ≤ OrderedNatInvRing.invNat (k + 1) := by
      have hinv_eq : (OrderedNatInvRing.invNat (k + 1) : Real0) = ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat)) := by
        rw [← ofRat_eq_ofRat0]; exact (ofRat_invNat (F := Real0) (k + 1) (by omega)).symm
      rw [hinv_eq]; change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) (rat_natCast_pos (by omega))
    exact ⟨le_transR (neg_le_negR hcap) (neg_le_negR ha.2), le_transR hneg0 hinv_nn⟩
  have hlim_diff := isLimitR_sub (hlim_pt x hx0 hx1) (hlim_pt y hy0 hy1)
  constructor
  · apply isLimitR_le_of_le (isLimitR_const _) hlim_diff
    intro M; rw [← ofRat0_sub, ← ofRat0_neg, ofRat0_le_iff]
    exact (ratAbs_le_iff.mp (einNegPoly_lip_rat hx0 hx1 hy0 hy1 M)).1
  · apply isLimitR_le_of_le hlim_diff (isLimitR_const _)
    intro M; rw [← ofRat0_sub, ofRat0_le_iff]
    exact (ratAbs_le_iff.mp (einNegPoly_lip_rat hx0 hx1 hy0 hy1 M)).2

private theorem qPow_isLipschitzOn_unit (m : Nat) :
    IsLipschitzOn 0 1 m (fun t => ofRat0 (qPow t m)) := by
  intro x y hx0 hx1 hy0 hy1
  rw [← ofRat0_sub, ← ofRat0_neg, ofRat0_le_iff, ofRat0_le_iff]
  exact ratAbs_le_iff.mp (qPow_diff_lip_unit hx0 hx1 hy0 hy1 m)

private theorem riemannInt_qPow_unit (m : Nat) :
    riemannInt 0 1 (fun t => ofRat0 (qPow t m)) m (by grind) (qPow_isLipschitzOn_unit m) =
    ofRat0 ((1 : Rat) / ((m + 1 : Nat) : Rat)) := by
  have h := riemannInt_pow_eq 0 1 (m + 1) m (by omega) Rat.le_refl (by grind) (qPow_isLipschitzOn_unit m)
  have hq1 : qPow 1 (m + 1) = 1 := qPow_one_eq (m + 1)
  have hq0 : qPow 0 (m + 1) = 0 := by simp [qPow]
  rw [hq1, hq0, show (1 : Rat) - 0 = 1 by grind] at h
  have hmul := congrArg (fun z => OrderedNatInvRing.invNat (m + 1) * z) h
  rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (m + 1)),
      OrderedNatInvRing.mul_invNat (m + 1) (by omega), OrderedIntRing.one_mul] at hmul
  have h1 : OrderedNatInvRing.invNat (m + 1) * ofRat0 (1 : Rat) = ofRat0 ((1 : Rat) / ((m + 1 : Nat) : Rat)) := by
    change OrderedNatInvRing.invNat (m + 1) * (1 : Real0) = _
    rw [mul_one, ← ofRat_eq_ofRat0]; exact (ofRat_invNat (F := Real0) (m + 1) (by omega)).symm
  rw [h1] at hmul; exact hmul

private theorem einPoly_isLipschitzOn (M : Nat) :
    IsLipschitzOn 0 1 3 (fun t => ofRat0 (einPoly M t)) := fun x y hx0 hx1 hy0 hy1 => by
  rw [← ofRat0_sub, ← ofRat0_neg, ofRat0_le_iff, ofRat0_le_iff]
  exact ratAbs_le_iff.mp (einPoly_lip_rat hx0 hx1 hy0 hy1 M)

private theorem einNegPoly_isLipschitzOn (M : Nat) :
    IsLipschitzOn 0 1 3 (fun t => ofRat0 (einNegPoly M t)) := fun x y hx0 hx1 hy0 hy1 => by
  rw [← ofRat0_sub, ← ofRat0_neg, ofRat0_le_iff, ofRat0_le_iff]
  exact ratAbs_le_iff.mp (einNegPoly_lip_rat hx0 hx1 hy0 hy1 M)

private theorem riemannInt_einPoly_eq (M : Nat) :
    riemannInt 0 1 (fun t => ofRat0 (einPoly M t)) 3 (by grind) (einPoly_isLipschitzOn M) =
    ofRat0 (einPartial M) := by
  induction M with
  | zero =>
    have hcon : ∀ t : Rat, 0 ≤ t → t ≤ 1 → ofRat0 (einPoly 0 t) = ofRat0 (1 : Rat) := fun t _ _ => by
      congr 1; simp [einPoly, sumUpto, signPow, qPow, fact]; grind
    rw [riemannInt_congr (einPoly_isLipschitzOn 0) (isLipschitzOn_const 0 1 (ofRat0 1)) hcon, riemannInt_const]
    rw [← ofRat0_mul]; congr 1
    simp [einPartial, BPartial, sumUpto, signPow, fact]; grind
  | succ M ih =>
    let c : Rat := signPow (M + 1) / (fact (M + 2) : Rat)
    have hc_bd : -(ofNat 1 : Real0) ≤ ofRat0 c ∧ ofRat0 c ≤ ofNat 1 := by
      change ofRat0 (-((1 : Int) : Rat)) ≤ _ ∧ _ ≤ ofRat0 ((1 : Int) : Rat)
      rw [ofRat0_le_iff, ofRat0_le_iff]
      have habs : ratAbs c ≤ 1 := by
        dsimp only [c]; rw [ratAbs_div (rat_natCast_pos (fact_pos (M + 2))), ratAbs_signPow]
        have h1 := rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) < 1)
          ((rat_natCast_le 1 (fact (M + 2))).mpr (fact_pos (M + 2)))
        grind
      have hb := ratAbs_le_iff.mp habs
      have hcast : ((1 : Int) : Rat) = 1 := rfl; rw [hcast]; exact hb
    have hlip_term := isLipschitzOn_mul_left hc_bd (qPow_isLipschitzOn_unit (M + 1))
    have hsplit : ∀ t : Rat, 0 ≤ t → t ≤ 1 →
        ofRat0 (einPoly (M + 1) t) = ofRat0 (einPoly M t) + ofRat0 c * ofRat0 (qPow t (M + 1)) := fun t _ _ => by
      rw [← ofRat0_mul, ← ofRat0_add]; congr 1
      unfold einPoly; simp only [sumUpto]; dsimp only [c]; grind
    rw [riemannInt_congr (einPoly_isLipschitzOn (M + 1)) (isLipschitzOn_add (einPoly_isLipschitzOn M) hlip_term) hsplit]
    rw [riemannInt_add (by grind) (einPoly_isLipschitzOn M) hlip_term, ih]
    rw [riemannInt_mul_left (by grind) hc_bd (qPow_isLipschitzOn_unit (M + 1)), riemannInt_qPow_unit (M + 1)]
    rw [← ofRat0_mul, ← ofRat0_add]; congr 1
    unfold einPartial BPartial; simp only [sumUpto]; dsimp only [c]
    have hf : (fact (M + 2) : Rat) = ((M + 2 : Nat) : Rat) * (fact (M + 1) : Rat) := by
      simp only [fact, Rat.natCast_mul]
    have hidx : M + 1 + 1 = M + 2 := by omega
    rw [hidx, hf]
    have hne1 : (fact (M + 1) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos (M + 1))
    have hne2 : ((M + 2 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    grind

private theorem riemannInt_einNegPoly_eq (M : Nat) :
    riemannInt 0 1 (fun t => ofRat0 (einNegPoly M t)) 3 (by grind) (einNegPoly_isLipschitzOn M) =
    ofRat0 (einNegPartial M) := by
  induction M with
  | zero =>
    have hcon : ∀ t : Rat, 0 ≤ t → t ≤ 1 → ofRat0 (einNegPoly 0 t) = ofRat0 (1 : Rat) := fun t _ _ => by
      congr 1; simp [einNegPoly, sumUpto, qPow, fact]; grind
    rw [riemannInt_congr (einNegPoly_isLipschitzOn 0) (isLipschitzOn_const 0 1 (ofRat0 1)) hcon, riemannInt_const]
    rw [← ofRat0_mul]; congr 1
    simp [einNegPartial, posEinTailSum, fact]; grind
  | succ M ih =>
    let c : Rat := (1 : Rat) / (fact (M + 2) : Rat)
    have hc_bd : -(ofNat 1 : Real0) ≤ ofRat0 c ∧ ofRat0 c ≤ ofNat 1 := by
      change ofRat0 (-((1 : Int) : Rat)) ≤ _ ∧ _ ≤ ofRat0 ((1 : Int) : Rat)
      rw [ofRat0_le_iff, ofRat0_le_iff]
      have hle : c ≤ 1 := by
        have h1 := rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) < 1)
          ((rat_natCast_le 1 (fact (M + 2))).mpr (fact_pos (M + 2)))
        dsimp only [c]; grind
      have hnn : 0 ≤ c := ratDivNonneg (by grind) (rat_natCast_pos (fact_pos (M + 2)))
      have hcast : ((1 : Int) : Rat) = 1 := rfl; rw [hcast]; grind
    have hlip_term := isLipschitzOn_mul_left hc_bd (qPow_isLipschitzOn_unit (M + 1))
    have hsplit : ∀ t : Rat, 0 ≤ t → t ≤ 1 →
        ofRat0 (einNegPoly (M + 1) t) = ofRat0 (einNegPoly M t) + ofRat0 c * ofRat0 (qPow t (M + 1)) := fun t _ _ => by
      rw [← ofRat0_mul, ← ofRat0_add]; congr 1
      unfold einNegPoly; simp only [sumUpto]; dsimp only [c]; grind
    rw [riemannInt_congr (einNegPoly_isLipschitzOn (M + 1)) (isLipschitzOn_add (einNegPoly_isLipschitzOn M) hlip_term) hsplit]
    rw [riemannInt_add (by grind) (einNegPoly_isLipschitzOn M) hlip_term, ih]
    rw [riemannInt_mul_left (by grind) hc_bd (qPow_isLipschitzOn_unit (M + 1)), riemannInt_qPow_unit (M + 1)]
    rw [← ofRat0_mul, ← ofRat0_add]; congr 1
    unfold einNegPartial
    rw [posEinTailSum_eq_sumUpto (M + 1), posEinTailSum_eq_sumUpto M]; simp only [sumUpto]; dsimp only [c]
    have hidx : M + 1 + 1 = M + 2 := by omega
    rw [hidx]
    have hne1 : (fact (M + 2) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos (M + 2))
    have hne2 : ((M + 2 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    grind

/-- **Exact Integral Representation of `Ein(1)`**: `∫_0^1 ((1 - e^{-t}) / t) dt = ein1R`. -/
theorem riemannInt_einKernel_eq_ein1R :
    riemannInt 0 1 einKernel 3 (by grind) einKernel_isLipschitzOn = ein1R := by
  have hlim_int : IsLimitR (fun M => ofRat0 (einPartial M))
      (riemannInt 0 1 einKernel 3 (by grind) einKernel_isLipschitzOn) := by
    apply isLimitR_of_tail_bound; intro k; refine ⟨k, fun M hM => ?_⟩
    have hlip_M := einPoly_isLipschitzOn M
    rw [← riemannInt_einPoly_eq M, ← riemannInt_sub (by grind) hlip_M einKernel_isLipschitzOn]
    have hlo : riemannInt 0 1 (fun _ => -(ofRat0 ((1 : Rat) / (fact (M + 2) : Rat)))) 0 (by grind) (isLipschitzOn_const _ _ _) ≤
        riemannInt 0 1 (fun t => ofRat0 (einPoly M t) - einKernel t) (3 + 3) (by grind) (isLipschitzOn_sub hlip_M einKernel_isLipschitzOn) := by
      apply riemannInt_mono (by grind) (isLipschitzOn_const _ _ _) _
      intro t ht0 ht1
      have ha := (einKernel_approx_einPoly ht0 ht1 M).2
      have hflip : ofRat0 (einPoly M t) - einKernel t = -(einKernel t - ofRat0 (einPoly M t)) := by
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]
      rw [hflip]; exact neg_le_negR ha
    have hhi : riemannInt 0 1 (fun t => ofRat0 (einPoly M t) - einKernel t) (3 + 3) (by grind) (isLipschitzOn_sub hlip_M einKernel_isLipschitzOn) ≤
        riemannInt 0 1 (fun _ => ofRat0 ((1 : Rat) / (fact (M + 2) : Rat))) 0 (by grind) (isLipschitzOn_const _ _ _) := by
      apply riemannInt_mono (by grind) _ (isLipschitzOn_const _ _ _)
      intro t ht0 ht1
      have ha := (einKernel_approx_einPoly ht0 ht1 M).1
      have hflip : ofRat0 (einPoly M t) - einKernel t = -(einKernel t - ofRat0 (einPoly M t)) := by
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]
      rw [hflip]; have h := neg_le_negR ha; rwa [neg_negR] at h
    rw [riemannInt_const, show (1 : Rat) - 0 = 1 by grind] at hlo hhi
    change (1 : Real0) * _ ≤ _ at hlo; change _ ≤ (1 : Real0) * _ at hhi
    rw [OrderedIntRing.one_mul] at hlo hhi
    have hcap : ofRat0 ((1 : Rat) / (fact (M + 2) : Rat)) ≤ OrderedNatInvRing.invNat (k + 1) := by
      have hinv_eq : (OrderedNatInvRing.invNat (k + 1) : Real0) = ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat)) := by
        rw [← ofRat_eq_ofRat0]; exact (ofRat_invNat (F := Real0) (k + 1) (by omega)).symm
      rw [hinv_eq, ofRat0_le_iff]
      have hle : k + 1 ≤ fact (M + 2) := by have := fact_ge_self (M + 2); omega
      exact rat_div_le_div_of_nonneg_left (by grind) (rat_natCast_pos (by omega)) ((rat_natCast_le _ _).mpr hle)
    exact ⟨le_transR (neg_le_negR hcap) hlo, le_transR hhi hcap⟩
  exact isLimitR_unique hlim_int (isLimitR_of_isLimitF isLimitF_ein1R)

/-- **Exact Integral Representation of `-Ein(-1)`**: `∫_0^1 ((e^t - 1) / t) dt = einNeg1R`. -/
theorem riemannInt_einNegKernel_eq_einNeg1R :
    riemannInt 0 1 einNegKernel 3 (by grind) einNegKernel_isLipschitzOn = einNeg1R := by
  have hlim_int : IsLimitR (fun M => ofRat0 (einNegPartial M))
      (riemannInt 0 1 einNegKernel 3 (by grind) einNegKernel_isLipschitzOn) := by
    apply isLimitR_of_tail_bound; intro k; refine ⟨2 * k + 1, fun M hM => ?_⟩
    have hlip_M := einNegPoly_isLipschitzOn M
    rw [← riemannInt_einNegPoly_eq M, ← riemannInt_sub (by grind) hlip_M einNegKernel_isLipschitzOn]
    have hlo : riemannInt 0 1 (fun _ => -(ofRat0 ((2 : Rat) / (fact (M + 2) : Rat)))) 0 (by grind) (isLipschitzOn_const _ _ _) ≤
        riemannInt 0 1 (fun t => ofRat0 (einNegPoly M t) - einNegKernel t) (3 + 3) (by grind) (isLipschitzOn_sub hlip_M einNegKernel_isLipschitzOn) := by
      apply riemannInt_mono (by grind) (isLipschitzOn_const _ _ _) _
      intro t ht0 ht1
      have ha := (einNegKernel_approx_einNegPoly ht0 ht1 M).2
      have hflip : ofRat0 (einNegPoly M t) - einNegKernel t = -(einNegKernel t - ofRat0 (einNegPoly M t)) := by
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]
      rw [hflip]; exact neg_le_negR ha
    have hhi : riemannInt 0 1 (fun t => ofRat0 (einNegPoly M t) - einNegKernel t) (3 + 3) (by grind) (isLipschitzOn_sub hlip_M einNegKernel_isLipschitzOn) ≤
        riemannInt 0 1 (fun _ => (0 : Real0)) 0 (by grind) (isLipschitzOn_const _ _ _) := by
      apply riemannInt_mono (by grind) _ (isLipschitzOn_const _ _ _)
      intro t ht0 ht1
      have ha := (einNegKernel_approx_einNegPoly ht0 ht1 M).1
      have hflip : ofRat0 (einNegPoly M t) - einNegKernel t = -(einNegKernel t - ofRat0 (einNegPoly M t)) := by
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]
      rw [hflip]
      have h := neg_le_negR ha
      rw [show -(0 : Real0) = 0 from by
        have h0 := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h0; exact h0] at h
      exact h
    rw [riemannInt_const, show (1 : Rat) - 0 = 1 by grind] at hlo hhi
    change (1 : Real0) * _ ≤ _ at hlo; change _ ≤ (1 : Real0) * (0 : Real0) at hhi
    rw [OrderedIntRing.one_mul] at hlo hhi
    have hcap : ofRat0 ((2 : Rat) / (fact (M + 2) : Rat)) ≤ OrderedNatInvRing.invNat (k + 1) := by
      have hinv_eq : (OrderedNatInvRing.invNat (k + 1) : Real0) = ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat)) := by
        rw [← ofRat_eq_ofRat0]; exact (ofRat_invNat (F := Real0) (k + 1) (by omega)).symm
      rw [hinv_eq, ofRat0_le_iff]
      have hle : 2 * (k + 1) ≤ fact (M + 2) := by have := fact_ge_self (M + 2); omega
      exact rat_div_le_div_cross (rat_natCast_pos (fact_pos (M + 2))) (rat_natCast_pos (by omega : 0 < k + 1))
        (by have hcast := (rat_natCast_le (2 * (k + 1)) (fact (M + 2))).mpr hle; rw [Rat.natCast_mul] at hcast; grind)
    have hinv_nn : (0 : Real0) ≤ OrderedNatInvRing.invNat (k + 1) := by
      have hinv_eq : (OrderedNatInvRing.invNat (k + 1) : Real0) = ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat)) := by
        rw [← ofRat_eq_ofRat0]; exact (ofRat_invNat (F := Real0) (k + 1) (by omega)).symm
      rw [hinv_eq]; change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) (rat_natCast_pos (by omega))
    exact ⟨le_transR (neg_le_negR hcap) hlo, le_transR hhi hinv_nn⟩
  exact isLimitR_unique hlim_int (isLimitR_of_isLimitF isLimitF_einNeg1R)

/-! ### Finite-`N` Euler–Laguerre Polynomial & Bridge 1 (`gammaR + eInvR * deltaR = ein1R`) -/

/-- Euler–Laguerre polynomial `lagPoly N t = (1/(N+1)) ∑_{r=0}^N (1 - t/(N+1))^r = (1 - (1 - t/(N+1))^{N+1}) / t`. -/
def lagPoly (N : Nat) (t : Rat) : Rat :=
  ((1 : Rat) / ((N + 1 : Nat) : Rat)) * sumUpto N (fun r => qPow (1 - t / ((N + 1 : Nat) : Rat)) r)

private theorem geom_sum_telescope (u : Rat) (N : Nat) :
    (1 - u) * sumUpto N (fun r => qPow u r) = 1 - qPow u (N + 1) := by
  induction N with
  | zero => simp [sumUpto, qPow]
  | succ N ih =>
    simp only [sumUpto]; rw [Rat.mul_add, ih]
    have hq : qPow u (N + 2) = qPow u (N + 1) * u := rfl
    rw [hq]; grind

private theorem mul_lagPoly_eq (N : Nat) (t : Rat) :
    t * lagPoly N t = 1 - qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1) := by
  unfold lagPoly
  have h1u : 1 - (1 - t / ((N + 1 : Nat) : Rat)) = t * ((1 : Rat) / ((N + 1 : Nat) : Rat)) := by grind
  rw [← Rat.mul_assoc, ← h1u]
  exact geom_sum_telescope (1 - t / ((N + 1 : Nat) : Rat)) N

private theorem lagPoly_zero (N : Nat) : lagPoly N 0 = 1 := by
  unfold lagPoly
  have h0 : 1 - (0 : Rat) / ((N + 1 : Nat) : Rat) = 1 := by grind
  rw [h0]
  have hsum : sumUpto N (fun r => qPow (1 : Rat) r) = ((N + 1 : Nat) : Rat) := by
    rw [sumUpto_congr (fun r _ => qPow_one_eq r), sumUpto_const_rat]; grind
  rw [hsum]
  have hne : ((N + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
  grind

private theorem lagPoly_unit_coord {N : Nat} {t : Rat} (ht0 : 0 ≤ t) (htN : t ≤ ((N + 1 : Nat) : Rat)) :
    0 ≤ 1 - t / ((N + 1 : Nat) : Rat) ∧ 1 - t / ((N + 1 : Nat) : Rat) ≤ 1 := by
  have hNp := rat_natCast_pos (by omega : 0 < N + 1)
  have hnn : 0 ≤ t / ((N + 1 : Nat) : Rat) := ratDivNonneg ht0 hNp
  have hle1 : t / ((N + 1 : Nat) : Rat) ≤ 1 := by
    have := rat_div_le_div_cross hNp (by grind : (0 : Rat) < 1) (by grind : t * 1 ≤ 1 * ((N + 1 : Nat) : Rat))
    grind
  grind

private theorem lagPoly_isLipschitzOn (N : Nat) :
    IsLipschitzOn 0 ((N + 1 : Nat) : Rat) 1 (fun t => ofRat0 (lagPoly N t)) := by
  intro x y hx0 hxN hy0 hyN
  rw [← ofRat0_sub, ← ofRat0_neg, ofRat0_le_iff, ofRat0_le_iff]
  apply ratAbs_le_iff.mp
  unfold lagPoly
  have hNp := rat_natCast_pos (by omega : 0 < N + 1)
  have hu := lagPoly_unit_coord hx0 hxN
  have hv := lagPoly_unit_coord hy0 hyN
  have hdiff_fac : ((1 : Rat) / ((N + 1 : Nat) : Rat)) * sumUpto N (fun r => qPow (1 - x / ((N + 1 : Nat) : Rat)) r) -
      ((1 : Rat) / ((N + 1 : Nat) : Rat)) * sumUpto N (fun r => qPow (1 - y / ((N + 1 : Nat) : Rat)) r) =
      ((1 : Rat) / ((N + 1 : Nat) : Rat)) * sumUpto N (fun r => qPow (1 - x / ((N + 1 : Nat) : Rat)) r - qPow (1 - y / ((N + 1 : Nat) : Rat)) r) := by
    rw [← sumUpto_mul_left, ← sumUpto_mul_left, ← sumUpto_sub, ← sumUpto_mul_left]; apply sumUpto_congr; intro r _; grind
  rw [hdiff_fac, ratAbs_mul, ratAbs_of_nonneg (ratDivNonneg (by grind) hNp)]
  have h1 := ratAbs_sumUpto_le N (fun r => qPow (1 - x / ((N + 1 : Nat) : Rat)) r - qPow (1 - y / ((N + 1 : Nat) : Rat)) r)
  have h2 : sumUpto N (fun r => ratAbs (qPow (1 - x / ((N + 1 : Nat) : Rat)) r - qPow (1 - y / ((N + 1 : Nat) : Rat)) r)) ≤
      sumUpto N (fun _ => ratAbs (x - y)) := by
    apply sumUpto_le; intro r hr
    have hqd := qPow_diff_lip_unit hu.1 hu.2 hv.1 hv.2 r
    have hdu : ratAbs ((1 - x / ((N + 1 : Nat) : Rat)) - (1 - y / ((N + 1 : Nat) : Rat))) =
        ratAbs (x - y) / ((N + 1 : Nat) : Rat) := by
      have heq : (1 - x / ((N + 1 : Nat) : Rat)) - (1 - y / ((N + 1 : Nat) : Rat)) =
          (-(x - y)) / ((N + 1 : Nat) : Rat) := by grind
      rw [heq, ratAbs_div hNp, ratAbs_neg]
    rw [hdu] at hqd
    have hrle : (r : Rat) ≤ ((N + 1 : Nat) : Rat) := (rat_natCast_le r (N + 1)).mpr (by omega)
    have hratio : (r : Rat) / ((N + 1 : Nat) : Rat) ≤ 1 := by
      have := rat_div_le_div_cross hNp (by grind : (0 : Rat) < 1) (by grind : (r : Rat) * 1 ≤ 1 * ((N + 1 : Nat) : Rat))
      grind
    have hmul := Rat.mul_le_mul_of_nonneg_right hratio (ratAbs_nonneg (x - y))
    have hne : ((N + 1 : Nat) : Rat) ≠ 0 := by grind
    have hrew : (r : Rat) * (ratAbs (x - y) / ((N + 1 : Nat) : Rat)) =
        ((r : Rat) / ((N + 1 : Nat) : Rat)) * ratAbs (x - y) := by grind
    rw [hrew] at hqd; grind
  have hsum_const : sumUpto N (fun _ => ratAbs (x - y)) = ((N + 1 : Nat) : Rat) * ratAbs (x - y) := sumUpto_const_rat N _
  rw [hsum_const] at h2
  have htot := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h1 h2) (ratDivNonneg (by grind : (0 : Rat) ≤ 1) hNp)
  have hne : ((N + 1 : Nat) : Rat) ≠ 0 := by grind
  grind

private theorem lagTerm_isLipschitzOn (N r : Nat) :
    IsLipschitzOn 0 ((N + 1 : Nat) : Rat) r (fun t => ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) r)) := by
  intro x y hx0 hxN hy0 hyN
  rw [← ofRat0_sub, ← ofRat0_neg, ofRat0_le_iff, ofRat0_le_iff]
  apply ratAbs_le_iff.mp
  have hu := lagPoly_unit_coord hx0 hxN; have hv := lagPoly_unit_coord hy0 hyN
  have hqd := qPow_diff_lip_unit hu.1 hu.2 hv.1 hv.2 r
  have hNp := rat_natCast_pos (by omega : 0 < N + 1)
  have hdu : ratAbs ((1 - x / ((N + 1 : Nat) : Rat)) - (1 - y / ((N + 1 : Nat) : Rat))) =
      ratAbs (x - y) / ((N + 1 : Nat) : Rat) := by
    have heq : (1 - x / ((N + 1 : Nat) : Rat)) - (1 - y / ((N + 1 : Nat) : Rat)) =
        (-(x - y)) / ((N + 1 : Nat) : Rat) := by grind
    rw [heq, ratAbs_div hNp, ratAbs_neg]
  rw [hdu] at hqd
  have hge1 : (1 : Rat) ≤ ((N + 1 : Nat) : Rat) := (rat_natCast_le 1 (N + 1)).mpr (by omega)
  have hdiv1 := rat_div_le_div_of_nonneg_left (ratAbs_nonneg (x - y)) (by grind : (0 : Rat) < 1) hge1
  have hmul := Rat.mul_le_mul_of_nonneg_left (by grind : ratAbs (x - y) / ((N + 1 : Nat) : Rat) ≤ ratAbs (x - y)) (rat_natCast_nonneg r)
  exact Rat.le_trans hqd hmul

private theorem riemannInt_lagPoly_term (N r : Nat) :
    riemannInt 0 ((N + 1 : Nat) : Rat) (fun t => ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) r)) r
      (rat_natCast_nonneg (N + 1)) (lagTerm_isLipschitzOn N r) =
    ofRat0 (((N + 1 : Nat) : Rat) / ((r + 1 : Nat) : Rat)) := by
  have hNp := rat_natCast_pos (by omega : 0 < N + 1)
  have hne : ((N + 1 : Nat) : Rat) ≠ 0 := by grind
  -- Reflect `v = (N + 1) - t` (`β = N + 1`):
  have hlip_v : IsLipschitzOn 0 ((N + 1 : Nat) : Rat) r (fun v => ofRat0 (qPow (v / ((N + 1 : Nat) : Rat)) r)) := by
    intro x y hx0 hxN hy0 hyN
    rw [← ofRat0_sub, ← ofRat0_neg, ofRat0_le_iff, ofRat0_le_iff]
    apply ratAbs_le_iff.mp
    have hux := lagPoly_unit_coord (N := N) (t := ((N + 1 : Nat) : Rat) - x) (by grind) (by grind)
    have huy := lagPoly_unit_coord (N := N) (t := ((N + 1 : Nat) : Rat) - y) (by grind) (by grind)
    have hx_eq : 1 - (((N + 1 : Nat) : Rat) - x) / ((N + 1 : Nat) : Rat) = x / ((N + 1 : Nat) : Rat) := by grind
    have hy_eq : 1 - (((N + 1 : Nat) : Rat) - y) / ((N + 1 : Nat) : Rat) = y / ((N + 1 : Nat) : Rat) := by grind
    rw [hx_eq] at hux; rw [hy_eq] at huy
    have hqd := qPow_diff_lip_unit hux.1 hux.2 huy.1 huy.2 r
    have hdu : ratAbs (x / ((N + 1 : Nat) : Rat) - y / ((N + 1 : Nat) : Rat)) = ratAbs (x - y) / ((N + 1 : Nat) : Rat) := by
      rw [show x / ((N + 1 : Nat) : Rat) - y / ((N + 1 : Nat) : Rat) = (x - y) / ((N + 1 : Nat) : Rat) by grind,
          ratAbs_div hNp]
    rw [hdu] at hqd
    have hge1 : (1 : Rat) ≤ ((N + 1 : Nat) : Rat) := (rat_natCast_le 1 (N + 1)).mpr (by omega)
    have hdiv1 := rat_div_le_div_of_nonneg_left (ratAbs_nonneg (x - y)) (by grind : (0 : Rat) < 1) hge1
    have hmul := Rat.mul_le_mul_of_nonneg_left (by grind : ratAbs (x - y) / ((N + 1 : Nat) : Rat) ≤ ratAbs (x - y)) (rat_natCast_nonneg r)
    exact Rat.le_trans hqd hmul
  have hlip_ref : IsLipschitzOn 0 ((N + 1 : Nat) : Rat) r
      (fun u => ofRat0 (qPow ((((N + 1 : Nat) : Rat) - u) / ((N + 1 : Nat) : Rat)) r)) := by
    intro x y hx0 hxN hy0 hyN
    have h := hlip_v (((N + 1 : Nat) : Rat) - x) (((N + 1 : Nat) : Rat) - y) (by grind) (by grind) (by grind) (by grind)
    have hd : ratAbs ((((N + 1 : Nat) : Rat) - x) - (((N + 1 : Nat) : Rat) - y)) = ratAbs (x - y) := by
      rw [show (((N + 1 : Nat) : Rat) - x) - (((N + 1 : Nat) : Rat) - y) = -(x - y) by grind, ratAbs_neg]
    rw [hd] at h; exact h
  have hlip_ref_out : IsLipschitzOn (((N + 1 : Nat) : Rat) - ((N + 1 : Nat) : Rat)) (((N + 1 : Nat) : Rat) - 0) r
      (fun v => ofRat0 (qPow (v / ((N + 1 : Nat) : Rat)) r)) := by
    have h0 : ((N + 1 : Nat) : Rat) - ((N + 1 : Nat) : Rat) = 0 := by grind
    have h1 : ((N + 1 : Nat) : Rat) - 0 = ((N + 1 : Nat) : Rat) := by grind
    rw [h0, h1]; exact hlip_v
  have href := riemannInt_reflect (u0 := 0) (u1 := ((N + 1 : Nat) : Rat)) (β := ((N + 1 : Nat) : Rat))
    (f := fun v => ofRat0 (qPow (v / ((N + 1 : Nat) : Rat)) r)) (Lf := r) (Lg := r)
    (rat_natCast_nonneg (N + 1)) hlip_ref_out hlip_ref
  have hcon1 : riemannInt 0 ((N + 1 : Nat) : Rat) (fun t => ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) r)) r
        (rat_natCast_nonneg (N + 1)) (lagTerm_isLipschitzOn N r) =
      riemannInt 0 ((N + 1 : Nat) : Rat) (fun u => ofRat0 (qPow ((((N + 1 : Nat) : Rat) - u) / ((N + 1 : Nat) : Rat)) r)) r
        (rat_natCast_nonneg (N + 1)) hlip_ref := by
    apply riemannInt_congr; intro t _ _; congr 2; grind
  have hcon2 : riemannInt (((N + 1 : Nat) : Rat) - ((N + 1 : Nat) : Rat)) (((N + 1 : Nat) : Rat) - 0)
        (fun v => ofRat0 (qPow (v / ((N + 1 : Nat) : Rat)) r)) r (by grind) hlip_ref_out =
      riemannInt 0 ((N + 1 : Nat) : Rat) (fun v => ofRat0 (qPow (v / ((N + 1 : Nat) : Rat)) r)) r
        (rat_natCast_nonneg (N + 1)) hlip_v := by
    apply riemannInt_eq_of_isLimitR
    apply isLimitR_congr (s := riemannSum 0 ((N + 1 : Nat) : Rat) (fun v => ofRat0 (qPow (v / ((N + 1 : Nat) : Rat)) r)))
    · intro M
      have h0 : ((N + 1 : Nat) : Rat) - ((N + 1 : Nat) : Rat) = 0 := by grind
      have h1 : ((N + 1 : Nat) : Rat) - 0 = ((N + 1 : Nat) : Rat) := by grind
      rw [h0, h1]
    · exact isLimitR_riemannInt _ _ _ _ _ _
  -- Now affine substitution `v = (N + 1) * u + 0` on `u ∈ [0, 1]`:
  have hlip_aff_out : IsLipschitzOn (((N + 1 : Nat) : Rat) * 0 + 0) (((N + 1 : Nat) : Rat) * 1 + 0) r
      (fun v => ofRat0 (qPow (v / ((N + 1 : Nat) : Rat)) r)) := by
    have h0 : ((N + 1 : Nat) : Rat) * 0 + 0 = 0 := by grind
    have h1 : ((N + 1 : Nat) : Rat) * 1 + 0 = ((N + 1 : Nat) : Rat) := by grind
    rw [h0, h1]; exact hlip_v
  have hlip_aff_in : IsLipschitzOn 0 1 r
      (fun u => ofRat0 (qPow ((((N + 1 : Nat) : Rat) * u + 0) / ((N + 1 : Nat) : Rat)) r)) := by
    intro x y hx0 hx1 hy0 hy1
    have h := qPow_isLipschitzOn_unit r x y hx0 hx1 hy0 hy1
    have hx_eq : (((N + 1 : Nat) : Rat) * x + 0) / ((N + 1 : Nat) : Rat) = x := by grind
    have hy_eq : (((N + 1 : Nat) : Rat) * y + 0) / ((N + 1 : Nat) : Rat) = y := by grind
    dsimp only; rw [hx_eq, hy_eq]; exact h
  have haff := riemannInt_affine (u0 := 0) (u1 := 1) (α := ((N + 1 : Nat) : Rat)) (β := 0)
    (f := fun v => ofRat0 (qPow (v / ((N + 1 : Nat) : Rat)) r)) (Lf := r) (Lg := r)
    (by grind : (0 : Rat) ≤ 1) hNp hlip_aff_out hlip_aff_in
  have hcon3 : riemannInt (((N + 1 : Nat) : Rat) * 0 + 0) (((N + 1 : Nat) : Rat) * 1 + 0)
        (fun v => ofRat0 (qPow (v / ((N + 1 : Nat) : Rat)) r)) r
        (by have := Rat.mul_le_mul_of_nonneg_left (by grind : (0 : Rat) ≤ 1) (Rat.le_of_lt hNp); grind) hlip_aff_out =
      riemannInt 0 ((N + 1 : Nat) : Rat) (fun v => ofRat0 (qPow (v / ((N + 1 : Nat) : Rat)) r)) r
        (rat_natCast_nonneg (N + 1)) hlip_v := by
    apply riemannInt_eq_of_isLimitR
    apply isLimitR_congr (s := riemannSum 0 ((N + 1 : Nat) : Rat) (fun v => ofRat0 (qPow (v / ((N + 1 : Nat) : Rat)) r)))
    · intro M; unfold riemannSum
      rw [show ((N + 1 : Nat) : Rat) * 0 + 0 = 0 by grind,
          show ((N + 1 : Nat) : Rat) * 1 + 0 = ((N + 1 : Nat) : Rat) by grind]
    · exact isLimitR_riemannInt _ _ _ _ _ _
  have hcon4 : riemannInt 0 1 (fun u => ofRat0 (qPow ((((N + 1 : Nat) : Rat) * u + 0) / ((N + 1 : Nat) : Rat)) r)) r
        (by grind) hlip_aff_in =
      riemannInt 0 1 (fun u => ofRat0 (qPow u r)) r (by grind) (qPow_isLipschitzOn_unit r) := by
    apply riemannInt_congr; intro u _ _; congr 2; grind
  rw [hcon1, href, hcon2, ← hcon3, ← haff, hcon4, riemannInt_qPow_unit r, ← ofRat0_mul]
  congr 1; grind

private theorem harmPos_eq_sumUpto (N : Nat) :
    harmPos (N + 1) = sumUpto N (fun r => (1 : Rat) / ((r + 1 : Nat) : Rat)) := by
  induction N with
  | zero => simp [harmPos, sumUpto]; grind
  | succ N ih =>
    change harmPos (N + 1) + _ = sumUpto N _ + _
    rw [ih]

theorem riemannInt_lagPoly_eq_harmPos (N : Nat) :
    riemannInt 0 ((N + 1 : Nat) : Rat) (fun t => ofRat0 (lagPoly N t)) 1
      (rat_natCast_nonneg (N + 1)) (lagPoly_isLipschitzOn N) =
    ofRat0 (harmPos (N + 1)) := by
  -- First compute `∫_0^{N+1} (∑_{r=0}^k (1 - t/(N+1))^r) dt = (N + 1) * harmPos (k + 1)` by induction on `k`:
  have hsum_int : ∀ k : Nat, ∃ L : Nat, ∃ hl : IsLipschitzOn 0 ((N + 1 : Nat) : Rat) L
      (fun t => ofRat0 (sumUpto k (fun r => qPow (1 - t / ((N + 1 : Nat) : Rat)) r))),
      riemannInt 0 ((N + 1 : Nat) : Rat)
        (fun t => ofRat0 (sumUpto k (fun r => qPow (1 - t / ((N + 1 : Nat) : Rat)) r)))
        L (rat_natCast_nonneg (N + 1)) hl =
      ofRat0 (((N + 1 : Nat) : Rat) * harmPos (k + 1)) := by
    intro k
    induction k with
    | zero =>
      have hlip0 : IsLipschitzOn 0 ((N + 1 : Nat) : Rat) 0 (fun t => ofRat0 (sumUpto 0 (fun r => qPow (1 - t / ((N + 1 : Nat) : Rat)) r))) :=
        isLipschitzOn_const _ _ (ofRat0 1)
      refine ⟨0, hlip0, ?_⟩
      have hcon : ∀ t : Rat, 0 ≤ t → t ≤ ((N + 1 : Nat) : Rat) →
          ofRat0 (sumUpto 0 (fun r => qPow (1 - t / ((N + 1 : Nat) : Rat)) r)) = ofRat0 (1 : Rat) := fun _ _ _ => rfl
      rw [riemannInt_congr hlip0 (isLipschitzOn_const _ _ (ofRat0 1)) hcon, riemannInt_const, ← ofRat0_mul]
      congr 1; simp [harmPos]; grind
    | succ k ih =>
      obtain ⟨Lk, hlk, heqk⟩ := ih
      have hl_term := lagTerm_isLipschitzOn N (k + 1)
      have hl_sum : IsLipschitzOn 0 ((N + 1 : Nat) : Rat) (Lk + (k + 1))
          (fun t => ofRat0 (sumUpto (k + 1) (fun r => qPow (1 - t / ((N + 1 : Nat) : Rat)) r))) := by
        have hadd := isLipschitzOn_add hlk hl_term
        intro x y hx0 hxN hy0 hyN
        have h := hadd x y hx0 hxN hy0 hyN
        have hrew : ∀ t : Rat, ofRat0 (sumUpto k (fun r => qPow (1 - t / ((N + 1 : Nat) : Rat)) r)) +
            ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (k + 1)) =
            ofRat0 (sumUpto (k + 1) (fun r => qPow (1 - t / ((N + 1 : Nat) : Rat)) r)) := fun t => by
          rw [← ofRat0_add]; rfl
        dsimp only at h ⊢; rw [hrew x, hrew y] at h; exact h
      refine ⟨Lk + (k + 1), hl_sum, ?_⟩
      have hcon : ∀ t : Rat, 0 ≤ t → t ≤ ((N + 1 : Nat) : Rat) →
          ofRat0 (sumUpto (k + 1) (fun r => qPow (1 - t / ((N + 1 : Nat) : Rat)) r)) =
          ofRat0 (sumUpto k (fun r => qPow (1 - t / ((N + 1 : Nat) : Rat)) r)) +
          ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (k + 1)) := fun t _ _ => by
        rw [← ofRat0_add]; rfl
      rw [riemannInt_congr hl_sum (isLipschitzOn_add hlk hl_term) hcon]
      rw [riemannInt_add (rat_natCast_nonneg (N + 1)) hlk hl_term, heqk, riemannInt_lagPoly_term N (k + 1)]
      rw [← ofRat0_add]; congr 1
      change ((N + 1 : Nat) : Rat) * harmPos (k + 1) + ((N + 1 : Nat) : Rat) / ((k + 2 : Nat) : Rat) =
        ((N + 1 : Nat) : Rat) * (harmPos (k + 1) + (1 : Rat) / ((k + 2 : Nat) : Rat))
      grind
  obtain ⟨LN, hlN, heqN⟩ := hsum_int N
  have hc_bd : -(ofNat 1 : Real0) ≤ ofRat0 ((1 : Rat) / ((N + 1 : Nat) : Rat)) ∧
      ofRat0 ((1 : Rat) / ((N + 1 : Nat) : Rat)) ≤ ofNat 1 := by
    change ofRat0 (-((1 : Int) : Rat)) ≤ _ ∧ _ ≤ ofRat0 ((1 : Int) : Rat)
    rw [ofRat0_le_iff, ofRat0_le_iff]
    have hle := rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) < 1)
      ((rat_natCast_le 1 (N + 1)).mpr (by omega))
    have hnn := ratDivNonneg (by grind : (0 : Rat) ≤ 1) (rat_natCast_pos (by omega : 0 < N + 1))
    have hcast : ((1 : Int) : Rat) = 1 := rfl; rw [hcast]; grind
  have hcon : ∀ t : Rat, 0 ≤ t → t ≤ ((N + 1 : Nat) : Rat) →
      ofRat0 (lagPoly N t) = ofRat0 ((1 : Rat) / ((N + 1 : Nat) : Rat)) *
        ofRat0 (sumUpto N (fun r => qPow (1 - t / ((N + 1 : Nat) : Rat)) r)) := fun t _ _ => by
    rw [← ofRat0_mul]; rfl
  rw [riemannInt_congr (lagPoly_isLipschitzOn N) (isLipschitzOn_mul_left hc_bd hlN) hcon]
  rw [riemannInt_mul_left (rat_natCast_nonneg (N + 1)) hc_bd hlN, heqN, ← ofRat0_mul]
  congr 1
  have hne : ((N + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
  grind

private theorem lagTail_isLipschitzOn (N : Nat) :
    IsLipschitzOn 1 ((N + 1 : Nat) : Rat) 2
      (fun t => ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1) / t)) := by
  have h1 : IsLipschitzOn 1 ((N + 1 : Nat) : Rat) 1 (fun t => ofRat0 ((1 : Rat) / t)) :=
    inv_isLipschitzOn_ge1 Rat.le_refl
  have h2 : IsLipschitzOn 1 ((N + 1 : Nat) : Rat) 1 (fun t => ofRat0 (lagPoly N t)) :=
    isLipschitzOn_subinterval (by grind : (0 : Rat) ≤ 1) Rat.le_refl (lagPoly_isLipschitzOn N)
  have hsub := isLipschitzOn_sub h1 h2
  intro x y hx1 hxN hy1 hyN
  have h := hsub x y hx1 hxN hy1 hyN
  have hrew : ∀ t : Rat, 1 ≤ t → ofRat0 ((1 : Rat) / t) - ofRat0 (lagPoly N t) =
      ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1) / t) := fun t ht => by
    rw [← ofRat0_sub]; congr 1
    have hml := mul_lagPoly_eq N t
    have hne : t ≠ 0 := by grind
    grind
  dsimp only at h ⊢; rw [hrew x hx1, hrew y hy1] at h; exact h

/-- **Exact Finite-`N` Euler–Laguerre Identity**:
    `gammaSeq N = ∫_0^1 lagPoly N t dt - ∫_1^{N+1} ((1 - t/(N+1))^{N+1} / t) dt`. -/
theorem gammaSeq_euler_laguerre (N : Nat) :
    gammaSeq N =
      riemannInt 0 1 (fun t => ofRat0 (lagPoly N t)) 1 (by grind)
        (isLipschitzOn_subinterval Rat.le_refl ((rat_natCast_le 1 (N + 1)).mpr (by omega)) (lagPoly_isLipschitzOn N)) -
      riemannInt 1 ((N + 1 : Nat) : Rat)
        (fun t => ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1) / t)) 2
        ((rat_natCast_le 1 (N + 1)).mpr (by omega)) (lagTail_isLipschitzOn N) := by
  have h1N : (1 : Rat) ≤ ((N + 1 : Nat) : Rat) := (rat_natCast_le 1 (N + 1)).mpr (by omega)
  have hsplit := riemannInt_split (by grind : (0 : Rat) ≤ 1) h1N (lagPoly_isLipschitzOn N)
  have hfull := riemannInt_lagPoly_eq_harmPos N
  rw [hsplit] at hfull
  have htail : riemannInt 1 ((N + 1 : Nat) : Rat) (fun t => ofRat0 (lagPoly N t)) 1 h1N
        (isLipschitzOn_subinterval (by grind : (0 : Rat) ≤ 1) Rat.le_refl (lagPoly_isLipschitzOn N)) =
      lnQ ((N + 1 : Nat) : Rat) h1N -
      riemannInt 1 ((N + 1 : Nat) : Rat)
        (fun t => ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1) / t)) 2 h1N (lagTail_isLipschitzOn N) := by
    have hinv := inv_isLipschitzOn_ge1 (a := 1) (b := ((N + 1 : Nat) : Rat)) Rat.le_refl
    have hcon : ∀ t : Rat, 1 ≤ t → t ≤ ((N + 1 : Nat) : Rat) →
        ofRat0 (lagPoly N t) = ofRat0 ((1 : Rat) / t) - ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1) / t) := by
      intro t ht1 _
      rw [← ofRat0_sub]; congr 1
      have hml := mul_lagPoly_eq N t
      have hne : t ≠ 0 := by grind
      grind
    rw [riemannInt_congr _ (isLipschitzOn_sub hinv (lagTail_isLipschitzOn N)) hcon]
    rw [riemannInt_sub h1N hinv (lagTail_isLipschitzOn N)]
    rfl
  unfold gammaSeq
  rw [← hfull, htail]
  exact sub_add_cancel_midR _ _ _

/-! ### Elementary Exponential-vs-Polynomial Bound & Bridge 1 Proof -/

/-- Natural power in `Real0`. -/
def powR (x : Real0) : Nat → Real0
  | 0 => 1
  | n + 1 => powR x n * x

private theorem powR_add (x : Real0) (a b : Nat) : powR x (a + b) = powR x a * powR x b := by
  induction b with
  | zero => simp only [Nat.add_zero, powR, mul_one]
  | succ b ih => rw [Nat.add_succ]; simp only [powR, ih, OrderedIntRing.mul_assoc]

private theorem powR_ofRat0 (q : Rat) (n : Nat) : powR (ofRat0 q) n = ofRat0 (qPow q n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [powR, qPow, ih, ← ofRat0_mul]

private theorem powR_expR (u : Rat) (n : Nat) : powR (expR u) n = expR ((n : Rat) * u) := by
  induction n with
  | zero => simp only [powR]; rw [show ((0 : Nat) : Rat) * u = 0 by grind, expR_zero]
  | succ n ih =>
    simp only [powR, ih, ← expR_add]
    congr 1; rw [Rat.natCast_add]; grind

private theorem powR_nonneg {x : Real0} (hx : 0 ≤ x) (n : Nat) : (0 : Real0) ≤ powR x n := by
  induction n with
  | zero => change ofRat0 0 ≤ ofRat0 1; rw [ofRat0_le_iff]; grind
  | succ n ih =>
    simp only [powR]
    have h := mul_le_mul_of_nonneg_rightR ih hx
    rwa [zero_mul] at h

private theorem powR_mono {x y : Real0} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : powR x n ≤ powR y n := by
  induction n with
  | zero => exact le_reflR 1
  | succ n ih =>
    simp only [powR]
    have hy : 0 ≤ y := le_transR hx hxy
    have h1 := mul_le_mul_of_nonneg_rightR ih hx
    have h2 := mul_le_mul_of_nonneg_leftR hxy (powR_nonneg hy n)
    exact le_transR h1 h2

private theorem powR_sub_telescope (a b : Real0) (n : Nat) :
    powR a (n + 1) - powR b (n + 1) = (a - b) * sumR (n + 1) (fun j => powR a j * powR b (n - j)) := by
  induction n with
  | zero =>
    simp only [powR, sumR, Nat.sub_self, OrderedIntRing.zero_add, OrderedIntRing.one_mul, mul_one]
  | succ n ih =>
    have hsplit : sumR (n + 2) (fun j => powR a j * powR b (n + 1 - j)) =
        sumR (n + 1) (fun j => powR a j * powR b (n + 1 - j)) + powR a (n + 1) * powR b 0 := by
      simp only [sumR, Nat.sub_self]
    have hfactor : sumR (n + 1) (fun j => powR a j * powR b (n + 1 - j)) =
        b * sumR (n + 1) (fun j => powR a j * powR b (n - j)) := by
      rw [← sumR_mul_left]
      apply sumR_congr; intro j hj
      have hidx : n + 1 - j = (n - j) + 1 := by omega
      rw [hidx]; simp only [powR]
      rw [OrderedIntRing.mul_comm b, OrderedIntRing.mul_assoc]
    rw [hsplit, hfactor, OrderedIntRing.left_distrib]
    have hleft : (a - b) * (b * sumR (n + 1) (fun j => powR a j * powR b (n - j))) =
        b * (powR a (n + 1) - powR b (n + 1)) := by
      rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (a - b) b, OrderedIntRing.mul_assoc, ← ih]
    rw [hleft]
    have hstep_alg : ∀ A B : Real0, b * (A - B) + (a - b) * (A * 1) = A * a - B * b := by
      intro A B
      rw [mul_one, OrderedIntRing.sub_eq_add_neg A B, OrderedIntRing.left_distrib, mul_neg,
          OrderedIntRing.sub_eq_add_neg a b, right_distrib, neg_mul,
          OrderedIntRing.mul_comm b A, OrderedIntRing.mul_comm b B,
          OrderedIntRing.mul_comm a A,
          OrderedIntRing.sub_eq_add_neg]
      calc (A * b + -(B * b)) + (A * a + -(A * b))
          = (A * b + -(A * b)) + (A * a + -(B * b)) := by
              rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc (-(B * b)),
                  OrderedIntRing.add_comm (-(B * b)) (A * a),
                  OrderedIntRing.add_assoc (A * a),
                  OrderedIntRing.add_comm (-(B * b)) (-(A * b)),
                  ← OrderedIntRing.add_assoc (A * a),
                  OrderedIntRing.add_comm (A * a) (-(A * b)),
                  OrderedIntRing.add_assoc (-(A * b)),
                  ← OrderedIntRing.add_assoc (A * b)]
        _ = A * a + -(B * b) := by rw [OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
    exact (hstep_alg (powR a (n + 1)) (powR b (n + 1))).symm

theorem expR_neg_sub_pow_bound (N : Nat) {t : Rat} (ht0 : 0 ≤ t) (htN : t ≤ ((N + 1 : Nat) : Rat)) :
    (0 : Real0) ≤ expR (-t) - ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1)) ∧
    expR (-t) - ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1)) ≤
      ofRat0 (3 * t * t / (2 * ((N + 1 : Nat) : Rat))) * expR (-t) := by
  let x : Rat := t / ((N + 1 : Nat) : Rat)
  have hNp := rat_natCast_pos (by omega : 0 < N + 1)
  have hx0 : 0 ≤ x := ratDivNonneg ht0 hNp
  have hx1 : x ≤ 1 := by
    have := rat_div_le_div_cross hNp (by grind : (0 : Rat) < 1) (by grind : t * 1 ≤ 1 * ((N + 1 : Nat) : Rat))
    grind
  let a : Real0 := expR (-x)
  let b : Real0 := ofRat0 (1 - x)
  have hb_nn : (0 : Real0) ≤ b := by change ofRat0 0 ≤ ofRat0 (1 - x); rw [ofRat0_le_iff]; grind
  have h1s := expR_neg_one_sub_le hx0 hx1
  have hab : b ≤ a := h1s.1
  have ha_sub_b_nn : (0 : Real0) ≤ a - b := sub_nonneg_iffR.mpr hab
  have ha_sub_b_le : a - b ≤ ofRat0 (x * x / 2) := by
    have h := add_le_addR h1s.2 (le_reflR (-b))
    have hR : ofRat0 (1 - x + x * x / 2) + -ofRat0 (1 - x) = ofRat0 (x * x / 2) := by
      rw [← ofRat0_neg, ← ofRat0_add]; congr 1; grind
    rw [← OrderedIntRing.sub_eq_add_neg] at h
    rw [hR] at h; exact h
  have ha_pow : powR a (N + 1) = expR (-t) := by
    dsimp only [a, x]; rw [powR_expR]; congr 1
    have hne : ((N + 1 : Nat) : Rat) ≠ 0 := by grind
    grind
  have hb_pow : powR b (N + 1) = ofRat0 (qPow (1 - x) (N + 1)) := powR_ofRat0 (1 - x) (N + 1)
  rw [← ha_pow, ← hb_pow, powR_sub_telescope a b N]
  have hsum_nn : (0 : Real0) ≤ sumR (N + 1) (fun j => powR a j * powR b (N - j)) := by
    have h0 : (0 : Real0) = sumR (N + 1) (fun _ => 0) := by
      rw [sumR_const, mul_zero]
    rw [h0]; apply sumR_le; intro j _
    have h := mul_le_mul_of_nonneg_rightR (powR_nonneg (le_transR hb_nn hab) j) (powR_nonneg hb_nn (N - j))
    rwa [zero_mul] at h
  have hsum_le : sumR (N + 1) (fun j => powR a j * powR b (N - j)) ≤ ofNat (N + 1) * powR a N := by
    rw [← sumR_const]
    apply sumR_le; intro j hj
    have h1 := mul_le_mul_of_nonneg_leftR (powR_mono hb_nn hab (N - j)) (powR_nonneg (le_transR hb_nn hab) j)
    rw [← powR_add, show j + (N - j) = N by omega] at h1
    exact h1
  have hpaN : powR a N ≤ ofNat 3 * expR (-t) := by
    dsimp only [a, x]; rw [powR_expR]
    have hsplit : ((N : Nat) : Rat) * -(t / ((N + 1 : Nat) : Rat)) = -t + x := by
      dsimp only [x]
      have hne : ((N + 1 : Nat) : Rat) ≠ 0 := by grind
      rw [Rat.natCast_add]; grind
    rw [hsplit, expR_add, OrderedIntRing.mul_comm (expR (-t))]
    have hex : expR x ≤ ofNat 3 := le_transR (expR_mono hx1) expR_one_le_three
    exact mul_le_mul_of_nonneg_rightR hex (le_of_ltR (expR_pos (-t)))
  constructor
  · have h := mul_le_mul_of_nonneg_rightR ha_sub_b_nn hsum_nn
    rwa [zero_mul] at h
  · have h1 := mul_le_mul_of_nonneg_leftR hsum_le ha_sub_b_nn
    have h2 := mul_le_mul_of_nonneg_rightR ha_sub_b_le
      (by
        have h := mul_le_mul_of_nonneg_rightR
          (by change ofRat0 0 ≤ ofRat0 (((N + 1 : Nat) : Int) : Rat); rw [ofRat0_le_iff]; exact rat_natCast_nonneg (N + 1))
          (powR_nonneg (le_transR hb_nn hab) N)
        change (0 : Real0) * _ ≤ _ at h; rwa [zero_mul] at h)
    have h3 := mul_le_mul_of_nonneg_leftR hpaN
      (by
        have h1' : (0 : Real0) ≤ ofRat0 (x * x / 2) := by
          change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (Rat.mul_nonneg hx0 hx0) (by decide)
        have h2' : (0 : Real0) ≤ ofNat (N + 1) := by
          change ofRat0 0 ≤ ofRat0 (((N + 1 : Nat) : Int) : Rat); rw [ofRat0_le_iff]; exact rat_natCast_nonneg (N + 1)
        have hm := mul_le_mul_of_nonneg_rightR h1' h2'
        rwa [zero_mul] at hm)
    have hmid : (a - b) * sumR (N + 1) (fun j => powR a j * powR b (N - j)) ≤
        (ofRat0 (x * x / 2) * ofNat (N + 1)) * (ofNat 3 * expR (-t)) := by
      have h12 := le_transR h1 h2
      rw [← OrderedIntRing.mul_assoc] at h12
      exact le_transR h12 h3
    have hrew : (ofRat0 (x * x / 2) * ofNat (N + 1)) * (ofNat 3 * expR (-t)) =
        ofRat0 (3 * t * t / (2 * ((N + 1 : Nat) : Rat))) * expR (-t) := by
      rw [← OrderedIntRing.mul_assoc]
      congr 1
      change (ofRat0 (x * x / 2) * ofRat0 (((N + 1 : Nat) : Int) : Rat)) * ofRat0 ((3 : Int) : Rat) = _
      rw [← ofRat0_mul, ← ofRat0_mul]; congr 1
      dsimp only [x]
      have hcast1 : (((N + 1 : Nat) : Int) : Rat) = ((N + 1 : Nat) : Rat) := rfl
      have hcast3 : ((3 : Int) : Rat) = 3 := rfl
      have hne : ((N + 1 : Nat) : Rat) ≠ 0 := by grind
      rw [hcast1, hcast3]; grind
    rw [ha_pow, ← hrew]; exact hmid

private theorem rat_bound_unit_step (N : Nat) {t : Rat} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (3 * t * t / (2 * ((N + 1 : Nat) : Rat))) * ((1 : Rat) / t) ≤ (2 : Rat) / ((N + 1 : Nat) : Rat) := by
  have hNp := rat_natCast_pos (by omega : 0 < N + 1)
  have hne_t : t ≠ 0 := by grind
  have hne_N : ((N + 1 : Nat) : Rat) ≠ 0 := by grind
  have hrew : (3 * t * t / (2 * ((N + 1 : Nat) : Rat))) * ((1 : Rat) / t) =
      (3 * t) / (2 * ((N + 1 : Nat) : Rat)) := by grind
  rw [hrew]
  exact rat_div_le_div_cross (by grind : (0 : Rat) < 2 * ((N + 1 : Nat) : Rat)) hNp
    (by have := Rat.mul_le_mul_of_nonneg_right (by grind : 3 * t ≤ 4) (Rat.le_of_lt hNp); grind)

private theorem rat_bound_tail_step (N : Nat) {t : Rat} (ht1 : 1 ≤ t) :
    (3 * t * t / (2 * ((N + 1 : Nat) : Rat))) * (6 / qPow t 3) * ((1 : Rat) / t) =
    ((9 : Rat) / ((N + 1 : Nat) : Rat)) * ((1 : Rat) / (t * t)) := by
  have hne_t : t ≠ 0 := by grind
  have hne_N : ((N + 1 : Nat) : Rat) ≠ 0 := by grind
  have hq3 : qPow t 3 = t * t * t := by simp [qPow]
  rw [hq3]; grind

/-- **THEOREM 28.3 (ANALYTIC BRIDGE 1 — ZERO EXTERNAL TCB)**:
    Inside concrete Cauchy reals `Real0`, from textbook `gammaR := lim (H_N - ln N)`,
    `deltaR := e * ∫_1^∞ (e^{-t}/t) dt`, `eInvR := exp(-1)`, and `ein1R := ∑ (-1)^m / (m!(m+1)^2)`:
      **`gammaR + eInvR * deltaR = ein1R`**! -/
theorem bridge_gamma_delta_ein1 : gammaR + eInvR * deltaR = ein1R := by
  -- Prove `0 ≤ gammaSeq N - (ein1R - E1Seq N) ≤ 11 / (N + 1)` for every `N : Nat`!
  have hgap : ∀ N : Nat,
      (0 : Real0) ≤ gammaSeq N - (ein1R - E1Seq N) ∧
      gammaSeq N - (ein1R - E1Seq N) ≤ ofRat0 ((11 : Rat) / ((N + 1 : Nat) : Rat)) := by
    intro N
    have h1N : (1 : Rat) ≤ ((N + 1 : Nat) : Rat) := (rat_natCast_le 1 (N + 1)).mpr (by omega)
    have hNp := rat_natCast_pos (by omega : 0 < N + 1)
    -- Part A: `[0, 1]` error `0 ≤ ∫_0^1 lagPoly N - ein1R ≤ 2 / (N + 1)`
    have hlip_lag01 : IsLipschitzOn 0 1 1 (fun t => ofRat0 (lagPoly N t)) :=
      isLipschitzOn_subinterval Rat.le_refl h1N (lagPoly_isLipschitzOn N)
    have hA_lo : (0 : Real0) ≤
        riemannInt 0 1 (fun t => ofRat0 (lagPoly N t)) 1 (by grind) hlip_lag01 - ein1R := by
      rw [← riemannInt_einKernel_eq_ein1R, ← riemannInt_sub (by grind) hlip_lag01 einKernel_isLipschitzOn]
      have h0 : (0 : Real0) = riemannInt 0 1 (fun _ => 0) 0 (by grind) (isLipschitzOn_const 0 1 0) := by
        rw [riemannInt_const, mul_zero]
      rw [h0]
      apply riemannInt_mono (by grind) (isLipschitzOn_const 0 1 0) _
      intro t ht0 ht1
      by_cases htz : t = 0
      · subst htz; unfold einKernel; simp only [↓reduceIte, lagPoly_zero]
        change (0 : Real0) ≤ (1 : Real0) - 1
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_neg_cancel]; exact le_reflR 0
      · have ht_pos : 0 < t := by grind
        unfold einKernel; simp only [htz, ↓reduceIte]
        have hrew : ofRat0 (lagPoly N t) - (1 - expR (-t)) * ofRat0 ((1 : Rat) / t) =
            (expR (-t) - ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1))) * ofRat0 ((1 : Rat) / t) := by
          have hl : ofRat0 (lagPoly N t) = (1 - ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1))) * ofRat0 ((1 : Rat) / t) := by
            rw [show (1 : Real0) = ofRat0 1 from rfl, ← ofRat0_sub, ← ofRat0_mul]; congr 1
            have hml := mul_lagPoly_eq N t; grind
          rw [hl, OrderedIntRing.sub_eq_add_neg, ← neg_mul, ← right_distrib, one_sub_add_neg_one_subR]
        rw [hrew]
        have hb := (expR_neg_sub_pow_bound N ht0 (by grind)).1
        have hinv_nn : (0 : Real0) ≤ ofRat0 ((1 : Rat) / t) := by
          change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) ht_pos
        have hm := mul_le_mul_of_nonneg_rightR hb hinv_nn
        rwa [zero_mul] at hm
    have hA_hi : riemannInt 0 1 (fun t => ofRat0 (lagPoly N t)) 1 (by grind) hlip_lag01 - ein1R ≤
        ofRat0 ((2 : Rat) / ((N + 1 : Nat) : Rat)) := by
      rw [← riemannInt_einKernel_eq_ein1R, ← riemannInt_sub (by grind) hlip_lag01 einKernel_isLipschitzOn]
      have hc : ofRat0 ((2 : Rat) / ((N + 1 : Nat) : Rat)) =
          riemannInt 0 1 (fun _ => ofRat0 ((2 : Rat) / ((N + 1 : Nat) : Rat))) 0 (by grind) (isLipschitzOn_const 0 1 _) := by
        rw [riemannInt_const, show (1 : Rat) - 0 = 1 by grind]
        change _ = (1 : Real0) * _; rw [OrderedIntRing.one_mul]
      rw [hc]
      apply riemannInt_mono (by grind) _ (isLipschitzOn_const 0 1 _)
      intro t ht0 ht1
      by_cases htz : t = 0
      · subst htz; unfold einKernel; simp only [↓reduceIte, lagPoly_zero]
        change (1 : Real0) - 1 ≤ _
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_neg_cancel]
        change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) hNp
      · have ht_pos : 0 < t := by grind
        unfold einKernel; simp only [htz, ↓reduceIte]
        have hrew : ofRat0 (lagPoly N t) - (1 - expR (-t)) * ofRat0 ((1 : Rat) / t) =
            (expR (-t) - ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1))) * ofRat0 ((1 : Rat) / t) := by
          have hl : ofRat0 (lagPoly N t) = (1 - ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1))) * ofRat0 ((1 : Rat) / t) := by
            rw [show (1 : Real0) = ofRat0 1 from rfl, ← ofRat0_sub, ← ofRat0_mul]; congr 1
            have hml := mul_lagPoly_eq N t; grind
          rw [hl, OrderedIntRing.sub_eq_add_neg, ← neg_mul, ← right_distrib, one_sub_add_neg_one_subR]
        rw [hrew]
        have hb := (expR_neg_sub_pow_bound N ht0 (by grind)).2
        have hinv_nn : (0 : Real0) ≤ ofRat0 ((1 : Rat) / t) := by
          change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) ht_pos
        have h1 := mul_le_mul_of_nonneg_rightR hb hinv_nn
        have hexp_le1 : expR (-t) ≤ 1 := by
          rw [← expR_zero]; exact expR_mono (by grind)
        have hcoef_nn : (0 : Real0) ≤ ofRat0 (3 * t * t / (2 * ((N + 1 : Nat) : Rat))) := by
          change ofRat0 0 ≤ _; rw [ofRat0_le_iff]
          exact ratDivNonneg (by have := Rat.mul_nonneg ht0 ht0; grind) (by grind)
        have h2 := mul_le_mul_of_nonneg_leftR hexp_le1 hcoef_nn
        rw [mul_one] at h2
        have h3 := mul_le_mul_of_nonneg_rightR h2 hinv_nn
        rw [← ofRat0_mul] at h3
        exact le_transR (le_transR h1 h3) ((ofRat0_le_iff _ _).mpr (rat_bound_unit_step N ht_pos ht1))
    -- Part B: `[1, N + 1]` error `0 ≤ E1Seq N - ∫_1^{N+1} ((1 - t/(N+1))^{N+1}/t) dt ≤ 9 / (N + 1)`
    let hlipE := expNeg_div_isLipschitzOn (a := 1) (b := ((N + 1 : Nat) : Rat)) (by grind) h1N
    have hB_lo : (0 : Real0) ≤
        E1Seq N - riemannInt 1 ((N + 1 : Nat) : Rat)
          (fun t => ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1) / t)) 2 h1N (lagTail_isLipschitzOn N) := by
      unfold E1Seq; dsimp only
      rw [← riemannInt_sub h1N (Classical.choose_spec hlipE) (lagTail_isLipschitzOn N)]
      have h0 : (0 : Real0) = riemannInt 1 ((N + 1 : Nat) : Rat) (fun _ => 0) 0 h1N (isLipschitzOn_const _ _ 0) := by
        rw [riemannInt_const, mul_zero]
      rw [h0]
      apply riemannInt_mono h1N (isLipschitzOn_const _ _ 0) _
      intro t ht1 htN
      have hrew : expR (-t) * ofRat0 ((1 : Rat) / t) - ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1) / t) =
          (expR (-t) - ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1))) * ofRat0 ((1 : Rat) / t) := by
        have hmul_q : ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1) / t) =
            ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1)) * ofRat0 ((1 : Rat) / t) := by
          rw [← ofRat0_mul]; congr 1; grind
        rw [hmul_q, sub_mul_rightR]
      rw [hrew]
      have hb := (expR_neg_sub_pow_bound N (by grind) htN).1
      have hinv_nn : (0 : Real0) ≤ ofRat0 ((1 : Rat) / t) := by
        change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) (by grind)
      have hm := mul_le_mul_of_nonneg_rightR hb hinv_nn
      rwa [zero_mul] at hm
    have hB_hi : E1Seq N - riemannInt 1 ((N + 1 : Nat) : Rat)
          (fun t => ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1) / t)) 2 h1N (lagTail_isLipschitzOn N) ≤
        ofRat0 ((9 : Rat) / ((N + 1 : Nat) : Rat)) := by
      unfold E1Seq; dsimp only
      rw [← riemannInt_sub h1N (Classical.choose_spec hlipE) (lagTail_isLipschitzOn N)]
      obtain ⟨Lsq, hLsq⟩ := inv_sq_isLipschitzOn_pos (a := 1) (b := ((N + 1 : Nat) : Rat)) (by grind)
      have hc9_bd : -(ofNat 9 : Real0) ≤ ofRat0 ((9 : Rat) / ((N + 1 : Nat) : Rat)) ∧
          ofRat0 ((9 : Rat) / ((N + 1 : Nat) : Rat)) ≤ ofNat 9 := by
        change ofRat0 (-((9 : Int) : Rat)) ≤ _ ∧ _ ≤ ofRat0 ((9 : Int) : Rat)
        rw [ofRat0_le_iff, ofRat0_le_iff]
        have hle := rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 9) (by grind : (0 : Rat) < 1) h1N
        have hnn := ratDivNonneg (by grind : (0 : Rat) ≤ 9) hNp
        have hcast : ((9 : Int) : Rat) = 9 := rfl; rw [hcast]; grind
      have hmono := riemannInt_mono h1N
        (isLipschitzOn_sub (Classical.choose_spec hlipE) (lagTail_isLipschitzOn N))
        (isLipschitzOn_mul_left hc9_bd hLsq)
        (by
          intro t ht1 htN
          have hrew : expR (-t) * ofRat0 ((1 : Rat) / t) - ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1) / t) =
              (expR (-t) - ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1))) * ofRat0 ((1 : Rat) / t) := by
            have hmul_q : ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1) / t) =
                ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1)) * ofRat0 ((1 : Rat) / t) := by
              rw [← ofRat0_mul]; congr 1; grind
            rw [hmul_q, sub_mul_rightR]
          rw [hrew]
          have hb := (expR_neg_sub_pow_bound N (by grind) htN).2
          have hinv_nn : (0 : Real0) ≤ ofRat0 ((1 : Rat) / t) := by
            change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) (by grind)
          have h1 := mul_le_mul_of_nonneg_rightR hb hinv_nn
          have hcoef_nn : (0 : Real0) ≤ ofRat0 (3 * t * t / (2 * ((N + 1 : Nat) : Rat))) := by
            change ofRat0 0 ≤ _; rw [ofRat0_le_iff]
            exact ratDivNonneg (by have := Rat.mul_nonneg (by grind : 0 ≤ t) (by grind : 0 ≤ t); grind) (by grind)
          have h2 := mul_le_mul_of_nonneg_leftR (expNeg_le_six_div_cube (by grind : 0 < t)) hcoef_nn
          have h3 := mul_le_mul_of_nonneg_rightR h2 hinv_nn
          rw [← ofRat0_mul, ← ofRat0_mul, rat_bound_tail_step N ht1, ofRat0_mul] at h3
          exact le_transR h1 h3)
      rw [riemannInt_mul_left h1N hc9_bd hLsq, riemannInt_inv_sq_eq 1 ((N + 1 : Nat) : Rat) Lsq (by grind) h1N hLsq] at hmono
      have hcap : ofRat0 ((9 : Rat) / ((N + 1 : Nat) : Rat)) * ofRat0 ((1 : Rat) / 1 - (1 : Rat) / ((N + 1 : Nat) : Rat)) ≤
          ofRat0 ((9 : Rat) / ((N + 1 : Nat) : Rat)) := by
        rw [← ofRat0_mul, ofRat0_le_iff]
        have hnn9 := ratDivNonneg (by grind : (0 : Rat) ≤ 9) hNp
        have hnn_inv := ratDivNonneg (by grind : (0 : Rat) ≤ 1) hNp
        have h := Rat.mul_le_mul_of_nonneg_left (by grind : (1 : Rat) / 1 - (1 : Rat) / ((N + 1 : Nat) : Rat) ≤ 1) hnn9
        grind
      exact le_transR hmono hcap
    -- Combine Parts A & B:
    have hcomb : gammaSeq N - (ein1R - E1Seq N) =
        (riemannInt 0 1 (fun t => ofRat0 (lagPoly N t)) 1 (by grind) hlip_lag01 - ein1R) +
        (E1Seq N - riemannInt 1 ((N + 1 : Nat) : Rat)
          (fun t => ofRat0 (qPow (1 - t / ((N + 1 : Nat) : Rat)) (N + 1) / t)) 2 h1N (lagTail_isLipschitzOn N)) := by
      rw [gammaSeq_euler_laguerre N]
      exact sub_sub_rearrR _ _ _ _
    rw [hcomb]
    constructor
    · have h := add_le_addR hA_lo hB_lo; rwa [OrderedIntRing.zero_add] at h
    · have h := add_le_addR hA_hi hB_hi
      rw [← ofRat0_add] at h
      have h11 : (2 : Rat) / ((N + 1 : Nat) : Rat) + (9 : Rat) / ((N + 1 : Nat) : Rat) =
          (11 : Rat) / ((N + 1 : Nat) : Rat) := by grind
      rw [h11] at h; exact h
  -- Take `N → ∞`: `gammaSeq N - (ein1R - E1Seq N) → 0` and also `→ gammaR - (ein1R - E1_R)`!
  have hlim0 : IsLimitR (fun N => gammaSeq N - (ein1R - E1Seq N)) 0 := by
    apply isLimitR_of_tail_bound; intro k; refine ⟨11 * (k + 1), fun N hN => ?_⟩
    have hsub : (gammaSeq N - (ein1R - E1Seq N)) - 0 = gammaSeq N - (ein1R - E1Seq N) := by
      rw [OrderedIntRing.sub_eq_add_neg, show -(0 : Real0) = 0 from by
        have h := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h; exact h, add_zero]
    rw [hsub]
    have hg := hgap N
    have hinv_eq : (OrderedNatInvRing.invNat (k + 1) : Real0) = ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat)) := by
      rw [← ofRat_eq_ofRat0]; exact (ofRat_invNat (F := Real0) (k + 1) (by omega)).symm
    have hinv_nn : (0 : Real0) ≤ OrderedNatInvRing.invNat (k + 1) := by
      rw [hinv_eq]; change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) (rat_natCast_pos (by omega))
    have hneg_le0 : -(OrderedNatInvRing.invNat (k + 1) : Real0) ≤ 0 := by
      have h := neg_le_negR hinv_nn
      rw [show -(0 : Real0) = 0 from by
        have h0 := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h0; exact h0] at h
      exact h
    have hcap : ofRat0 ((11 : Rat) / ((N + 1 : Nat) : Rat)) ≤ OrderedNatInvRing.invNat (k + 1) := by
      rw [hinv_eq, ofRat0_le_iff]
      exact rat_div_le_div_cross (rat_natCast_pos (by omega : 0 < N + 1)) (rat_natCast_pos (by omega : 0 < k + 1))
        (by
          have hle := (rat_natCast_le (11 * (k + 1)) (N + 1)).mpr (by omega)
          rw [Rat.natCast_mul] at hle; grind)
    exact ⟨le_transR hneg_le0 hg.1, le_transR hg.2 hcap⟩
  have hlim_diff : IsLimitR (fun N => gammaSeq N - (ein1R - E1Seq N)) (gammaR - (ein1R - E1_R)) :=
    isLimitR_sub isLimitR_gammaR (isLimitR_sub (isLimitR_const ein1R) isLimitR_E1_R)
  have hzero : gammaR - (ein1R - E1_R) = 0 := isLimitR_unique hlim_diff hlim0
  have hge_E1 : gammaR + E1_R = ein1R := by
    have h1 := congrArg (fun z => z + (ein1R - E1_R)) hzero
    rw [OrderedIntRing.zero_add, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_assoc,
        OrderedIntRing.add_comm (-(ein1R - E1_R)), OrderedIntRing.add_neg_cancel, add_zero] at h1
    rw [h1, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_assoc,
        OrderedIntRing.add_comm (-E1_R) E1_R, OrderedIntRing.add_neg_cancel, add_zero]
  have hed : eInvR * deltaR = E1_R := by
    unfold deltaR
    rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm eInvR eValR, eValR_mul_eInvR, OrderedIntRing.one_mul]
  rw [hed]; exact hge_E1

/-! ====================================================================================
    SECTION 4: CAUCHY PRINCIPAL VALUE `Ei(1)` (`Ei1_R`), `δ⁻` (`deltaNegR`), AND
               BRIDGE 2 (`eValR * deltaNegR - gammaR = einNeg1R`)
    ==================================================================================== -/

/-- Principal-value cutoff `ε_m := 1 / (m + 2)` (`0 < ε_m ≤ 1/2 < 1`). -/
def epsQ (m : Nat) : Rat := (1 : Rat) / ((m + 2 : Nat) : Rat)

private theorem epsQ_pos (m : Nat) : (0 : Rat) < epsQ m := by
  unfold epsQ; exact ratDivPos (by grind) (rat_natCast_pos (by omega))

private theorem epsQ_le_half (m : Nat) : epsQ m ≤ (1 : Rat) / 2 := by
  unfold epsQ
  exact rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) < 2)
    ((rat_natCast_le 2 (m + 2)).mpr (by omega))

private theorem inv_isLipschitzOn_neg {a b : Rat} (hb : b < 0) :
    ∃ L : Nat, IsLipschitzOn a b L (fun t => ofRat0 ((1 : Rat) / t)) := by
  obtain ⟨L, hL⟩ := inv_isLipschitzOn_pos (a := -b) (b := -a) (by grind)
  refine ⟨L, fun x y hx1 hx2 hy1 hy2 => ?_⟩
  have h := hL (-x) (-y) (by grind) (by grind) (by grind) (by grind)
  have hrew : ∀ t : Rat, ofRat0 ((1 : Rat) / (-t)) = -ofRat0 ((1 : Rat) / t) := fun t => by
    rw [← ofRat0_neg]; congr 1; grind
  have hdiff : ofRat0 ((1 : Rat) / (-x)) - ofRat0 ((1 : Rat) / (-y)) =
      -(ofRat0 ((1 : Rat) / x) - ofRat0 ((1 : Rat) / y)) := by
    rw [hrew x, hrew y, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR]
  have habs : ratAbs (-x - -y) = ratAbs (x - y) := by
    rw [show -x - -y = -(x - y) by grind, ratAbs_neg]
  dsimp only at h
  rw [hdiff, habs] at h
  have hlo := neg_le_negR h.2
  have hhi := neg_le_negR h.1
  rw [neg_negR] at hlo
  rw [neg_negR, neg_negR] at hhi
  exact ⟨hlo, hhi⟩

theorem exp_div_isLipschitzOn_pos {a b : Rat} (ha : 0 < a) (_hab : a ≤ b) :
    ∃ L : Nat, IsLipschitzOn a b L (fun t => expR t * ofRat0 ((1 : Rat) / t)) := by
  obtain ⟨L1, hL1⟩ := expR_isLipschitzOn a b
  obtain ⟨L2, hL2⟩ := inv_isLipschitzOn_pos (b := b) ha
  obtain ⟨C1, hC1⟩ := real0_archimedean (expR b)
  obtain ⟨C2, hC2⟩ := rat_exists_nat_gt ((1 : Rat) / a)
  have hfb : ∀ x, a ≤ x → x ≤ b → -(ofNat C1 : Real0) ≤ expR x ∧ expR x ≤ ofNat C1 := by
    intro x _ hx2
    have hpos := le_of_ltR (expR_pos x)
    have hle := le_transR (expR_mono hx2) (le_of_ltR hC1)
    have hneg : -(ofNat C1 : Real0) ≤ 0 := by
      have hC1_nn : (0 : Real0) ≤ ofNat C1 := by
        change ofRat0 0 ≤ ofRat0 ((C1 : Int) : Rat); rw [ofRat0_le_iff]; exact rat_natCast_nonneg C1
      have := neg_le_negR hC1_nn
      rw [show -(0 : Real0) = 0 from by
        have h := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h; exact h] at this
      exact this
    exact ⟨le_transR hneg hpos, hle⟩
  have hgb : ∀ x, a ≤ x → x ≤ b → -(ofNat C2 : Real0) ≤ ofRat0 ((1 : Rat) / x) ∧ ofRat0 ((1 : Rat) / x) ≤ ofNat C2 := by
    intro x hx1 _
    have h1 := rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 1) ha hx1
    have hpos := ratDivNonneg (by grind : (0 : Rat) ≤ 1) (by grind : 0 < x)
    change ofRat0 (-((C2 : Int) : Rat)) ≤ _ ∧ _ ≤ ofRat0 ((C2 : Int) : Rat)
    rw [ofRat0_le_iff, ofRat0_le_iff]
    have hcast : ((C2 : Int) : Rat) = (C2 : Rat) := rfl; rw [hcast]; grind
  exact ⟨C1 * L2 + C2 * L1, isLipschitzOn_mul hfb hgb hL1 hL2⟩

theorem exp_div_isLipschitzOn_neg {a b : Rat} (hb : b < 0) (_hab : a ≤ b) :
    ∃ L : Nat, IsLipschitzOn a b L (fun t => expR t * ofRat0 ((1 : Rat) / t)) := by
  obtain ⟨L1, hL1⟩ := expR_isLipschitzOn a b
  obtain ⟨L2, hL2⟩ := inv_isLipschitzOn_neg (a := a) hb
  obtain ⟨C1, hC1⟩ := real0_archimedean (expR b)
  obtain ⟨C2, hC2⟩ := rat_exists_nat_gt ((1 : Rat) / (-b))
  have hfb : ∀ x, a ≤ x → x ≤ b → -(ofNat C1 : Real0) ≤ expR x ∧ expR x ≤ ofNat C1 := by
    intro x _ hx2
    have hpos := le_of_ltR (expR_pos x)
    have hle := le_transR (expR_mono hx2) (le_of_ltR hC1)
    have hneg : -(ofNat C1 : Real0) ≤ 0 := by
      have hC1_nn : (0 : Real0) ≤ ofNat C1 := by
        change ofRat0 0 ≤ ofRat0 ((C1 : Int) : Rat); rw [ofRat0_le_iff]; exact rat_natCast_nonneg C1
      have := neg_le_negR hC1_nn
      rw [show -(0 : Real0) = 0 from by
        have h := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h; exact h] at this
      exact this
    exact ⟨le_transR hneg hpos, hle⟩
  have hgb : ∀ x, a ≤ x → x ≤ b → -(ofNat C2 : Real0) ≤ ofRat0 ((1 : Rat) / x) ∧ ofRat0 ((1 : Rat) / x) ≤ ofNat C2 := by
    intro x _ hx2
    have h1 := rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 1) (by grind : 0 < -b) (by grind : -b ≤ -x)
    have hnn := ratDivNonneg (by grind : (0 : Rat) ≤ 1) (by grind : 0 < -x)
    have hinv_neg : (1 : Rat) / x = -((1 : Rat) / (-x)) := by grind
    change ofRat0 (-((C2 : Int) : Rat)) ≤ _ ∧ _ ≤ ofRat0 ((C2 : Int) : Rat)
    rw [ofRat0_le_iff, ofRat0_le_iff, hinv_neg]
    have hcast : ((C2 : Int) : Rat) = (C2 : Rat) := rfl; rw [hcast]; grind
  exact ⟨C1 * L2 + C2 * L1, isLipschitzOn_mul hfb hgb hL1 hL2⟩

/-- Symmetric truncated Cauchy principal-value integral:
    `EiTrunc m n := ∫_{-(n+1)}^{-ε_m} (e^u / u) du + ∫_{ε_m}^1 (e^u / u) du`. -/
noncomputable def EiTrunc (m n : Nat) : Real0 :=
  have hneg_le : -((n + 1 : Nat) : Rat) ≤ -(epsQ m) := by
    have h1 : epsQ m ≤ (1 : Rat) / 2 := epsQ_le_half m
    have h2 : (1 : Rat) ≤ ((n + 1 : Nat) : Rat) := (rat_natCast_le 1 (n + 1)).mpr (by omega)
    grind
  have hpos_le : epsQ m ≤ 1 := Rat.le_trans (epsQ_le_half m) (by grind)
  let hL1 := exp_div_isLipschitzOn_neg (a := -((n + 1 : Nat) : Rat)) (b := -(epsQ m))
    (by have := epsQ_pos m; grind) hneg_le
  let hL2 := exp_div_isLipschitzOn_pos (a := epsQ m) (b := 1) (epsQ_pos m) hpos_le
  riemannInt (-((n + 1 : Nat) : Rat)) (-(epsQ m)) (fun u => expR u * ofRat0 ((1 : Rat) / u))
    (Classical.choose hL1) hneg_le (Classical.choose_spec hL1) +
  riemannInt (epsQ m) 1 (fun u => expR u * ofRat0 ((1 : Rat) / u))
    (Classical.choose hL2) hpos_le (Classical.choose_spec hL2)

/-- **Exact Singular-Pole Cancellation for `EiTrunc m n`**:
    `EiTrunc m n = ∫_{ε_m}^1 einNegKernel + ∫_{ε_m}^1 einKernel - E1Seq n`! -/
theorem EiTrunc_eq_decomp (m n : Nat) :
    have he1 : epsQ m ≤ 1 := Rat.le_trans (epsQ_le_half m) (by grind)
    EiTrunc m n =
      riemannInt (epsQ m) 1 einNegKernel 3 he1
        (isLipschitzOn_subinterval (Rat.le_of_lt (epsQ_pos m)) Rat.le_refl einNegKernel_isLipschitzOn) +
      riemannInt (epsQ m) 1 einKernel 3 he1
        (isLipschitzOn_subinterval (Rat.le_of_lt (epsQ_pos m)) Rat.le_refl einKernel_isLipschitzOn) -
      E1Seq n := by
  intro he1
  have he_pos : (0 : Rat) < epsQ m := epsQ_pos m
  have h1n : (1 : Rat) ≤ ((n + 1 : Nat) : Rat) := (rat_natCast_le 1 (n + 1)).mpr (by omega)
  have hen : epsQ m ≤ ((n + 1 : Nat) : Rat) := Rat.le_trans he1 h1n
  have hneg_le : -((n + 1 : Nat) : Rat) ≤ -(epsQ m) := by grind
  unfold EiTrunc; dsimp only
  let hL1 := exp_div_isLipschitzOn_neg (a := -((n + 1 : Nat) : Rat)) (b := -(epsQ m)) (by grind) hneg_le
  let hL2 := exp_div_isLipschitzOn_pos (a := epsQ m) (b := 1) he_pos he1
  let hLneg := expNeg_div_isLipschitzOn (a := epsQ m) (b := ((n + 1 : Nat) : Rat)) he_pos hen
  -- Step 1: Reflect `u = 0 - t = -t` on `t ∈ [epsQ m, n + 1]`:
  have hlip_ref_out : IsLipschitzOn (0 - ((n + 1 : Nat) : Rat)) (0 - epsQ m) (Classical.choose hL1)
      (fun u => expR u * ofRat0 ((1 : Rat) / u)) := by
    have h0 : (0 : Rat) - ((n + 1 : Nat) : Rat) = -((n + 1 : Nat) : Rat) := by grind
    have h1 : (0 : Rat) - epsQ m = -(epsQ m) := by grind
    rw [h0, h1]; exact Classical.choose_spec hL1
  have hlip_ref_in : IsLipschitzOn (epsQ m) ((n + 1 : Nat) : Rat) (Classical.choose hL1)
      (fun t => expR (0 - t) * ofRat0 ((1 : Rat) / (0 - t))) := by
    intro x y hx1 hx2 hy1 hy2
    have h := Classical.choose_spec hL1 (-x) (-y) (by grind) (by grind) (by grind) (by grind)
    have habs : ratAbs (-x - -y) = ratAbs (x - y) := by rw [show -x - -y = -(x - y) by grind, ratAbs_neg]
    have hx0 : (0 : Rat) - x = -x := by grind
    have hy0 : (0 : Rat) - y = -y := by grind
    dsimp only; rw [hx0, hy0]; rw [habs] at h; exact h
  have href := riemannInt_reflect (u0 := epsQ m) (u1 := ((n + 1 : Nat) : Rat)) (β := 0)
    (f := fun u => expR u * ofRat0 ((1 : Rat) / u))
    (Lf := Classical.choose hL1) (Lg := Classical.choose hL1) hen hlip_ref_out hlip_ref_in
  have hneg_part : riemannInt (-((n + 1 : Nat) : Rat)) (-(epsQ m)) (fun u => expR u * ofRat0 ((1 : Rat) / u))
        (Classical.choose hL1) hneg_le (Classical.choose_spec hL1) =
      -(riemannInt (epsQ m) ((n + 1 : Nat) : Rat) (fun t => expR (-t) * ofRat0 ((1 : Rat) / t))
        (Classical.choose hLneg) hen (Classical.choose_spec hLneg)) := by
    have hzero_end : riemannInt (-((n + 1 : Nat) : Rat)) (-(epsQ m)) (fun u => expR u * ofRat0 ((1 : Rat) / u))
          (Classical.choose hL1) hneg_le (Classical.choose_spec hL1) =
        riemannInt (0 - ((n + 1 : Nat) : Rat)) (0 - epsQ m) (fun u => expR u * ofRat0 ((1 : Rat) / u))
          (Classical.choose hL1) (by grind) hlip_ref_out := by
      apply riemannInt_eq_of_isLimitR
      apply isLimitR_congr (s := riemannSum (0 - ((n + 1 : Nat) : Rat)) (0 - epsQ m) (fun u => expR u * ofRat0 ((1 : Rat) / u)))
      · intro M
        have h0 : (0 : Rat) - ((n + 1 : Nat) : Rat) = -((n + 1 : Nat) : Rat) := by grind
        have h1 : (0 : Rat) - epsQ m = -(epsQ m) := by grind
        rw [h0, h1]
      · exact isLimitR_riemannInt _ _ _ _ _ _
    rw [hzero_end, ← href]
    have hcon_neg : ∀ t : Rat, epsQ m ≤ t → t ≤ ((n + 1 : Nat) : Rat) →
        expR (0 - t) * ofRat0 ((1 : Rat) / (0 - t)) =
        -(1 : Real0) * (expR (-t) * ofRat0 ((1 : Rat) / t)) := fun t _ _ => by
      have h0t : (0 : Rat) - t = -t := by grind
      have hinv : ofRat0 ((1 : Rat) / (-t)) = -ofRat0 ((1 : Rat) / t) := by rw [← ofRat0_neg]; congr 1; grind
      rw [h0t, hinv, mul_neg, neg_mul, OrderedIntRing.one_mul]
    have hm1_bd : -(ofNat 1 : Real0) ≤ -(1 : Real0) ∧ -(1 : Real0) ≤ ofNat 1 := by
      change ofRat0 (-((1 : Int) : Rat)) ≤ ofRat0 (-1) ∧ ofRat0 (-1) ≤ ofRat0 ((1 : Int) : Rat)
      rw [ofRat0_le_iff, ofRat0_le_iff]; grind
    rw [riemannInt_congr hlip_ref_in (isLipschitzOn_mul_left hm1_bd (Classical.choose_spec hLneg)) hcon_neg]
    rw [riemannInt_mul_left hen hm1_bd (Classical.choose_spec hLneg), neg_mul, OrderedIntRing.one_mul]
  -- Step 2: Split `[epsQ m, n + 1]` at `1`:
  have hsplit := riemannInt_split he1 h1n (Classical.choose_spec hLneg)
  have hE1_same : riemannInt 1 ((n + 1 : Nat) : Rat) (fun t => expR (-t) * ofRat0 ((1 : Rat) / t))
        (Classical.choose hLneg) h1n (isLipschitzOn_subinterval he1 Rat.le_refl (Classical.choose_spec hLneg)) =
      E1Seq n := by
    unfold E1Seq; dsimp only
    exact riemannInt_congr _ _ (fun _ _ _ => rfl)
  rw [hE1_same] at hsplit
  rw [hneg_part, hsplit, neg_add_eqR]
  -- Step 3: Merge `∫_{ε_m}^1 (e^t / t) dt - ∫_{ε_m}^1 (e^{-t} / t) dt = ∫_{ε_m}^1 einNegKernel + ∫_{ε_m}^1 einKernel`:
  have hmerge : riemannInt (epsQ m) 1 (fun u => expR u * ofRat0 ((1 : Rat) / u)) (Classical.choose hL2) he1 (Classical.choose_spec hL2) -
      riemannInt (epsQ m) 1 (fun t => expR (-t) * ofRat0 ((1 : Rat) / t)) (Classical.choose hLneg) he1
        (isLipschitzOn_subinterval Rat.le_refl h1n (Classical.choose_spec hLneg)) =
      riemannInt (epsQ m) 1 einNegKernel 3 he1
        (isLipschitzOn_subinterval (Rat.le_of_lt he_pos) Rat.le_refl einNegKernel_isLipschitzOn) +
      riemannInt (epsQ m) 1 einKernel 3 he1
        (isLipschitzOn_subinterval (Rat.le_of_lt he_pos) Rat.le_refl einKernel_isLipschitzOn) := by
    rw [← riemannInt_sub he1 (Classical.choose_spec hL2) (isLipschitzOn_subinterval Rat.le_refl h1n (Classical.choose_spec hLneg)),
        ← riemannInt_add he1 (isLipschitzOn_subinterval (Rat.le_of_lt he_pos) Rat.le_refl einNegKernel_isLipschitzOn)
          (isLipschitzOn_subinterval (Rat.le_of_lt he_pos) Rat.le_refl einKernel_isLipschitzOn)]
    apply riemannInt_congr
    intro t ht1 _
    have ht_ne : t ≠ 0 := by grind
    unfold einNegKernel einKernel; simp only [ht_ne, ↓reduceIte]
    rw [sub_mul_rightR, ← right_distrib]
    congr 1
    rw [OrderedIntRing.sub_eq_add_neg (expR t), OrderedIntRing.sub_eq_add_neg (expR t),
        OrderedIntRing.sub_eq_add_neg 1]
    calc expR t + -expR (-t)
        = (expR t + 0) + -expR (-t) := by rw [add_zero]
      _ = (expR t + (-1 + 1)) + -expR (-t) := by rw [OrderedIntRing.add_comm (-1) 1, OrderedIntRing.add_neg_cancel]
      _ = ((expR t + -1) + 1) + -expR (-t) := by rw [← OrderedIntRing.add_assoc (expR t) (-1) 1]
      _ = (expR t + -1) + (1 + -expR (-t)) := OrderedIntRing.add_assoc _ _ _
  -- Rearrange `(-A + -E1Seq n) + B = (B - A) - E1Seq n`:
  have hrearr : ∀ A B C : Real0, (-A + -C) + B = (B - A) - C := fun A B C => by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg]
    calc (-A + -C) + B
        = -A + (-C + B) := OrderedIntRing.add_assoc _ _ _
      _ = -A + (B + -C) := by rw [OrderedIntRing.add_comm (-C) B]
      _ = (-A + B) + -C := (OrderedIntRing.add_assoc (-A) B (-C)).symm
      _ = (B + -A) + -C := by rw [OrderedIntRing.add_comm (-A) B]
  rw [hrearr, hmerge]

/-- Inner cutoff limit `EiCut m := lim_{n→∞} EiTrunc m n = ∫_{ε_m}^1 einNegKernel + ∫_{ε_m}^1 einKernel - E1_R`. -/
noncomputable def EiCut (m : Nat) : Real0 :=
  have he1 : epsQ m ≤ 1 := Rat.le_trans (epsQ_le_half m) (by grind)
  riemannInt (epsQ m) 1 einNegKernel 3 he1
    (isLipschitzOn_subinterval (Rat.le_of_lt (epsQ_pos m)) Rat.le_refl einNegKernel_isLipschitzOn) +
  riemannInt (epsQ m) 1 einKernel 3 he1
    (isLipschitzOn_subinterval (Rat.le_of_lt (epsQ_pos m)) Rat.le_refl einKernel_isLipschitzOn) -
  E1_R

theorem isLimitR_EiCut (m : Nat) : IsLimitR (fun n => EiTrunc m n) (EiCut m) := by
  apply isLimitR_congr (s := fun n =>
    (riemannInt (epsQ m) 1 einNegKernel 3 (Rat.le_trans (epsQ_le_half m) (by grind))
      (isLipschitzOn_subinterval (Rat.le_of_lt (epsQ_pos m)) Rat.le_refl einNegKernel_isLipschitzOn) +
     riemannInt (epsQ m) 1 einKernel 3 (Rat.le_trans (epsQ_le_half m) (by grind))
      (isLipschitzOn_subinterval (Rat.le_of_lt (epsQ_pos m)) Rat.le_refl einKernel_isLipschitzOn)) - E1Seq n)
  · intro n; exact (EiTrunc_eq_decomp m n).symm
  · exact isLimitR_sub (isLimitR_const _) isLimitR_E1_R

private theorem einKernel_bounds_unit {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (0 : Real0) ≤ einKernel t ∧ einKernel t ≤ 1 := by
  by_cases h0 : t = 0
  · subst h0; unfold einKernel; simp only [↓reduceIte]
    exact ⟨by change ofRat0 0 ≤ ofRat0 1; rw [ofRat0_le_iff]; grind, le_reflR 1⟩
  · have ht_pos : 0 < t := by grind
    unfold einKernel; simp only [h0, ↓reduceIte]
    have hinv_nn : (0 : Real0) ≤ ofRat0 ((1 : Rat) / t) := by
      change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) ht_pos
    have h1 := expR_neg_one_sub_le ht0 ht1
    have hle1 : expR (-t) ≤ 1 := by rw [← expR_zero]; exact expR_mono (by grind)
    have hsub_nn : (0 : Real0) ≤ 1 - expR (-t) := sub_nonneg_iffR.mpr hle1
    have hsub_le_t : 1 - expR (-t) ≤ ofRat0 t := by
      have h := add_le_addR (le_reflR (1 : Real0)) (neg_le_negR h1.1)
      have hR : (1 : Real0) + -ofRat0 (1 - t) = ofRat0 t := by
        change ofRat0 1 + -ofRat0 (1 - t) = _; rw [← ofRat0_neg, ← ofRat0_add]; congr 1; grind
      rw [← OrderedIntRing.sub_eq_add_neg, hR] at h; exact h
    constructor
    · have hm := mul_le_mul_of_nonneg_rightR hsub_nn hinv_nn; rwa [zero_mul] at hm
    · have hm := mul_le_mul_of_nonneg_rightR hsub_le_t hinv_nn
      rw [← ofRat0_mul] at hm
      have hne : t ≠ 0 := by grind
      have hcancel : t * ((1 : Rat) / t) = 1 := by grind
      rw [hcancel] at hm; exact hm

private theorem einNegKernel_bounds_unit {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (0 : Real0) ≤ einNegKernel t ∧ einNegKernel t ≤ ofNat 2 := by
  by_cases h0 : t = 0
  · subst h0; unfold einNegKernel; simp only [↓reduceIte]
    exact ⟨by change ofRat0 0 ≤ ofRat0 1; rw [ofRat0_le_iff]; grind,
           by change ofRat0 1 ≤ ofRat0 ((2 : Int) : Rat); rw [ofRat0_le_iff]; grind⟩
  · have ht_pos : 0 < t := by grind
    unfold einNegKernel; simp only [h0, ↓reduceIte]
    have hinv_nn : (0 : Real0) ≤ ofRat0 ((1 : Rat) / t) := by
      change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) ht_pos
    have htb := expR_pos_taylor_bounds ht0 ht1 0
    have hp0 : expPartial t 0 = 1 := by simp [expPartial, sumUpto, qPow, fact]; grind
    have ht1_eq : 2 * (qPow t 1 / (fact 1 : Rat)) = 2 * t := by simp [qPow, fact]; grind
    rw [hp0, ht1_eq] at htb
    constructor
    · have hm := mul_le_mul_of_nonneg_rightR htb.1 hinv_nn; rwa [zero_mul] at hm
    · have hm := mul_le_mul_of_nonneg_rightR htb.2 hinv_nn
      rw [← ofRat0_mul] at hm
      have hne : t ≠ 0 := by grind
      have hcancel : (2 * t) * ((1 : Rat) / t) = ((2 : Int) : Rat) := by grind
      rw [hcancel] at hm; exact hm

private theorem isLimitR_EiCut_target :
    IsLimitR EiCut (einNeg1R + ein1R - E1_R) := by
  have hdiff : ∀ m : Nat,
      (0 : Real0) ≤ (einNeg1R + ein1R - E1_R) - EiCut m ∧
      (einNeg1R + ein1R - E1_R) - EiCut m ≤ ofRat0 (3 * epsQ m) := by
    intro m
    have he0 : (0 : Rat) ≤ epsQ m := Rat.le_of_lt (epsQ_pos m)
    have he1 : epsQ m ≤ 1 := Rat.le_trans (epsQ_le_half m) (by grind)
    have hs1 := riemannInt_split he0 he1 einKernel_isLipschitzOn
    have hs2 := riemannInt_split he0 he1 einNegKernel_isLipschitzOn
    rw [riemannInt_einKernel_eq_ein1R] at hs1
    rw [riemannInt_einNegKernel_eq_einNeg1R] at hs2
    have hgap_eq : (einNeg1R + ein1R - E1_R) - EiCut m =
        riemannInt 0 (epsQ m) einNegKernel 3 he0
          (isLipschitzOn_subinterval Rat.le_refl he1 einNegKernel_isLipschitzOn) +
        riemannInt 0 (epsQ m) einKernel 3 he0
          (isLipschitzOn_subinterval Rat.le_refl he1 einKernel_isLipschitzOn) := by
      unfold EiCut; rw [hs1, hs2]
      have halg : ∀ a b c d e : Real0, ((a + b) + (c + d) - e) - (b + d - e) = a + c := by
        intro a b c d e
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
            neg_add_eqR, neg_negR, neg_add_eqR]
        calc (((a + b) + (c + d)) + -e) + ((-b + -d) + e)
            = (((a + b) + (c + d)) + (-b + -d)) + (-e + e) := by
                rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc (-e),
                    OrderedIntRing.add_comm (-e) (-b + -d), OrderedIntRing.add_assoc (-b + -d),
                    ← OrderedIntRing.add_assoc ((a + b) + (c + d))]
          _ = ((a + b) + (c + d)) + (-b + -d) := by
                rw [OrderedIntRing.add_comm (-e) e, OrderedIntRing.add_neg_cancel, add_zero]
          _ = (a + c) + ((b + -b) + (d + -d)) := by
                calc ((a + b) + (c + d)) + (-b + -d)
                    = ((a + b) + -b) + ((c + d) + -d) := by
                        rw [OrderedIntRing.add_assoc (a + b), ← OrderedIntRing.add_assoc (c + d),
                            OrderedIntRing.add_comm (c + d) (-b), OrderedIntRing.add_assoc (-b),
                            ← OrderedIntRing.add_assoc (a + b)]
                  _ = (a + (b + -b)) + (c + (d + -d)) := by
                        rw [OrderedIntRing.add_assoc a b (-b), OrderedIntRing.add_assoc c d (-d)]
                  _ = (a + c) + ((b + -b) + (d + -d)) := by
                        rw [OrderedIntRing.add_assoc a, ← OrderedIntRing.add_assoc (b + -b),
                            OrderedIntRing.add_comm (b + -b) c, OrderedIntRing.add_assoc c,
                            ← OrderedIntRing.add_assoc a]
          _ = a + c := by
                rw [OrderedIntRing.add_neg_cancel, OrderedIntRing.add_neg_cancel, add_zero, add_zero]
      exact halg _ _ _ _ _
    rw [hgap_eq]
    have hI1_lo : (0 : Real0) ≤ riemannInt 0 (epsQ m) einKernel 3 he0
        (isLipschitzOn_subinterval Rat.le_refl he1 einKernel_isLipschitzOn) := by
      have h0 : (0 : Real0) = riemannInt 0 (epsQ m) (fun _ => 0) 0 he0 (isLipschitzOn_const _ _ 0) := by
        rw [riemannInt_const, mul_zero]
      rw [h0]; apply riemannInt_mono he0 (isLipschitzOn_const _ _ 0) _
      intro t ht0 ht1; exact (einKernel_bounds_unit ht0 (Rat.le_trans ht1 he1)).1
    have hI1_hi : riemannInt 0 (epsQ m) einKernel 3 he0
        (isLipschitzOn_subinterval Rat.le_refl he1 einKernel_isLipschitzOn) ≤ ofRat0 (epsQ m) := by
      have hc : ofRat0 (epsQ m) = riemannInt 0 (epsQ m) (fun _ => (1 : Real0)) 0 he0 (isLipschitzOn_const _ _ 1) := by
        rw [riemannInt_const, mul_one, show epsQ m - 0 = epsQ m by grind]
      rw [hc]; apply riemannInt_mono he0 _ (isLipschitzOn_const _ _ 1)
      intro t ht0 ht1; exact (einKernel_bounds_unit ht0 (Rat.le_trans ht1 he1)).2
    have hI2_lo : (0 : Real0) ≤ riemannInt 0 (epsQ m) einNegKernel 3 he0
        (isLipschitzOn_subinterval Rat.le_refl he1 einNegKernel_isLipschitzOn) := by
      have h0 : (0 : Real0) = riemannInt 0 (epsQ m) (fun _ => 0) 0 he0 (isLipschitzOn_const _ _ 0) := by
        rw [riemannInt_const, mul_zero]
      rw [h0]; apply riemannInt_mono he0 (isLipschitzOn_const _ _ 0) _
      intro t ht0 ht1; exact (einNegKernel_bounds_unit ht0 (Rat.le_trans ht1 he1)).1
    have hI2_hi : riemannInt 0 (epsQ m) einNegKernel 3 he0
        (isLipschitzOn_subinterval Rat.le_refl he1 einNegKernel_isLipschitzOn) ≤ ofRat0 (2 * epsQ m) := by
      have hc : ofRat0 (2 * epsQ m) = riemannInt 0 (epsQ m) (fun _ => ofNat 2) 0 he0 (isLipschitzOn_const _ _ (ofNat 2)) := by
        rw [riemannInt_const, show epsQ m - 0 = epsQ m by grind]
        change _ = ofRat0 (epsQ m) * ofRat0 ((2 : Int) : Rat)
        rw [← ofRat0_mul]; congr 1; grind
      rw [hc]; apply riemannInt_mono he0 _ (isLipschitzOn_const _ _ (ofNat 2))
      intro t ht0 ht1; exact (einNegKernel_bounds_unit ht0 (Rat.le_trans ht1 he1)).2
    constructor
    · have h := add_le_addR hI2_lo hI1_lo; rwa [OrderedIntRing.zero_add] at h
    · have h := add_le_addR hI2_hi hI1_hi
      rw [← ofRat0_add] at h
      have h3 : 2 * epsQ m + epsQ m = 3 * epsQ m := by grind
      rw [h3] at h; exact h
  apply isLimitR_of_tail_bound; intro k; refine ⟨3 * (k + 1), fun m hm => ?_⟩
  have hd := hdiff m
  have hflip : ∀ A B : Real0, A - B = -(B - A) := fun A B => by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]
  rw [hflip (EiCut m) (einNeg1R + ein1R - E1_R)]
  have hinv_eq : (OrderedNatInvRing.invNat (k + 1) : Real0) = ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat)) := by
    rw [← ofRat_eq_ofRat0]; exact (ofRat_invNat (F := Real0) (k + 1) (by omega)).symm
  have hinv_nn : (0 : Real0) ≤ OrderedNatInvRing.invNat (k + 1) := by
    rw [hinv_eq]; change ofRat0 0 ≤ _; rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) (rat_natCast_pos (by omega))
  have hcap : ofRat0 (3 * epsQ m) ≤ OrderedNatInvRing.invNat (k + 1) := by
    rw [hinv_eq, ofRat0_le_iff]; unfold epsQ
    have hrew : (3 : Rat) * ((1 : Rat) / ((m + 2 : Nat) : Rat)) = (3 : Rat) / ((m + 2 : Nat) : Rat) := by grind
    rw [hrew]
    exact rat_div_le_div_cross (rat_natCast_pos (by omega : 0 < m + 2)) (rat_natCast_pos (by omega : 0 < k + 1))
      (by have hle := (rat_natCast_le (3 * (k + 1)) (m + 2)).mpr (by omega); rw [Rat.natCast_mul] at hle; grind)
  have hneg0 : -((einNeg1R + ein1R - E1_R) - EiCut m) ≤ 0 := by
    have h := neg_le_negR hd.1
    rw [show -(0 : Real0) = 0 from by
      have h0 := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h0; exact h0] at h
    exact h
  exact ⟨le_transR (neg_le_negR hcap) (neg_le_negR hd.2), le_transR hneg0 hinv_nn⟩

theorem EiCut_isCauchyR : IsCauchyR EiCut :=
  isCauchyR_of_isLimitR isLimitR_EiCut_target

/-- **Concrete Textbook Cauchy Principal Value `Ei(1) := p.v. ∫_{-∞}^1 (e^u / u) du ∈ Real0`**. -/
noncomputable def Ei1_R : Real0 := limR EiCut EiCut_isCauchyR

theorem isLimitR_Ei1_R : IsLimitR EiCut Ei1_R := isLimitR_limR EiCut EiCut_isCauchyR

/-- **Concrete Textbook Dual Gompertz Constant `δ⁻ := e^{-1} Ei(1) = p.v. ∫_0^∞ (e^{-t} / (1 - t)) dt ∈ Real0`**. -/
noncomputable def deltaNegR : Real0 := eInvR * Ei1_R

/-- **Gompertz-Dual Principal-Value Integral Equivalence**:
    For every cutoff `m` and upper truncation `n`,
      `e^{-1} * (∫_{-(n+1)}^{-ε_m} (e^u/u) du + ∫_{ε_m}^1 (e^u/u) du)`
      `= ∫_0^{1 - ε_m} (e^{-t}/(1 - t)) dt + ∫_{1 + ε_m}^{n + 2} (e^{-t}/(1 - t)) dt`! -/
theorem deltaNegR_eq_pv_integral (m n : Nat) :
    have he1 : epsQ m ≤ 1 := Rat.le_trans (epsQ_le_half m) (by grind)
    have h0_le : (0 : Rat) ≤ 1 - epsQ m := by grind
    have h1_le : 1 + epsQ m ≤ ((n + 2 : Nat) : Rat) := by
      have h2n : (2 : Rat) ≤ ((n + 2 : Nat) : Rat) := (rat_natCast_le 2 (n + 2)).mpr (by omega)
      grind
    ∃ (L_a L_b : Nat)
      (hLa : IsLipschitzOn 0 (1 - epsQ m) L_a (fun t => expR (-t) * ofRat0 ((1 : Rat) / (1 - t))))
      (hLb : IsLipschitzOn (1 + epsQ m) ((n + 2 : Nat) : Rat) L_b (fun t => expR (-t) * ofRat0 ((1 : Rat) / (1 - t)))),
      eInvR * EiTrunc m n =
        riemannInt 0 (1 - epsQ m) (fun t => expR (-t) * ofRat0 ((1 : Rat) / (1 - t))) L_a h0_le hLa +
        riemannInt (1 + epsQ m) ((n + 2 : Nat) : Rat) (fun t => expR (-t) * ofRat0 ((1 : Rat) / (1 - t))) L_b h1_le hLb := by
  intro he1 h0_le h1_le
  have hneg_le : -((n + 1 : Nat) : Rat) ≤ -(epsQ m) := by
    have _h1n : (1 : Rat) ≤ ((n + 1 : Nat) : Rat) := (rat_natCast_le 1 (n + 1)).mpr (by omega)
    grind
  let hL1 := exp_div_isLipschitzOn_neg (a := -((n + 1 : Nat) : Rat)) (b := -(epsQ m)) (by have := epsQ_pos m; grind) hneg_le
  let hL2 := exp_div_isLipschitzOn_pos (a := epsQ m) (b := 1) (epsQ_pos m) he1
  have heinv_bd : -(ofNat 1 : Real0) ≤ eInvR ∧ eInvR ≤ ofNat 1 := by
    have hpos := le_of_ltR (expR_pos (-1))
    have hle1 : eInvR ≤ 1 := by unfold eInvR; rw [← expR_zero]; exact expR_mono (by grind)
    have hneg : -(ofNat 1 : Real0) ≤ 0 := by
      change ofRat0 (-((1 : Int) : Rat)) ≤ ofRat0 0; rw [ofRat0_le_iff]; grind
    exact ⟨le_transR hneg hpos, hle1⟩
  -- Part 1: reflect `u = 1 - t` on `t ∈ [0, 1 - ε_m]` (`u ∈ [ε_m, 1]`)
  have hlip_ref2_out : IsLipschitzOn (1 - (1 - epsQ m)) (1 - 0) (Classical.choose hL2)
      (fun u => expR u * ofRat0 ((1 : Rat) / u)) := by
    rw [show (1 : Rat) - (1 - epsQ m) = epsQ m by grind, show (1 : Rat) - 0 = 1 by grind]
    exact Classical.choose_spec hL2
  have hlip_ref2_in : IsLipschitzOn 0 (1 - epsQ m) (Classical.choose hL2)
      (fun t => expR (1 - t) * ofRat0 ((1 : Rat) / (1 - t))) := by
    intro x y hx1 hx2 hy1 hy2
    have h := Classical.choose_spec hL2 (1 - x) (1 - y) (by grind) (by grind) (by grind) (by grind)
    have habs : ratAbs ((1 - x) - (1 - y)) = ratAbs (x - y) := by
      rw [show (1 - x) - (1 - y) = -(x - y) by grind, ratAbs_neg]
    rw [habs] at h; exact h
  have href2 := riemannInt_reflect (u0 := 0) (u1 := 1 - epsQ m) (β := 1)
    (f := fun u => expR u * ofRat0 ((1 : Rat) / u))
    (Lf := Classical.choose hL2) (Lg := Classical.choose hL2) h0_le hlip_ref2_out hlip_ref2_in
  -- Part 2: reflect `u = 1 - t` on `t ∈ [1 + ε_m, n + 2]` (`u ∈ [-(n + 1), -ε_m]`)
  have hlip_ref1_out : IsLipschitzOn (1 - ((n + 2 : Nat) : Rat)) (1 - (1 + epsQ m)) (Classical.choose hL1)
      (fun u => expR u * ofRat0 ((1 : Rat) / u)) := by
    have h0 : (1 : Rat) - ((n + 2 : Nat) : Rat) = -((n + 1 : Nat) : Rat) := by rw [Rat.natCast_add, Rat.natCast_add]; grind
    have h1 : (1 : Rat) - (1 + epsQ m) = -(epsQ m) := by grind
    rw [h0, h1]; exact Classical.choose_spec hL1
  have hlip_ref1_in : IsLipschitzOn (1 + epsQ m) ((n + 2 : Nat) : Rat) (Classical.choose hL1)
      (fun t => expR (1 - t) * ofRat0 ((1 : Rat) / (1 - t))) := by
    intro x y hx1 hx2 hy1 hy2
    have h := Classical.choose_spec hL1 (1 - x) (1 - y)
      (by rw [Rat.natCast_add] at hx2; rw [Rat.natCast_add]; grind) (by grind)
      (by rw [Rat.natCast_add] at hy2; rw [Rat.natCast_add]; grind) (by grind)
    have habs : ratAbs ((1 - x) - (1 - y)) = ratAbs (x - y) := by
      rw [show (1 - x) - (1 - y) = -(x - y) by grind, ratAbs_neg]
    rw [habs] at h; exact h
  have href1 := riemannInt_reflect (u0 := 1 + epsQ m) (u1 := ((n + 2 : Nat) : Rat)) (β := 1)
    (f := fun u => expR u * ofRat0 ((1 : Rat) / u))
    (Lf := Classical.choose hL1) (Lg := Classical.choose hL1) h1_le hlip_ref1_out hlip_ref1_in
  have hmul_id : ∀ t : Rat, eInvR * (expR (1 - t) * ofRat0 ((1 : Rat) / (1 - t))) =
      expR (-t) * ofRat0 ((1 : Rat) / (1 - t)) := fun t => by
    rw [← OrderedIntRing.mul_assoc, show eInvR = expR (-1) from rfl, ← expR_add,
        show (-1 : Rat) + (1 - t) = -t by grind]
  have hLa : IsLipschitzOn 0 (1 - epsQ m) (1 * Classical.choose hL2)
      (fun t => expR (-t) * ofRat0 ((1 : Rat) / (1 - t))) := by
    have hm := isLipschitzOn_mul_left heinv_bd hlip_ref2_in
    intro x y hx1 hx2 hy1 hy2
    have h := hm x y hx1 hx2 hy1 hy2
    dsimp only at h ⊢; rw [hmul_id x, hmul_id y] at h; exact h
  have hLb : IsLipschitzOn (1 + epsQ m) ((n + 2 : Nat) : Rat) (1 * Classical.choose hL1)
      (fun t => expR (-t) * ofRat0 ((1 : Rat) / (1 - t))) := by
    have hm := isLipschitzOn_mul_left heinv_bd hlip_ref1_in
    intro x y hx1 hx2 hy1 hy2
    have h := hm x y hx1 hx2 hy1 hy2
    dsimp only at h ⊢; rw [hmul_id x, hmul_id y] at h; exact h
  refine ⟨1 * Classical.choose hL2, 1 * Classical.choose hL1, hLa, hLb, ?_⟩
  unfold EiTrunc; dsimp only
  rw [OrderedIntRing.left_distrib, OrderedIntRing.add_comm]
  have hI2_eq : riemannInt (epsQ m) 1 (fun u => expR u * ofRat0 ((1 : Rat) / u)) (Classical.choose hL2) he1 (Classical.choose_spec hL2) =
      riemannInt (1 - (1 - epsQ m)) (1 - 0) (fun u => expR u * ofRat0 ((1 : Rat) / u)) (Classical.choose hL2) (by grind) hlip_ref2_out := by
    apply riemannInt_eq_of_isLimitR
    apply isLimitR_congr (s := riemannSum (1 - (1 - epsQ m)) (1 - 0) (fun u => expR u * ofRat0 ((1 : Rat) / u)))
    · intro M
      rw [show (1 : Rat) - (1 - epsQ m) = epsQ m by grind, show (1 : Rat) - 0 = 1 by grind]
    · exact isLimitR_riemannInt _ _ _ _ _ _
  have hI1_eq : riemannInt (-((n + 1 : Nat) : Rat)) (-(epsQ m)) (fun u => expR u * ofRat0 ((1 : Rat) / u)) (Classical.choose hL1) hneg_le (Classical.choose_spec hL1) =
      riemannInt (1 - ((n + 2 : Nat) : Rat)) (1 - (1 + epsQ m)) (fun u => expR u * ofRat0 ((1 : Rat) / u)) (Classical.choose hL1) (by grind) hlip_ref1_out := by
    apply riemannInt_eq_of_isLimitR
    apply isLimitR_congr (s := riemannSum (1 - ((n + 2 : Nat) : Rat)) (1 - (1 + epsQ m)) (fun u => expR u * ofRat0 ((1 : Rat) / u)))
    · intro M
      have h0 : (1 : Rat) - ((n + 2 : Nat) : Rat) = -((n + 1 : Nat) : Rat) := by rw [Rat.natCast_add, Rat.natCast_add]; grind
      have h1 : (1 : Rat) - (1 + epsQ m) = -(epsQ m) := by grind
      rw [h0, h1]
    · exact isLimitR_riemannInt _ _ _ _ _ _
  rw [hI2_eq, ← href2, hI1_eq, ← href1,
      ← riemannInt_mul_left h0_le heinv_bd hlip_ref2_in,
      ← riemannInt_mul_left h1_le heinv_bd hlip_ref1_in]
  congr 1
  · exact riemannInt_congr _ hLa (fun t _ _ => hmul_id t)
  · exact riemannInt_congr _ hLb (fun t _ _ => hmul_id t)

/-- **THEOREM 28.4 (ANALYTIC BRIDGE 2 — ZERO EXTERNAL TCB)**:
    Inside concrete Cauchy reals `Real0`, from textbook `gammaR := lim (H_N - ln N)`,
    `deltaNegR := e^{-1} p.v. ∫_{-∞}^1 (e^u/u) du = p.v. ∫_0^∞ (e^{-t}/(1-t)) dt`,
    `eValR := exp(1)`, and `einNeg1R := ∑ 1 / ((m+1)(m+1)!)`:
      **`eValR * deltaNegR - gammaR = einNeg1R`**! -/
theorem bridge_gamma_deltaNeg_einNeg1 : eValR * deltaNegR - gammaR = einNeg1R := by
  have hEi : Ei1_R = einNeg1R + ein1R - E1_R := isLimitR_unique isLimitR_Ei1_R isLimitR_EiCut_target
  have hge : gammaR + E1_R = ein1R := by
    have h1 := bridge_gamma_delta_ein1
    have hed : eInvR * deltaR = E1_R := by
      unfold deltaR
      rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm eInvR eValR, eValR_mul_eInvR, OrderedIntRing.one_mul]
    rw [hed] at h1; exact h1
  have hEi2 : Ei1_R = einNeg1R + gammaR := by
    rw [hEi, ← hge, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_assoc,
        OrderedIntRing.add_assoc gammaR E1_R (-E1_R), OrderedIntRing.add_neg_cancel, add_zero]
  have hev : eValR * deltaNegR = Ei1_R := by
    unfold deltaNegR
    rw [← OrderedIntRing.mul_assoc, eValR_mul_eInvR, OrderedIntRing.one_mul]
  rw [hev, hEi2, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_assoc,
      OrderedIntRing.add_neg_cancel, add_zero]

/-! ====================================================================================
    SECTION 5: ZERO-HYPOTHESIS MASTER THEOREMS ON CONCRETE `Real0`
    ==================================================================================== -/

/-- Concrete `cosh(1) := (e + e^{-1}) / 2 ∈ Real0`. -/
def cosh1R : Real0 := OrderedNatInvRing.invNat 2 * (eValR + eInvR)

/-- Concrete `sinh(1) := (e - e^{-1}) / 2 ∈ Real0`. -/
def sinh1R : Real0 := OrderedNatInvRing.invNat 2 * (eValR - eInvR)

/-- Concrete `Shi(1) := (Ein(1) - Ein(-1)) / 2 ∈ Real0`. -/
def shi1R : Real0 := OrderedNatInvRing.invNat 2 * (ein1R + einNeg1R)

/-- **Zero-Hypothesis Hyperbolic Limits & Coupling on `Real0`**. -/
theorem real0_hyperbolic_limits_and_coupling :
    IsLimitF coshPartial cosh1R ∧
    IsLimitF sinhPartial sinh1R ∧
    IsLimitF shiPartial shi1R ∧
    ofNat 2 * shi1R = (deltaR + deltaNegR) * cosh1R + (deltaNegR - deltaR) * sinh1R :=
  hyperbolic_limits_from_exp_ein isLimitF_eInvR isLimitF_eValR isLimitF_ein1R isLimitF_einNeg1R
    bridge_gamma_delta_ein1 bridge_gamma_deltaNeg_einNeg1

/-- **Zero-Hypothesis Dirichlet-Optimal Linear Independence Measure (`μ_lin = 2`) for `{1, e⁻¹, Ein(1)}` on `Real0`**. -/
theorem real0_dirichlet_optimal_linear_independence_one_eInv_ein1
    (u0 u1 u2 : Int) (hne : u1 ≠ 0 ∨ u2 ≠ 0) (n : Nat)
    (hwin : 133200 * 120 ^ (n + 2) * max u1.natAbs u2.natAbs < fact n) :
    let D := DirichletOptimal.dirichletLinDenom n
    ¬ (-(OrderedNatInvRing.invNat D) < OrderedIntRing.ofInt u0 + OrderedIntRing.ofInt u1 * eInvR + OrderedIntRing.ofInt u2 * ein1R ∧
       OrderedIntRing.ofInt u0 + OrderedIntRing.ofInt u1 * eInvR + OrderedIntRing.ofInt u2 * ein1R < OrderedNatInvRing.invNat D) :=
  DirichletOptimal.dirichlet_optimal_linear_independence_measure_one_eInv_ein1
    isLimitF_eInvR isLimitF_ein1R u0 u1 u2 hne n hwin

/-- **Zero-Hypothesis Dirichlet-Optimal Linear Independence Measure (`μ_lin = 2`) for `{1, e, -Ein(-1)}` on `Real0`**. -/
theorem real0_dirichlet_optimal_linear_independence_one_e_einNeg
    (u0 u1 u2 : Int) (hne : u1 ≠ 0 ∨ u2 ≠ 0) (n : Nat)
    (hwin : 133200 * 120 ^ (n + 2) * max u1.natAbs u2.natAbs < fact n) :
    let D := DirichletOptimal.dirichletLinDenom n
    ¬ (-(OrderedNatInvRing.invNat D) < OrderedIntRing.ofInt u0 + OrderedIntRing.ofInt u1 * eValR + OrderedIntRing.ofInt u2 * einNeg1R ∧
       OrderedIntRing.ofInt u0 + OrderedIntRing.ofInt u1 * eValR + OrderedIntRing.ofInt u2 * einNeg1R < OrderedNatInvRing.invNat D) :=
  DualEinMeasures.dirichlet_optimal_linear_independence_measure_one_e_einNeg
    isLimitF_eValR isLimitF_einNeg1R u0 u1 u2 hne n hwin

/-- **Zero-Hypothesis Dirichlet-Optimal Linear Independence Measure (`μ_lin = 2`) for `{cosh 1, sinh 1, Shi 1}` on `Real0`**. -/
theorem real0_dirichlet_optimal_linear_independence_cosh_sinh_shi
    (u0 u1 u2 : Int) (hu : u0 ≠ 0 ∨ u1 ≠ 0 ∨ u2 ≠ 0)
    (n : Nat) (hwin : 2 ^ (58 * n + 148) * max u1.natAbs u2.natAbs < fact (2 * n)) :
    let Λ := OrderedIntRing.ofInt u0 * cosh1R +
             OrderedIntRing.ofInt u1 * sinh1R +
             OrderedIntRing.ofInt u2 * shi1R
    ¬ (-(OrderedNatInvRing.invNat (shiLinDenom n)) < Λ ∧
       Λ < OrderedNatInvRing.invNat (shiLinDenom n)) :=
  dirichlet_optimal_linear_independence_measure_cosh_sinh_shi
    real0_hyperbolic_limits_and_coupling.1
    real0_hyperbolic_limits_and_coupling.2.1
    real0_hyperbolic_limits_and_coupling.2.2.1
    u0 u1 u2 hu n hwin

/-- **Zero-Hypothesis Dirichlet-Optimal Simultaneous Measure (`μ_sim = 3/2`) for `(e⁻¹, Ein(1))` on `Real0`**. -/
theorem real0_dirichlet_optimal_simultaneous_eInv_ein1
    (p r : Int) (q n : Nat) (hq : 0 < q)
    (hwin : 133200 * 120 ^ (n + 2) * (Nat.sqrt (9 * q) + 1) < fact n) :
    let M := Nat.sqrt (9 * q) + 1
    let D_sim := 2 * M * DirichletOptimal.dirichletLinDenom n
    ¬ (-(OrderedNatInvRing.invNat D_sim) < eInvR - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
       eInvR - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_sim ∧
       -(OrderedNatInvRing.invNat D_sim) < ein1R - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q ∧
       ein1R - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_sim) :=
  DirichletOptimal.dirichlet_optimal_simultaneous_measure_eInv_ein1
    isLimitF_eInvR isLimitF_ein1R p r q n hq hwin

/-- **Zero-Hypothesis Dirichlet-Optimal Simultaneous Measure (`μ_sim = 3/2`) for `(e, -Ein(-1))` on `Real0`**. -/
theorem real0_dirichlet_optimal_simultaneous_e_einNeg
    (p r : Int) (q n : Nat) (hq : 0 < q)
    (hwin : 133200 * 120 ^ (n + 2) * (Nat.sqrt (9 * q) + 1) < fact n) :
    let M := Nat.sqrt (9 * q) + 1
    let D_sim := 2 * M * DirichletOptimal.dirichletLinDenom n
    ¬ (-(OrderedNatInvRing.invNat D_sim) < eValR - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
       eValR - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_sim ∧
       -(OrderedNatInvRing.invNat D_sim) < einNeg1R - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q ∧
       einNeg1R - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_sim) :=
  DualEinMeasures.dirichlet_optimal_simultaneous_measure_e_einNeg
    isLimitF_eValR isLimitF_einNeg1R p r q n hq hwin

/-- **Zero-Hypothesis Irrationality Measure `μ(Ein(1)) ≤ 3` on `Real0`**. -/
theorem real0_irrationality_measure_ein1_le_3
    (p : Int) (q n : Nat) (hq : 0 < q)
    (hwin : 133200 * 120 ^ (n + 2) * q < fact n) :
    let D_ein := q * DirichletOptimal.dirichletLinDenom n
    ¬ (-(OrderedNatInvRing.invNat D_ein) < ein1R - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
       ein1R - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_ein) :=
  DirichletOptimal.unconditional_irrationality_measure_ein1_le_3
    isLimitF_eInvR isLimitF_ein1R p q n hq hwin

/-- **Zero-Hypothesis Irrationality Measure `μ(-Ein(-1)) ≤ 3` on `Real0`**. -/
theorem real0_irrationality_measure_einNeg_le_3
    (p : Int) (q n : Nat) (hq : 0 < q)
    (hwin : 133200 * 120 ^ (n + 2) * q < fact n) :
    let D_ein := q * DirichletOptimal.dirichletLinDenom n
    ¬ (-(OrderedNatInvRing.invNat D_ein) < einNeg1R - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
       einNeg1R - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_ein) :=
  DualEinMeasures.unconditional_irrationality_measure_einNeg_le_3
    isLimitF_eValR isLimitF_einNeg1R p q n hq hwin

/-- **Zero-Hypothesis Irrationality Measure `μ(Shi(1) / cosh(1)) ≤ 3` on `Real0`**. -/
theorem real0_irrationality_measure_shi_over_cosh_le_3
    (p : Int) (q n : Nat) (hq : 0 < q)
    (hwin : 2 ^ (58 * n + 148) * q < fact (2 * n)) :
    ¬ (-(OrderedNatInvRing.invNat (shiLinDenom n)) <
         OrderedIntRing.ofInt (q : Int) * shi1R - OrderedIntRing.ofInt p * cosh1R ∧
       OrderedIntRing.ofInt (q : Int) * shi1R - OrderedIntRing.ofInt p * cosh1R <
         OrderedNatInvRing.invNat (shiLinDenom n)) :=
  unconditional_irrationality_measure_shi_over_cosh_le_3
    real0_hyperbolic_limits_and_coupling.1
    real0_hyperbolic_limits_and_coupling.2.1
    real0_hyperbolic_limits_and_coupling.2.2.1
    p q n hq hwin

/-- **THEOREM 28.5 (ZERO-HYPOTHESIS GRAND UNIFIED TRIPLE THEOREM ON CONCRETE `Real0`)**:
    With **ZERO hypotheses, ZERO external analytic TCB, ZERO Mathlib, ZERO `sorry`, ZERO custom axioms**,
    for the concrete textbook Cauchy reals:
      - `gammaR    := lim_{N→∞} (H_N - ∫_1^N dt/t)`
      - `deltaR    := exp(1) · lim_{N→∞} ∫_1^N (e^{-t}/t) dt = lim_{N→∞} ∫_0^N (e^{-u}/(1+u)) du`
      - `deltaNegR := exp(-1) · p.v. ∫_{-∞}^1 (e^u/u) du = p.v. ∫_0^∞ (e^{-t}/(1-t)) dt`
    ALL SEVEN conclusions hold unconditionally:
    1. `¬ (IsRational gammaR ∧ IsRational deltaR)`
    2. `¬ (IsRational gammaR ∧ IsRational deltaNegR)`
    3. `¬ (IsRational deltaR ∧ IsRational deltaNegR)`
    4. At least TWO of `{gammaR, deltaR, deltaNegR}` are irrational
    5. Effective sharp `μ_sim(gammaR, deltaR) ≤ 3`
    6. Effective sharp `μ_sim(gammaR, deltaNegR) ≤ 3`
    7. Effective sharp `μ_sim(deltaR, deltaNegR) ≤ 3`! -/
theorem real0_grand_triple_theorem_unconditional :
    ¬ (IsRational gammaR ∧ IsRational deltaR) ∧
    ¬ (IsRational gammaR ∧ IsRational deltaNegR) ∧
    ¬ (IsRational deltaR ∧ IsRational deltaNegR) ∧
    ((¬ IsRational gammaR ∧ ¬ IsRational deltaR) ∨
     (¬ IsRational gammaR ∧ ¬ IsRational deltaNegR) ∨
     (¬ IsRational deltaR ∧ ¬ IsRational deltaNegR)) ∧
    (∀ (p r : Int) (q n : Nat), 0 < q →
      133200 * 120 ^ (n + 2) * max r.natAbs q < fact n →
      let D_gd := 2 * q * DirichletOptimal.dirichletLinDenom n
      ¬ (-(OrderedNatInvRing.invNat D_gd) < gammaR - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
         gammaR - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_gd ∧
         -(OrderedNatInvRing.invNat D_gd) < deltaR - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q ∧
         deltaR - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_gd)) ∧
    (∀ (p r : Int) (q n : Nat), 0 < q →
      133200 * 120 ^ (n + 2) * max r.natAbs q < fact n →
      let D_gd := 4 * q * DirichletOptimal.dirichletLinDenom n
      ¬ (-(OrderedNatInvRing.invNat D_gd) < gammaR - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
         gammaR - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_gd ∧
         -(OrderedNatInvRing.invNat D_gd) < deltaNegR - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q ∧
         deltaNegR - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_gd)) ∧
    (∀ (p r : Int) (q n : Nat), 0 < q →
      2 ^ (58 * n + 148) * max (r - p).natAbs (2 * q) < fact (2 * n) →
      let D_dd := 8 * q * shiLinDenom n
      ¬ (-(OrderedNatInvRing.invNat D_dd) < deltaR - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
         deltaR - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_dd ∧
         -(OrderedNatInvRing.invNat D_dd) < deltaNegR - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q ∧
         deltaNegR - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_dd)) :=
  unconditional_grand_triple_theorem_gamma_delta_deltaNeg
    isLimitF_eInvR isLimitF_eValR isLimitF_ein1R isLimitF_einNeg1R
    bridge_gamma_delta_ein1 bridge_gamma_deltaNeg_einNeg1

end ZeroTCB

end EulerGamma
