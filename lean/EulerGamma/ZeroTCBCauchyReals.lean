import EulerGamma.AptekarevTheorem

/-!
# EulerGamma.ZeroTCBCauchyReals

Stage 22a — Complete, Self-Contained Zero-Mathlib Construction of the Real Numbers (`Real0`)
and Lipschitz Riemann Integration (`riemannInt`) Inside Lean 4.36.0 (`Init` + `Std` only).

Zero `sorry`, zero custom axioms, zero `native_decide`, zero Mathlib dependencies!

This module provides:
1. **Concrete Complete Ordered Field `Real0`** (quotient of Cauchy sequences of `Rat`):
   - `instance : OrderedIntRing Real0` and `instance : OrderedNatInvRing Real0`
   - `Real0.exists_inv`: multiplicative inverse for every `x ≠ 0`
   - `Real0.archimedean`, `Real0.invNat_lt_of_pos`, `Real0.cauchy_complete`
   - `monotone_inc_isCauchyR` and `monotone_dec_isCauchyR` (Monotone Bounded Convergence)
2. **Textbook Lipschitz Riemann Integral `riemannInt`** on rational intervals `[a, b]`:
   - Convergence of uniform Riemann sums via exact common-refinement bound
   - Linearity (`add`, `sub`, `mul_left`), monotonicity, constant & absolute bounds
   - Interval additivity (`riemannInt_split` for `a ≤ c ≤ b`)
   - Exact affine substitution (`α > 0`) and reflection (`β - u`)
   - Exact polynomial integral `k * ∫_a^b t^{k-1} dt = b^k - a^k` (`k ≥ 1`)
   - Exact reciprocal-square integral `∫_a^b (1 / t^2) dt = 1 / a - 1 / b` (`0 < a ≤ b`)
-/

namespace EulerGamma

namespace ZeroTCB

/-! ====================================================================================
    SECTION 1: RATIONAL HELPERS & CAUCHY SEQUENCES OF RATIONALS
    ==================================================================================== -/

/-- Exact rational power `x^n` (recursive, avoids Mathlib `HPow`). -/
def qPow (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => qPow x n * x

theorem qPow_add (x : Rat) (m n : Nat) : qPow x (m + n) = qPow x m * qPow x n := by
  induction n with
  | zero => simp [qPow]
  | succ k ih => rw [Nat.add_succ, qPow, qPow, ih]; grind

theorem qPow_mul (x y : Rat) (n : Nat) : qPow (x * y) n = qPow x n * qPow y n := by
  induction n with
  | zero => simp [qPow]
  | succ k ih => simp only [qPow, ih]; grind

theorem qPow_nonneg {x : Rat} (hx : 0 ≤ x) (n : Nat) : 0 ≤ qPow x n := by
  induction n with
  | zero => simp [qPow]; grind
  | succ k ih => exact Rat.mul_nonneg ih hx

theorem qPow_pos {x : Rat} (hx : 0 < x) (n : Nat) : 0 < qPow x n := by
  induction n with
  | zero => simp [qPow]; grind
  | succ k ih => exact Rat.mul_pos ih hx

theorem qPow_mono {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    qPow x n ≤ qPow y n := by
  induction n with
  | zero => simp [qPow]
  | succ k ih =>
    simp only [qPow]
    have hy : 0 ≤ y := by grind
    have h1 : qPow x k * x ≤ qPow y k * x := Rat.mul_le_mul_of_nonneg_right ih hx
    have h2 : qPow y k * x ≤ qPow y k * y := Rat.mul_le_mul_of_nonneg_left hxy (qPow_nonneg hy k)
    grind

theorem rat_natCast_pos' {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) :=
  rat_natCast_pos hn

theorem rat_natCast_nonneg' (n : Nat) : (0 : Rat) ≤ (n : Rat) :=
  rat_natCast_nonneg n

theorem ratDivPos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have h := rat_div_lt_div_of_pos_right ha hb
  have h0 : (0 : Rat) / b = 0 := by grind
  rw [h0] at h; exact h

theorem ratDivNonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have h := rat_div_le_div_of_pos_right ha hb
  have h0 : (0 : Rat) / b = 0 := by grind
  rw [h0] at h; exact h

theorem rat_inv_pos_nat (k : Nat) : (0 : Rat) < (1 : Rat) / ((k + 1 : Nat) : Rat) :=
  ratDivPos (by grind) (rat_natCast_pos' (by omega))

theorem rat_div_le_div_nat {a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    (1 : Rat) / (b : Rat) ≤ (1 : Rat) / (a : Rat) :=
  rat_div_le_div_of_nonneg_left (by grind) (rat_natCast_pos ha) ((rat_natCast_le a b).mpr hab)

theorem rat_div_le_inv_of_mul_le {A B C : Rat} (hB : 0 < B) (hC : 0 < C)
    (h : A * C ≤ B) : A / B ≤ (1 : Rat) / C := by
  have hneB : B ≠ 0 := by grind
  have hneC : C ≠ 0 := by grind
  have h1 := rat_div_le_div_of_pos_right h (Rat.mul_pos hB hC)
  have hL : A * C / (B * C) = A / B := by grind
  have hR : B / (B * C) = (1 : Rat) / C := by grind
  rw [hL, hR] at h1; exact h1

theorem rat_sub_inv_eq {u v h : Rat} (hu : u ≠ 0) (hv : v ≠ 0) (huv : v - u = h) :
    (1 : Rat) / u - (1 : Rat) / v = h / (u * v) := by grind

theorem rat_sub_inv_sq_eq {u v h : Rat} (hu : u ≠ 0) (hv : v ≠ 0) (huv : v - u = h) :
    (1 : Rat) / u - (1 : Rat) / v - h / (v * v) = (h * h) / (u * v * v) := by grind

theorem rat_exists_nat_gt (q : Rat) : ∃ N : Nat, q < (N : Rat) := by
  refine ⟨q.num.natAbs + 1, ?_⟩
  have hden_pos : (0 : Rat) < (q.den : Rat) := rat_natCast_pos q.den_pos
  have hden_ge1 : (1 : Rat) ≤ (q.den : Rat) := (rat_natCast_le 1 q.den).mpr q.den_pos
  have hnum_lt : (q.num : Rat) < ((q.num.natAbs + 1 : Nat) : Rat) := by
    have h1 : q.num < ((q.num.natAbs + 1 : Nat) : Int) := by omega
    have h2 := (rat_intCast_lt q.num ((q.num.natAbs + 1 : Nat) : Int)).mpr h1
    have hcast : (((q.num.natAbs + 1 : Nat) : Int) : Rat) = ((q.num.natAbs + 1 : Nat) : Rat) := rfl
    rw [hcast] at h2; exact h2
  have hq : q = (q.num : Rat) / (q.den : Rat) := (rat_eq_num_div_den q).symm
  rw [hq]
  have h1 := rat_div_lt_div_of_pos_right hnum_lt hden_pos
  have h2 := rat_div_le_div_of_nonneg_left (rat_natCast_nonneg (q.num.natAbs + 1)) (by grind : (0 : Rat) < 1) hden_ge1
  grind

theorem rat_exists_inv_lt {ε : Rat} (hε : 0 < ε) :
    ∃ k : Nat, (1 : Rat) / ((k + 1 : Nat) : Rat) < ε := by
  obtain ⟨N, hN⟩ := rat_exists_nat_gt ((1 : Rat) / ε)
  refine ⟨N, ?_⟩
  have hN1 : (0 : Rat) < ((N + 1 : Nat) : Rat) := rat_natCast_pos' (by omega)
  have hgt : (1 : Rat) / ε < ((N + 1 : Nat) : Rat) := by
    have : (N : Rat) < ((N + 1 : Nat) : Rat) := (rat_natCast_lt N (N + 1)).mpr (by omega)
    grind
  have hmul : (1 : Rat) < ε * ((N + 1 : Nat) : Rat) := by
    have h1 := Rat.mul_lt_mul_of_pos_left hgt hε
    have hne : ε ≠ 0 := by grind
    have hl : ε * ((1 : Rat) / ε) = 1 := by grind
    rw [hl] at h1
    exact h1
  have hneN : ((N + 1 : Nat) : Rat) ≠ 0 := by grind
  have h2 := rat_div_lt_div_of_pos_right hmul hN1
  have hr : ε * ((N + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat) = ε := by grind
  rw [hr] at h2
  exact h2

/-- Standard Cauchy condition for a rational sequence `a : ℕ → ℚ`. -/
def IsCauchyRat (a : Nat → Rat) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
    ratAbs (a m - a n) < (1 : Rat) / ((k + 1 : Nat) : Rat)

structure CauchySeq where
  seq : Nat → Rat
  isCauchy : IsCauchyRat seq

/-- Equivalence of Cauchy sequences: `|a n - b n| → 0`. -/
def CauchyEquiv (a b : CauchySeq) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
    ratAbs (a.seq n - b.seq n) < (1 : Rat) / ((k + 1 : Nat) : Rat)

theorem cauchyEquiv_refl (a : CauchySeq) : CauchyEquiv a a := by
  intro k; refine ⟨0, fun n _ => ?_⟩
  have h0 : ratAbs (a.seq n - a.seq n) = 0 := by
    have : a.seq n - a.seq n = 0 := by grind
    rw [this, ratAbs_of_nonneg (by grind : (0 : Rat) ≤ 0)]
  rw [h0]; exact rat_inv_pos_nat k

theorem cauchyEquiv_symm {a b : CauchySeq} (h : CauchyEquiv a b) : CauchyEquiv b a := by
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have h1 : b.seq n - a.seq n = -(a.seq n - b.seq n) := by grind
  rw [h1, ratAbs_neg]; exact hN n hn

theorem cauchyEquiv_trans {a b c : CauchySeq} (h1 : CauchyEquiv a b) (h2 : CauchyEquiv b c) :
    CauchyEquiv a c := by
  intro k
  obtain ⟨N1, hN1⟩ := h1 (2 * k + 1)
  obtain ⟨N2, hN2⟩ := h2 (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have ha := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have htri : ratAbs (a.seq n - c.seq n) ≤ ratAbs (a.seq n - b.seq n) + ratAbs (b.seq n - c.seq n) := by
    have heq : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by grind
    rw [heq]; exact ratAbs_add_le _ _
  have hhalf : (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) + (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) =
      (1 : Rat) / ((k + 1 : Nat) : Rat) := by
    have hne1 : ((k + 1 : Nat) : Rat) ≠ 0 := by
      have := rat_natCast_pos' (n := k + 1) (by omega); grind
    have h2eq : (((2 * k + 1) + 1 : Nat) : Rat) = 2 * ((k + 1 : Nat) : Rat) := by
      rw [show (2 * k + 1) + 1 = 2 * (k + 1) by omega, Rat.natCast_mul]; simp
    rw [h2eq]; grind
  grind

instance realSetoid : Setoid CauchySeq where
  r := CauchyEquiv
  iseqv := ⟨cauchyEquiv_refl, cauchyEquiv_symm, cauchyEquiv_trans⟩

/-- Every Cauchy sequence of rationals is bounded by a positive natural number `B`. -/
theorem cauchy_bounded (a : CauchySeq) : ∃ B : Nat, 0 < B ∧ ∀ n : Nat, ratAbs (a.seq n) ≤ (B : Rat) := by
  obtain ⟨N, hN⟩ := a.isCauchy 0
  have hfin : ∀ M : Nat, ∃ B : Nat, ∀ n, n ≤ M → ratAbs (a.seq n) ≤ (B : Rat) := by
    intro M
    induction M with
    | zero =>
      obtain ⟨B0, hB0⟩ := rat_exists_nat_gt (ratAbs (a.seq 0))
      refine ⟨B0, fun n hn => ?_⟩
      have : n = 0 := by omega
      subst this; exact Rat.le_of_lt hB0
    | succ M ih =>
      obtain ⟨B1, hB1⟩ := ih
      obtain ⟨B2, hB2⟩ := rat_exists_nat_gt (ratAbs (a.seq (M + 1)))
      refine ⟨max B1 B2, fun n hn => ?_⟩
      by_cases hle : n ≤ M
      · have h1 := hB1 n hle
        have hm : (B1 : Rat) ≤ ((max B1 B2 : Nat) : Rat) := (rat_natCast_le _ _).mpr (Nat.le_max_left _ _)
        grind
      · have heq : n = M + 1 := by omega
        subst heq
        have hm : (B2 : Rat) ≤ ((max B1 B2 : Nat) : Rat) := (rat_natCast_le _ _).mpr (Nat.le_max_right _ _)
        grind
  obtain ⟨B0, hB0⟩ := hfin N
  refine ⟨B0 + 2, by omega, fun n => ?_⟩
  have hB0_le : (B0 : Rat) ≤ ((B0 + 2 : Nat) : Rat) := by
    rw [Rat.natCast_add]; grind
  by_cases hn : n ≤ N
  · have := hB0 n hn; grind
  · have hge : N ≤ n := by omega
    have hdiff := hN n N hge (Nat.le_refl N)
    have h1 : (1 : Rat) / ((0 + 1 : Nat) : Rat) = 1 := by grind
    rw [h1] at hdiff
    have hNle := hB0 N (Nat.le_refl N)
    have htri : ratAbs (a.seq n) ≤ ratAbs (a.seq n - a.seq N) + ratAbs (a.seq N) := by
      calc ratAbs (a.seq n) = ratAbs ((a.seq n - a.seq N) + a.seq N) := congrArg ratAbs (by grind)
        _ ≤ ratAbs (a.seq n - a.seq N) + ratAbs (a.seq N) := ratAbs_add_le _ _
    have hB02 : ((B0 + 2 : Nat) : Rat) = (B0 : Rat) + 2 := by rw [Rat.natCast_add]; simp
    grind

def cConst (q : Rat) : CauchySeq where
  seq := fun _ => q
  isCauchy := fun k => ⟨0, fun _ _ _ _ => by
    have : ratAbs (q - q) = 0 := by
      rw [show q - q = 0 by grind, ratAbs_of_nonneg (by grind : (0 : Rat) ≤ 0)]
    rw [this]; exact rat_inv_pos_nat k⟩

def cAdd (a b : CauchySeq) : CauchySeq where
  seq := fun n => a.seq n + b.seq n
  isCauchy := fun k => by
    obtain ⟨N1, hN1⟩ := a.isCauchy (2 * k + 1)
    obtain ⟨N2, hN2⟩ := b.isCauchy (2 * k + 1)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have ha := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hb := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have htri : ratAbs ((a.seq m + b.seq m) - (a.seq n + b.seq n)) ≤
        ratAbs (a.seq m - a.seq n) + ratAbs (b.seq m - b.seq n) := by
      have heq : (a.seq m + b.seq m) - (a.seq n + b.seq n) = (a.seq m - a.seq n) + (b.seq m - b.seq n) := by grind
      rw [heq]; exact ratAbs_add_le _ _
    have hhalf : (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) + (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) =
        (1 : Rat) / ((k + 1 : Nat) : Rat) := by
      have hne1 : ((k + 1 : Nat) : Rat) ≠ 0 := by
        have := rat_natCast_pos' (n := k + 1) (by omega); grind
      have h2eq : (((2 * k + 1) + 1 : Nat) : Rat) = 2 * ((k + 1 : Nat) : Rat) := by
        rw [show (2 * k + 1) + 1 = 2 * (k + 1) by omega, Rat.natCast_mul]; simp
      rw [h2eq]; grind
    grind

def cNeg (a : CauchySeq) : CauchySeq where
  seq := fun n => -a.seq n
  isCauchy := fun k => by
    obtain ⟨N, hN⟩ := a.isCauchy k
    refine ⟨N, fun m n hm hn => ?_⟩
    have : (-a.seq m) - (-a.seq n) = -(a.seq m - a.seq n) := by grind
    rw [this, ratAbs_neg]; exact hN m n hm hn

def cSub (a b : CauchySeq) : CauchySeq := cAdd a (cNeg b)

def cMul (a b : CauchySeq) : CauchySeq where
  seq := fun n => a.seq n * b.seq n
  isCauchy := fun k => by
    obtain ⟨Ba, hBa_pos, hBa⟩ := cauchy_bounded a
    obtain ⟨Bb, hBb_pos, hBb⟩ := cauchy_bounded b
    let B := max Ba Bb
    have hB_pos : 0 < B := Nat.lt_of_lt_of_le hBa_pos (Nat.le_max_left _ _)
    have hBa_le : (Ba : Rat) ≤ (B : Rat) := by
      have : Ba ≤ B := Nat.le_max_left _ _
      by_cases he : Ba = B
      · rw [he]; exact Rat.le_refl
      · exact Rat.le_of_lt ((rat_natCast_lt _ _).mpr (by omega))
    have hBb_le : (Bb : Rat) ≤ (B : Rat) := by
      have : Bb ≤ B := Nat.le_max_right _ _
      by_cases he : Bb = B
      · rw [he]; exact Rat.le_refl
      · exact Rat.le_of_lt ((rat_natCast_lt _ _).mpr (by omega))
    let K := 2 * B * (k + 1) - 1
    have hK1 : K + 1 = 2 * B * (k + 1) := by
      have : 1 ≤ 2 * B * (k + 1) := by
        have := Nat.mul_pos (by omega : 0 < 2 * B) (by omega : 0 < k + 1); omega
      omega
    obtain ⟨N1, hN1⟩ := a.isCauchy K
    obtain ⟨N2, hN2⟩ := b.isCauchy K
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have ha := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hb := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have htri : ratAbs (a.seq m * b.seq m - a.seq n * b.seq n) ≤
        ratAbs (a.seq m) * ratAbs (b.seq m - b.seq n) + ratAbs (b.seq n) * ratAbs (a.seq m - a.seq n) := by
      have heq : a.seq m * b.seq m - a.seq n * b.seq n =
          a.seq m * (b.seq m - b.seq n) + b.seq n * (a.seq m - a.seq n) := by grind
      rw [heq]
      calc ratAbs (a.seq m * (b.seq m - b.seq n) + b.seq n * (a.seq m - a.seq n))
          ≤ ratAbs (a.seq m * (b.seq m - b.seq n)) + ratAbs (b.seq n * (a.seq m - a.seq n)) :=
              ratAbs_add_le _ _
        _ = ratAbs (a.seq m) * ratAbs (b.seq m - b.seq n) + ratAbs (b.seq n) * ratAbs (a.seq m - a.seq n) := by
              rw [ratAbs_mul, ratAbs_mul]
    have hB_posR : (0 : Rat) < (B : Rat) := rat_natCast_pos' hB_pos
    have ham : ratAbs (a.seq m) ≤ (B : Rat) := by have := hBa m; grind
    have hbn : ratAbs (b.seq n) ≤ (B : Rat) := by have := hBb n; grind
    have ht1 : ratAbs (a.seq m) * ratAbs (b.seq m - b.seq n) < (B : Rat) * ((1 : Rat) / ((K + 1 : Nat) : Rat)) := by
      have hle1 : ratAbs (a.seq m) * ratAbs (b.seq m - b.seq n) ≤ (B : Rat) * ratAbs (b.seq m - b.seq n) :=
        Rat.mul_le_mul_of_nonneg_right ham (ratAbs_nonneg _)
      have hlt1 : (B : Rat) * ratAbs (b.seq m - b.seq n) < (B : Rat) * ((1 : Rat) / ((K + 1 : Nat) : Rat)) :=
        Rat.mul_lt_mul_of_pos_left hb hB_posR
      grind
    have ht2 : ratAbs (b.seq n) * ratAbs (a.seq m - a.seq n) < (B : Rat) * ((1 : Rat) / ((K + 1 : Nat) : Rat)) := by
      have hle2 : ratAbs (b.seq n) * ratAbs (a.seq m - a.seq n) ≤ (B : Rat) * ratAbs (a.seq m - a.seq n) :=
        Rat.mul_le_mul_of_nonneg_right hbn (ratAbs_nonneg _)
      have hlt2 : (B : Rat) * ratAbs (a.seq m - a.seq n) < (B : Rat) * ((1 : Rat) / ((K + 1 : Nat) : Rat)) :=
        Rat.mul_lt_mul_of_pos_left ha hB_posR
      grind
    have hsum : (B : Rat) * ((1 : Rat) / ((K + 1 : Nat) : Rat)) + (B : Rat) * ((1 : Rat) / ((K + 1 : Nat) : Rat)) =
        (1 : Rat) / ((k + 1 : Nat) : Rat) := by
      rw [hK1, Rat.natCast_mul, Rat.natCast_mul]
      have hneB : (B : Rat) ≠ 0 := by grind
      have hnek : ((k + 1 : Nat) : Rat) ≠ 0 := by
        have := rat_natCast_pos' (n := k + 1) (by omega); grind
      grind
    grind

theorem cAdd_congr {a1 a2 b1 b2 : CauchySeq} (ha : CauchyEquiv a1 a2) (hb : CauchyEquiv b1 b2) :
    CauchyEquiv (cAdd a1 b1) (cAdd a2 b2) := by
  intro k
  obtain ⟨N1, hN1⟩ := ha (2 * k + 1)
  obtain ⟨N2, hN2⟩ := hb (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have htri : ratAbs ((a1.seq n + b1.seq n) - (a2.seq n + b2.seq n)) ≤
      ratAbs (a1.seq n - a2.seq n) + ratAbs (b1.seq n - b2.seq n) := by
    have heq : (a1.seq n + b1.seq n) - (a2.seq n + b2.seq n) = (a1.seq n - a2.seq n) + (b1.seq n - b2.seq n) := by grind
    rw [heq]; exact ratAbs_add_le _ _
  have hhalf : (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) + (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) =
      (1 : Rat) / ((k + 1 : Nat) : Rat) := by
    have hne1 : ((k + 1 : Nat) : Rat) ≠ 0 := by
      have := rat_natCast_pos' (n := k + 1) (by omega); grind
    have h2eq : (((2 * k + 1) + 1 : Nat) : Rat) = 2 * ((k + 1 : Nat) : Rat) := by
      rw [show (2 * k + 1) + 1 = 2 * (k + 1) by omega, Rat.natCast_mul]; simp
    rw [h2eq]; grind
  change ratAbs ((a1.seq n + b1.seq n) - (a2.seq n + b2.seq n)) < _; grind

theorem cNeg_congr {a1 a2 : CauchySeq} (ha : CauchyEquiv a1 a2) :
    CauchyEquiv (cNeg a1) (cNeg a2) := by
  intro k
  obtain ⟨N, hN⟩ := ha k
  refine ⟨N, fun n hn => ?_⟩
  change ratAbs ((-a1.seq n) - (-a2.seq n)) < _
  have : (-a1.seq n) - (-a2.seq n) = -(a1.seq n - a2.seq n) := by grind
  rw [this, ratAbs_neg]; exact hN n hn

theorem cMul_congr {a1 a2 b1 b2 : CauchySeq} (ha : CauchyEquiv a1 a2) (hb : CauchyEquiv b1 b2) :
    CauchyEquiv (cMul a1 b1) (cMul a2 b2) := by
  intro k
  obtain ⟨Ba, hBa_pos, hBa⟩ := cauchy_bounded a1
  obtain ⟨Bb, hBb_pos, hBb⟩ := cauchy_bounded b2
  let B := max Ba Bb
  have hB_pos : 0 < B := Nat.lt_of_lt_of_le hBa_pos (Nat.le_max_left _ _)
  have hBa_le : (Ba : Rat) ≤ (B : Rat) := by
    have : Ba ≤ B := Nat.le_max_left _ _
    by_cases he : Ba = B
    · rw [he]; exact Rat.le_refl
    · exact Rat.le_of_lt ((rat_natCast_lt _ _).mpr (by omega))
  have hBb_le : (Bb : Rat) ≤ (B : Rat) := by
    have : Bb ≤ B := Nat.le_max_right _ _
    by_cases he : Bb = B
    · rw [he]; exact Rat.le_refl
    · exact Rat.le_of_lt ((rat_natCast_lt _ _).mpr (by omega))
  let K := 2 * B * (k + 1) - 1
  have hK1 : K + 1 = 2 * B * (k + 1) := by
    have := Nat.mul_pos (by omega : 0 < 2 * B) (by omega : 0 < k + 1); omega
  obtain ⟨N1, hN1⟩ := ha K
  obtain ⟨N2, hN2⟩ := hb K
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have htri : ratAbs (a1.seq n * b1.seq n - a2.seq n * b2.seq n) ≤
      ratAbs (a1.seq n) * ratAbs (b1.seq n - b2.seq n) + ratAbs (b2.seq n) * ratAbs (a1.seq n - a2.seq n) := by
    have heq : a1.seq n * b1.seq n - a2.seq n * b2.seq n =
        a1.seq n * (b1.seq n - b2.seq n) + b2.seq n * (a1.seq n - a2.seq n) := by grind
    rw [heq]
    calc ratAbs (a1.seq n * (b1.seq n - b2.seq n) + b2.seq n * (a1.seq n - a2.seq n))
        ≤ ratAbs (a1.seq n * (b1.seq n - b2.seq n)) + ratAbs (b2.seq n * (a1.seq n - a2.seq n)) :=
            ratAbs_add_le _ _
      _ = ratAbs (a1.seq n) * ratAbs (b1.seq n - b2.seq n) + ratAbs (b2.seq n) * ratAbs (a1.seq n - a2.seq n) := by
            rw [ratAbs_mul, ratAbs_mul]
  have hB_posR : (0 : Rat) < (B : Rat) := rat_natCast_pos' hB_pos
  have ha1n : ratAbs (a1.seq n) ≤ (B : Rat) := by have := hBa n; grind
  have hb2n : ratAbs (b2.seq n) ≤ (B : Rat) := by have := hBb n; grind
  have ht1 : ratAbs (a1.seq n) * ratAbs (b1.seq n - b2.seq n) < (B : Rat) * ((1 : Rat) / ((K + 1 : Nat) : Rat)) := by
    have hle1 := Rat.mul_le_mul_of_nonneg_right ha1n (ratAbs_nonneg (b1.seq n - b2.seq n))
    have hlt1 := Rat.mul_lt_mul_of_pos_left h2 hB_posR
    grind
  have ht2 : ratAbs (b2.seq n) * ratAbs (a1.seq n - a2.seq n) < (B : Rat) * ((1 : Rat) / ((K + 1 : Nat) : Rat)) := by
    have hle2 := Rat.mul_le_mul_of_nonneg_right hb2n (ratAbs_nonneg (a1.seq n - a2.seq n))
    have hlt2 := Rat.mul_lt_mul_of_pos_left h1 hB_posR
    grind
  have hsum : (B : Rat) * ((1 : Rat) / ((K + 1 : Nat) : Rat)) + (B : Rat) * ((1 : Rat) / ((K + 1 : Nat) : Rat)) =
      (1 : Rat) / ((k + 1 : Nat) : Rat) := by
    rw [hK1, Rat.natCast_mul, Rat.natCast_mul]
    have hneB : (B : Rat) ≠ 0 := by grind
    have hnek : ((k + 1 : Nat) : Rat) ≠ 0 := by
      have := rat_natCast_pos' (n := k + 1) (by omega); grind
    grind
  change ratAbs (a1.seq n * b1.seq n - a2.seq n * b2.seq n) < _; grind

/-- Strict positivity on `CauchySeq`: eventually bounded below by `1 / (k + 1)`. -/
def CauchyPos (a : CauchySeq) : Prop :=
  ∃ k N : Nat, ∀ n : Nat, N ≤ n → (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ a.seq n

theorem cauchyPos_of_equiv {a b : CauchySeq} (hab : CauchyEquiv a b) (ha : CauchyPos a) :
    CauchyPos b := by
  obtain ⟨k, N1, hN1⟩ := ha
  obtain ⟨N2, hN2⟩ := hab (2 * k + 1)
  refine ⟨2 * k + 1, max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h2r := (ratAbs_lt_iff.mp h2).2
  have hhalf : (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) + (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) =
      (1 : Rat) / ((k + 1 : Nat) : Rat) := by
    have hne1 : ((k + 1 : Nat) : Rat) ≠ 0 := by
      have := rat_natCast_pos' (n := k + 1) (by omega); grind
    have h2eq : (((2 * k + 1) + 1 : Nat) : Rat) = 2 * ((k + 1 : Nat) : Rat) := by
      rw [show (2 * k + 1) + 1 = 2 * (k + 1) by omega, Rat.natCast_mul]; simp
    rw [h2eq]; grind
  grind

/-! ====================================================================================
    SECTION 2: THE CONCRETE COMPLETE ORDERED FIELD `Real0`
    ==================================================================================== -/

/-- Concrete Cauchy real numbers built strictly from Lean 4 `Init` (zero Mathlib!). -/
def Real0 : Type := Quotient realSetoid

def ofRat0 (q : Rat) : Real0 := Quotient.mk realSetoid (cConst q)

def realAdd (x y : Real0) : Real0 :=
  Quotient.liftOn₂ x y (fun a b => Quotient.mk realSetoid (cAdd a b))
    (fun _ _ _ _ ha hb => Quotient.sound (cAdd_congr ha hb))

def realNeg (x : Real0) : Real0 :=
  Quotient.liftOn x (fun a => Quotient.mk realSetoid (cNeg a))
    (fun _ _ ha => Quotient.sound (cNeg_congr ha))

def realSub (x y : Real0) : Real0 := realAdd x (realNeg y)

def realMul (x y : Real0) : Real0 :=
  Quotient.liftOn₂ x y (fun a b => Quotient.mk realSetoid (cMul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (cMul_congr ha hb))

def realLt (x y : Real0) : Prop :=
  Quotient.liftOn₂ x y (fun a b => CauchyPos (cSub b a))
    (fun _ _ _ _ ha hb => propext ⟨
      fun h => cauchyPos_of_equiv (cAdd_congr hb (cNeg_congr ha)) h,
      fun h => cauchyPos_of_equiv (cAdd_congr (cauchyEquiv_symm hb) (cNeg_congr (cauchyEquiv_symm ha))) h⟩)

def realLe (x y : Real0) : Prop := ¬ realLt y x

instance : Add Real0 := ⟨realAdd⟩
instance : Neg Real0 := ⟨realNeg⟩
instance : Sub Real0 := ⟨realSub⟩
instance : Mul Real0 := ⟨realMul⟩
instance : Zero Real0 := ⟨ofRat0 0⟩
instance : One Real0 := ⟨ofRat0 1⟩
instance : LT Real0 := ⟨realLt⟩
instance : LE Real0 := ⟨realLe⟩

private theorem mk_eq_of_seq_eq {a b : CauchySeq} (h : ∀ n, a.seq n = b.seq n) :
    (Quotient.mk realSetoid a : Real0) = Quotient.mk realSetoid b := by
  apply Quotient.sound
  intro k; refine ⟨0, fun n _ => ?_⟩
  rw [h n, show b.seq n - b.seq n = 0 by grind, ratAbs_of_nonneg (by grind : (0 : Rat) ≤ 0)]
  exact rat_inv_pos_nat k

theorem real0_lt_irrefl (x : Real0) : ¬ (x < x) := by
  refine Quotient.inductionOn x (fun a h => ?_)
  obtain ⟨k, N, hN⟩ := h
  have h1 := hN N (Nat.le_refl N)
  change (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ a.seq N + (-a.seq N) at h1
  have hpos := rat_inv_pos_nat k
  grind

theorem real0_lt_trans {x y z : Real0} : x < y → y < z → x < z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_)
  obtain ⟨k1, N1, hN1⟩ := h1
  obtain ⟨k2, N2, hN2⟩ := h2
  refine ⟨k1 + k2 + 1, max N1 N2, fun n hn => ?_⟩
  have ha := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change (1 : Rat) / ((k1 + 1 : Nat) : Rat) ≤ b.seq n + (-a.seq n) at ha
  change (1 : Rat) / ((k2 + 1 : Nat) : Rat) ≤ c.seq n + (-b.seq n) at hb
  change (1 : Rat) / (((k1 + k2 + 1) + 1 : Nat) : Rat) ≤ c.seq n + (-a.seq n)
  have hle1 : (1 : Rat) / (((k1 + k2 + 1) + 1 : Nat) : Rat) ≤ (1 : Rat) / ((k1 + 1 : Nat) : Rat) :=
    rat_div_le_div_nat (by omega) (by omega)
  have hpos2 : (0 : Rat) < (1 : Rat) / ((k2 + 1 : Nat) : Rat) := rat_inv_pos_nat k2
  grind

theorem real0_lt_trichotomy (x y : Real0) : x < y ∨ x = y ∨ y < x := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  by_cases heq : CauchyEquiv a b
  · exact Or.inr (Or.inl (Quotient.sound heq))
  · unfold CauchyEquiv at heq
    have hex : ∃ k : Nat, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧
        (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ ratAbs (a.seq n - b.seq n) := by
      apply Classical.byContradiction
      intro hno; apply heq; intro k
      apply Classical.byContradiction
      intro hnoN; apply hno; refine ⟨k, fun N => ?_⟩
      apply Classical.byContradiction
      intro hno_n; apply hnoN; refine ⟨N, fun n hn => ?_⟩
      apply Classical.byContradiction
      intro hnotlt; apply hno_n; exact ⟨n, hn, by grind⟩
    obtain ⟨k, hk⟩ := hex
    obtain ⟨Na, hNa⟩ := a.isCauchy (4 * k + 3)
    obtain ⟨Nb, hNb⟩ := b.isCauchy (4 * k + 3)
    let N := max Na Nb
    obtain ⟨n0, hn0, hgap⟩ := hk N
    have hq : (1 : Rat) / (((4 * k + 3) + 1 : Nat) : Rat) + (1 : Rat) / (((4 * k + 3) + 1 : Nat) : Rat) =
        (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) := by
      have hne : ((k + 1 : Nat) : Rat) ≠ 0 := by
        have := rat_natCast_pos' (n := k + 1) (by omega); grind
      have h4 : (((4 * k + 3) + 1 : Nat) : Rat) = 4 * ((k + 1 : Nat) : Rat) := by
        rw [show (4 * k + 3) + 1 = 4 * (k + 1) by omega, Rat.natCast_mul]; simp
      have h2 : (((2 * k + 1) + 1 : Nat) : Rat) = 2 * ((k + 1 : Nat) : Rat) := by
        rw [show (2 * k + 1) + 1 = 2 * (k + 1) by omega, Rat.natCast_mul]; simp
      rw [h4, h2]; grind
    have hhalf : (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) + (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) =
        (1 : Rat) / ((k + 1 : Nat) : Rat) := by
      have hne : ((k + 1 : Nat) : Rat) ≠ 0 := by
        have := rat_natCast_pos' (n := k + 1) (by omega); grind
      have h2 : (((2 * k + 1) + 1 : Nat) : Rat) = 2 * ((k + 1 : Nat) : Rat) := by
        rw [show (2 * k + 1) + 1 = 2 * (k + 1) by omega, Rat.natCast_mul]; simp
      rw [h2]; grind
    by_cases hsign : 0 ≤ a.seq n0 - b.seq n0
    · right; right
      rw [ratAbs_of_nonneg hsign] at hgap
      refine ⟨2 * k + 1, N, fun n hn => ?_⟩
      change (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) ≤ a.seq n + (-b.seq n)
      have hda := (ratAbs_lt_iff.mp (hNa n0 n (Nat.le_trans (Nat.le_max_left _ _) hn0) (Nat.le_trans (Nat.le_max_left _ _) hn))).2
      have hdb := (ratAbs_lt_iff.mp (hNb n n0 (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hn0))).2
      grind
    · left
      rw [ratAbs_of_nonpos (by grind)] at hgap
      refine ⟨2 * k + 1, N, fun n hn => ?_⟩
      change (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) ≤ b.seq n + (-a.seq n)
      have hda := (ratAbs_lt_iff.mp (hNa n n0 (Nat.le_trans (Nat.le_max_left _ _) hn) (Nat.le_trans (Nat.le_max_left _ _) hn0))).2
      have hdb := (ratAbs_lt_iff.mp (hNb n0 n (Nat.le_trans (Nat.le_max_right _ _) hn0) (Nat.le_trans (Nat.le_max_right _ _) hn))).2
      grind

theorem real0_mul_pos {x y : Real0} : (0 : Real0) < x → (0 : Real0) < y → (0 : Real0) < x * y := by
  refine Quotient.inductionOn₂ x y (fun a b ha hb => ?_)
  obtain ⟨ka, Na, hNa⟩ := ha
  obtain ⟨kb, Nb, hNb⟩ := hb
  refine ⟨(ka + 1) * (kb + 1) - 1, max Na Nb, fun n hn => ?_⟩
  have h1 := hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change (1 : Rat) / ((ka + 1 : Nat) : Rat) ≤ a.seq n + (-0) at h1
  change (1 : Rat) / ((kb + 1 : Nat) : Rat) ≤ b.seq n + (-0) at h2
  have h1' : (1 : Rat) / ((ka + 1 : Nat) : Rat) ≤ a.seq n := by grind
  have h2' : (1 : Rat) / ((kb + 1 : Nat) : Rat) ≤ b.seq n := by grind
  have hka := rat_inv_pos_nat ka
  have hkb := rat_inv_pos_nat kb
  have hprod : ((1 : Rat) / ((ka + 1 : Nat) : Rat)) * ((1 : Rat) / ((kb + 1 : Nat) : Rat)) ≤ a.seq n * b.seq n := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right h1' (Rat.le_of_lt hkb)
    have hm2 := Rat.mul_le_mul_of_nonneg_left h2' (by grind : (0 : Rat) ≤ a.seq n)
    grind
  have hkk : ((ka + 1) * (kb + 1) - 1) + 1 = (ka + 1) * (kb + 1) := by
    have := Nat.mul_pos (by omega : 0 < ka + 1) (by omega : 0 < kb + 1); omega
  change (1 : Rat) / (((((ka + 1) * (kb + 1) - 1) + 1 : Nat) : Rat)) ≤ a.seq n * b.seq n + (-0)
  rw [hkk, Rat.natCast_mul]
  have hnea : ((ka + 1 : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos' (n := ka + 1) (by omega); grind
  have hneb : ((kb + 1 : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos' (n := kb + 1) (by omega); grind
  have hmul : (1 : Rat) / (((ka + 1 : Nat) : Rat) * ((kb + 1 : Nat) : Rat)) =
      ((1 : Rat) / ((ka + 1 : Nat) : Rat)) * ((1 : Rat) / ((kb + 1 : Nat) : Rat)) := by grind
  rw [hmul]; grind

theorem real0_add_lt_add_left {x y z : Real0} : y < z → x + y < x + z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h => ?_)
  obtain ⟨k, N, hN⟩ := h
  refine ⟨k, N, fun n hn => ?_⟩
  have := hN n hn
  change (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ c.seq n + (-b.seq n) at this
  change (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ (a.seq n + c.seq n) + (-(a.seq n + b.seq n))
  grind

theorem real0_neg_pos_of_neg {x : Real0} : x < 0 → (0 : Real0) < -x := by
  refine Quotient.inductionOn x (fun a h => ?_)
  obtain ⟨k, N, hN⟩ := h
  refine ⟨k, N, fun n hn => ?_⟩
  have := hN n hn
  change (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ 0 + (-a.seq n) at this
  change (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ (-a.seq n) + (-0)
  grind

/-- **Theorem 28.1a (`Real0` is an `OrderedIntRing`)**: Concrete zero-Mathlib Cauchy reals satisfy
    all ordered commutative ring axioms with strictly order-preserving `ofInt : ℤ → Real0`. -/
instance : OrderedIntRing Real0 where
  ofInt := fun z => ofRat0 (z : Rat)
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => mk_eq_of_seq_eq (fun n => by
    change (a.seq n + b.seq n) + c.seq n = a.seq n + (b.seq n + c.seq n); grind))
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => mk_eq_of_seq_eq (fun n => by
    change a.seq n + b.seq n = b.seq n + a.seq n; grind))
  zero_add := fun x => Quotient.inductionOn x (fun a => mk_eq_of_seq_eq (fun n => by
    change 0 + a.seq n = a.seq n; grind))
  add_neg_cancel := fun x => Quotient.inductionOn x (fun a => mk_eq_of_seq_eq (fun n => by
    change a.seq n + (-a.seq n) = 0; grind))
  sub_eq_add_neg := fun _ _ => rfl
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => mk_eq_of_seq_eq (fun n => by
    change (a.seq n * b.seq n) * c.seq n = a.seq n * (b.seq n * c.seq n); grind))
  mul_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => mk_eq_of_seq_eq (fun n => by
    change a.seq n * b.seq n = b.seq n * a.seq n; grind))
  one_mul := fun x => Quotient.inductionOn x (fun a => mk_eq_of_seq_eq (fun n => by
    change 1 * a.seq n = a.seq n; grind))
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => mk_eq_of_seq_eq (fun n => by
    change a.seq n * (b.seq n + c.seq n) = a.seq n * b.seq n + a.seq n * c.seq n; grind))
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun m n => mk_eq_of_seq_eq (fun _ => by
    change ((m + n : Int) : Rat) = (m : Rat) + (n : Rat); exact Rat.intCast_add m n)
  ofInt_neg := fun m => mk_eq_of_seq_eq (fun _ => by
    change ((-m : Int) : Rat) = -(m : Rat); exact Rat.intCast_neg m)
  ofInt_mul := fun m n => mk_eq_of_seq_eq (fun _ => by
    change ((m * n : Int) : Rat) = (m : Rat) * (n : Rat); exact Rat.intCast_mul m n)
  ofInt_lt_iff := fun m n => by
    constructor
    · intro ⟨k, N, hN⟩
      have h := hN N (Nat.le_refl N)
      change (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ (n : Rat) + (-(m : Rat)) at h
      have hpos := rat_inv_pos_nat k
      have hlt : (m : Rat) < (n : Rat) := by grind
      exact (rat_intCast_lt m n).mp hlt
    · intro hmn
      refine ⟨0, 0, fun _ _ => ?_⟩
      change (1 : Rat) / ((0 + 1 : Nat) : Rat) ≤ (n : Rat) + (-(m : Rat))
      have h1 : (m + 1 : Int) ≤ n := by omega
      have h1r : ((m + 1 : Int) : Rat) ≤ (n : Rat) := by
        by_cases he : m + 1 = n
        · rw [he]; exact Rat.le_refl
        · exact Rat.le_of_lt ((rat_intCast_lt (m + 1) n).mpr (by omega))
      rw [Rat.intCast_add] at h1r
      have : (1 : Rat) / ((0 + 1 : Nat) : Rat) = 1 := by grind
      rw [this]; grind
  lt_trans := real0_lt_trans
  lt_irrefl := real0_lt_irrefl
  add_lt_add_left := real0_add_lt_add_left
  mul_pos := real0_mul_pos
  mul_lt_mul_of_pos_left := fun {a b c} hbc ha => by
    refine Quotient.inductionOn₃ a b c (fun sa sb sc h1 h2 => ?_) hbc ha
    have hprod := real0_mul_pos (x := Quotient.mk realSetoid sa) (y := Quotient.mk realSetoid (cSub sc sb)) h2 (by
      obtain ⟨k, N, hN⟩ := h1
      refine ⟨k, N, fun n hn => ?_⟩
      have := hN n hn
      change (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ sc.seq n + (-sb.seq n) at this
      change (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ (sc.seq n + (-sb.seq n)) + (-0); grind)
    obtain ⟨k, N, hN⟩ := hprod
    refine ⟨k, N, fun n hn => ?_⟩
    have := hN n hn
    change (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ sa.seq n * (sc.seq n + (-sb.seq n)) + (-0) at this
    change (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ sa.seq n * sc.seq n + (-(sa.seq n * sb.seq n)); grind
  neg_pos_of_neg := real0_neg_pos_of_neg
  lt_trichotomy := real0_lt_trichotomy

/-- **Theorem 28.1b (`Real0` is an `OrderedNatInvRing`)**: Natural reciprocals are exact constant
    Cauchy sequences `1 / k`. -/
instance : OrderedNatInvRing Real0 where
  invNat := fun k => ofRat0 ((1 : Rat) / (k : Rat))
  mul_invNat := fun k hk => by
    apply mk_eq_of_seq_eq
    intro _
    change (((k : Int) : Rat)) * ((1 : Rat) / (k : Rat)) = 1
    have hne : (k : Rat) ≠ 0 := rat_natCast_ne_zero hk
    have hcast : ((k : Int) : Rat) = (k : Rat) := rfl
    rw [hcast]; grind

theorem ofRat0_add (p q : Rat) : ofRat0 (p + q) = ofRat0 p + ofRat0 q :=
  mk_eq_of_seq_eq (fun _ => rfl)

theorem ofRat0_neg (p : Rat) : ofRat0 (-p) = -(ofRat0 p) :=
  mk_eq_of_seq_eq (fun _ => rfl)

theorem ofRat0_sub (p q : Rat) : ofRat0 (p - q) = ofRat0 p - ofRat0 q :=
  mk_eq_of_seq_eq (fun _ => by change p - q = p + (-q); grind)

theorem ofRat0_mul (p q : Rat) : ofRat0 (p * q) = ofRat0 p * ofRat0 q :=
  mk_eq_of_seq_eq (fun _ => rfl)

theorem ofRat0_lt_iff (p q : Rat) : ofRat0 p < ofRat0 q ↔ p < q := by
  constructor
  · intro ⟨k, N, hN⟩
    have h := hN N (Nat.le_refl N)
    change (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ q + (-p) at h
    have hpos := rat_inv_pos_nat k
    grind
  · intro hpq
    obtain ⟨k, hk⟩ := rat_exists_inv_lt (by grind : 0 < q - p)
    refine ⟨k, 0, fun _ _ => ?_⟩
    change (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ q + (-p)
    grind

theorem ofRat0_le_iff (p q : Rat) : ofRat0 p ≤ ofRat0 q ↔ p ≤ q := by
  change (¬ ofRat0 q < ofRat0 p) ↔ p ≤ q
  rw [ofRat0_lt_iff]; grind

theorem ofRat_eq_ofRat0 (q : Rat) : (ofRat q : Real0) = ofRat0 q := by
  apply ofRat_eq_of_mul_pos (c := q.den) q.den_pos
  rw [ofNat_mul_ofRat_den q]
  change ofRat0 (q.num : Rat) = ofRat0 ((q.den : Int) : Rat) * ofRat0 q
  rw [← ofRat0_mul]
  congr 1
  have h1 := rat_eq_num_div_den q
  have hne : (q.den : Rat) ≠ 0 := rat_natCast_ne_zero q.den_pos
  have hcast : ((q.den : Int) : Rat) = (q.den : Rat) := rfl
  rw [hcast, ← h1]; grind

/-- **Theorem 28.1c (`Real0` is an Ordered Field)**: Every nonzero `x : Real0` has an exact
    multiplicative inverse `y : Real0` (`x * y = 1`). -/
theorem real0_exists_inv (x : Real0) (hx : x ≠ 0) : ∃ y : Real0, x * y = 1 := by
  have h_pos_inv : ∀ z : Real0, (0 : Real0) < z → ∃ y : Real0, z * y = 1 := by
    intro z hz
    refine Quotient.inductionOn z (fun a ha => ?_) hz
    obtain ⟨k0, N0, hN0⟩ := ha
    have hbound : ∀ n, N0 ≤ n → (1 : Rat) / ((k0 + 1 : Nat) : Rat) ≤ a.seq n := by
      intro n hn
      have h := hN0 n hn
      change (1 : Rat) / ((k0 + 1 : Nat) : Rat) ≤ a.seq n + (-0) at h
      grind
    let invSeq : Nat → Rat := fun n => if n < N0 then 1 else (1 : Rat) / a.seq n
    have hCauchy : IsCauchyRat invSeq := by
      intro k
      let K := (k0 + 1) * (k0 + 1) * (k + 1) - 1
      have hK1 : K + 1 = (k0 + 1) * (k0 + 1) * (k + 1) := by
        have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < k0 + 1) (by omega : 0 < k0 + 1)) (by omega : 0 < k + 1)
        omega
      obtain ⟨N1, hN1⟩ := a.isCauchy K
      refine ⟨max N0 N1, fun m n hm hn => ?_⟩
      have hm0 : ¬ (m < N0) := by have := Nat.le_trans (Nat.le_max_left N0 N1) hm; omega
      have hn0 : ¬ (n < N0) := by have := Nat.le_trans (Nat.le_max_left N0 N1) hn; omega
      simp only [invSeq, hm0, hn0, ↓reduceIte]
      have ham := hbound m (Nat.le_trans (Nat.le_max_left _ _) hm)
      have han := hbound n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have hk0_pos := rat_inv_pos_nat k0
      have ham_pos : 0 < a.seq m := by grind
      have han_pos : 0 < a.seq n := by grind
      have hprod_pos : 0 < a.seq m * a.seq n := Rat.mul_pos ham_pos han_pos
      have hdiff : (1 : Rat) / a.seq m - (1 : Rat) / a.seq n = (a.seq n - a.seq m) / (a.seq m * a.seq n) := by
        have h1 : a.seq m ≠ 0 := by grind
        have h2 : a.seq n ≠ 0 := by grind
        grind
      rw [hdiff, ratAbs_div hprod_pos]
      have hnum : ratAbs (a.seq n - a.seq m) < (1 : Rat) / ((K + 1 : Nat) : Rat) :=
        hN1 n m (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hm)
      have hden_ge : ((1 : Rat) / ((k0 + 1 : Nat) : Rat)) * ((1 : Rat) / ((k0 + 1 : Nat) : Rat)) ≤
          a.seq m * a.seq n := by
        have h1 := Rat.mul_le_mul_of_nonneg_right ham (Rat.le_of_lt hk0_pos)
        have h2 := Rat.mul_le_mul_of_nonneg_left han (Rat.le_of_lt ham_pos)
        grind
      have hden_pos : 0 < ((1 : Rat) / ((k0 + 1 : Nat) : Rat)) * ((1 : Rat) / ((k0 + 1 : Nat) : Rat)) :=
        Rat.mul_pos hk0_pos hk0_pos
      have h1 : ratAbs (a.seq n - a.seq m) / (a.seq m * a.seq n) <
          ((1 : Rat) / ((K + 1 : Nat) : Rat)) / (a.seq m * a.seq n) :=
        rat_div_lt_div_of_pos_right hnum hprod_pos
      have h2 : ((1 : Rat) / ((K + 1 : Nat) : Rat)) / (a.seq m * a.seq n) ≤
          ((1 : Rat) / ((K + 1 : Nat) : Rat)) /
            (((1 : Rat) / ((k0 + 1 : Nat) : Rat)) * ((1 : Rat) / ((k0 + 1 : Nat) : Rat))) :=
        rat_div_le_div_of_nonneg_left (Rat.le_of_lt (rat_inv_pos_nat K)) hden_pos hden_ge
      have h3 : ((1 : Rat) / ((K + 1 : Nat) : Rat)) /
          (((1 : Rat) / ((k0 + 1 : Nat) : Rat)) * ((1 : Rat) / ((k0 + 1 : Nat) : Rat))) =
          (1 : Rat) / ((k + 1 : Nat) : Rat) := by
        rw [hK1, Rat.natCast_mul, Rat.natCast_mul]
        have hne0 : ((k0 + 1 : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos' (n := k0 + 1) (by omega); grind
        have hnek : ((k + 1 : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos' (n := k + 1) (by omega); grind
        grind
      grind
    refine ⟨Quotient.mk realSetoid ⟨invSeq, hCauchy⟩, ?_⟩
    apply Quotient.sound
    intro k; refine ⟨N0, fun n hn => ?_⟩
    have hn0 : ¬ (n < N0) := by omega
    have han := hbound n hn
    have hk0_pos := rat_inv_pos_nat k0
    have hne : a.seq n ≠ 0 := by grind
    change ratAbs (a.seq n * (if n < N0 then 1 else (1 : Rat) / a.seq n) - 1) < (1 : Rat) / ((k + 1 : Nat) : Rat)
    simp only [hn0, ↓reduceIte]
    have h0 : a.seq n * ((1 : Rat) / a.seq n) - 1 = 0 := by grind
    rw [h0, ratAbs_of_nonneg (by grind : (0 : Rat) ≤ 0)]
    exact rat_inv_pos_nat k
  rcases real0_lt_trichotomy 0 x with hpos | hzero | hneg
  · exact h_pos_inv x hpos
  · exact absurd hzero.symm hx
  · obtain ⟨y, hy⟩ := h_pos_inv (-x) (real0_neg_pos_of_neg hneg)
    refine ⟨-y, ?_⟩
    rw [mul_neg, ← neg_mul]; exact hy

/-! ### Order Algebra & Completeness on `Real0` -/

theorem le_reflR (x : Real0) : x ≤ x := real0_lt_irrefl x

theorem le_of_ltR {x y : Real0} (h : x < y) : x ≤ y :=
  fun hyx => real0_lt_irrefl x (real0_lt_trans h hyx)

theorem le_transR {x y z : Real0} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  intro hzx
  rcases real0_lt_trichotomy x y with hxy | rfl | hyx
  · exact h2 (real0_lt_trans hzx hxy)
  · exact h2 hzx
  · exact h1 hyx

theorem le_antisymmR {x y : Real0} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  rcases real0_lt_trichotomy x y with hxy | heq | hyx
  · exact absurd hxy h2
  · exact heq
  · exact absurd hyx h1

theorem lt_of_le_of_ltR {x y z : Real0} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rcases real0_lt_trichotomy x y with hxy | rfl | hyx
  · exact real0_lt_trans hxy h2
  · exact h2
  · exact absurd hyx h1

theorem lt_of_lt_of_leR {x y z : Real0} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rcases real0_lt_trichotomy y z with hyz | rfl | hzy
  · exact real0_lt_trans h1 hyz
  · exact h1
  · exact absurd hzy h2

theorem neg_negR (x : Real0) : -(-x) = x := by
  have h1 : (-x) + -(-x) = 0 := OrderedIntRing.add_neg_cancel (-x)
  have h2 := congrArg (x + ·) h1
  rw [add_zero, ← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add] at h2
  exact h2

theorem neg_lt_negR {x y : Real0} (h : x < y) : -y < -x := by
  have h1 := real0_add_lt_add_left (x := -x) h
  rw [OrderedIntRing.add_comm (-x) x, OrderedIntRing.add_neg_cancel] at h1
  have h2 := real0_add_lt_add_left (x := -y) h1
  rw [add_zero, OrderedIntRing.add_comm (-x) y, ← OrderedIntRing.add_assoc,
      OrderedIntRing.add_comm (-y) y, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add] at h2
  exact h2

theorem neg_le_negR {x y : Real0} (h : x ≤ y) : -y ≤ -x := by
  intro hlt; apply h
  have := neg_lt_negR hlt
  rw [neg_negR, neg_negR] at this; exact this

theorem add_lt_addR {a b c d : Real0} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have hL : a + c < a + d := real0_add_lt_add_left h2
  have hR : a + d < b + d := by
    rw [OrderedIntRing.add_comm a d, OrderedIntRing.add_comm b d]
    exact real0_add_lt_add_left h1
  exact real0_lt_trans hL hR

theorem add_le_addR {a b c d : Real0} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  intro hlt
  rcases real0_lt_trichotomy a b with hab | rfl | hba
  · rcases real0_lt_trichotomy c d with hcd | rfl | hdc
    · exact real0_lt_irrefl _ (real0_lt_trans hlt (add_lt_addR hab hcd))
    · have hR : a + c < b + c := by
        rw [OrderedIntRing.add_comm a c, OrderedIntRing.add_comm b c]; exact real0_add_lt_add_left hab
      exact real0_lt_irrefl _ (real0_lt_trans hlt hR)
    · exact h2 hdc
  · rcases real0_lt_trichotomy c d with hcd | rfl | hdc
    · exact real0_lt_irrefl _ (real0_lt_trans hlt (real0_add_lt_add_left hcd))
    · exact real0_lt_irrefl _ hlt
    · exact h2 hdc
  · exact h1 hba

theorem sub_le_subR {a b c d : Real0} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d :=
  add_le_addR h1 (neg_le_negR h2)

theorem mul_le_mul_of_nonneg_leftR {a b c : Real0} (hbc : b ≤ c) (ha : (0 : Real0) ≤ a) :
    a * b ≤ a * c := by
  rcases real0_lt_trichotomy 0 a with ha_pos | h0 | ha_neg
  · rcases real0_lt_trichotomy b c with hlt | rfl | hgt
    · exact le_of_ltR (OrderedIntRing.mul_lt_mul_of_pos_left hlt ha_pos)
    · exact le_reflR _
    · exact absurd hgt hbc
  · rw [← h0, zero_mul, zero_mul]; exact le_reflR _
  · exact absurd ha_neg ha

theorem mul_le_mul_of_nonneg_rightR {a b c : Real0} (hab : a ≤ b) (hc : (0 : Real0) ≤ c) :
    a * c ≤ b * c := by
  rw [OrderedIntRing.mul_comm a c, OrderedIntRing.mul_comm b c]
  exact mul_le_mul_of_nonneg_leftR hab hc

theorem mul_nonnegR {a b : Real0} (ha : (0 : Real0) ≤ a) (hb : (0 : Real0) ≤ b) :
    (0 : Real0) ≤ a * b := by
  have h := mul_le_mul_of_nonneg_leftR hb ha
  rw [mul_zero] at h; exact h

theorem sub_nonneg_iffR {a b : Real0} : (0 : Real0) ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h hba
    have h1 := real0_add_lt_add_left (x := -a) hba
    rw [OrderedIntRing.add_comm (-a) b, ← OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.add_comm (-a) a, OrderedIntRing.add_neg_cancel] at h1
    exact h h1
  · intro hab hneg
    have h1 := real0_add_lt_add_left (x := a) hneg
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_comm b (-a), ← OrderedIntRing.add_assoc,
        OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add, add_zero] at h1
    exact hab h1

theorem sub_pos_iffR {a b : Real0} : (0 : Real0) < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 := real0_add_lt_add_left (x := a) h
    rw [add_zero, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_comm b (-a),
        ← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add] at h1
    exact h1
  · intro h
    have h1 := real0_add_lt_add_left (x := -a) h
    rw [OrderedIntRing.add_comm (-a) a, OrderedIntRing.add_neg_cancel,
        OrderedIntRing.add_comm (-a) b, ← OrderedIntRing.sub_eq_add_neg] at h1
    exact h1

theorem real0_archimedean (x : Real0) : ∃ N : Nat, x < ofNat N := by
  refine Quotient.inductionOn x (fun a => ?_)
  obtain ⟨B, _, hB⟩ := cauchy_bounded a
  refine ⟨B + 1, 0, 0, fun n _ => ?_⟩
  change (1 : Rat) / ((0 + 1 : Nat) : Rat) ≤ (((B + 1 : Nat) : Int) : Rat) + (-a.seq n)
  have hn := (ratAbs_le_iff.mp (hB n)).2
  have h1 : (1 : Rat) / ((0 + 1 : Nat) : Rat) = 1 := by grind
  have hcast : (((B + 1 : Nat) : Int) : Rat) = (B : Rat) + 1 := by
    change ((B + 1 : Nat) : Rat) = (B : Rat) + 1
    rw [Rat.natCast_add]; simp
  rw [h1, hcast]; grind

theorem real0_invNat_lt_of_pos {ε : Real0} (hε : (0 : Real0) < ε) :
    ∃ k : Nat, (OrderedNatInvRing.invNat (k + 1) : Real0) < ε := by
  refine Quotient.inductionOn ε (fun a ha => ?_) hε
  obtain ⟨k, N, hN⟩ := ha
  refine ⟨k + 1, (k + 1) * (k + 2) - 1, N, fun n hn => ?_⟩
  have h := hN n hn
  change (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ a.seq n + (-0) at h
  change (1 : Rat) / ((((k + 1) * (k + 2) - 1) + 1 : Nat) : Rat) ≤
    a.seq n + (-((1 : Rat) / (((k + 1) + 1 : Nat) : Rat)))
  have h12 : (((k + 1) + 1 : Nat) : Rat) = ((k + 2 : Nat) : Rat) := rfl
  rw [h12]
  have hkk : ((k + 1) * (k + 2) - 1) + 1 = (k + 1) * (k + 2) := by
    have := Nat.mul_pos (by omega : 0 < k + 1) (by omega : 0 < k + 2); omega
  rw [hkk, Rat.natCast_mul]
  have hne1 : ((k + 1 : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos' (n := k + 1) (by omega); grind
  have hne2 : ((k + 2 : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos' (n := k + 2) (by omega); grind
  have hsub : (1 : Rat) / ((k + 1 : Nat) : Rat) - (1 : Rat) / ((k + 2 : Nat) : Rat) =
      (1 : Rat) / (((k + 1 : Nat) : Rat) * ((k + 2 : Nat) : Rat)) := by
    have h2 : ((k + 2 : Nat) : Rat) = ((k + 1 : Nat) : Rat) + 1 := by
      rw [show k + 2 = (k + 1) + 1 by omega, Rat.natCast_add]; simp
    rw [h2]; grind
  grind

theorem real0_eq_of_abs_lt_all {x y : Real0}
    (h : ∀ k : Nat, -(OrderedNatInvRing.invNat (k + 1) : Real0) < x - y ∧
                    x - y < OrderedNatInvRing.invNat (k + 1)) : x = y := by
  rcases real0_lt_trichotomy x y with hxy | heq | hyx
  · exfalso
    have hpos : (0 : Real0) < y - x := sub_pos_iffR.mpr hxy
    obtain ⟨k, hk⟩ := real0_invNat_lt_of_pos hpos
    have hL := (h k).1
    have hL' : y - x < OrderedNatInvRing.invNat (k + 1) := by
      have := neg_lt_negR hL
      rw [neg_negR] at this
      have heq : -(x - y) = y - x := by
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg]
        have hsum : (x + -y) + (y + -x) = 0 := by
          calc (x + -y) + (y + -x)
              = x + ((-y + y) + -x) := by
                  rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc (-y) y (-x)]
            _ = x + (0 + -x) := by rw [OrderedIntRing.add_comm (-y) y, OrderedIntRing.add_neg_cancel]
            _ = x + -x := by rw [OrderedIntRing.zero_add]
            _ = 0 := OrderedIntRing.add_neg_cancel x
        have hstep := congrArg (-(x + -y) + ·) hsum
        rw [add_zero, ← OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-(x + -y)) (x + -y),
            OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add] at hstep
        exact hstep.symm
      rw [heq] at this; exact this
    exact real0_lt_irrefl _ (real0_lt_trans hk hL')
  · exact heq
  · exfalso
    have hpos : (0 : Real0) < x - y := sub_pos_iffR.mpr hyx
    obtain ⟨k, hk⟩ := real0_invNat_lt_of_pos hpos
    exact real0_lt_irrefl _ (real0_lt_trans hk (h k).2)

/-- Direct rational Cauchy limit constructor in `Real0`. -/
def limRat (a : Nat → Rat) (ha : IsCauchyRat a) : Real0 :=
  Quotient.mk realSetoid ⟨a, ha⟩

/-- Every rational Cauchy sequence satisfies `IsLimitF a (limRat a ha)`! -/
theorem isLimitF_limRat (a : Nat → Rat) (ha : IsCauchyRat a) :
    IsLimitF a (limRat a ha) := by
  intro k
  obtain ⟨N, hN⟩ := ha (2 * k + 1)
  refine ⟨N, fun M hM => ?_⟩
  rw [ofRat_eq_ofRat0]
  have hhalf : (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) + (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) =
      (1 : Rat) / ((k + 1 : Nat) : Rat) := by
    have hne : ((k + 1 : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos' (n := k + 1) (by omega); grind
    have h2 : (((2 * k + 1) + 1 : Nat) : Rat) = 2 * ((k + 1 : Nat) : Rat) := by
      rw [show (2 * k + 1) + 1 = 2 * (k + 1) by omega, Rat.natCast_mul]; simp
    rw [h2]; grind
  constructor
  · refine ⟨2 * k + 1, N, fun n hn => ?_⟩
    change (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) ≤
      (a M + (-a n)) + (-(-((1 : Rat) / ((k + 1 : Nat) : Rat))))
    have hd := ratAbs_lt_iff.mp (hN M n hM hn)
    grind
  · refine ⟨2 * k + 1, N, fun n hn => ?_⟩
    change (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) ≤
      ((1 : Rat) / ((k + 1 : Nat) : Rat)) + (-(a M + (-a n)))
    have hd := ratAbs_lt_iff.mp (hN M n hM hn)
    grind

/-- Rational approximation density: every `x : Real0` is within `1/(k+1)` of a rational. -/
theorem real0_exists_rat_approx (x : Real0) (k : Nat) :
    ∃ q : Rat, -(OrderedNatInvRing.invNat (k + 1) : Real0) < ofRat0 q - x ∧
               ofRat0 q - x < OrderedNatInvRing.invNat (k + 1) := by
  refine Quotient.inductionOn x (fun a => ?_)
  have hlim := isLimitF_limRat a.seq a.isCauchy k
  obtain ⟨M0, hM0⟩ := hlim
  refine ⟨a.seq M0, ?_⟩
  have h := hM0 M0 (Nat.le_refl M0)
  rw [ofRat_eq_ofRat0] at h
  exact h

/-- `Real0`-valued convergence (`s n → L`). -/
def IsLimitR (s : Nat → Real0) (L : Real0) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
    -(OrderedNatInvRing.invNat (k + 1) : Real0) < s n - L ∧
    s n - L < OrderedNatInvRing.invNat (k + 1)

/-- `Real0`-valued Cauchy condition. -/
def IsCauchyR (s : Nat → Real0) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
    -(OrderedNatInvRing.invNat (k + 1) : Real0) < s m - s n ∧
    s m - s n < OrderedNatInvRing.invNat (k + 1)

private theorem invNat_half_add (k : Nat) :
    (OrderedNatInvRing.invNat (2 * k + 2) : Real0) + OrderedNatInvRing.invNat (2 * k + 2) =
    OrderedNatInvRing.invNat (k + 1) := by
  change ofRat0 ((1 : Rat) / ((2 * k + 2 : Nat) : Rat)) + ofRat0 ((1 : Rat) / ((2 * k + 2 : Nat) : Rat)) =
    ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat))
  rw [← ofRat0_add]
  congr 1
  have hne : ((k + 1 : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos' (n := k + 1) (by omega); grind
  have h2 : ((2 * k + 2 : Nat) : Rat) = 2 * ((k + 1 : Nat) : Rat) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, Rat.natCast_mul]; simp
  rw [h2]; grind

private theorem invNat_third_add (k : Nat) :
    (OrderedNatInvRing.invNat (3 * k + 3) : Real0) +
    OrderedNatInvRing.invNat (3 * k + 3) +
    OrderedNatInvRing.invNat (3 * k + 3) =
    OrderedNatInvRing.invNat (k + 1) := by
  change ofRat0 ((1 : Rat) / ((3 * k + 3 : Nat) : Rat)) +
    ofRat0 ((1 : Rat) / ((3 * k + 3 : Nat) : Rat)) +
    ofRat0 ((1 : Rat) / ((3 * k + 3 : Nat) : Rat)) =
    ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat))
  rw [← ofRat0_add, ← ofRat0_add]
  congr 1
  have hne : ((k + 1 : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos' (n := k + 1) (by omega); grind
  have h3 : ((3 * k + 3 : Nat) : Rat) = 3 * ((k + 1 : Nat) : Rat) := by
    rw [show 3 * k + 3 = 3 * (k + 1) by omega, Rat.natCast_mul]; simp
  rw [h3]; grind

private theorem invNat_le_of_le {a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    (OrderedNatInvRing.invNat b : Real0) ≤ OrderedNatInvRing.invNat a := by
  change ofRat0 ((1 : Rat) / (b : Rat)) ≤ ofRat0 ((1 : Rat) / (a : Rat))
  rw [ofRat0_le_iff]; exact rat_div_le_div_nat ha hab

theorem neg_add_eqR (a b : Real0) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b)
        = (a + -a) + (b + -b) := by
            rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc b (-a) (-b),
                OrderedIntRing.add_comm b (-a), OrderedIntRing.add_assoc (-a) b (-b),
                ← OrderedIntRing.add_assoc a (-a)]
      _ = 0 + 0 := by rw [OrderedIntRing.add_neg_cancel, OrderedIntRing.add_neg_cancel]
      _ = 0 := add_zero 0
  have h2 := congrArg (-(a + b) + ·) h
  rw [add_zero, ← OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-(a + b)) (a + b),
      OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add] at h2
  exact h2.symm

theorem sub_sub_subR (a b c : Real0) : a - b = (a - c) - (b - c) :=
  Quotient.inductionOn₃ a b c (fun sa sb sc => mk_eq_of_seq_eq (fun n => by
    change sa.seq n + -sb.seq n = (sa.seq n + -sc.seq n) + -(sb.seq n + -sc.seq n); grind))

theorem sub_add_subR (a b c : Real0) : (a - b) + (b - c) = a - c := by
  rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg]
  calc (a + -b) + (b + -c)
      = a + ((-b + b) + -c) := by rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc (-b) b (-c)]
    _ = a + (0 + -c) := by rw [OrderedIntRing.add_comm (-b) b, OrderedIntRing.add_neg_cancel]
    _ = a + -c := by rw [OrderedIntRing.zero_add]

/-- **Theorem 28.1d (Cauchy Completeness of `Real0`)**: Every Cauchy sequence in `Real0`
    converges to a limit `L : Real0`. -/
theorem real0_cauchy_complete (s : Nat → Real0) (hs : IsCauchyR s) :
    ∃ L : Real0, IsLimitR s L := by
  let q : Nat → Rat := fun n => Classical.choose (real0_exists_rat_approx (s n) n)
  have hq : ∀ n : Nat,
      -(OrderedNatInvRing.invNat (n + 1) : Real0) < ofRat0 (q n) - s n ∧
      ofRat0 (q n) - s n < OrderedNatInvRing.invNat (n + 1) :=
    fun n => Classical.choose_spec (real0_exists_rat_approx (s n) n)
  have hqCauchy : IsCauchyRat q := by
    intro k
    obtain ⟨N0, hN0⟩ := hs (3 * k + 2)
    refine ⟨max N0 (3 * k + 2), fun m n hm hn => ?_⟩
    have hm0 := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn0 := Nat.le_trans (Nat.le_max_left _ _) hn
    have hmk : 3 * k + 3 ≤ m + 1 := by have := Nat.le_trans (Nat.le_max_right _ _) hm; omega
    have hnk : 3 * k + 3 ≤ n + 1 := by have := Nat.le_trans (Nat.le_max_right _ _) hn; omega
    have hsm := hq m
    have hsn := hq n
    have hdiff := hN0 m n hm0 hn0
    have h3 : (OrderedNatInvRing.invNat (m + 1) : Real0) ≤ OrderedNatInvRing.invNat (3 * k + 3) :=
      invNat_le_of_le (by omega) hmk
    have h4 : (OrderedNatInvRing.invNat (n + 1) : Real0) ≤ OrderedNatInvRing.invNat (3 * k + 3) :=
      invNat_le_of_le (by omega) hnk
    have hqm_hi : ofRat0 (q m) - s m < OrderedNatInvRing.invNat (3 * k + 3) :=
      lt_of_lt_of_leR hsm.2 h3
    have hqm_lo : -(OrderedNatInvRing.invNat (3 * k + 3) : Real0) < ofRat0 (q m) - s m :=
      lt_of_le_of_ltR (neg_le_negR h3) hsm.1
    have hqn_hi : s n - ofRat0 (q n) < OrderedNatInvRing.invNat (3 * k + 3) := by
      have := neg_lt_negR (lt_of_le_of_ltR (neg_le_negR h4) hsn.1)
      rw [neg_negR] at this
      have heq : -(ofRat0 (q n) - s n) = s n - ofRat0 (q n) := by
        rw [OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]; rfl
      rw [heq] at this; exact this
    have hqn_lo : -(OrderedNatInvRing.invNat (3 * k + 3) : Real0) < s n - ofRat0 (q n) := by
      have := neg_lt_negR (lt_of_lt_of_leR hsn.2 h4)
      have heq : -(ofRat0 (q n) - s n) = s n - ofRat0 (q n) := by
        rw [OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]; rfl
      rw [heq] at this; exact this
    have heq_diff : ofRat0 (q m - q n) = (ofRat0 (q m) - s m) + (s m - s n) + (s n - ofRat0 (q n)) := by
      rw [ofRat0_sub, sub_add_subR, sub_add_subR]
    have hhi : ofRat0 (q m - q n) < OrderedNatInvRing.invNat (k + 1) := by
      rw [heq_diff, ← invNat_third_add k]
      exact add_lt_addR (add_lt_addR hqm_hi hdiff.2) hqn_hi
    have hlo : -(OrderedNatInvRing.invNat (k + 1) : Real0) < ofRat0 (q m - q n) := by
      rw [heq_diff, ← invNat_third_add k, neg_add_eqR, neg_add_eqR]
      exact add_lt_addR (add_lt_addR hqm_lo hdiff.1) hqn_lo
    change ofRat0 (q m - q n) < ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat)) at hhi
    rw [ofRat0_lt_iff] at hhi
    have hlo' : ofRat0 (-((1 : Rat) / ((k + 1 : Nat) : Rat))) < ofRat0 (q m - q n) := by
      rw [ofRat0_neg]; exact hlo
    rw [ofRat0_lt_iff] at hlo'
    exact ratAbs_lt_iff.mpr ⟨hlo', hhi⟩
  let L := limRat q hqCauchy
  refine ⟨L, fun k => ?_⟩
  obtain ⟨N0, hN0⟩ := isLimitF_limRat q hqCauchy (2 * k + 1)
  refine ⟨max N0 (2 * k + 1), fun n hn => ?_⟩
  have h1 := hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  rw [ofRat_eq_ofRat0] at h1
  have h2 := hq n
  have hle : (OrderedNatInvRing.invNat (n + 1) : Real0) ≤ OrderedNatInvRing.invNat (2 * k + 2) :=
    invNat_le_of_le (by omega) (by have := Nat.le_trans (Nat.le_max_right _ _) hn; omega)
  have hsn_hi : s n - ofRat0 (q n) < OrderedNatInvRing.invNat (2 * k + 2) := by
    have := neg_lt_negR (lt_of_le_of_ltR (neg_le_negR hle) h2.1)
    rw [neg_negR] at this
    have heq : -(ofRat0 (q n) - s n) = s n - ofRat0 (q n) := by
      rw [OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]; rfl
    rw [heq] at this; exact this
  have hsn_lo : -(OrderedNatInvRing.invNat (2 * k + 2) : Real0) < s n - ofRat0 (q n) := by
    have := neg_lt_negR (lt_of_lt_of_leR h2.2 hle)
    have heq : -(ofRat0 (q n) - s n) = s n - ofRat0 (q n) := by
      rw [OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]; rfl
    rw [heq] at this; exact this
  have hdecomp : s n - L = (s n - ofRat0 (q n)) + (ofRat0 (q n) - L) := (sub_add_subR _ _ _).symm
  rw [hdecomp, ← invNat_half_add k]
  constructor
  · rw [neg_add_eqR]; exact add_lt_addR hsn_lo h1.1
  · exact add_lt_addR hsn_hi h1.2

noncomputable def limR (s : Nat → Real0) (hs : IsCauchyR s) : Real0 :=
  Classical.choose (real0_cauchy_complete s hs)

theorem isLimitR_limR (s : Nat → Real0) (hs : IsCauchyR s) :
    IsLimitR s (limR s hs) :=
  Classical.choose_spec (real0_cauchy_complete s hs)

theorem isLimitR_unique {s : Nat → Real0} {L1 L2 : Real0}
    (h1 : IsLimitR s L1) (h2 : IsLimitR s L2) : L1 = L2 := by
  apply real0_eq_of_abs_lt_all
  intro k
  obtain ⟨N1, hN1⟩ := h1 (2 * k + 1)
  obtain ⟨N2, hN2⟩ := h2 (2 * k + 1)
  let n := max N1 N2
  have a1 := hN1 n (Nat.le_max_left _ _)
  have a2 := hN2 n (Nat.le_max_right _ _)
  have hneg1 : L1 - s n < OrderedNatInvRing.invNat (2 * k + 2) ∧
      -(OrderedNatInvRing.invNat (2 * k + 2) : Real0) < L1 - s n := by
    have heq : -(s n - L1) = L1 - s n := by
      rw [OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]; rfl
    constructor
    · have := neg_lt_negR a1.1; rw [neg_negR, heq] at this; exact this
    · have := neg_lt_negR a1.2; rw [heq] at this; exact this
  have hdec : L1 - L2 = (L1 - s n) + (s n - L2) := (sub_add_subR _ _ _).symm
  rw [hdec, ← invNat_half_add k]
  exact ⟨by rw [neg_add_eqR]; exact add_lt_addR hneg1.2 a2.1, add_lt_addR hneg1.1 a2.2⟩

theorem isLimitR_const (c : Real0) : IsLimitR (fun _ => c) c := by
  intro k; refine ⟨0, fun _ _ => ?_⟩
  have h0 : c - c = 0 := OrderedIntRing.add_neg_cancel c
  rw [h0]
  have hp : (0 : Real0) < OrderedNatInvRing.invNat (k + 1) := by
    change ofRat0 0 < ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat))
    rw [ofRat0_lt_iff]; exact rat_inv_pos_nat k
  exact ⟨by have := neg_lt_negR hp; rw [show -(0 : Real0) = 0 from by
    have h := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h; exact h] at this; exact this, hp⟩

theorem isLimitR_add {s t : Nat → Real0} {L1 L2 : Real0}
    (h1 : IsLimitR s L1) (h2 : IsLimitR t L2) :
    IsLimitR (fun n => s n + t n) (L1 + L2) := by
  intro k
  obtain ⟨N1, hN1⟩ := h1 (2 * k + 1)
  obtain ⟨N2, hN2⟩ := h2 (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have a1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have a2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hdec : (s n + t n) - (L1 + L2) = (s n - L1) + (t n - L2) := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_eqR]
    calc (s n + t n) + (-L1 + -L2)
        = s n + ((t n + -L1) + -L2) := by
            rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc (t n) (-L1) (-L2)]
      _ = s n + ((-L1 + t n) + -L2) := by rw [OrderedIntRing.add_comm (t n) (-L1)]
      _ = (s n + -L1) + (t n + -L2) := by
            rw [OrderedIntRing.add_assoc (-L1) (t n) (-L2), ← OrderedIntRing.add_assoc]
  rw [hdec, ← invNat_half_add k]
  exact ⟨by rw [neg_add_eqR]; exact add_lt_addR a1.1 a2.1, add_lt_addR a1.2 a2.2⟩

theorem isLimitR_neg {s : Nat → Real0} {L : Real0} (h : IsLimitR s L) :
    IsLimitR (fun n => -s n) (-L) := by
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have a := hN n hn
  have hdec : (-s n) - (-L) = -(s n - L) := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_eqR]
  rw [hdec]
  exact ⟨neg_lt_negR a.2, by have := neg_lt_negR a.1; rw [neg_negR] at this; exact this⟩

theorem isLimitR_sub {s t : Nat → Real0} {L1 L2 : Real0}
    (h1 : IsLimitR s L1) (h2 : IsLimitR t L2) :
    IsLimitR (fun n => s n - t n) (L1 - L2) :=
  isLimitR_add h1 (isLimitR_neg h2)

theorem isLimitR_mul_left (c : Real0) {s : Nat → Real0} {L : Real0} (h : IsLimitR s L) :
    IsLimitR (fun n => c * s n) (c * L) := by
  obtain ⟨B1, hB1⟩ := real0_archimedean c
  obtain ⟨B2, hB2⟩ := real0_archimedean (-c)
  let B := max B1 B2 + 1
  have hc_lo : -(ofNat B : Real0) < c := by
    have hle : (ofNat B2 : Real0) < ofNat B := by
      unfold ofNat; rw [OrderedIntRing.ofInt_lt_iff]; omega
    have hlt := real0_lt_trans hB2 hle
    have := neg_lt_negR hlt; rw [neg_negR] at this; exact this
  have hc_hi : c < ofNat B := by
    have hle : (ofNat B1 : Real0) < ofNat B := by
      unfold ofNat; rw [OrderedIntRing.ofInt_lt_iff]; omega
    exact real0_lt_trans hB1 hle
  intro k
  let K := B * (k + 1) - 1
  have hK1 : K + 1 = B * (k + 1) := by
    have := Nat.mul_pos (by omega : 0 < B) (by omega : 0 < k + 1); omega
  obtain ⟨N, hN⟩ := h K
  refine ⟨N, fun n hn => ?_⟩
  have a := hN n hn
  have hdec : c * s n - c * L = c * (s n - L) := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.left_distrib, mul_neg]
  rw [hdec]
  have hBeq : (ofNat B : Real0) * OrderedNatInvRing.invNat (K + 1) = OrderedNatInvRing.invNat (k + 1) := by
    change ofRat0 ((B : Int) : Rat) * ofRat0 ((1 : Rat) / ((K + 1 : Nat) : Rat)) =
      ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat))
    rw [← ofRat0_mul]; congr 1
    rw [hK1, Rat.natCast_mul]
    have hneB : (B : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hnek : ((k + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hcast : ((B : Int) : Rat) = (B : Rat) := rfl
    rw [hcast]; grind
  have hinv_pos : (0 : Real0) < OrderedNatInvRing.invNat (K + 1) := by
    change ofRat0 0 < ofRat0 ((1 : Rat) / ((K + 1 : Nat) : Rat))
    rw [ofRat0_lt_iff]; exact rat_inv_pos_nat K
  rcases real0_lt_trichotomy 0 c with hc_pos | h0 | hc_neg
  · have h1 := OrderedIntRing.mul_lt_mul_of_pos_left a.1 hc_pos
    have h2 := OrderedIntRing.mul_lt_mul_of_pos_left a.2 hc_pos
    have h3 : c * OrderedNatInvRing.invNat (K + 1) < OrderedNatInvRing.invNat (k + 1) := by
      rw [← hBeq, OrderedIntRing.mul_comm c, OrderedIntRing.mul_comm (ofNat B)]
      exact OrderedIntRing.mul_lt_mul_of_pos_left hc_hi hinv_pos
    rw [mul_neg] at h1
    exact ⟨real0_lt_trans (neg_lt_negR h3) h1, real0_lt_trans h2 h3⟩
  · rw [← h0, zero_mul]
    have hp : (0 : Real0) < OrderedNatInvRing.invNat (k + 1) := by
      change ofRat0 0 < ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat))
      rw [ofRat0_lt_iff]; exact rat_inv_pos_nat k
    exact ⟨by have := neg_lt_negR hp; rw [show -(0 : Real0) = 0 from by
      have h := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h; exact h] at this; exact this, hp⟩
  · have hnc_pos : (0 : Real0) < -c := real0_neg_pos_of_neg hc_neg
    have hnc_lt : -c < ofNat B := by have := neg_lt_negR hc_lo; rw [neg_negR] at this; exact this
    have h1 := OrderedIntRing.mul_lt_mul_of_pos_left a.1 hnc_pos
    have h2 := OrderedIntRing.mul_lt_mul_of_pos_left a.2 hnc_pos
    have h3 : (-c) * OrderedNatInvRing.invNat (K + 1) < OrderedNatInvRing.invNat (k + 1) := by
      rw [← hBeq, OrderedIntRing.mul_comm (-c), OrderedIntRing.mul_comm (ofNat B)]
      exact OrderedIntRing.mul_lt_mul_of_pos_left hnc_lt hinv_pos
    rw [neg_mul, mul_neg, neg_negR] at h1
    rw [neg_mul] at h2
    have hlo := neg_lt_negR (real0_lt_trans h2 h3)
    rw [neg_negR] at hlo
    have hhi' : c * (s n - L) < OrderedNatInvRing.invNat (k + 1) := by
      have h1b := OrderedIntRing.mul_lt_mul_of_pos_left a.1 hnc_pos
      rw [mul_neg, neg_mul, neg_mul, neg_negR] at h1b
      have h1c := neg_lt_negR h1b
      rw [neg_negR, ← neg_mul] at h1c
      exact real0_lt_trans h1c h3
    exact ⟨hlo, hhi'⟩

theorem isLimitR_le_of_le {s t : Nat → Real0} {L1 L2 : Real0}
    (hs : IsLimitR s L1) (ht : IsLimitR t L2) (hle : ∀ n, s n ≤ t n) : L1 ≤ L2 := by
  intro hlt
  have hpos : (0 : Real0) < L1 - L2 := sub_pos_iffR.mpr hlt
  obtain ⟨k, hk⟩ := real0_invNat_lt_of_pos hpos
  obtain ⟨N1, hN1⟩ := hs (2 * k + 1)
  obtain ⟨N2, hN2⟩ := ht (2 * k + 1)
  let n := max N1 N2
  have a1 := (hN1 n (Nat.le_max_left _ _)).1
  have a2 := (hN2 n (Nat.le_max_right _ _)).2
  have htn_lt_sn : t n < s n := by
    have hsum : (t n - L2) + (L1 - s n) < L1 - L2 := by
      have hL1 : L1 - s n < OrderedNatInvRing.invNat (2 * k + 2) := by
        have := neg_lt_negR a1; rw [neg_negR] at this
        have heq : -(s n - L1) = L1 - s n := by
          rw [OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]; rfl
        rw [heq] at this; exact this
      have hsum1 := add_lt_addR a2 hL1
      rw [invNat_half_add k] at hsum1
      exact real0_lt_trans hsum1 hk
    have hdiff_pos : (0 : Real0) < s n - t n := by
      have h1 := real0_add_lt_add_left (x := -(t n - L2) + -(L1 - s n)) hsum
      have hL : (-(t n - L2) + -(L1 - s n)) + ((t n - L2) + (L1 - s n)) = 0 := by
        rw [← neg_add_eqR, OrderedIntRing.add_comm, OrderedIntRing.add_neg_cancel]
      have hR : (-(t n - L2) + -(L1 - s n)) + (L1 - L2) = s n - t n := by
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
            neg_add_eqR, neg_add_eqR, neg_negR, neg_negR]
        calc (-t n + L2 + (-L1 + s n)) + (L1 + -L2)
            = (-t n + s n) + ((L2 + -L2) + (-L1 + L1)) := by
                have hc1 : (-t n + L2) + (-L1 + s n) = (-t n + s n) + (L2 + -L1) := by
                  rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc L2 (-L1) (s n),
                      OrderedIntRing.add_comm (L2 + -L1) (s n), ← OrderedIntRing.add_assoc]
                rw [hc1, OrderedIntRing.add_assoc]
                congr 1
                calc (L2 + -L1) + (L1 + -L2)
                    = L2 + ((-L1 + L1) + -L2) := by
                        rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc (-L1) L1 (-L2)]
                  _ = L2 + (-L2 + (-L1 + L1)) := by rw [OrderedIntRing.add_comm (-L1 + L1) (-L2)]
                  _ = (L2 + -L2) + (-L1 + L1) := (OrderedIntRing.add_assoc _ _ _).symm
          _ = (-t n + s n) + (0 + 0) := by
                rw [OrderedIntRing.add_neg_cancel, OrderedIntRing.add_comm (-L1) L1, OrderedIntRing.add_neg_cancel]
          _ = s n + -t n := by rw [add_zero, add_zero, OrderedIntRing.add_comm]
      rw [hL, hR] at h1; exact h1
    exact sub_pos_iffR.mp hdiff_pos
  exact hle n htn_lt_sn

theorem isLimitR_of_tail_bound {s : Nat → Real0} {L : Real0}
    (h : ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n →
      -(OrderedNatInvRing.invNat (k + 1) : Real0) ≤ s n - L ∧
      s n - L ≤ OrderedNatInvRing.invNat (k + 1)) : IsLimitR s L := by
  intro k
  obtain ⟨N, hN⟩ := h (k + 1)
  refine ⟨N, fun n hn => ?_⟩
  have a := hN n hn
  have hlt : (OrderedNatInvRing.invNat (k + 2) : Real0) < OrderedNatInvRing.invNat (k + 1) := by
    change ofRat0 ((1 : Rat) / ((k + 2 : Nat) : Rat)) < ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat))
    rw [ofRat0_lt_iff]
    have h1 : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos' (by omega)
    have h2 : (0 : Rat) < ((k + 2 : Nat) : Rat) := rat_natCast_pos' (by omega)
    have hne1 : ((k + 1 : Nat) : Rat) ≠ 0 := by grind
    have hne2 : ((k + 2 : Nat) : Rat) ≠ 0 := by grind
    have h2eq : ((k + 2 : Nat) : Rat) = ((k + 1 : Nat) : Rat) + 1 := by
      rw [show k + 2 = (k + 1) + 1 by omega, Rat.natCast_add]; simp
    have hlt_den : ((k + 1 : Nat) : Rat) < ((k + 2 : Nat) : Rat) := (rat_natCast_lt (k + 1) (k + 2)).mpr (by omega)
    have hsub := ratDivPos (by grind : (0 : Rat) < ((k + 2 : Nat) : Rat) - ((k + 1 : Nat) : Rat)) (Rat.mul_pos h1 h2)
    have hdiff_eq : (1 : Rat) / ((k + 1 : Nat) : Rat) - (1 : Rat) / ((k + 2 : Nat) : Rat) =
        (((k + 2 : Nat) : Rat) - ((k + 1 : Nat) : Rat)) / (((k + 1 : Nat) : Rat) * ((k + 2 : Nat) : Rat)) := by grind
    grind
  exact ⟨lt_of_lt_of_leR (neg_lt_negR hlt) a.1, lt_of_le_of_ltR a.2 hlt⟩

theorem isLimitR_of_subseq {s : Nat → Real0} {L : Real0} (hs : IsCauchyR s)
    (φ : Nat → Nat) (hφ : ∀ M N : Nat, ∃ m : Nat, M ≤ m ∧ N ≤ φ m)
    (hsub : IsLimitR (fun m => s (φ m)) L) : IsLimitR s L := by
  intro k
  obtain ⟨N1, hN1⟩ := hs (2 * k + 1)
  obtain ⟨M2, hM2⟩ := hsub (2 * k + 1)
  obtain ⟨m0, hm0_ge, hφ_ge⟩ := hφ M2 N1
  refine ⟨N1, fun n hn => ?_⟩
  have h1 := hN1 n (φ m0) hn hφ_ge
  have h2 := hM2 m0 hm0_ge
  have hdec : s n - L = (s n - s (φ m0)) + (s (φ m0) - L) := (sub_add_subR _ _ _).symm
  rw [hdec, ← invNat_half_add k]
  exact ⟨by rw [neg_add_eqR]; exact add_lt_addR h1.1 h2.1, add_lt_addR h1.2 h2.2⟩

theorem isLimitR_subseq {s : Nat → Real0} {L : Real0} (h : IsLimitR s L)
    (φ : Nat → Nat) (hφ : ∀ N : Nat, ∃ M : Nat, ∀ m, M ≤ m → N ≤ φ m) :
    IsLimitR (fun m => s (φ m)) L := by
  intro k
  obtain ⟨N, hN⟩ := h k
  obtain ⟨M, hM⟩ := hφ N
  exact ⟨M, fun m hm => hN (φ m) (hM m hm)⟩

theorem isLimitR_of_isLimitF {a : Nat → Rat} {L : Real0} (h : IsLimitF a L) :
    IsLimitR (fun n => ofRat0 (a n)) L := by
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have a1 := hN n hn
  rw [ofRat_eq_ofRat0] at a1
  exact a1

theorem isLimitR_congr {s t : Nat → Real0} {L : Real0} (h : ∀ n, s n = t n) (hs : IsLimitR s L) :
    IsLimitR t L := by
  intro k
  obtain ⟨N, hN⟩ := hs k
  exact ⟨N, fun n hn => by rw [← h n]; exact hN n hn⟩

theorem isCauchyR_of_isLimitR {s : Nat → Real0} {L : Real0} (h : IsLimitR s L) : IsCauchyR s := by
  intro k
  obtain ⟨N, hN⟩ := h (2 * k + 1)
  refine ⟨N, fun m n hm hn => ?_⟩
  have am := hN m hm
  have an := hN n hn
  have hneg : L - s n < OrderedNatInvRing.invNat (2 * k + 2) ∧
      -(OrderedNatInvRing.invNat (2 * k + 2) : Real0) < L - s n := by
    have heq : -(s n - L) = L - s n := by
      rw [OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]; rfl
    exact ⟨by have := neg_lt_negR an.1; rw [neg_negR, heq] at this; exact this,
           by have := neg_lt_negR an.2; rw [heq] at this; exact this⟩
  have hdec : s m - s n = (s m - L) + (L - s n) := (sub_add_subR _ _ _).symm
  rw [hdec, ← invNat_half_add k]
  exact ⟨by rw [neg_add_eqR]; exact add_lt_addR am.1 hneg.2, add_lt_addR am.2 hneg.1⟩

/-- **Theorem 28.1e (Monotone Bounded Convergence — Increasing)**:
    Any monotone increasing, upper-bounded sequence in `Real0` is Cauchy (hence converges!). -/
theorem monotone_inc_isCauchyR {s : Nat → Real0} {U : Real0}
    (hmono : ∀ m n : Nat, m ≤ n → s m ≤ s n)
    (hbd : ∀ n : Nat, s n ≤ U) : IsCauchyR s := by
  intro k
  apply Classical.byContradiction
  intro hno
  have hjump : ∀ N : Nat, ∃ n : Nat, N ≤ n ∧
      (OrderedNatInvRing.invNat (k + 1) : Real0) ≤ s n - s N := by
    intro N
    apply Classical.byContradiction
    intro hnoN
    apply hno
    refine ⟨N, fun m n hm hn => ?_⟩
    have hm_lt : s m - s N < OrderedNatInvRing.invNat (k + 1) := by
      rcases real0_lt_trichotomy (s m - s N) (OrderedNatInvRing.invNat (k + 1)) with hlt | heq | hgt
      · exact hlt
      · exfalso; apply hnoN; exact ⟨m, hm, by rw [heq]; exact le_reflR _⟩
      · exfalso; apply hnoN; exact ⟨m, hm, le_of_ltR hgt⟩
    have hn_lt : s n - s N < OrderedNatInvRing.invNat (k + 1) := by
      rcases real0_lt_trichotomy (s n - s N) (OrderedNatInvRing.invNat (k + 1)) with hlt | heq | hgt
      · exact hlt
      · exfalso; apply hnoN; exact ⟨n, hn, by rw [heq]; exact le_reflR _⟩
      · exfalso; apply hnoN; exact ⟨n, hn, le_of_ltR hgt⟩
    have hm_ge : (0 : Real0) ≤ s m - s N := sub_nonneg_iffR.mpr (hmono N m hm)
    have hn_ge : (0 : Real0) ≤ s n - s N := sub_nonneg_iffR.mpr (hmono N n hn)
    have hdec : s m - s n = (s m - s N) - (s n - s N) := sub_sub_subR (s m) (s n) (s N)
    rw [hdec]
    constructor
    · have h1 : -(OrderedNatInvRing.invNat (k + 1) : Real0) < -(s n - s N) := neg_lt_negR hn_lt
      have h2 : (0 : Real0) + (-(OrderedNatInvRing.invNat (k + 1) : Real0)) < (s m - s N) + -(s n - s N) := by
        rcases real0_lt_trichotomy 0 (s m - s N) with hpos | h0 | hneg
        · exact add_lt_addR hpos h1
        · rw [← h0]; exact real0_add_lt_add_left h1
        · exact absurd hneg hm_ge
      rw [OrderedIntRing.zero_add] at h2; exact h2
    · have h1 : -(s n - s N) ≤ 0 := by
        have := neg_le_negR hn_ge
        rw [show -(0 : Real0) = 0 from by
          have h := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h; exact h] at this
        exact this
      have h2 : (s m - s N) + -(s n - s N) ≤ (s m - s N) + 0 :=
        add_le_addR (le_reflR _) h1
      rw [add_zero] at h2
      exact lt_of_le_of_ltR h2 hm_lt
  -- Inductively climb by `1 / (k + 1)` at each step: `∀ t, ∃ idx, s 0 + t/(k+1) ≤ s idx`
  have hclimb : ∀ t : Nat, ∃ idx : Nat,
      s 0 + ofNat t * OrderedNatInvRing.invNat (k + 1) ≤ s idx := by
    intro t
    induction t with
    | zero =>
      refine ⟨0, ?_⟩
      change s 0 + OrderedIntRing.ofInt 0 * _ ≤ s 0
      rw [OrderedIntRing.ofInt_zero, zero_mul, add_zero]; exact le_reflR _
    | succ t ih =>
      obtain ⟨idx, hidx⟩ := ih
      obtain ⟨idx', _, hstep⟩ := hjump idx
      refine ⟨idx', ?_⟩
      have h1 : s idx + OrderedNatInvRing.invNat (k + 1) ≤ s idx' := by
        have hsum := add_le_addR (le_reflR (s idx)) hstep
        have heq : s idx + (s idx' - s idx) = s idx' := by
          rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_comm (s idx') (-s idx),
              ← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
        rw [heq] at hsum; exact hsum
      have ht1 : (ofNat (t + 1) : Real0) * OrderedNatInvRing.invNat (k + 1) =
          ofNat t * OrderedNatInvRing.invNat (k + 1) + OrderedNatInvRing.invNat (k + 1) := by
        unfold ofNat
        rw [Int.natCast_add, OrderedIntRing.ofInt_add, show ((1 : Nat) : Int) = 1 from rfl,
            OrderedIntRing.ofInt_one, right_distrib, OrderedIntRing.one_mul]
      rw [ht1, ← OrderedIntRing.add_assoc]
      exact le_transR (add_le_addR hidx (le_reflR _)) h1
  obtain ⟨B, hB⟩ := real0_archimedean (U - s 0)
  obtain ⟨idx, hidx⟩ := hclimb (B * (k + 1))
  have hmul : (ofNat (B * (k + 1)) : Real0) * OrderedNatInvRing.invNat (k + 1) = ofNat B := by
    rw [ofNat_mul, OrderedIntRing.mul_assoc, OrderedNatInvRing.mul_invNat (k + 1) (by omega), mul_one]
  rw [hmul] at hidx
  have hU_lt : U < s 0 + ofNat B := by
    have h1 := real0_add_lt_add_left (x := s 0) hB
    have heq : s 0 + (U - s 0) = U := by
      rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_comm U (-s 0),
          ← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
    rw [heq] at h1; exact h1
  exact le_transR (hbd idx) (le_reflR U) (lt_of_lt_of_leR hU_lt hidx)

/-- **Theorem 28.1f (Monotone Bounded Convergence — Decreasing)**:
    Any monotone decreasing, lower-bounded sequence in `Real0` is Cauchy (hence converges!). -/
theorem monotone_dec_isCauchyR {s : Nat → Real0} {L : Real0}
    (hmono : ∀ m n : Nat, m ≤ n → s n ≤ s m)
    (hbd : ∀ n : Nat, L ≤ s n) : IsCauchyR s := by
  have hinc : IsCauchyR (fun n => -s n) :=
    monotone_inc_isCauchyR (U := -L) (fun m n hmn => neg_le_negR (hmono m n hmn))
      (fun n => neg_le_negR (hbd n))
  intro k
  obtain ⟨N, hN⟩ := hinc k
  refine ⟨N, fun m n hm hn => ?_⟩
  have a := hN m n hm hn
  have heq : (-s m) - (-s n) = -(s m - s n) := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_eqR]
  rw [heq] at a
  exact ⟨by have := neg_lt_negR a.2; rw [neg_negR] at this; exact this,
         by have := neg_lt_negR a.1; rw [neg_negR, neg_negR] at this; exact this⟩

/-! ====================================================================================
    SECTION 3: TEXTBOOK LIPSCHITZ RIEMANN INTEGRAL ON `[a, b]` IN `Real0`
    ==================================================================================== -/

/-- Finite sum `∑_{j=0}^{n-1} f j` in `Real0`. -/
def sumR : Nat → (Nat → Real0) → Real0
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

theorem sumR_congr (n : Nat) {f g : Nat → Real0} (h : ∀ j, j < n → f j = g j) :
    sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumR, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem sumR_add (n : Nat) (f g : Nat → Real0) :
    sumR n (fun j => f j + g j) = sumR n f + sumR n g := by
  induction n with
  | zero => simp [sumR, add_zero]
  | succ n ih =>
    simp only [sumR, ih]
    calc (sumR n f + sumR n g) + (f n + g n)
        = sumR n f + ((sumR n g + f n) + g n) := by
            rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc (sumR n g) (f n) (g n)]
      _ = sumR n f + ((f n + sumR n g) + g n) := by rw [OrderedIntRing.add_comm (sumR n g) (f n)]
      _ = (sumR n f + f n) + (sumR n g + g n) := by
            rw [OrderedIntRing.add_assoc (f n) (sumR n g) (g n), ← OrderedIntRing.add_assoc]

theorem sumR_neg (n : Nat) (f : Nat → Real0) :
    sumR n (fun j => -f j) = -sumR n f := by
  induction n with
  | zero =>
    simp only [sumR]
    have h := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h; exact h.symm
  | succ n ih =>
    simp only [sumR, ih, neg_add_eqR]

theorem sumR_sub (n : Nat) (f g : Nat → Real0) :
    sumR n (fun j => f j - g j) = sumR n f - sumR n g := by
  change sumR n (fun j => f j + -g j) = sumR n f + -sumR n g
  rw [sumR_add, sumR_neg]

theorem sumR_mul_left (n : Nat) (c : Real0) (f : Nat → Real0) :
    sumR n (fun j => c * f j) = c * sumR n f := by
  induction n with
  | zero => simp [sumR, mul_zero]
  | succ n ih => simp only [sumR, ih, OrderedIntRing.left_distrib]

theorem sumR_const (n : Nat) (c : Real0) :
    sumR n (fun _ => c) = ofNat n * c := by
  induction n with
  | zero =>
    simp only [sumR]; unfold ofNat; rw [show ((0 : Nat) : Int) = 0 from rfl, OrderedIntRing.ofInt_zero, zero_mul]
  | succ n ih =>
    simp only [sumR, ih]
    unfold ofNat
    rw [Int.natCast_add, OrderedIntRing.ofInt_add, show ((1 : Nat) : Int) = 1 from rfl,
        OrderedIntRing.ofInt_one, right_distrib, OrderedIntRing.one_mul]

theorem sumR_le (n : Nat) {f g : Nat → Real0} (h : ∀ j, j < n → f j ≤ g j) :
    sumR n f ≤ sumR n g := by
  induction n with
  | zero => exact le_reflR 0
  | succ n ih =>
    simp only [sumR]
    exact add_le_addR (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h n (Nat.lt_succ_self n))

theorem sumR_split (a b : Nat) (f : Nat → Real0) :
    sumR (a + b) f = sumR a f + sumR b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumR, add_zero]
  | succ b ih =>
    rw [Nat.add_succ, sumR, ih, sumR, OrderedIntRing.add_assoc]

/-- Double-sum reindexing: `∑_{t=0}^{M*K-1} g t = ∑_{j=0}^{M-1} ∑_{r=0}^{K-1} g (j*K + r)`. -/
theorem sumR_mul_reindex (M K : Nat) (g : Nat → Real0) :
    sumR (M * K) g = sumR M (fun j => sumR K (fun r => g (j * K + r))) := by
  induction M with
  | zero => simp [sumR]
  | succ M ih =>
    rw [Nat.succ_mul, sumR_split (M * K) K g, ih, sumR]

/-- Telescoping sum: `∑_{j=0}^{n-1} (F (j + 1) - F j) = F n - F 0`. -/
theorem sumR_telescope (n : Nat) (F : Nat → Real0) :
    sumR n (fun j => F (j + 1) - F j) = F n - F 0 := by
  induction n with
  | zero =>
    simp only [sumR]
    exact (OrderedIntRing.add_neg_cancel (F 0)).symm
  | succ n ih =>
    simp only [sumR, ih]
    rw [OrderedIntRing.add_comm (F n - F 0), sub_add_subR]

/-- Reversed finite sum: `∑_{j=0}^{n-1} f j = ∑_{j=0}^{n-1} f (n - 1 - j)`. -/
theorem sumR_rev (n : Nat) (f : Nat → Real0) :
    sumR n f = sumR n (fun j => f (n - 1 - j)) := by
  have hhead : ∀ (m : Nat) (g : Nat → Real0),
      sumR (m + 1) g = g 0 + sumR m (fun j => g (j + 1)) := by
    intro m; induction m with
    | zero => intro g; simp [sumR, OrderedIntRing.zero_add, add_zero]
    | succ m ihm =>
      intro g
      change sumR (m + 1) g + g (m + 1) = g 0 + (sumR m (fun j => g (j + 1)) + g (m + 1))
      rw [ihm g, OrderedIntRing.add_assoc]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.add_sub_cancel]
    rw [hhead n (fun j => f (n - j)), Nat.sub_zero]
    change sumR n f + f n = f n + sumR n (fun j => f (n - (j + 1)))
    have hcongr : sumR n (fun j => f (n - (j + 1))) = sumR n (fun j => f (n - 1 - j)) := by
      apply sumR_congr; intro j _
      have : n - (j + 1) = n - 1 - j := by omega
      rw [this]
    rw [hcongr, ← ih, OrderedIntRing.add_comm]

/-- Right-endpoint uniform Riemann sum of `f` on `[a, b]` with `N + 1` equal subintervals. -/
def riemannSum (a b : Rat) (f : Rat → Real0) (N : Nat) : Real0 :=
  ofRat0 ((b - a) / ((N + 1 : Nat) : Rat)) *
    sumR (N + 1) (fun j => f (a + (((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (b - a)))

/-- Lipschitz condition for `f : ℚ → Real0` on `[a, b]` with integer constant `L : ℕ`. -/
def IsLipschitzOn (a b : Rat) (L : Nat) (f : Rat → Real0) : Prop :=
  ∀ x y : Rat, a ≤ x → x ≤ b → a ≤ y → y ≤ b →
    -(ofRat0 ((L : Rat) * ratAbs (x - y))) ≤ f x - f y ∧
    f x - f y ≤ ofRat0 ((L : Rat) * ratAbs (x - y))

theorem isLipschitzOn_of_le {a b : Rat} {L1 L2 : Nat} {f : Rat → Real0}
    (hL : L1 ≤ L2) (hf : IsLipschitzOn a b L1 f) : IsLipschitzOn a b L2 f := by
  intro x y hx1 hx2 hy1 hy2
  have h := hf x y hx1 hx2 hy1 hy2
  have hle : ofRat0 ((L1 : Rat) * ratAbs (x - y)) ≤ ofRat0 ((L2 : Rat) * ratAbs (x - y)) := by
    rw [ofRat0_le_iff]
    have h12 : (L1 : Rat) ≤ (L2 : Rat) := by
      by_cases he : L1 = L2
      · rw [he]; exact Rat.le_refl
      · exact Rat.le_of_lt ((rat_natCast_lt _ _).mpr (by omega))
    exact Rat.mul_le_mul_of_nonneg_right h12 (ratAbs_nonneg _)
  exact ⟨le_transR (neg_le_negR hle) h.1, le_transR h.2 hle⟩

theorem isLipschitzOn_subinterval {a b c d : Rat} {L : Nat} {f : Rat → Real0}
    (hac : a ≤ c) (hdb : d ≤ b) (hf : IsLipschitzOn a b L f) :
    IsLipschitzOn c d L f :=
  fun x y hx1 hx2 hy1 hy2 => hf x y (by grind) (by grind) (by grind) (by grind)

theorem isLipschitzOn_const (a b : Rat) (c : Real0) : IsLipschitzOn a b 0 (fun _ => c) := by
  intro x y _ _ _ _
  have h0 : c - c = 0 := OrderedIntRing.add_neg_cancel c
  have h0r : ofRat0 (((0 : Nat) : Rat) * ratAbs (x - y)) = 0 := by
    change ofRat0 (0 * ratAbs (x - y)) = ofRat0 0; congr 1; grind
  rw [h0, h0r]
  exact ⟨by rw [show -(0 : Real0) = 0 from by
    have h := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h; exact h]; exact le_reflR 0, le_reflR 0⟩

theorem isLipschitzOn_add {a b : Rat} {L1 L2 : Nat} {f g : Rat → Real0}
    (hf : IsLipschitzOn a b L1 f) (hg : IsLipschitzOn a b L2 g) :
    IsLipschitzOn a b (L1 + L2) (fun x => f x + g x) := by
  intro x y hx1 hx2 hy1 hy2
  have af := hf x y hx1 hx2 hy1 hy2
  have ag := hg x y hx1 hx2 hy1 hy2
  have hdec : (f x + g x) - (f y + g y) = (f x - f y) + (g x - g y) := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_eqR]
    calc (f x + g x) + (-f y + -g y)
        = f x + ((g x + -f y) + -g y) := by
            rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc (g x) (-f y) (-g y)]
      _ = f x + ((-f y + g x) + -g y) := by rw [OrderedIntRing.add_comm (g x) (-f y)]
      _ = (f x + -f y) + (g x + -g y) := by
            rw [OrderedIntRing.add_assoc (-f y) (g x) (-g y), ← OrderedIntRing.add_assoc]
  have hsum : ofRat0 (((L1 + L2 : Nat) : Rat) * ratAbs (x - y)) =
      ofRat0 ((L1 : Rat) * ratAbs (x - y)) + ofRat0 ((L2 : Rat) * ratAbs (x - y)) := by
    rw [← ofRat0_add]; congr 1; rw [Rat.natCast_add]; grind
  rw [hdec, hsum]
  exact ⟨by rw [neg_add_eqR]; exact add_le_addR af.1 ag.1, add_le_addR af.2 ag.2⟩

theorem isLipschitzOn_neg {a b : Rat} {L : Nat} {f : Rat → Real0}
    (hf : IsLipschitzOn a b L f) : IsLipschitzOn a b L (fun x => -f x) := by
  intro x y hx1 hx2 hy1 hy2
  have af := hf x y hx1 hx2 hy1 hy2
  have hdec : (-f x) - (-f y) = -(f x - f y) := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_eqR]
  rw [hdec]
  exact ⟨neg_le_negR af.2, by have := neg_le_negR af.1; rw [neg_negR] at this; exact this⟩

theorem isLipschitzOn_sub {a b : Rat} {L1 L2 : Nat} {f g : Rat → Real0}
    (hf : IsLipschitzOn a b L1 f) (hg : IsLipschitzOn a b L2 g) :
    IsLipschitzOn a b (L1 + L2) (fun x => f x - g x) :=
  isLipschitzOn_add hf (isLipschitzOn_neg hg)

theorem isLipschitzOn_mul_left {a b : Rat} {L C : Nat} {c : Real0} {f : Rat → Real0}
    (hc : -(ofNat C : Real0) ≤ c ∧ c ≤ ofNat C)
    (hf : IsLipschitzOn a b L f) : IsLipschitzOn a b (C * L) (fun x => c * f x) := by
  intro x y hx1 hx2 hy1 hy2
  have af := hf x y hx1 hx2 hy1 hy2
  have hdec : c * f x - c * f y = c * (f x - f y) := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.left_distrib, mul_neg]
  have hbd : ofRat0 (((C * L : Nat) : Rat) * ratAbs (x - y)) =
      ofNat C * ofRat0 ((L : Rat) * ratAbs (x - y)) := by
    change ofRat0 (((C * L : Nat) : Rat) * ratAbs (x - y)) =
      ofRat0 ((C : Int) : Rat) * ofRat0 ((L : Rat) * ratAbs (x - y))
    rw [← ofRat0_mul]; congr 1
    rw [Rat.natCast_mul]; have hcast : ((C : Int) : Rat) = (C : Rat) := rfl; rw [hcast]; grind
  have hnonneg : (0 : Real0) ≤ ofRat0 ((L : Rat) * ratAbs (x - y)) := by
    change ofRat0 0 ≤ ofRat0 ((L : Rat) * ratAbs (x - y))
    rw [ofRat0_le_iff]; exact Rat.mul_nonneg (rat_natCast_nonneg' L) (ratAbs_nonneg _)
  rw [hdec, hbd]
  rcases real0_lt_trichotomy 0 c with hc_pos | h0 | hc_neg
  · have h1 := mul_le_mul_of_nonneg_leftR af.1 (le_of_ltR hc_pos)
    have h2 := mul_le_mul_of_nonneg_leftR af.2 (le_of_ltR hc_pos)
    have h3 := mul_le_mul_of_nonneg_rightR hc.2 hnonneg
    rw [mul_neg] at h1
    exact ⟨le_transR (neg_le_negR h3) h1, le_transR h2 h3⟩
  · rw [← h0, zero_mul]
    have h0le : (0 : Real0) ≤ ofNat C * ofRat0 ((L : Rat) * ratAbs (x - y)) :=
      mul_nonnegR (by change ofRat0 0 ≤ ofRat0 ((C : Int) : Rat); rw [ofRat0_le_iff]; exact rat_natCast_nonneg' C) hnonneg
    exact ⟨by have := neg_le_negR h0le; rw [show -(0 : Real0) = 0 from by
      have h := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h; exact h] at this; exact this, h0le⟩
  · have hnc_nonneg : (0 : Real0) ≤ -c := le_of_ltR (real0_neg_pos_of_neg hc_neg)
    have hnc_le : -c ≤ ofNat C := by have := neg_le_negR hc.1; rw [neg_negR] at this; exact this
    have h1 := mul_le_mul_of_nonneg_leftR af.1 hnc_nonneg
    have h2 := mul_le_mul_of_nonneg_leftR af.2 hnc_nonneg
    have h3 := mul_le_mul_of_nonneg_rightR hnc_le hnonneg
    rw [neg_mul, mul_neg] at h1
    rw [neg_mul] at h2
    have hlo : -(ofNat C * ofRat0 ((L : Rat) * ratAbs (x - y))) ≤ c * (f x - f y) := by
      have := neg_le_negR (le_transR h2 h3); rw [neg_negR] at this; exact this
    have hhi : c * (f x - f y) ≤ ofNat C * ofRat0 ((L : Rat) * ratAbs (x - y)) := by
      have h1b := mul_le_mul_of_nonneg_leftR af.1 hnc_nonneg
      rw [mul_neg, neg_mul, neg_mul, neg_negR] at h1b
      have h1c := neg_le_negR h1b
      rw [neg_negR, ← neg_mul] at h1c
      exact le_transR h1c h3
    exact ⟨hlo, hhi⟩

/-- Product of two bounded Lipschitz functions is Lipschitz! -/
theorem isLipschitzOn_mul {a b : Rat} {Lf Lg Cf Cg : Nat} {f g : Rat → Real0}
    (hfb : ∀ x, a ≤ x → x ≤ b → -(ofNat Cf : Real0) ≤ f x ∧ f x ≤ ofNat Cf)
    (hgb : ∀ x, a ≤ x → x ≤ b → -(ofNat Cg : Real0) ≤ g x ∧ g x ≤ ofNat Cg)
    (hf : IsLipschitzOn a b Lf f) (hg : IsLipschitzOn a b Lg g) :
    IsLipschitzOn a b (Cf * Lg + Cg * Lf) (fun x => f x * g x) := by
  intro x y hx1 hx2 hy1 hy2
  have hdec : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.left_distrib, OrderedIntRing.left_distrib, mul_neg, mul_neg]
    calc f x * g x + -(f y * g y)
        = f x * g x + ((-(f x * g y) + f x * g y) + -(f y * g y)) := by
            rw [OrderedIntRing.add_comm (-(f x * g y)), OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
      _ = (f x * g x + -(f x * g y)) + (g y * f x + -(g y * f y)) := by
            calc f x * g x + ((-(f x * g y) + f x * g y) + -(f y * g y))
                = f x * g x + (-(f x * g y) + (f x * g y + -(f y * g y))) := by
                    rw [OrderedIntRing.add_assoc (-(f x * g y))]
              _ = (f x * g x + -(f x * g y)) + (f x * g y + -(f y * g y)) :=
                    (OrderedIntRing.add_assoc _ _ _).symm
              _ = (f x * g x + -(f x * g y)) + (g y * f x + -(g y * f y)) := by
                    rw [OrderedIntRing.mul_comm (f x) (g y), OrderedIntRing.mul_comm (f y) (g y)]
  have h1 := isLipschitzOn_mul_left (c := f x) (hfb x hx1 hx2) hg x y hx1 hx2 hy1 hy2
  have h2 := isLipschitzOn_mul_left (c := g y) (hgb y hy1 hy2) hf x y hx1 hx2 hy1 hy2
  have h1' : -(ofRat0 (((Cf * Lg : Nat) : Rat) * ratAbs (x - y))) ≤ f x * (g x - g y) ∧
      f x * (g x - g y) ≤ ofRat0 (((Cf * Lg : Nat) : Rat) * ratAbs (x - y)) := by
    have : f x * g x - f x * g y = f x * (g x - g y) := by
      rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.left_distrib, mul_neg]
    rw [← this]; exact h1
  have h2' : -(ofRat0 (((Cg * Lf : Nat) : Rat) * ratAbs (x - y))) ≤ g y * (f x - f y) ∧
      g y * (f x - f y) ≤ ofRat0 (((Cg * Lf : Nat) : Rat) * ratAbs (x - y)) := by
    have : g y * f x - g y * f y = g y * (f x - f y) := by
      rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.left_distrib, mul_neg]
    rw [← this]; exact h2
  have hsum : ofRat0 (((Cf * Lg + Cg * Lf : Nat) : Rat) * ratAbs (x - y)) =
      ofRat0 (((Cf * Lg : Nat) : Rat) * ratAbs (x - y)) +
      ofRat0 (((Cg * Lf : Nat) : Rat) * ratAbs (x - y)) := by
    rw [← ofRat0_add]; congr 1; rw [Rat.natCast_add]; grind
  rw [hdec, hsum]
  exact ⟨by rw [neg_add_eqR]; exact add_le_addR h1'.1 h2'.1, add_le_addR h1'.2 h2'.2⟩

/-- Core common-refinement bound: `|R_M(f) - R_{(M+1)(K+1)-1}(f)| ≤ L (b - a)^2 / (M + 1)`. -/
theorem riemannSum_refinement_bound (a b : Rat) (f : Rat → Real0) (L : Nat)
    (hab : a ≤ b) (hf : IsLipschitzOn a b L f) (M K : Nat) :
    -(ofRat0 ((L : Rat) * (b - a) * (b - a) / ((M + 1 : Nat) : Rat))) ≤
      riemannSum a b f M - riemannSum a b f ((M + 1) * (K + 1) - 1) ∧
    riemannSum a b f M - riemannSum a b f ((M + 1) * (K + 1) - 1) ≤
      ofRat0 ((L : Rat) * (b - a) * (b - a) / ((M + 1 : Nat) : Rat)) := by
  let M1 := M + 1
  let K1 := K + 1
  let MK := M1 * K1 - 1
  have hMK1 : MK + 1 = M1 * K1 := by
    have := Nat.mul_pos (by omega : 0 < M1) (by omega : 0 < K1); omega
  unfold riemannSum
  rw [hMK1, sumR_mul_reindex M1 K1]
  have hM1_pos : (0 : Rat) < (M1 : Rat) := rat_natCast_pos' (by omega)
  have hK1_pos : (0 : Rat) < (K1 : Rat) := rat_natCast_pos' (by omega)
  have hMK_pos : (0 : Rat) < ((M1 * K1 : Nat) : Rat) := rat_natCast_pos' (Nat.mul_pos (by omega) (by omega))
  have hstep_rel : ofRat0 ((b - a) / (M1 : Rat)) = ofRat0 ((b - a) / ((M1 * K1 : Nat) : Rat)) * ofNat K1 := by
    change ofRat0 ((b - a) / (M1 : Rat)) = ofRat0 ((b - a) / ((M1 * K1 : Nat) : Rat)) * ofRat0 ((K1 : Int) : Rat)
    rw [← ofRat0_mul]; congr 1
    rw [Rat.natCast_mul]
    have hneM : (M1 : Rat) ≠ 0 := by grind
    have hneK : (K1 : Rat) ≠ 0 := by grind
    have hcast : ((K1 : Int) : Rat) = (K1 : Rat) := rfl
    rw [hcast]; grind
  have hL_rew : ofRat0 ((b - a) / (M1 : Rat)) *
      sumR M1 (fun j => f (a + (((j + 1 : Nat) : Rat) / (M1 : Rat)) * (b - a))) =
      ofRat0 ((b - a) / ((M1 * K1 : Nat) : Rat)) *
      sumR M1 (fun j => sumR K1 (fun _ => f (a + (((j + 1 : Nat) : Rat) / (M1 : Rat)) * (b - a)))) := by
    rw [hstep_rel, OrderedIntRing.mul_assoc]
    congr 1
    rw [← sumR_mul_left]
    apply sumR_congr; intro j _
    rw [sumR_const]
  rw [hL_rew]
  have hdiff : ofRat0 ((b - a) / ((M1 * K1 : Nat) : Rat)) *
        sumR M1 (fun j => sumR K1 (fun _ => f (a + (((j + 1 : Nat) : Rat) / (M1 : Rat)) * (b - a)))) -
      ofRat0 ((b - a) / ((M1 * K1 : Nat) : Rat)) *
        sumR M1 (fun j => sumR K1 (fun r => f (a + (((j * K1 + r + 1 : Nat) : Rat) / ((M1 * K1 : Nat) : Rat)) * (b - a)))) =
      ofRat0 ((b - a) / ((M1 * K1 : Nat) : Rat)) *
        sumR M1 (fun j => sumR K1 (fun r =>
          f (a + (((j + 1 : Nat) : Rat) / (M1 : Rat)) * (b - a)) -
          f (a + (((j * K1 + r + 1 : Nat) : Rat) / ((M1 * K1 : Nat) : Rat)) * (b - a)))) := by
    rw [OrderedIntRing.sub_eq_add_neg, ← mul_neg, ← OrderedIntRing.left_distrib]
    congr 1
    rw [← OrderedIntRing.sub_eq_add_neg, ← sumR_sub]
    apply sumR_congr; intro j _
    rw [← sumR_sub]
  rw [hdiff]
  let termBound := ofRat0 ((L : Rat) * ((b - a) / (M1 : Rat)))
  have hinner : ∀ j, j < M1 → ∀ r, r < K1 →
      -termBound ≤
        f (a + (((j + 1 : Nat) : Rat) / (M1 : Rat)) * (b - a)) -
        f (a + (((j * K1 + r + 1 : Nat) : Rat) / ((M1 * K1 : Nat) : Rat)) * (b - a)) ∧
      f (a + (((j + 1 : Nat) : Rat) / (M1 : Rat)) * (b - a)) -
        f (a + (((j * K1 + r + 1 : Nat) : Rat) / ((M1 * K1 : Nat) : Rat)) * (b - a)) ≤ termBound := by
    intro j hj r hr
    let x := a + (((j + 1 : Nat) : Rat) / (M1 : Rat)) * (b - a)
    let y := a + (((j * K1 + r + 1 : Nat) : Rat) / ((M1 * K1 : Nat) : Rat)) * (b - a)
    have hfrac_x_nonneg : (0 : Rat) ≤ ((j + 1 : Nat) : Rat) / (M1 : Rat) :=
      ratDivNonneg (rat_natCast_nonneg' _) hM1_pos
    have hfrac_x_le1 : ((j + 1 : Nat) : Rat) / (M1 : Rat) ≤ 1 := by
      have hj1 : ((j + 1 : Nat) : Rat) ≤ (M1 : Rat) := by
        by_cases he : j + 1 = M1
        · rw [he]; exact Rat.le_refl
        · exact Rat.le_of_lt ((rat_natCast_lt _ _).mpr (by omega))
      have hne : (M1 : Rat) ≠ 0 := by grind
      have h1 := rat_div_le_div_of_pos_right hj1 hM1_pos
      have h2 : (M1 : Rat) / (M1 : Rat) = 1 := by grind
      grind
    have hfrac_y_nonneg : (0 : Rat) ≤ ((j * K1 + r + 1 : Nat) : Rat) / ((M1 * K1 : Nat) : Rat) :=
      ratDivNonneg (rat_natCast_nonneg' _) hMK_pos
    have hfrac_y_le1 : ((j * K1 + r + 1 : Nat) : Rat) / ((M1 * K1 : Nat) : Rat) ≤ 1 := by
      have hle_nat : j * K1 + r + 1 ≤ M1 * K1 := by
        have h1 : (j + 1) * K1 ≤ M1 * K1 := Nat.mul_le_mul_right K1 (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hle_rat : ((j * K1 + r + 1 : Nat) : Rat) ≤ ((M1 * K1 : Nat) : Rat) := by
        by_cases he : j * K1 + r + 1 = M1 * K1
        · rw [he]; exact Rat.le_refl
        · exact Rat.le_of_lt ((rat_natCast_lt _ _).mpr (by omega))
      have hne : ((M1 * K1 : Nat) : Rat) ≠ 0 := by grind
      have h1 := rat_div_le_div_of_pos_right hle_rat hMK_pos
      have h2 : ((M1 * K1 : Nat) : Rat) / ((M1 * K1 : Nat) : Rat) = 1 := by grind
      grind
    have hx1 : a ≤ x := by
      have := Rat.mul_nonneg hfrac_x_nonneg (by grind : 0 ≤ b - a); grind
    have hx2 : x ≤ b := by
      have := Rat.mul_le_mul_of_nonneg_right hfrac_x_le1 (by grind : 0 ≤ b - a); grind
    have hy1 : a ≤ y := by
      have := Rat.mul_nonneg hfrac_y_nonneg (by grind : 0 ≤ b - a); grind
    have hy2 : y ≤ b := by
      have := Rat.mul_le_mul_of_nonneg_right hfrac_y_le1 (by grind : 0 ≤ b - a); grind
    have hlip := hf x y hx1 hx2 hy1 hy2
    have hdist : ratAbs (x - y) ≤ (b - a) / (M1 : Rat) := by
      have hneM : (M1 : Rat) ≠ 0 := by grind
      have hneK : (K1 : Rat) ≠ 0 := by grind
      have hxy : x - y = (((K1 - 1 - r : Nat) : Rat) / ((M1 * K1 : Nat) : Rat)) * (b - a) := by
        have hnum : (j + 1) * K1 = (j * K1 + r + 1) + (K1 - 1 - r) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hnumR : (((j + 1 : Nat) : Rat) * (K1 : Rat)) =
            ((j * K1 + r + 1 : Nat) : Rat) + ((K1 - 1 - r : Nat) : Rat) := by
          rw [← Rat.natCast_mul, hnum, Rat.natCast_add]
        have hMK_eq : ((M1 * K1 : Nat) : Rat) = (M1 : Rat) * (K1 : Rat) := Rat.natCast_mul M1 K1
        change (a + (((j + 1 : Nat) : Rat) / (M1 : Rat)) * (b - a)) -
          (a + (((j * K1 + r + 1 : Nat) : Rat) / ((M1 * K1 : Nat) : Rat)) * (b - a)) = _
        rw [hMK_eq] at ⊢
        grind
      rw [hxy]
      have hcoeff_nonneg : (0 : Rat) ≤ ((K1 - 1 - r : Nat) : Rat) / ((M1 * K1 : Nat) : Rat) :=
        ratDivNonneg (rat_natCast_nonneg' _) hMK_pos
      rw [ratAbs_of_nonneg (Rat.mul_nonneg hcoeff_nonneg (by grind : 0 ≤ b - a))]
      have hcoeff_le : ((K1 - 1 - r : Nat) : Rat) / ((M1 * K1 : Nat) : Rat) ≤ (1 : Rat) / (M1 : Rat) := by
        have hle_nat : K1 - 1 - r ≤ K1 := by omega
        have hle_rat : ((K1 - 1 - r : Nat) : Rat) ≤ (K1 : Rat) := by
          by_cases he : K1 - 1 - r = K1
          · rw [he]; exact Rat.le_refl
          · exact Rat.le_of_lt ((rat_natCast_lt _ _).mpr (by omega))
        have h1 := rat_div_le_div_of_pos_right hle_rat hMK_pos
        have hMK_eq : ((M1 * K1 : Nat) : Rat) = (M1 : Rat) * (K1 : Rat) := Rat.natCast_mul M1 K1
        rw [hMK_eq] at h1
        have h2 : (K1 : Rat) / ((M1 : Rat) * (K1 : Rat)) = (1 : Rat) / (M1 : Rat) := by grind
        grind
      have h3 := Rat.mul_le_mul_of_nonneg_right hcoeff_le (by grind : 0 ≤ b - a)
      grind
    have hLmul : ofRat0 ((L : Rat) * ratAbs (x - y)) ≤ termBound := by
      rw [ofRat0_le_iff]
      exact Rat.mul_le_mul_of_nonneg_left hdist (rat_natCast_nonneg' L)
    exact ⟨le_transR (neg_le_negR hLmul) hlip.1, le_transR hlip.2 hLmul⟩
  have hsum_hi : sumR M1 (fun j => sumR K1 (fun r =>
      f (a + (((j + 1 : Nat) : Rat) / (M1 : Rat)) * (b - a)) -
      f (a + (((j * K1 + r + 1 : Nat) : Rat) / ((M1 * K1 : Nat) : Rat)) * (b - a)))) ≤
      ofNat (M1 * K1) * termBound := by
    have h1 : sumR M1 (fun j => sumR K1 (fun r =>
        f (a + (((j + 1 : Nat) : Rat) / (M1 : Rat)) * (b - a)) -
        f (a + (((j * K1 + r + 1 : Nat) : Rat) / ((M1 * K1 : Nat) : Rat)) * (b - a)))) ≤
        sumR M1 (fun _ => sumR K1 (fun _ => termBound)) :=
      sumR_le M1 (fun j hj => sumR_le K1 (fun r hr => (hinner j hj r hr).2))
    have h2 : sumR M1 (fun _ => sumR K1 (fun _ => termBound)) = ofNat (M1 * K1) * termBound := by
      rw [sumR_const, sumR_const, ← OrderedIntRing.mul_assoc, ← ofNat_mul]
    rw [← h2]; exact h1
  have hsum_lo : -(ofNat (M1 * K1) * termBound) ≤
      sumR M1 (fun j => sumR K1 (fun r =>
        f (a + (((j + 1 : Nat) : Rat) / (M1 : Rat)) * (b - a)) -
        f (a + (((j * K1 + r + 1 : Nat) : Rat) / ((M1 * K1 : Nat) : Rat)) * (b - a)))) := by
    have h1 : sumR M1 (fun _ => sumR K1 (fun _ => -termBound)) ≤
        sumR M1 (fun j => sumR K1 (fun r =>
          f (a + (((j + 1 : Nat) : Rat) / (M1 : Rat)) * (b - a)) -
          f (a + (((j * K1 + r + 1 : Nat) : Rat) / ((M1 * K1 : Nat) : Rat)) * (b - a)))) :=
      sumR_le M1 (fun j hj => sumR_le K1 (fun r hr => (hinner j hj r hr).1))
    have h2 : sumR M1 (fun _ => sumR K1 (fun _ => -termBound)) = -(ofNat (M1 * K1) * termBound) := by
      rw [sumR_const, sumR_const, ← OrderedIntRing.mul_assoc, ← ofNat_mul, mul_neg]
    rw [← h2]; exact h1
  have hstep_nonneg : (0 : Real0) ≤ ofRat0 ((b - a) / ((M1 * K1 : Nat) : Rat)) := by
    change ofRat0 0 ≤ ofRat0 ((b - a) / ((M1 * K1 : Nat) : Rat))
    rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) hMK_pos
  have hprod_eq : ofRat0 ((b - a) / ((M1 * K1 : Nat) : Rat)) * (ofNat (M1 * K1) * termBound) =
      ofRat0 ((L : Rat) * (b - a) * (b - a) / (M1 : Rat)) := by
    change ofRat0 ((b - a) / ((M1 * K1 : Nat) : Rat)) *
      (ofRat0 (((M1 * K1 : Nat) : Int) : Rat) * ofRat0 ((L : Rat) * ((b - a) / (M1 : Rat)))) = _
    rw [← ofRat0_mul, ← ofRat0_mul]
    congr 1
    have hne : ((M1 * K1 : Nat) : Rat) ≠ 0 := by grind
    have hneM : (M1 : Rat) ≠ 0 := by grind
    have hcast : (((M1 * K1 : Nat) : Int) : Rat) = ((M1 * K1 : Nat) : Rat) := rfl
    rw [hcast]; grind
  constructor
  · have h := mul_le_mul_of_nonneg_leftR hsum_lo hstep_nonneg
    rw [mul_neg, hprod_eq] at h; exact h
  · have h := mul_le_mul_of_nonneg_leftR hsum_hi hstep_nonneg
    rw [hprod_eq] at h; exact h

/-- **Theorem 28.2a (Convergence of Uniform Riemann Sums for Every Lipschitz Function)**:
    If `f` is `L`-Lipschitz on `[a, b]` (`a ≤ b`), then `riemannSum a b f` is Cauchy in `Real0`. -/
theorem riemannSum_isCauchyR (a b : Rat) (f : Rat → Real0) (L : Nat)
    (hab : a ≤ b) (hf : IsLipschitzOn a b L f) : IsCauchyR (riemannSum a b f) := by
  intro k
  obtain ⟨B, hB⟩ := rat_exists_nat_gt ((L : Rat) * (b - a) * (b - a))
  let N := 2 * (B + 1) * (k + 1)
  refine ⟨N, fun m n hm hn => ?_⟩
  have hm_ref := riemannSum_refinement_bound a b f L hab hf m n
  have hn_ref := riemannSum_refinement_bound a b f L hab hf n m
  have hcomm_idx : (m + 1) * (n + 1) - 1 = (n + 1) * (m + 1) - 1 := by rw [Nat.mul_comm]
  rw [← hcomm_idx] at hn_ref
  have hdec : riemannSum a b f m - riemannSum a b f n =
      (riemannSum a b f m - riemannSum a b f ((m + 1) * (n + 1) - 1)) -
      (riemannSum a b f n - riemannSum a b f ((m + 1) * (n + 1) - 1)) :=
    sub_sub_subR _ _ _
  have hbound_small : ∀ t : Nat, N ≤ t →
      ofRat0 ((L : Rat) * (b - a) * (b - a) / ((t + 1 : Nat) : Rat)) <
      OrderedNatInvRing.invNat (2 * k + 2) := by
    intro t ht
    change ofRat0 ((L : Rat) * (b - a) * (b - a) / ((t + 1 : Nat) : Rat)) <
      ofRat0 ((1 : Rat) / ((2 * k + 2 : Nat) : Rat))
    rw [ofRat0_lt_iff]
    have ht1_pos : (0 : Rat) < ((t + 1 : Nat) : Rat) := rat_natCast_pos' (by omega)
    have h2k_pos : (0 : Rat) < ((2 * k + 2 : Nat) : Rat) := rat_natCast_pos' (by omega)
    have hB_lt : (L : Rat) * (b - a) * (b - a) < ((B + 1 : Nat) : Rat) := by
      have : (B : Rat) < ((B + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; grind
      grind
    have ht_ge : (((B + 1) * (2 * k + 2) : Nat) : Rat) ≤ ((t + 1 : Nat) : Rat) := by
      have hnat : (B + 1) * (2 * k + 2) ≤ t + 1 := by
        have : (B + 1) * (2 * k + 2) = 2 * (B + 1) * (k + 1) := by
          calc (B + 1) * (2 * k + 2) = (B + 1) * (2 * (k + 1)) := by congr 1
            _ = 2 * (B + 1) * (k + 1) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
        omega
      by_cases he : (B + 1) * (2 * k + 2) = t + 1
      · rw [he]; exact Rat.le_refl
      · exact Rat.le_of_lt ((rat_natCast_lt _ _).mpr (by omega))
    have h1 : (L : Rat) * (b - a) * (b - a) / ((t + 1 : Nat) : Rat) <
        ((B + 1 : Nat) : Rat) / ((t + 1 : Nat) : Rat) :=
      rat_div_lt_div_of_pos_right hB_lt ht1_pos
    have h2 : ((B + 1 : Nat) : Rat) / ((t + 1 : Nat) : Rat) ≤ (1 : Rat) / ((2 * k + 2 : Nat) : Rat) := by
      rw [Rat.natCast_mul] at ht_ge
      exact rat_div_le_inv_of_mul_le ht1_pos h2k_pos ht_ge
    grind
  have hm_lt := hbound_small m hm
  have hn_lt := hbound_small n hn
  rw [hdec, ← invNat_half_add k]
  constructor
  · rw [neg_add_eqR]
    have h1 := lt_of_lt_of_leR (neg_lt_negR hm_lt) hm_ref.1
    have h2 := neg_lt_negR (lt_of_le_of_ltR hn_ref.2 hn_lt)
    exact add_lt_addR h1 h2
  · have h1 := lt_of_le_of_ltR hm_ref.2 hm_lt
    have h2 : -(riemannSum a b f n - riemannSum a b f ((m + 1) * (n + 1) - 1)) <
        OrderedNatInvRing.invNat (2 * k + 2) := by
      have := neg_lt_negR (lt_of_lt_of_leR (neg_lt_negR hn_lt) hn_ref.1)
      rw [neg_negR] at this; exact this
    exact add_lt_addR h1 h2

/-- **Textbook Riemann Integral `∫_a^b f(t) dt`** for any Lipschitz function `f` on `[a, b]`. -/
noncomputable def riemannInt (a b : Rat) (f : Rat → Real0) (L : Nat)
    (hab : a ≤ b) (hf : IsLipschitzOn a b L f) : Real0 :=
  limR (riemannSum a b f) (riemannSum_isCauchyR a b f L hab hf)

theorem isLimitR_riemannInt (a b : Rat) (f : Rat → Real0) (L : Nat)
    (hab : a ≤ b) (hf : IsLipschitzOn a b L f) :
    IsLimitR (riemannSum a b f) (riemannInt a b f L hab hf) :=
  isLimitR_limR (riemannSum a b f) (riemannSum_isCauchyR a b f L hab hf)

theorem riemannInt_eq_of_isLimitR {a b : Rat} {f : Rat → Real0} {L : Nat}
    {hab : a ≤ b} {hf : IsLipschitzOn a b L f} {I : Real0}
    (hI : IsLimitR (riemannSum a b f) I) :
    riemannInt a b f L hab hf = I :=
  isLimitR_unique (isLimitR_riemannInt a b f L hab hf) hI

theorem riemannInt_congr {a b : Rat} {f g : Rat → Real0} {Lf Lg : Nat}
    {hab : a ≤ b} (hf : IsLipschitzOn a b Lf f) (hg : IsLipschitzOn a b Lg g)
    (heq : ∀ x : Rat, a ≤ x → x ≤ b → f x = g x) :
    riemannInt a b f Lf hab hf = riemannInt a b g Lg hab hg := by
  apply isLimitR_unique (isLimitR_riemannInt a b f Lf hab hf)
  apply isLimitR_congr (s := riemannSum a b g)
  · intro N
    unfold riemannSum; congr 1
    apply sumR_congr; intro j hj
    have hN1_pos : (0 : Rat) < ((N + 1 : Nat) : Rat) := rat_natCast_pos' (by omega)
    have hfr_nn : (0 : Rat) ≤ ((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat) :=
      ratDivNonneg (rat_natCast_nonneg' _) hN1_pos
    have hfr_le : ((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat) ≤ 1 := by
      have hj1 : ((j + 1 : Nat) : Rat) ≤ ((N + 1 : Nat) : Rat) := by
        by_cases he : j + 1 = N + 1
        · rw [he]; exact Rat.le_refl
        · exact Rat.le_of_lt ((rat_natCast_lt _ _).mpr (by omega))
      have hne : ((N + 1 : Nat) : Rat) ≠ 0 := by grind
      have h1 := rat_div_le_div_of_pos_right hj1 hN1_pos
      have h2 : ((N + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat) = 1 := by grind
      grind
    have hx1 : a ≤ a + (((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (b - a) := by
      have := Rat.mul_nonneg hfr_nn (by grind : 0 ≤ b - a); grind
    have hx2 : a + (((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (b - a) ≤ b := by
      have := Rat.mul_le_mul_of_nonneg_right hfr_le (by grind : 0 ≤ b - a); grind
    exact (heq _ hx1 hx2).symm
  · exact isLimitR_riemannInt a b g Lg hab hg

theorem riemannInt_const (a b : Rat) (c : Real0) (hab : a ≤ b) :
    riemannInt a b (fun _ => c) 0 hab (isLipschitzOn_const a b c) = ofRat0 (b - a) * c := by
  apply riemannInt_eq_of_isLimitR
  apply isLimitR_congr (s := fun _ => ofRat0 (b - a) * c)
  · intro N
    unfold riemannSum
    rw [sumR_const, ← OrderedIntRing.mul_assoc]
    congr 1
    change ofRat0 (b - a) = ofRat0 ((b - a) / ((N + 1 : Nat) : Rat)) * ofRat0 (((N + 1 : Nat) : Int) : Rat)
    rw [← ofRat0_mul]; congr 1
    have hne : ((N + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hcast : (((N + 1 : Nat) : Int) : Rat) = ((N + 1 : Nat) : Rat) := rfl
    rw [hcast]; grind
  · exact isLimitR_const _

theorem riemannInt_add {a b : Rat} {f g : Rat → Real0} {Lf Lg : Nat}
    (hab : a ≤ b) (hf : IsLipschitzOn a b Lf f) (hg : IsLipschitzOn a b Lg g) :
    riemannInt a b (fun x => f x + g x) (Lf + Lg) hab (isLipschitzOn_add hf hg) =
    riemannInt a b f Lf hab hf + riemannInt a b g Lg hab hg := by
  apply riemannInt_eq_of_isLimitR
  apply isLimitR_congr (s := fun N => riemannSum a b f N + riemannSum a b g N)
  · intro N; unfold riemannSum; rw [sumR_add, OrderedIntRing.left_distrib]
  · exact isLimitR_add (isLimitR_riemannInt a b f Lf hab hf) (isLimitR_riemannInt a b g Lg hab hg)

theorem riemannInt_sub {a b : Rat} {f g : Rat → Real0} {Lf Lg : Nat}
    (hab : a ≤ b) (hf : IsLipschitzOn a b Lf f) (hg : IsLipschitzOn a b Lg g) :
    riemannInt a b (fun x => f x - g x) (Lf + Lg) hab (isLipschitzOn_sub hf hg) =
    riemannInt a b f Lf hab hf - riemannInt a b g Lg hab hg := by
  apply riemannInt_eq_of_isLimitR
  apply isLimitR_congr (s := fun N => riemannSum a b f N - riemannSum a b g N)
  · intro N; unfold riemannSum
    rw [sumR_sub]
    simp only [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.left_distrib, mul_neg]
  · exact isLimitR_sub (isLimitR_riemannInt a b f Lf hab hf) (isLimitR_riemannInt a b g Lg hab hg)

theorem riemannInt_mul_left {a b : Rat} {f : Rat → Real0} {L C : Nat} {c : Real0}
    (hab : a ≤ b) (hc : -(ofNat C : Real0) ≤ c ∧ c ≤ ofNat C) (hf : IsLipschitzOn a b L f) :
    riemannInt a b (fun x => c * f x) (C * L) hab (isLipschitzOn_mul_left hc hf) =
    c * riemannInt a b f L hab hf := by
  apply riemannInt_eq_of_isLimitR
  apply isLimitR_congr (s := fun N => c * riemannSum a b f N)
  · intro N; unfold riemannSum
    rw [sumR_mul_left, ← OrderedIntRing.mul_assoc,
        OrderedIntRing.mul_comm c (ofRat0 ((b - a) / ((N + 1 : Nat) : Rat))),
        OrderedIntRing.mul_assoc]
  · exact isLimitR_mul_left c (isLimitR_riemannInt a b f L hab hf)

theorem riemannInt_mono {a b : Rat} {f g : Rat → Real0} {Lf Lg : Nat}
    (hab : a ≤ b) (hf : IsLipschitzOn a b Lf f) (hg : IsLipschitzOn a b Lg g)
    (hle : ∀ x : Rat, a ≤ x → x ≤ b → f x ≤ g x) :
    riemannInt a b f Lf hab hf ≤ riemannInt a b g Lg hab hg := by
  apply isLimitR_le_of_le (isLimitR_riemannInt a b f Lf hab hf) (isLimitR_riemannInt a b g Lg hab hg)
  intro N
  unfold riemannSum
  have hstep_nn : (0 : Real0) ≤ ofRat0 ((b - a) / ((N + 1 : Nat) : Rat)) := by
    change ofRat0 0 ≤ ofRat0 ((b - a) / ((N + 1 : Nat) : Rat))
    rw [ofRat0_le_iff]
    exact ratDivNonneg (by grind) (rat_natCast_pos' (by omega))
  apply mul_le_mul_of_nonneg_leftR _ hstep_nn
  apply sumR_le; intro j hj
  have hN1_pos : (0 : Rat) < ((N + 1 : Nat) : Rat) := rat_natCast_pos' (by omega)
  have hfr_nn : (0 : Rat) ≤ ((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat) :=
    ratDivNonneg (rat_natCast_nonneg' _) hN1_pos
  have hfr_le : ((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat) ≤ 1 := by
    have hj1 : ((j + 1 : Nat) : Rat) ≤ ((N + 1 : Nat) : Rat) := by
      by_cases he : j + 1 = N + 1
      · rw [he]; exact Rat.le_refl
      · exact Rat.le_of_lt ((rat_natCast_lt _ _).mpr (by omega))
    have hne : ((N + 1 : Nat) : Rat) ≠ 0 := by grind
    have h1 := rat_div_le_div_of_pos_right hj1 hN1_pos
    have h2 : ((N + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat) = 1 := by grind
    grind
  exact hle _ (by have := Rat.mul_nonneg hfr_nn (by grind : 0 ≤ b - a); grind)
    (by have := Rat.mul_le_mul_of_nonneg_right hfr_le (by grind : 0 ≤ b - a); grind)

theorem riemannInt_same_endpoints (a : Rat) (f : Rat → Real0) (L : Nat)
    (hf : IsLipschitzOn a a L f) :
    riemannInt a a f L Rat.le_refl hf = 0 := by
  apply riemannInt_eq_of_isLimitR
  apply isLimitR_congr (s := fun _ => (0 : Real0))
  · intro N; unfold riemannSum
    have h0 : (a - a) / ((N + 1 : Nat) : Rat) = 0 := by grind
    rw [h0]; change (0 : Real0) = 0 * _; rw [zero_mul]
  · exact isLimitR_const 0

private theorem rat_div_mul_cancel {x y z : Rat} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (x / y) / (z * x) = (1 : Rat) / (z * y) := by grind

private theorem rat_div_mul_swap (u v w : Rat) : (u / v) * w = u * (w / v) := by grind

private theorem rat_eq_add_sub (a c : Rat) : c = a + (c - a) := by grind

private theorem rat_split_grid_alg (a0 K P J D0 : Rat) (hK : K ≠ 0) (hD : D0 ≠ 0) :
    a0 + (K * P + J) * ((1 : Rat) / (K * D0)) =
    a0 + P / D0 + J * ((1 : Rat) / (K * D0)) := by grind

/-- **Theorem 28.2b (Interval Additivity)**: For any rational `a ≤ c ≤ b`,
    `∫_a^b f = ∫_a^c f + ∫_c^b f`. -/
theorem riemannInt_split {a c b : Rat} {f : Rat → Real0} {L : Nat}
    (hac : a ≤ c) (hcb : c ≤ b) (hf : IsLipschitzOn a b L f) :
    riemannInt a b f L (by grind) hf =
    riemannInt a c f L hac (isLipschitzOn_subinterval Rat.le_refl hcb hf) +
    riemannInt c b f L hcb (isLipschitzOn_subinterval hac Rat.le_refl hf) := by
  by_cases heq1 : a = c
  · subst heq1
    rw [riemannInt_same_endpoints a f L _, OrderedIntRing.zero_add]
  · by_cases heq2 : c = b
    · subst heq2
      rw [riemannInt_same_endpoints c f L _, add_zero]
    · have hlt1 : 0 < c - a := by grind
      have hlt2 : 0 < b - c := by grind
      let D := (c - a).den * (b - c).den
      have hD_pos : 0 < D := Nat.mul_pos (c - a).den_pos (b - c).den_pos
      let p := (c - a).num.natAbs * (b - c).den
      let q := (b - c).num.natAbs * (c - a).den
      have hnum_pos_of_pos : ∀ r : Rat, 0 < r → 0 < r.num := by
        intro r hr
        have h1 := rat_eq_num_div_den r
        have hd := rat_natCast_pos r.den_pos
        have hm := Rat.mul_pos hr hd
        have hne : (r.den : Rat) ≠ 0 := by grind
        have hmul : r * (r.den : Rat) = (r.num : Rat) := by rw [← h1]; grind
        rw [hmul] at hm
        exact (rat_intCast_lt 0 r.num).mp hm
      have hca_num_pos : 0 < (c - a).num := hnum_pos_of_pos (c - a) hlt1
      have hbc_num_pos : 0 < (b - c).num := hnum_pos_of_pos (b - c) hlt2
      have hp_pos : 0 < p := Nat.mul_pos (by omega) (b - c).den_pos
      have hq_pos : 0 < q := Nat.mul_pos (by omega) (c - a).den_pos
      have hca_eq : c - a = (p : Rat) / (D : Rat) := by
        have h1 := rat_eq_num_div_den (c - a)
        have hcast : ((c - a).num.natAbs : Int) = (c - a).num := by omega
        have hpR : (p : Rat) = ((c - a).num : Rat) * ((b - c).den : Rat) := by
          change (((c - a).num.natAbs * (b - c).den : Nat) : Rat) = _
          rw [Rat.natCast_mul]
          have : ((c - a).num.natAbs : Rat) = ((c - a).num : Rat) := by
            have : (((c - a).num.natAbs : Int) : Rat) = ((c - a).num : Rat) := congrArg Int.cast hcast
            exact this
          rw [this]
        have hDR : (D : Rat) = ((c - a).den : Rat) * ((b - c).den : Rat) := Rat.natCast_mul _ _
        have hne1 : ((c - a).den : Rat) ≠ 0 := rat_natCast_ne_zero (c - a).den_pos
        have hne2 : ((b - c).den : Rat) ≠ 0 := rat_natCast_ne_zero (b - c).den_pos
        rw [hpR, hDR, ← h1]; grind
      have hbc_eq : b - c = (q : Rat) / (D : Rat) := by
        have h1 := rat_eq_num_div_den (b - c)
        have hcast : ((b - c).num.natAbs : Int) = (b - c).num := by omega
        have hqR : (q : Rat) = ((b - c).num : Rat) * ((c - a).den : Rat) := by
          change (((b - c).num.natAbs * (c - a).den : Nat) : Rat) = _
          rw [Rat.natCast_mul]
          have : ((b - c).num.natAbs : Rat) = ((b - c).num : Rat) := by
            have : (((b - c).num.natAbs : Int) : Rat) = ((b - c).num : Rat) := congrArg Int.cast hcast
            exact this
          rw [this]
        have hDR : (D : Rat) = ((c - a).den : Rat) * ((b - c).den : Rat) := Rat.natCast_mul _ _
        have hne1 : ((c - a).den : Rat) ≠ 0 := rat_natCast_ne_zero (c - a).den_pos
        have hne2 : ((b - c).den : Rat) ≠ 0 := rat_natCast_ne_zero (b - c).den_pos
        rw [hqR, hDR, ← h1]; grind
      have hba_eq : b - a = ((p + q : Nat) : Rat) / (D : Rat) := by
        have hneD : (D : Rat) ≠ 0 := rat_natCast_ne_zero hD_pos
        rw [Rat.natCast_add]; grind
      let φab : Nat → Nat := fun k => (k + 1) * (p + q) - 1
      let φac : Nat → Nat := fun k => (k + 1) * p - 1
      let φcb : Nat → Nat := fun k => (k + 1) * q - 1
      have hsub_eq : ∀ k : Nat,
          riemannSum a b f (φab k) = riemannSum a c f (φac k) + riemannSum c b f (φcb k) := by
        intro k
        have h1 : φab k + 1 = (k + 1) * (p + q) := by
          change ((k + 1) * (p + q) - 1) + 1 = (k + 1) * (p + q)
          have := Nat.mul_pos (by omega : 0 < k + 1) (by omega : 0 < p + q); omega
        have h2 : φac k + 1 = (k + 1) * p := by
          change ((k + 1) * p - 1) + 1 = (k + 1) * p
          have := Nat.mul_pos (by omega : 0 < k + 1) hp_pos; omega
        have h3 : φcb k + 1 = (k + 1) * q := by
          change ((k + 1) * q - 1) + 1 = (k + 1) * q
          have := Nat.mul_pos (by omega : 0 < k + 1) hq_pos; omega
        have hneD : (D : Rat) ≠ 0 := rat_natCast_ne_zero hD_pos
        have hnep : (p : Rat) ≠ 0 := rat_natCast_ne_zero hp_pos
        have hneq : (q : Rat) ≠ 0 := rat_natCast_ne_zero hq_pos
        have hnepq : ((p + q : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
        have hnek : ((k + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
        have hstep_ab : (b - a) / (((φab k) + 1 : Nat) : Rat) = (1 : Rat) / (((k + 1 : Nat) : Rat) * (D : Rat)) := by
          rw [h1, hba_eq, Rat.natCast_mul (k + 1) (p + q)]; exact rat_div_mul_cancel hnepq hneD hnek
        have hstep_ac : (c - a) / (((φac k) + 1 : Nat) : Rat) = (1 : Rat) / (((k + 1 : Nat) : Rat) * (D : Rat)) := by
          rw [h2, hca_eq, Rat.natCast_mul (k + 1) p]; exact rat_div_mul_cancel hnep hneD hnek
        have hstep_cb : (b - c) / (((φcb k) + 1 : Nat) : Rat) = (1 : Rat) / (((k + 1 : Nat) : Rat) * (D : Rat)) := by
          rw [h3, hbc_eq, Rat.natCast_mul (k + 1) q]; exact rat_div_mul_cancel hneq hneD hnek
        unfold riemannSum
        rw [hstep_ab, hstep_ac, hstep_cb, ← OrderedIntRing.left_distrib]
        congr 1
        have hsum_ab : sumR (φab k + 1) (fun j => f (a + (((j + 1 : Nat) : Rat) / (((φab k) + 1 : Nat) : Rat)) * (b - a))) =
            sumR ((k + 1) * (p + q)) (fun j => f (a + (((j + 1 : Nat) : Rat) / (((k + 1) * (p + q) : Nat) : Rat)) * (b - a))) := by
          rw [h1]
        have hsum_ac : sumR (φac k + 1) (fun j => f (a + (((j + 1 : Nat) : Rat) / (((φac k) + 1 : Nat) : Rat)) * (c - a))) =
            sumR ((k + 1) * p) (fun j => f (a + (((j + 1 : Nat) : Rat) / (((k + 1) * p : Nat) : Rat)) * (c - a))) := by
          rw [h2]
        have hsum_cb : sumR (φcb k + 1) (fun j => f (c + (((j + 1 : Nat) : Rat) / (((φcb k) + 1 : Nat) : Rat)) * (b - c))) =
            sumR ((k + 1) * q) (fun j => f (c + (((j + 1 : Nat) : Rat) / (((k + 1) * q : Nat) : Rat)) * (b - c))) := by
          rw [h3]
        rw [hsum_ab, hsum_ac, hsum_cb, Nat.mul_add, sumR_split ((k + 1) * p) ((k + 1) * q)]
        have heq1 : (b - a) / ((((k + 1) * (p + q) : Nat) : Rat)) = (1 : Rat) / (((k + 1 : Nat) : Rat) * (D : Rat)) := by
          rw [← h1]; exact hstep_ab
        have heq2 : (c - a) / ((((k + 1) * p : Nat) : Rat)) = (1 : Rat) / (((k + 1 : Nat) : Rat) * (D : Rat)) := by
          rw [← h2]; exact hstep_ac
        have heq3 : (b - c) / ((((k + 1) * q : Nat) : Rat)) = (1 : Rat) / (((k + 1 : Nat) : Rat) * (D : Rat)) := by
          rw [← h3]; exact hstep_cb
        congr 1
        · apply sumR_congr; intro j _
          congr 1
          rw [← Nat.mul_add (k + 1) p q, rat_div_mul_swap, heq1, rat_div_mul_swap, heq2]
        · apply sumR_congr; intro j _
          congr 1
          rw [← Nat.mul_add (k + 1) p q, rat_div_mul_swap, heq1, rat_div_mul_swap, heq3]
          rw [show (k + 1) * p + j + 1 = (k + 1) * p + (j + 1) by omega,
              Rat.natCast_add ((k + 1) * p) (j + 1), Rat.natCast_mul (k + 1) p]
          have hc_eq : c = a + (p : Rat) / (D : Rat) := by
            rw [← hca_eq]; exact rat_eq_add_sub a c
          rw [hc_eq]
          exact rat_split_grid_alg a ((k + 1 : Nat) : Rat) (p : Rat) ((j + 1 : Nat) : Rat) (D : Rat) hnek hneD
      have hlim_ab : IsLimitR (fun k => riemannSum a b f (φab k)) (riemannInt a b f L (Rat.le_trans hac hcb) hf) :=
        isLimitR_subseq (isLimitR_riemannInt a b f L (Rat.le_trans hac hcb) hf) φab (fun N => ⟨N, fun m hm => by
          have : m + 1 ≤ (m + 1) * (p + q) := Nat.le_mul_of_pos_right _ (by omega)
          change N ≤ (m + 1) * (p + q) - 1; omega⟩)
      have hlim_ac : IsLimitR (fun k => riemannSum a c f (φac k))
          (riemannInt a c f L hac (isLipschitzOn_subinterval Rat.le_refl hcb hf)) :=
        isLimitR_subseq (isLimitR_riemannInt a c f L hac _) φac (fun N => ⟨N, fun m hm => by
          have : m + 1 ≤ (m + 1) * p := Nat.le_mul_of_pos_right _ hp_pos
          change N ≤ (m + 1) * p - 1; omega⟩)
      have hlim_cb : IsLimitR (fun k => riemannSum c b f (φcb k))
          (riemannInt c b f L hcb (isLipschitzOn_subinterval hac Rat.le_refl hf)) :=
        isLimitR_subseq (isLimitR_riemannInt c b f L hcb _) φcb (fun N => ⟨N, fun m hm => by
          have : m + 1 ≤ (m + 1) * q := Nat.le_mul_of_pos_right _ hq_pos
          change N ≤ (m + 1) * q - 1; omega⟩)
      exact isLimitR_unique hlim_ab (isLimitR_congr (fun k => (hsub_eq k).symm) (isLimitR_add hlim_ac hlim_cb))

/-- **Theorem 28.2c (Affine Substitution `t = α u + β`, `α > 0`)**:
    `α * ∫_{u0}^{u1} f(α u + β) du = ∫_{α u0 + β}^{α u1 + β} f(t) dt`. -/
theorem riemannInt_affine {u0 u1 α β : Rat} {f : Rat → Real0} {Lf Lg : Nat}
    (hu : u0 ≤ u1) (hα : 0 < α)
    (hf : IsLipschitzOn (α * u0 + β) (α * u1 + β) Lf f)
    (hg : IsLipschitzOn u0 u1 Lg (fun u => f (α * u + β))) :
    ofRat0 α * riemannInt u0 u1 (fun u => f (α * u + β)) Lg hu hg =
    riemannInt (α * u0 + β) (α * u1 + β) f Lf
      (by have := Rat.mul_le_mul_of_nonneg_left hu (Rat.le_of_lt hα); grind) hf := by
  have hab : α * u0 + β ≤ α * u1 + β := by
    have := Rat.mul_le_mul_of_nonneg_left hu (Rat.le_of_lt hα); grind
  apply isLimitR_unique
    (isLimitR_mul_left (ofRat0 α) (isLimitR_riemannInt u0 u1 (fun u => f (α * u + β)) Lg hu hg))
  apply isLimitR_congr (s := riemannSum (α * u0 + β) (α * u1 + β) f)
  · intro N
    unfold riemannSum
    rw [← OrderedIntRing.mul_assoc, ← ofRat0_mul]
    have hstep : ((α * u1 + β) - (α * u0 + β)) / ((N + 1 : Nat) : Rat) =
        α * ((u1 - u0) / ((N + 1 : Nat) : Rat)) := by
      have hne : ((N + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
      grind
    rw [hstep]
    congr 1
    apply sumR_congr; intro j _
    congr 1; grind
  · exact isLimitR_riemannInt (α * u0 + β) (α * u1 + β) f Lf hab hf

/-- **Theorem 28.2d (Reflection Substitution `t = β - u`)**:
    `∫_{u0}^{u1} f(β - u) du = ∫_{β - u1}^{β - u0} f(t) dt`. -/
theorem riemannInt_reflect {u0 u1 β : Rat} {f : Rat → Real0} {Lf Lg : Nat}
    (hu : u0 ≤ u1)
    (hf : IsLipschitzOn (β - u1) (β - u0) Lf f)
    (hg : IsLipschitzOn u0 u1 Lg (fun u => f (β - u))) :
    riemannInt u0 u1 (fun u => f (β - u)) Lg hu hg =
    riemannInt (β - u1) (β - u0) f Lf (by grind) hf := by
  have hab : β - u1 ≤ β - u0 := by grind
  apply isLimitR_unique (isLimitR_riemannInt u0 u1 (fun u => f (β - u)) Lg hu hg)
  have hdiff_lim : IsLimitR
      (fun N => riemannSum u0 u1 (fun u => f (β - u)) N - riemannSum (β - u1) (β - u0) f N) 0 := by
    apply isLimitR_of_tail_bound
    intro k
    obtain ⟨B, hB⟩ := rat_exists_nat_gt ((Lf : Rat) * (u1 - u0) * (u1 - u0))
    refine ⟨(B + 1) * (k + 1), fun N hN => ?_⟩
    have hsub0 : ∀ x : Real0, x - 0 = x := fun x => by
      rw [OrderedIntRing.sub_eq_add_neg, show -(0 : Real0) = 0 from by
        have h := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h; exact h, add_zero]
    rw [hsub0]
    unfold riemannSum
    have hlen : (β - u0) - (β - u1) = u1 - u0 := by grind
    rw [hlen]
    rw [sumR_rev (N + 1) (fun j => f (β - (u0 + (((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (u1 - u0))))]
    have hcomb : ofRat0 ((u1 - u0) / ((N + 1 : Nat) : Rat)) *
          sumR (N + 1) (fun j => f (β - (u0 + (((N + 1 - 1 - j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (u1 - u0)))) -
        ofRat0 ((u1 - u0) / ((N + 1 : Nat) : Rat)) *
          sumR (N + 1) (fun j => f ((β - u1) + (((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (u1 - u0))) =
        ofRat0 ((u1 - u0) / ((N + 1 : Nat) : Rat)) *
          sumR (N + 1) (fun j =>
            f (β - (u0 + (((N - j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (u1 - u0))) -
            f ((β - u1) + (((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (u1 - u0))) := by
      rw [OrderedIntRing.sub_eq_add_neg, ← mul_neg, ← OrderedIntRing.left_distrib]
      congr 1
      rw [← OrderedIntRing.sub_eq_add_neg, ← sumR_sub]
      apply sumR_congr; intro j _
      simp only [Nat.add_sub_cancel]
    rw [hcomb]
    have hN1_pos : (0 : Rat) < ((N + 1 : Nat) : Rat) := rat_natCast_pos' (by omega)
    have hneN : ((N + 1 : Nat) : Rat) ≠ 0 := by grind
    let bnd := ofRat0 ((Lf : Rat) * ((u1 - u0) / ((N + 1 : Nat) : Rat)))
    have hterm : ∀ j, j < N + 1 →
        -bnd ≤ f (β - (u0 + (((N - j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (u1 - u0))) -
               f ((β - u1) + (((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (u1 - u0)) ∧
        f (β - (u0 + (((N - j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (u1 - u0))) -
               f ((β - u1) + (((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (u1 - u0)) ≤ bnd := by
      intro j hj
      let x := β - (u0 + (((N - j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (u1 - u0))
      let y := (β - u1) + (((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (u1 - u0)
      have hx_eq : x = (β - u1) + ((j : Rat) / ((N + 1 : Nat) : Rat)) * (u1 - u0) := by
        have hsum : (N - j + 1) + j = N + 1 := by omega
        have hsumR : ((N - j + 1 : Nat) : Rat) + (j : Rat) = ((N + 1 : Nat) : Rat) := by
          rw [← Rat.natCast_add, hsum]
        grind
      have hxy : x - y = -((u1 - u0) / ((N + 1 : Nat) : Rat)) := by
        rw [hx_eq, Rat.natCast_add]; grind
      have hdist : ratAbs (x - y) = (u1 - u0) / ((N + 1 : Nat) : Rat) := by
        rw [hxy, ratAbs_neg, ratAbs_of_nonneg (ratDivNonneg (by grind) hN1_pos)]
      have hfr_j_nn : (0 : Rat) ≤ (j : Rat) / ((N + 1 : Nat) : Rat) :=
        ratDivNonneg (rat_natCast_nonneg' j) hN1_pos
      have hfr_j1_nn : (0 : Rat) ≤ ((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat) :=
        ratDivNonneg (rat_natCast_nonneg' _) hN1_pos
      have hfr_j1_le : ((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat) ≤ 1 := by
        have hj1 : ((j + 1 : Nat) : Rat) ≤ ((N + 1 : Nat) : Rat) := by
          by_cases he : j + 1 = N + 1
          · rw [he]; exact Rat.le_refl
          · exact Rat.le_of_lt ((rat_natCast_lt _ _).mpr (by omega))
        have h1 := rat_div_le_div_of_pos_right hj1 hN1_pos
        have h2 : ((N + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat) = 1 := by grind
        grind
      have hfr_j_le : (j : Rat) / ((N + 1 : Nat) : Rat) ≤ 1 := by
        have hj0 : (j : Rat) ≤ ((j + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; grind
        have := rat_div_le_div_of_pos_right hj0 hN1_pos; grind
      have hx1 : β - u1 ≤ x := by rw [hx_eq]; have := Rat.mul_nonneg hfr_j_nn (by grind : 0 ≤ u1 - u0); grind
      have hx2 : x ≤ β - u0 := by rw [hx_eq]; have := Rat.mul_le_mul_of_nonneg_right hfr_j_le (by grind : 0 ≤ u1 - u0); grind
      have hy1 : β - u1 ≤ y := by have := Rat.mul_nonneg hfr_j1_nn (by grind : 0 ≤ u1 - u0); grind
      have hy2 : y ≤ β - u0 := by have := Rat.mul_le_mul_of_nonneg_right hfr_j1_le (by grind : 0 ≤ u1 - u0); grind
      have hlip := hf x y hx1 hx2 hy1 hy2
      rw [hdist] at hlip
      exact hlip
    have hstep_nn : (0 : Real0) ≤ ofRat0 ((u1 - u0) / ((N + 1 : Nat) : Rat)) := by
      change ofRat0 0 ≤ ofRat0 ((u1 - u0) / ((N + 1 : Nat) : Rat))
      rw [ofRat0_le_iff]; exact ratDivNonneg (by grind) hN1_pos
    have hprod_eq : ofRat0 ((u1 - u0) / ((N + 1 : Nat) : Rat)) * (ofNat (N + 1) * bnd) =
        ofRat0 ((Lf : Rat) * (u1 - u0) * (u1 - u0) / ((N + 1 : Nat) : Rat)) := by
      change ofRat0 ((u1 - u0) / ((N + 1 : Nat) : Rat)) *
        (ofRat0 (((N + 1 : Nat) : Int) : Rat) * ofRat0 ((Lf : Rat) * ((u1 - u0) / ((N + 1 : Nat) : Rat)))) = _
      rw [← ofRat0_mul, ← ofRat0_mul]; congr 1
      have hcast : (((N + 1 : Nat) : Int) : Rat) = ((N + 1 : Nat) : Rat) := rfl
      rw [hcast]; grind
    have hle_inv : ofRat0 ((Lf : Rat) * (u1 - u0) * (u1 - u0) / ((N + 1 : Nat) : Rat)) ≤
        OrderedNatInvRing.invNat (k + 1) := by
      change ofRat0 ((Lf : Rat) * (u1 - u0) * (u1 - u0) / ((N + 1 : Nat) : Rat)) ≤
        ofRat0 ((1 : Rat) / ((k + 1 : Nat) : Rat))
      rw [ofRat0_le_iff]
      have hB1 : (Lf : Rat) * (u1 - u0) * (u1 - u0) ≤ ((B + 1 : Nat) : Rat) := by
        have : (B : Rat) ≤ ((B + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; grind
        grind
      have hN_ge : (((B + 1) * (k + 1) : Nat) : Rat) ≤ ((N + 1 : Nat) : Rat) := by
        have hnat : (B + 1) * (k + 1) ≤ N + 1 := by omega
        by_cases he : (B + 1) * (k + 1) = N + 1
        · rw [he]; exact Rat.le_refl
        · exact Rat.le_of_lt ((rat_natCast_lt _ _).mpr (by omega))
      have h1 := rat_div_le_div_of_pos_right hB1 hN1_pos
      have hk1_pos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos' (by omega)
      rw [Rat.natCast_mul] at hN_ge
      have h2 := rat_div_le_inv_of_mul_le hN1_pos hk1_pos hN_ge
      exact Rat.le_trans h1 h2
    let diffFn : Nat → Real0 := fun j =>
      f (β - (u0 + (((N - j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (u1 - u0))) -
      f ((β - u1) + (((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (u1 - u0))
    have hhi : ofRat0 ((u1 - u0) / ((N + 1 : Nat) : Rat)) * sumR (N + 1) diffFn ≤
        ofRat0 ((Lf : Rat) * (u1 - u0) * (u1 - u0) / ((N + 1 : Nat) : Rat)) := by
      rw [← hprod_eq]
      apply mul_le_mul_of_nonneg_leftR _ hstep_nn
      rw [← sumR_const]; exact sumR_le (N + 1) (fun j hj => (hterm j hj).2)
    have hlo : -(ofRat0 ((Lf : Rat) * (u1 - u0) * (u1 - u0) / ((N + 1 : Nat) : Rat))) ≤
        ofRat0 ((u1 - u0) / ((N + 1 : Nat) : Rat)) * sumR (N + 1) diffFn := by
      rw [← hprod_eq, ← mul_neg]
      apply mul_le_mul_of_nonneg_leftR _ hstep_nn
      rw [← mul_neg, ← sumR_const]; exact sumR_le (N + 1) (fun j hj => (hterm j hj).1)
    exact ⟨le_transR (neg_le_negR hle_inv) hlo, le_transR hhi hle_inv⟩
  have hsum := isLimitR_add hdiff_lim (isLimitR_riemannInt (β - u1) (β - u0) f Lf hab hf)
  rw [OrderedIntRing.zero_add] at hsum
  apply isLimitR_congr _ hsum
  intro N
  rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_assoc,
      OrderedIntRing.add_comm (-riemannSum (β - u1) (β - u0) f N),
      OrderedIntRing.add_neg_cancel, add_zero]

/-- **Theorem 28.2e (Elementary Polynomial Integral `k * ∫_a^b t^{k-1} dt = b^k - a^k`)**:
    Proved directly by telescoping `x_j^k - x_{j-1}^k` with zero differentiation! -/
theorem riemannInt_pow_eq (a b : Rat) (k L : Nat) (hk : 1 ≤ k) (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : IsLipschitzOn a b L (fun t => ofRat0 (qPow t (k - 1)))) :
    ofNat k * riemannInt a b (fun t => ofRat0 (qPow t (k - 1))) L hab hf =
    ofRat0 (qPow b k - qPow a k) := by
  have hpow_diff : ∀ (x y : Rat) (m : Nat),
      qPow x m - qPow y m = (x - y) * sumUpto (m - 1) (fun r => if r < m then qPow x r * qPow y (m - 1 - r) else 0) := by
    -- Simpler recursive telescoping directly for `m = k`:
    intro x y m
    induction m with
    | zero =>
      simp only [qPow, Nat.zero_sub, sumUpto, Nat.lt_irrefl, ↓reduceIte]; grind
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [qPow, sumUpto]
      · have hpos : 1 ≤ m := by omega
        have hstep : sumUpto m (fun r => if r < m + 1 then qPow x r * qPow y (m - r) else 0) =
            sumUpto (m - 1) (fun r => if r < m then qPow x r * qPow y (m - 1 - r) else 0) * y + qPow x m := by
          have hsplit : sumUpto m (fun r => if r < m + 1 then qPow x r * qPow y (m - r) else 0) =
              sumUpto (m - 1) (fun r => if r < m + 1 then qPow x r * qPow y (m - r) else 0) +
              (if m < m + 1 then qPow x m * qPow y (m - m) else 0) := by
            conv => lhs; rw [show m = (m - 1) + 1 by omega]; unfold sumUpto
            simp only [show m - 1 + 1 = m by omega]
          rw [hsplit]
          simp only [Nat.lt_succ_self, ↓reduceIte, Nat.sub_self, qPow, Rat.mul_one]
          congr 1
          rw [← sumUpto_mul_right]
          apply sumUpto_congr; intro r hr
          have hr1 : r < m := by omega
          have hr2 : r < m + 1 := by omega
          simp only [hr1, hr2, ↓reduceIte]
          have hsub : m - r = (m - 1 - r) + 1 := by omega
          rw [hsub, qPow]; grind
        simp only [Nat.add_sub_cancel] at hstep ⊢
        rw [hstep, qPow, qPow]
        have hmul : (x - y) * (sumUpto (m - 1) (fun r => if r < m then qPow x r * qPow y (m - 1 - r) else 0) * y + qPow x m) =
            ((x - y) * sumUpto (m - 1) (fun r => if r < m then qPow x r * qPow y (m - 1 - r) else 0)) * y + (x - y) * qPow x m := by
          grind
        rw [hmul, ← ih]; grind
  apply isLimitR_unique
    (isLimitR_mul_left (ofNat k) (isLimitR_riemannInt a b (fun t => ofRat0 (qPow t (k - 1))) L hab hf))
  apply isLimitR_of_tail_bound
  intro eps
  obtain ⟨M, hM⟩ := rat_exists_nat_gt b
  have hM_pos : (0 : Rat) ≤ (M : Rat) := rat_natCast_nonneg' M
  have hb_le_M : b ≤ (M : Rat) := Rat.le_of_lt hM
  -- Bound on `|x_j^k - x_{j-1}^k - k h x_j^{k-1}| ≤ k^2 * M^{k-1} * h^2`!
  -- Actually `|x_j^r x_{j-1}^{k-1-r} - x_j^{k-1}| = x_j^r (x_j^{k-1-r} - x_{j-1}^{k-1-r}) ≤ k * M^{k-2} * h`
  -- Wait: even simpler! `x_{j-1}^{k-1} ≤ x_j^r x_{j-1}^{k-1-r} ≤ x_j^{k-1}`, so:
  -- `0 ≤ k h x_j^{k-1} - (x_j^k - x_{j-1}^k) ≤ k h (x_j^{k-1} - x_{j-1}^{k-1})`!!
  -- WHOA!! TELESCOPING AGAIN!! `∑ (x_j^{k-1} - x_{j-1}^{k-1}) = b^{k-1} - a^{k-1}`!!
  -- THAT'S LITERALLY 5 LINES AND ZERO `M` NEEDED!!
  obtain ⟨C, hC⟩ := rat_exists_nat_gt ((k : Rat) * (b - a) * (qPow b (k - 1) - qPow a (k - 1)))
  refine ⟨(C + 1) * (eps + 1), fun N hN => ?_⟩
  have hN1_pos : (0 : Rat) < ((N + 1 : Nat) : Rat) := rat_natCast_pos' (by omega)
  have hneN : ((N + 1 : Nat) : Rat) ≠ 0 := by grind
  let h : Rat := (b - a) / ((N + 1 : Nat) : Rat)
  have hh_nn : 0 ≤ h := ratDivNonneg (by grind) hN1_pos
  let x : Nat → Rat := fun j => a + ((j : Rat) / ((N + 1 : Nat) : Rat)) * (b - a)
  have hx_step : ∀ j, x (j + 1) - x j = h := by
    intro j; change (a + (((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (b - a)) -
      (a + ((j : Rat) / ((N + 1 : Nat) : Rat)) * (b - a)) = (b - a) / ((N + 1 : Nat) : Rat)
    rw [Rat.natCast_add]; grind
  have hx_nn : ∀ j, 0 ≤ x j := fun j => by
    have := Rat.mul_nonneg (ratDivNonneg (rat_natCast_nonneg' j) hN1_pos) (by grind : 0 ≤ b - a)
    change 0 ≤ a + _; grind
  have hx_mono : ∀ j, x j ≤ x (j + 1) := fun j => by have := hx_step j; grind
  have hterm_sand : ∀ j,
      ofRat0 (qPow (x (j + 1)) k - qPow (x j) k) ≤
        ofNat k * (ofRat0 h * ofRat0 (qPow (x (j + 1)) (k - 1))) ∧
      ofNat k * (ofRat0 h * ofRat0 (qPow (x (j + 1)) (k - 1))) -
        ofRat0 (qPow (x (j + 1)) k - qPow (x j) k) ≤
        ofRat0 ((k : Rat) * h) * ofRat0 (qPow (x (j + 1)) (k - 1) - qPow (x j) (k - 1)) := by
    intro j
    have h1 := hpow_diff (x (j + 1)) (x j) k
    rw [hx_step j] at h1
    have hsum_ub : sumUpto (k - 1) (fun r => if r < k then qPow (x (j + 1)) r * qPow (x j) (k - 1 - r) else 0) ≤
        (k : Rat) * qPow (x (j + 1)) (k - 1) := by
      have hle : sumUpto (k - 1) (fun r => if r < k then qPow (x (j + 1)) r * qPow (x j) (k - 1 - r) else 0) ≤
          sumUpto (k - 1) (fun _ => qPow (x (j + 1)) (k - 1)) := by
        apply sumUpto_le; intro r hr
        have hlt : r < k := by omega
        simp only [hlt, ↓reduceIte]
        have hm := qPow_mono (hx_nn j) (hx_mono j) (k - 1 - r)
        have hmul := Rat.mul_le_mul_of_nonneg_left hm (qPow_nonneg (hx_nn (j + 1)) r)
        rw [← qPow_add, show r + (k - 1 - r) = k - 1 by omega] at hmul
        exact hmul
      have hconst : ∀ m (c : Rat), sumUpto m (fun _ => c) = ((m + 1 : Nat) : Rat) * c := by
        intro m c; induction m with
        | zero => simp [sumUpto]
        | succ m ihm => simp only [sumUpto, ihm, Rat.natCast_add]; grind
      rw [hconst, show k - 1 + 1 = k by omega] at hle; exact hle
    have hsum_lb : (k : Rat) * qPow (x j) (k - 1) ≤
        sumUpto (k - 1) (fun r => if r < k then qPow (x (j + 1)) r * qPow (x j) (k - 1 - r) else 0) := by
      have hle : sumUpto (k - 1) (fun _ => qPow (x j) (k - 1)) ≤
          sumUpto (k - 1) (fun r => if r < k then qPow (x (j + 1)) r * qPow (x j) (k - 1 - r) else 0) := by
        apply sumUpto_le; intro r hr
        have hlt : r < k := by omega
        simp only [hlt, ↓reduceIte]
        have hm := qPow_mono (hx_nn j) (hx_mono j) r
        have hmul := Rat.mul_le_mul_of_nonneg_right hm (qPow_nonneg (hx_nn j) (k - 1 - r))
        rw [← qPow_add, show r + (k - 1 - r) = k - 1 by omega] at hmul
        exact hmul
      have hconst : ∀ m (c : Rat), sumUpto m (fun _ => c) = ((m + 1 : Nat) : Rat) * c := by
        intro m c; induction m with
        | zero => simp [sumUpto]
        | succ m ihm => simp only [sumUpto, ihm, Rat.natCast_add]; grind
      rw [hconst, show k - 1 + 1 = k by omega] at hle; exact hle
    have hleft_eq : ofNat k * (ofRat0 h * ofRat0 (qPow (x (j + 1)) (k - 1))) =
        ofRat0 ((k : Rat) * h * qPow (x (j + 1)) (k - 1)) := by
      change ofRat0 ((k : Int) : Rat) * (ofRat0 h * ofRat0 (qPow (x (j + 1)) (k - 1))) = _
      rw [← ofRat0_mul, ← ofRat0_mul]; congr 1
      have hcast : ((k : Int) : Rat) = (k : Rat) := rfl; rw [hcast]; grind
    constructor
    · rw [hleft_eq, ofRat0_le_iff, h1]
      have := Rat.mul_le_mul_of_nonneg_left hsum_ub hh_nn; grind
    · rw [hleft_eq, ← ofRat0_sub, ← ofRat0_mul, ofRat0_le_iff, h1]
      have := Rat.mul_le_mul_of_nonneg_left hsum_lb hh_nn; grind
  have hx0 : x 0 = a := by change a + ((0 : Rat) / _) * _ = a; grind
  have hxN1 : x (N + 1) = b := by
    change a + (((N + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (b - a) = b; grind
  have hsum_eq : ofNat k * riemannSum a b (fun t => ofRat0 (qPow t (k - 1))) N =
      sumR (N + 1) (fun j => ofNat k * (ofRat0 h * ofRat0 (qPow (x (j + 1)) (k - 1)))) := by
    unfold riemannSum
    rw [← OrderedIntRing.mul_assoc, ← sumR_mul_left]
    apply sumR_congr; intro j _
    rw [OrderedIntRing.mul_assoc]
  have htel1 : sumR (N + 1) (fun j => ofRat0 (qPow (x (j + 1)) k - qPow (x j) k)) =
      ofRat0 (qPow b k - qPow a k) := by
    have hcongr : sumR (N + 1) (fun j => ofRat0 (qPow (x (j + 1)) k - qPow (x j) k)) =
        sumR (N + 1) (fun j => ofRat0 (qPow (x (j + 1)) k) - ofRat0 (qPow (x j) k)) := by
      apply sumR_congr; intro j _; exact ofRat0_sub _ _
    rw [hcongr, sumR_telescope (N + 1) (fun j => ofRat0 (qPow (x j) k)), hxN1, hx0, ← ofRat0_sub]
  have htel2 : sumR (N + 1) (fun j => ofRat0 ((k : Rat) * h) * ofRat0 (qPow (x (j + 1)) (k - 1) - qPow (x j) (k - 1))) =
      ofRat0 ((k : Rat) * h * (qPow b (k - 1) - qPow a (k - 1))) := by
    rw [sumR_mul_left]
    have hcongr : sumR (N + 1) (fun j => ofRat0 (qPow (x (j + 1)) (k - 1) - qPow (x j) (k - 1))) =
        sumR (N + 1) (fun j => ofRat0 (qPow (x (j + 1)) (k - 1)) - ofRat0 (qPow (x j) (k - 1))) := by
      apply sumR_congr; intro j _; exact ofRat0_sub _ _
    rw [hcongr, sumR_telescope (N + 1) (fun j => ofRat0 (qPow (x j) (k - 1))), hxN1, hx0, ← ofRat0_sub, ← ofRat0_mul]
  have hge0 : (0 : Real0) ≤ ofNat k * riemannSum a b (fun t => ofRat0 (qPow t (k - 1))) N -
      ofRat0 (qPow b k - qPow a k) := by
    rw [sub_nonneg_iffR, hsum_eq, ← htel1]
    exact sumR_le (N + 1) (fun j _ => (hterm_sand j).1)
  have hle_err : ofNat k * riemannSum a b (fun t => ofRat0 (qPow t (k - 1))) N -
      ofRat0 (qPow b k - qPow a k) ≤
      ofRat0 ((k : Rat) * h * (qPow b (k - 1) - qPow a (k - 1))) := by
    rw [hsum_eq, ← htel1, ← sumR_sub, ← htel2]
    exact sumR_le (N + 1) (fun j _ => (hterm_sand j).2)
  have herr_le : ofRat0 ((k : Rat) * h * (qPow b (k - 1) - qPow a (k - 1))) ≤
      OrderedNatInvRing.invNat (eps + 1) := by
    change ofRat0 ((k : Rat) * ((b - a) / ((N + 1 : Nat) : Rat)) * (qPow b (k - 1) - qPow a (k - 1))) ≤
      ofRat0 ((1 : Rat) / ((eps + 1 : Nat) : Rat))
    rw [ofRat0_le_iff]
    have hrew : (k : Rat) * ((b - a) / ((N + 1 : Nat) : Rat)) * (qPow b (k - 1) - qPow a (k - 1)) =
        ((k : Rat) * (b - a) * (qPow b (k - 1) - qPow a (k - 1))) / ((N + 1 : Nat) : Rat) := by grind
    rw [hrew]
    have hC1 : (k : Rat) * (b - a) * (qPow b (k - 1) - qPow a (k - 1)) ≤ ((C + 1 : Nat) : Rat) := by
      have : (C : Rat) ≤ ((C + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; grind
      grind
    have hN_ge : (((C + 1) * (eps + 1) : Nat) : Rat) ≤ ((N + 1 : Nat) : Rat) := by
      have hnat : (C + 1) * (eps + 1) ≤ N + 1 := by omega
      by_cases he : (C + 1) * (eps + 1) = N + 1
      · rw [he]; exact Rat.le_refl
      · exact Rat.le_of_lt ((rat_natCast_lt _ _).mpr (by omega))
    have h1 := rat_div_le_div_of_pos_right hC1 hN1_pos
    have he_pos : (0 : Rat) < ((eps + 1 : Nat) : Rat) := rat_natCast_pos' (by omega)
    rw [Rat.natCast_mul] at hN_ge
    have h2 := rat_div_le_inv_of_mul_le hN1_pos he_pos hN_ge
    exact Rat.le_trans h1 h2
  have hinv_nn : (0 : Real0) ≤ OrderedNatInvRing.invNat (eps + 1) := by
    change ofRat0 0 ≤ ofRat0 ((1 : Rat) / ((eps + 1 : Nat) : Rat))
    rw [ofRat0_le_iff]; exact Rat.le_of_lt (rat_inv_pos_nat eps)
  have hneg_le : -(OrderedNatInvRing.invNat (eps + 1) : Real0) ≤ 0 := by
    have := neg_le_negR hinv_nn
    rw [show -(0 : Real0) = 0 from by
      have h := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h; exact h] at this
    exact this
  exact ⟨le_transR hneg_le hge0, le_transR hle_err herr_le⟩

/-- **Theorem 28.2f (Exact Reciprocal-Square Integral `∫_a^b t^{-2} dt = 1/a - 1/b`)**:
    Proved directly by telescoping `1/x_{j-1} - 1/x_j`! -/
theorem riemannInt_inv_sq_eq (a b : Rat) (L : Nat) (ha : 0 < a) (hab : a ≤ b)
    (hf : IsLipschitzOn a b L (fun t => ofRat0 ((1 : Rat) / (t * t)))) :
    riemannInt a b (fun t => ofRat0 ((1 : Rat) / (t * t))) L hab hf =
    ofRat0 ((1 : Rat) / a - (1 : Rat) / b) := by
  apply riemannInt_eq_of_isLimitR
  apply isLimitR_of_tail_bound
  intro eps
  obtain ⟨C, hC⟩ := rat_exists_nat_gt (((b - a) * (b - a)) / (a * a * a))
  refine ⟨(C + 1) * (eps + 1), fun N hN => ?_⟩
  have hN1_pos : (0 : Rat) < ((N + 1 : Nat) : Rat) := rat_natCast_pos' (by omega)
  have hneN : ((N + 1 : Nat) : Rat) ≠ 0 := by grind
  let h : Rat := (b - a) / ((N + 1 : Nat) : Rat)
  have hh_nn : 0 ≤ h := ratDivNonneg (by grind) hN1_pos
  let x : Nat → Rat := fun j => a + ((j : Rat) / ((N + 1 : Nat) : Rat)) * (b - a)
  have hx_step : ∀ j, x (j + 1) - x j = h := by
    intro j; change (a + (((j + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (b - a)) -
      (a + ((j : Rat) / ((N + 1 : Nat) : Rat)) * (b - a)) = (b - a) / ((N + 1 : Nat) : Rat)
    rw [Rat.natCast_add]; grind
  have hx_ge_a : ∀ j, a ≤ x j := fun j => by
    have := Rat.mul_nonneg (ratDivNonneg (rat_natCast_nonneg' j) hN1_pos) (by grind : 0 ≤ b - a)
    change a ≤ a + _; grind
  have hterm : ∀ j,
      ofRat0 (h / (x (j + 1) * x (j + 1))) ≤ ofRat0 ((1 : Rat) / x j - (1 : Rat) / x (j + 1)) ∧
      ofRat0 ((1 : Rat) / x j - (1 : Rat) / x (j + 1)) - ofRat0 (h / (x (j + 1) * x (j + 1))) ≤
        ofRat0 ((h * h) / (a * a * a)) := by
    intro j
    have hxj_pos : 0 < x j := by have := hx_ge_a j; grind
    have hxj1_pos : 0 < x (j + 1) := by have := hx_ge_a (j + 1); grind
    have hne1 : x j ≠ 0 := by grind
    have hne2 : x (j + 1) ≠ 0 := by grind
    have hnea : a ≠ 0 := by grind
    have hid : (1 : Rat) / x j - (1 : Rat) / x (j + 1) = h / (x j * x (j + 1)) :=
      rat_sub_inv_eq hne1 hne2 (hx_step j)
    have hdiff : (1 : Rat) / x j - (1 : Rat) / x (j + 1) - h / (x (j + 1) * x (j + 1)) =
        (h * h) / (x j * x (j + 1) * x (j + 1)) :=
      rat_sub_inv_sq_eq hne1 hne2 (hx_step j)
    have ha3_pos : 0 < a * a * a := Rat.mul_pos (Rat.mul_pos ha ha) ha
    have hden_pos : 0 < x j * x (j + 1) * x (j + 1) := Rat.mul_pos (Rat.mul_pos hxj_pos hxj1_pos) hxj1_pos
    have hden_ge : a * a * a ≤ x j * x (j + 1) * x (j + 1) := by
      have h1 : a * a ≤ x j * x (j + 1) := by
        have hm1 := Rat.mul_le_mul_of_nonneg_right (hx_ge_a j) (Rat.le_of_lt ha)
        have hm2 := Rat.mul_le_mul_of_nonneg_left (hx_ge_a (j + 1)) (Rat.le_of_lt hxj_pos)
        grind
      have hm3 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt ha)
      have hm4 := Rat.mul_le_mul_of_nonneg_left (hx_ge_a (j + 1)) (Rat.le_of_lt (Rat.mul_pos hxj_pos hxj1_pos))
      grind
    constructor
    · rw [ofRat0_le_iff]
      have hpos_d : 0 ≤ (h * h) / (x j * x (j + 1) * x (j + 1)) :=
        ratDivNonneg (Rat.mul_nonneg hh_nn hh_nn) hden_pos
      grind
    · rw [← ofRat0_sub, ofRat0_le_iff, hdiff]
      exact rat_div_le_div_of_nonneg_left (Rat.mul_nonneg hh_nn hh_nn) ha3_pos hden_ge
  have hx0 : x 0 = a := by change a + ((0 : Rat) / _) * _ = a; grind
  have hxN1 : x (N + 1) = b := by
    change a + (((N + 1 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * (b - a) = b; grind
  have hsum_eq : riemannSum a b (fun t => ofRat0 ((1 : Rat) / (t * t))) N =
      sumR (N + 1) (fun j => ofRat0 (h / (x (j + 1) * x (j + 1)))) := by
    unfold riemannSum
    rw [← sumR_mul_left]
    apply sumR_congr; intro j _
    rw [← ofRat0_mul]; congr 1
    change h * ((1 : Rat) / (x (j + 1) * x (j + 1))) = h / (x (j + 1) * x (j + 1))
    grind
  have htel : sumR (N + 1) (fun j => ofRat0 ((1 : Rat) / x j - (1 : Rat) / x (j + 1))) =
      ofRat0 ((1 : Rat) / a - (1 : Rat) / b) := by
    have hcongr : sumR (N + 1) (fun j => ofRat0 ((1 : Rat) / x j - (1 : Rat) / x (j + 1))) =
        sumR (N + 1) (fun j => (-ofRat0 ((1 : Rat) / x (j + 1))) - (-ofRat0 ((1 : Rat) / x j))) := by
      apply sumR_congr; intro j _
      rw [ofRat0_sub, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_negR, OrderedIntRing.add_comm]
    rw [hcongr, sumR_telescope (N + 1) (fun j => -ofRat0 ((1 : Rat) / x j)), hxN1, hx0,
        OrderedIntRing.sub_eq_add_neg, neg_negR, OrderedIntRing.add_comm,
        ← OrderedIntRing.sub_eq_add_neg, ← ofRat0_sub]
  have hle0 : riemannSum a b (fun t => ofRat0 ((1 : Rat) / (t * t))) N -
      ofRat0 ((1 : Rat) / a - (1 : Rat) / b) ≤ 0 := by
    have h1 : riemannSum a b (fun t => ofRat0 ((1 : Rat) / (t * t))) N ≤ ofRat0 ((1 : Rat) / a - (1 : Rat) / b) := by
      rw [hsum_eq, ← htel]
      exact sumR_le (N + 1) (fun j _ => (hterm j).1)
    have h2 : (0 : Real0) ≤ ofRat0 ((1 : Rat) / a - (1 : Rat) / b) -
        riemannSum a b (fun t => ofRat0 ((1 : Rat) / (t * t))) N := sub_nonneg_iffR.mpr h1
    have h3 := neg_le_negR h2
    rw [show -(0 : Real0) = 0 from by
      have h := OrderedIntRing.add_neg_cancel (0 : Real0); rw [OrderedIntRing.zero_add] at h; exact h] at h3
    have heq : -(ofRat0 ((1 : Rat) / a - (1 : Rat) / b) - riemannSum a b (fun t => ofRat0 ((1 : Rat) / (t * t))) N) =
        riemannSum a b (fun t => ofRat0 ((1 : Rat) / (t * t))) N - ofRat0 ((1 : Rat) / a - (1 : Rat) / b) := by
      rw [OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]; rfl
    rw [heq] at h3; exact h3
  have hge_err : -(ofRat0 (((b - a) * (b - a)) / (a * a * a) / ((N + 1 : Nat) : Rat))) ≤
      riemannSum a b (fun t => ofRat0 ((1 : Rat) / (t * t))) N - ofRat0 ((1 : Rat) / a - (1 : Rat) / b) := by
    have h1 : ofRat0 ((1 : Rat) / a - (1 : Rat) / b) - riemannSum a b (fun t => ofRat0 ((1 : Rat) / (t * t))) N ≤
        ofNat (N + 1) * ofRat0 ((h * h) / (a * a * a)) := by
      rw [← htel, hsum_eq, ← sumR_sub, ← sumR_const]
      exact sumR_le (N + 1) (fun j _ => (hterm j).2)
    have h2 : ofNat (N + 1) * ofRat0 ((h * h) / (a * a * a)) =
        ofRat0 (((b - a) * (b - a)) / (a * a * a) / ((N + 1 : Nat) : Rat)) := by
      change ofRat0 (((N + 1 : Nat) : Int) : Rat) * ofRat0 ((h * h) / (a * a * a)) = _
      rw [← ofRat0_mul]; congr 1
      have hcast : (((N + 1 : Nat) : Int) : Rat) = ((N + 1 : Nat) : Rat) := rfl
      have hnea : a ≠ 0 := by grind
      rw [hcast]; grind
    rw [h2] at h1
    have h3 := neg_le_negR h1
    have heq : -(ofRat0 ((1 : Rat) / a - (1 : Rat) / b) - riemannSum a b (fun t => ofRat0 ((1 : Rat) / (t * t))) N) =
        riemannSum a b (fun t => ofRat0 ((1 : Rat) / (t * t))) N - ofRat0 ((1 : Rat) / a - (1 : Rat) / b) := by
      rw [OrderedIntRing.sub_eq_add_neg, neg_add_eqR, neg_negR, OrderedIntRing.add_comm]; rfl
    rw [heq] at h3; exact h3
  have herr_le : ofRat0 (((b - a) * (b - a)) / (a * a * a) / ((N + 1 : Nat) : Rat)) ≤
      OrderedNatInvRing.invNat (eps + 1) := by
    change ofRat0 (((b - a) * (b - a)) / (a * a * a) / ((N + 1 : Nat) : Rat)) ≤
      ofRat0 ((1 : Rat) / ((eps + 1 : Nat) : Rat))
    rw [ofRat0_le_iff]
    have hC1 : ((b - a) * (b - a)) / (a * a * a) ≤ ((C + 1 : Nat) : Rat) := by
      have : (C : Rat) ≤ ((C + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; grind
      grind
    have hN_ge : (((C + 1) * (eps + 1) : Nat) : Rat) ≤ ((N + 1 : Nat) : Rat) := by
      have hnat : (C + 1) * (eps + 1) ≤ N + 1 := by omega
      by_cases he : (C + 1) * (eps + 1) = N + 1
      · rw [he]; exact Rat.le_refl
      · exact Rat.le_of_lt ((rat_natCast_lt _ _).mpr (by omega))
    have h1 := rat_div_le_div_of_pos_right hC1 hN1_pos
    have he_pos : (0 : Rat) < ((eps + 1 : Nat) : Rat) := rat_natCast_pos' (by omega)
    rw [Rat.natCast_mul] at hN_ge
    have h2 := rat_div_le_inv_of_mul_le hN1_pos he_pos hN_ge
    exact Rat.le_trans h1 h2
  have hinv_nn : (0 : Real0) ≤ OrderedNatInvRing.invNat (eps + 1) := by
    change ofRat0 0 ≤ ofRat0 ((1 : Rat) / ((eps + 1 : Nat) : Rat))
    rw [ofRat0_le_iff]; exact Rat.le_of_lt (rat_inv_pos_nat eps)
  exact ⟨le_transR (neg_le_negR herr_le) hge_err, le_transR hle0 hinv_nn⟩

end ZeroTCB

end EulerGamma

