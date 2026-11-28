import EulerGamma.ChebyshevLCM

/-!
# EulerGamma.PartialFractions

Completely self-contained, zero-`sorry`, zero-custom-axiom Lean 4 formalization of:
1. Elementary `Nat`/`Int` → `Rat` cast bridge lemmas, `ratAbs`, `sumUpto`, and `RatTendstoZero`.
2. Exact alternating partial sums `eInvPartial`, `einPartial`, `APartial`, `BPartial`, `SPartial`
   and their exact finite telescoping recurrences (ZERO integrals, ZERO real analysis!).
3. Exact partial-fraction decomposition of
   `R_n(m) = ((n + m)! * n! / (2n + m + 1)!)^2`
   together with the Pascal-triangle closed form `b_{n,k} = 2 C(n,k)^2 (H_k - H_{n-k})`.
4. Exact asymptotic identity (`SPartial_tendsto`):
   `RatTendstoZero (fun M => SPartial n M - (qApt n * einPartial M - rApt n * eInvPartial M - pApt n))`
   for ALL `n ∈ ℕ`.
-/

namespace EulerGamma

/-! ### Section 0: Elementary `Nat`/`Int` → `Rat` Cast Bridge Lemmas -/

theorem rat_intCast_le (a b : Int) : (a : Rat) ≤ (b : Rat) ↔ a ≤ b := by
  rw [Rat.le_iff]; simp

theorem rat_intCast_lt (a b : Int) : (a : Rat) < (b : Rat) ↔ a < b := by
  rw [Rat.lt_iff]; simp

theorem rat_natCast_le (a b : Nat) : (a : Rat) ≤ (b : Rat) ↔ a ≤ b := by
  rw [Rat.le_iff]; simp

theorem rat_natCast_lt (a b : Nat) : (a : Rat) < (b : Rat) ↔ a < b := by
  rw [Rat.lt_iff]; simp

theorem rat_natCast_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) :=
  (rat_natCast_lt 0 n).mpr h

theorem rat_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) :=
  (rat_natCast_le 0 n).mpr (Nat.zero_le n)

theorem rat_natCast_ne_zero {n : Nat} (h : 0 < n) : (n : Rat) ≠ 0 := by
  have hp := rat_natCast_pos h; grind

theorem rat_intCast_ne_zero {z : Int} (h : z ≠ 0) : (z : Rat) ≠ 0 := by
  intro h0
  by_cases hpos : 0 < z
  · have := (rat_intCast_lt 0 z).mpr hpos; grind
  · have hneg : z < 0 := by omega
    have := (rat_intCast_lt z 0).mpr hneg; grind

theorem rat_eq_num_div_den (q : Rat) : (q.num : Rat) / (q.den : Rat) = q := by
  by_cases hq : q = 0
  · subst hq
    change ((0 : Int) : Rat) / ((1 : Nat) : Rat) = 0
    grind
  · have hinv : q⁻¹ = (q.den : Rat) / (q.num : Rat) := by
      rw [Rat.inv_def, Rat.divInt_eq_div]; rfl
    have hden : (q.den : Rat) ≠ 0 := rat_natCast_ne_zero q.den_pos
    have hnum : (q.num : Rat) ≠ 0 := by
      intro h0
      have hnum0 : q.num = 0 := by
        by_cases hpos : 0 < q.num
        · have := (rat_intCast_lt 0 q.num).mpr hpos; grind
        · by_cases hneg : q.num < 0
          · have := (rat_intCast_lt q.num 0).mpr hneg; grind
          · omega
      have hq0 : q = 0 := by
        have hlt1 : ¬ (0 < q) := by rw [Rat.lt_iff]; simp [hnum0]
        have hlt2 : ¬ (q < 0) := by rw [Rat.lt_iff]; simp [hnum0]
        grind
      exact hq hq0
    have hinv_inv : (q⁻¹)⁻¹ = q := by grind
    rw [← hinv_inv, hinv]
    grind

/-! ### Section 1: `ratAbs`, `sumUpto`, and `RatTendstoZero` -/

/-- Absolute value on `Rat` with self-contained elementary lemmas. -/
def ratAbs (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem ratAbs_nonneg (x : Rat) : 0 ≤ ratAbs x := by
  unfold ratAbs; split <;> grind

theorem le_ratAbs (x : Rat) : x ≤ ratAbs x := by
  unfold ratAbs; split <;> grind

theorem neg_le_ratAbs (x : Rat) : -x ≤ ratAbs x := by
  unfold ratAbs; split <;> grind

theorem ratAbs_le_iff {x b : Rat} : ratAbs x ≤ b ↔ (-b ≤ x ∧ x ≤ b) := by
  unfold ratAbs; split <;> constructor <;> intro h <;> grind

theorem ratAbs_lt_iff {x b : Rat} : ratAbs x < b ↔ (-b < x ∧ x < b) := by
  unfold ratAbs; split <;> constructor <;> intro h <;> grind

theorem ratAbs_of_nonneg {x : Rat} (h : 0 ≤ x) : ratAbs x = x := by
  unfold ratAbs; simp [h]

theorem ratAbs_of_nonpos {x : Rat} (h : x ≤ 0) : ratAbs x = -x := by
  unfold ratAbs; split <;> grind

theorem ratAbs_neg (x : Rat) : ratAbs (-x) = ratAbs x := by
  unfold ratAbs; split <;> split <;> grind

theorem ratAbs_add_le (x y : Rat) : ratAbs (x + y) ≤ ratAbs x + ratAbs y := by
  unfold ratAbs; split <;> split <;> split <;> grind

theorem ratAbs_sub_le (x y : Rat) : ratAbs (x - y) ≤ ratAbs x + ratAbs y := by
  have : x - y = x + (-y) := by grind
  rw [this, ← ratAbs_neg y]
  exact ratAbs_add_le x (-y)

theorem ratAbs_mul (x y : Rat) : ratAbs (x * y) = ratAbs x * ratAbs y := by
  unfold ratAbs
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · have hxy : 0 ≤ x * y := Rat.mul_nonneg hx hy
      simp [hx, hy, hxy]
    · have hy' : 0 ≤ -y := by grind
      have hxy : x * y ≤ 0 := by have := Rat.mul_nonneg hx hy'; grind
      have h1 : (if 0 ≤ x * y then x * y else -(x * y)) = -(x * y) := by split <;> grind
      simp [hx, hy, h1]; grind
  · have hx' : 0 ≤ -x := by grind
    by_cases hy : 0 ≤ y
    · have hxy : x * y ≤ 0 := by have := Rat.mul_nonneg hx' hy; grind
      have h1 : (if 0 ≤ x * y then x * y else -(x * y)) = -(x * y) := by split <;> grind
      simp [hx, hy, h1]; grind
    · have hy' : 0 ≤ -y := by grind
      have hxy : 0 ≤ x * y := by have := Rat.mul_nonneg hx' hy'; grind
      simp [hx, hy, hxy]; grind

theorem ratAbs_div {x y : Rat} (hy : 0 < y) : ratAbs (x / y) = ratAbs x / y := by
  have hy_ne : y ≠ 0 := by grind
  have h1 : ratAbs (x / y) * y = ratAbs x := by
    calc ratAbs (x / y) * y
        = ratAbs (x / y) * ratAbs y := by rw [ratAbs_of_nonneg (by grind : 0 ≤ y)]
      _ = ratAbs (x / y * y) := (ratAbs_mul (x / y) y).symm
      _ = ratAbs x := by rw [show x / y * y = x by grind]
  have h2 := congrArg (· / y) h1
  have h3 : ratAbs (x / y) * y / y = ratAbs (x / y) := by grind
  rw [← h3, h2]

theorem rat_div_le_div_of_nonneg_left {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := by grind
  have h1 : a * b ≤ a * c := Rat.mul_le_mul_of_nonneg_left hbc ha
  have hbc_pos : 0 < b * c := Rat.mul_pos hb hc
  have hinv_pos : 0 ≤ (b * c)⁻¹ := by
    have := Rat.inv_pos.mpr hbc_pos; grind
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 hinv_pos
  have hlhs : a * b * (b * c)⁻¹ = a / c := by grind
  have hrhs : a * c * (b * c)⁻¹ = a / b := by grind
  rw [hlhs, hrhs] at h2
  exact h2

theorem rat_div_le_div_of_pos_right {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  have hinv : 0 ≤ c⁻¹ := by have := Rat.inv_pos.mpr hc; grind
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right hab hinv

theorem rat_div_lt_div_of_pos_right {a b c : Rat} (hab : a < b) (hc : 0 < c) :
    a / c < b / c := by
  have hinv : 0 < c⁻¹ := Rat.inv_pos.mpr hc
  have hdiff : 0 < (b - a) * c⁻¹ := Rat.mul_pos (by grind) hinv
  rw [Rat.div_def, Rat.div_def]
  grind

/-- Finite inclusive sum `∑_{k=0}^n f k` over `Rat`. -/
def sumUpto (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => f 0
  | n + 1 => sumUpto n f + f (n + 1)

theorem sumUpto_congr {n : Nat} {f g : Nat → Rat} (h : ∀ k, k ≤ n → f k = g k) :
    sumUpto n f = sumUpto n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumUpto, ih (fun k hk => h k (by omega)), h (n + 1) (Nat.le_refl _)]

theorem sumUpto_zero_fn (n : Nat) : sumUpto n (fun _ => (0 : Rat)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumUpto, ih]; grind

theorem sumUpto_add (n : Nat) (f g : Nat → Rat) :
    sumUpto n (fun k => f k + g k) = sumUpto n f + sumUpto n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumUpto, ih]; grind

theorem sumUpto_sub (n : Nat) (f g : Nat → Rat) :
    sumUpto n (fun k => f k - g k) = sumUpto n f - sumUpto n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumUpto, ih]; grind

theorem sumUpto_neg (n : Nat) (f : Nat → Rat) :
    sumUpto n (fun k => -(f k)) = -(sumUpto n f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumUpto, ih]; grind

theorem sumUpto_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumUpto n (fun k => c * f k) = c * sumUpto n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumUpto, ih]; grind

theorem sumUpto_mul_right (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumUpto n (fun k => f k * c) = sumUpto n f * c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumUpto, ih]; grind

theorem sumUpto_swap (m n : Nat) (f : Nat → Nat → Rat) :
    sumUpto m (fun i => sumUpto n (fun j => f i j)) =
    sumUpto n (fun j => sumUpto m (fun i => f i j)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumUpto, ih, ← sumUpto_add]

theorem sumUpto_le {n : Nat} {f g : Nat → Rat} (h : ∀ k, k ≤ n → f k ≤ g k) :
    sumUpto n f ≤ sumUpto n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h (n + 1) (Nat.le_refl _)
    simp only [sumUpto]; grind

theorem ratAbs_sumUpto_le (n : Nat) (f : Nat → Rat) :
    ratAbs (sumUpto n f) ≤ sumUpto n (fun k => ratAbs (f k)) := by
  induction n with
  | zero =>
    simp only [sumUpto]
    exact Rat.le_refl
  | succ n ih =>
    simp only [sumUpto]
    have h1 := ratAbs_add_le (sumUpto n f) (f (n + 1))
    grind

theorem sumUpto_succ_shift (n : Nat) (f : Nat → Rat) :
    sumUpto (n + 1) f = f 0 + sumUpto n (fun k => f (k + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumUpto (n + 1) f + f (n + 2) = f 0 + (sumUpto n (fun k => f (k + 1)) + f (n + 2))
    rw [ih]; grind

theorem sumUpto_single {n k0 : Nat} (hk0 : k0 ≤ n) (f : Nat → Rat)
    (h0 : ∀ k, k ≤ n → k ≠ k0 → f k = 0) :
    sumUpto n f = f k0 := by
  induction n with
  | zero =>
    have : k0 = 0 := by omega
    subst this; rfl
  | succ n ih =>
    simp only [sumUpto]
    by_cases heq : k0 = n + 1
    · subst heq
      have hzero : sumUpto n f = 0 := by
        rw [sumUpto_congr (g := fun _ => 0) (fun k hk => h0 k (by omega) (by omega)),
            sumUpto_zero_fn]
      rw [hzero]; grind
    · rw [ih (by omega) (fun k hk hne => h0 k (by omega) hne),
          h0 (n + 1) (Nat.le_refl _) (by omega)]
      grind

/-- Rational sequence convergence to `0`: `∀ ε > 0, ∃ M0, ∀ M ≥ M0, |s M| < ε`. -/
def RatTendstoZero (s : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ M0 : Nat, ∀ M, M0 ≤ M → ratAbs (s M) < ε

theorem RatTendstoZero.zero : RatTendstoZero (fun _ => 0) := by
  intro ε hε
  refine ⟨0, fun _ _ => ?_⟩
  rw [ratAbs_of_nonneg (by grind : (0 : Rat) ≤ 0)]
  exact hε

theorem RatTendstoZero.congr {s t : Nat → Rat} (h : ∀ M, s M = t M)
    (hs : RatTendstoZero s) : RatTendstoZero t := by
  intro ε hε
  obtain ⟨M0, hM0⟩ := hs ε hε
  exact ⟨M0, fun M hM => by rw [← h M]; exact hM0 M hM⟩

theorem RatTendstoZero.add {s t : Nat → Rat}
    (hs : RatTendstoZero s) (ht : RatTendstoZero t) :
    RatTendstoZero (fun M => s M + t M) := by
  intro ε hε
  obtain ⟨M1, h1⟩ := hs (ε / 2) (by grind)
  obtain ⟨M2, h2⟩ := ht (ε / 2) (by grind)
  refine ⟨max M1 M2, fun M hM => ?_⟩
  have a1 := h1 M (by omega)
  have a2 := h2 M (by omega)
  have htri := ratAbs_add_le (s M) (t M)
  grind

theorem RatTendstoZero.neg {s : Nat → Rat} (hs : RatTendstoZero s) :
    RatTendstoZero (fun M => -(s M)) := by
  intro ε hε
  obtain ⟨M0, hM0⟩ := hs ε hε
  exact ⟨M0, fun M hM => by rw [ratAbs_neg]; exact hM0 M hM⟩

theorem RatTendstoZero.sub {s t : Nat → Rat}
    (hs : RatTendstoZero s) (ht : RatTendstoZero t) :
    RatTendstoZero (fun M => s M - t M) := by
  have h := hs.add ht.neg
  exact h.congr (fun M => by grind)

theorem RatTendstoZero.mul_left {s : Nat → Rat} (c : Rat) (hs : RatTendstoZero s) :
    RatTendstoZero (fun M => c * s M) := by
  intro ε hε
  have hden : 0 < ratAbs c + 1 := by have := ratAbs_nonneg c; grind
  have hε' : 0 < ε / (ratAbs c + 1) := by
    rw [Rat.div_def]
    exact Rat.mul_pos hε (Rat.inv_pos.mpr hden)
  obtain ⟨M0, hM0⟩ := hs (ε / (ratAbs c + 1)) hε'
  refine ⟨M0, fun M hM => ?_⟩
  rw [ratAbs_mul]
  have h1 : ratAbs (s M) < ε / (ratAbs c + 1) := hM0 M hM
  have h2 : ratAbs c * ratAbs (s M) ≤ ratAbs c * (ε / (ratAbs c + 1)) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) (ratAbs_nonneg c)
  have h3 : ratAbs c * (ε / (ratAbs c + 1)) < ε := by
    have hdiff : ε - ratAbs c * (ε / (ratAbs c + 1)) = ε / (ratAbs c + 1) := by grind
    grind
  grind

theorem RatTendstoZero.sumUpto (n : Nat) (f : Nat → Nat → Rat)
    (hf : ∀ k, k ≤ n → RatTendstoZero (f k)) :
    RatTendstoZero (fun M => sumUpto n (fun k => f k M)) := by
  induction n with
  | zero => exact hf 0 (Nat.le_refl 0)
  | succ n ih =>
    have h1 := ih (fun k hk => hf k (by omega))
    have h2 := hf (n + 1) (Nat.le_refl _)
    exact (h1.add h2).congr (fun _ => rfl)

theorem RatTendstoZero.of_le {s t : Nat → Rat} (N0 : Nat)
    (hle : ∀ M, N0 ≤ M → ratAbs (s M) ≤ t M)
    (ht : RatTendstoZero t) : RatTendstoZero s := by
  intro ε hε
  obtain ⟨M0, hM0⟩ := ht ε hε
  refine ⟨max N0 M0, fun M hM => ?_⟩
  have h1 := hle M (by omega)
  have h2 := hM0 M (by omega)
  have h3 := le_ratAbs (t M)
  grind

/-- Archimedean property on `Rat`: for any `ε > 0`, there is `N : Nat` with `1 / (N + 1) < ε`. -/
theorem exists_nat_inv_lt {ε : Rat} (hε : 0 < ε) :
    ∃ N : Nat, (1 : Rat) / ((N + 1 : Nat) : Rat) < ε := by
  refine ⟨ε.den, ?_⟩
  have hnum_pos : 0 < ε.num := by
    rw [Rat.lt_iff] at hε; simp at hε; exact hε
  have hden_pos : (0 : Rat) < (ε.den : Rat) := rat_natCast_pos ε.den_pos
  have hden1_pos : (0 : Rat) < ((ε.den + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos _)
  have h1 : (1 : Rat) ≤ (ε.num : Rat) := (rat_intCast_le 1 ε.num).mpr (by omega)
  have h2 : (1 : Rat) / (ε.den : Rat) ≤ ε :=
    calc (1 : Rat) / (ε.den : Rat)
        ≤ (ε.num : Rat) / (ε.den : Rat) := rat_div_le_div_of_pos_right h1 hden_pos
      _ = ε := rat_eq_num_div_den ε
  have h3 : (1 : Rat) / ((ε.den + 1 : Nat) : Rat) < (1 : Rat) / (ε.den : Rat) := by
    have hinv_pos : (0 : Rat) < (1 : Rat) / ((ε.den : Rat) * ((ε.den + 1 : Nat) : Rat)) := by
      rw [Rat.div_def, Rat.one_mul]
      exact Rat.inv_pos.mpr (Rat.mul_pos hden_pos hden1_pos)
    have hadd : ((ε.den + 1 : Nat) : Rat) = (ε.den : Rat) + 1 := by
      rw [Rat.natCast_add]; rfl
    have hdiff : (1 : Rat) / (ε.den : Rat) - (1 : Rat) / ((ε.den + 1 : Nat) : Rat) =
        (1 : Rat) / ((ε.den : Rat) * ((ε.den + 1 : Nat) : Rat)) := by
      rw [hadd]; grind
    grind
  grind

theorem le_fact (n : Nat) : n ≤ fact n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      have hpos : 1 ≤ fact (m + 1) := fact_pos (m + 1)
      rw [fact]
      calc m + 2 = (m + 2) * 1 := (Nat.mul_one _).symm
        _ ≤ (m + 2) * fact (m + 1) := Nat.mul_le_mul_left _ hpos

theorem RatTendstoZero.inv_fact :
    RatTendstoZero (fun M => (1 : Rat) / (fact M : Rat)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_inv_lt hε
  refine ⟨N + 1, fun M hM => ?_⟩
  have hfac_pos : (0 : Rat) < (fact M : Rat) := rat_natCast_pos (fact_pos M)
  have hN1_pos : (0 : Rat) < ((N + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos N)
  have hge : ((N + 1 : Nat) : Rat) ≤ (fact M : Rat) :=
    (rat_natCast_le (N + 1) (fact M)).mpr (Nat.le_trans hM (le_fact M))
  have hdiv : (1 : Rat) / (fact M : Rat) ≤ (1 : Rat) / ((N + 1 : Nat) : Rat) :=
    rat_div_le_div_of_nonneg_left (by grind) hN1_pos hge
  have hnn : (0 : Rat) ≤ (1 : Rat) / (fact M : Rat) := by
    rw [Rat.div_def, Rat.one_mul]; have := Rat.inv_pos.mpr hfac_pos; grind
  rw [ratAbs_of_nonneg hnn]
  grind

/-! ### Section 2: Sign Powers, Alternating Partial Sums, and Exact Telescoping -/

/-- Alternating sign `(-1)^m` in `Rat`. -/
def signPow (m : Nat) : Rat := if m % 2 = 0 then 1 else -1

theorem signPow_zero : signPow 0 = 1 := rfl

theorem signPow_succ (m : Nat) : signPow (m + 1) = -(signPow m) := by
  unfold signPow
  by_cases h : m % 2 = 0
  · have h1 : (m + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (m + 1) % 2 = 0 := by omega
    simp [h, h1]

theorem signPow_add (a b : Nat) : signPow (a + b) = signPow a * signPow b := by
  unfold signPow
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]; grind

theorem signPow_mul_self (m : Nat) : signPow m * signPow m = 1 := by
  unfold signPow
  split <;> grind

theorem ratAbs_signPow (m : Nat) : ratAbs (signPow m) = 1 := by
  unfold signPow
  split
  · rw [ratAbs_of_nonneg (by decide : (0 : Rat) ≤ 1)]
  · rw [ratAbs_neg, ratAbs_of_nonneg (by decide : (0 : Rat) ≤ 1)]

/-- `M`-th partial sum of `e^{-1} = ∑_{m=0}^∞ (-1)^m / m!`. -/
def eInvPartial (M : Nat) : Rat :=
  sumUpto M (fun m => signPow m / (fact m : Rat))

/-- `M`-th partial sum of `A(K) = ∑_{m=0}^∞ (-1)^m / (m! (m + K))`. -/
def APartial (K M : Nat) : Rat :=
  sumUpto M (fun m => signPow m / ((fact m : Rat) * ((m + K : Nat) : Rat)))

/-- `M`-th partial sum of `B(K) = ∑_{m=0}^∞ (-1)^m / (m! (m + K)^2)`. -/
def BPartial (K M : Nat) : Rat :=
  sumUpto M (fun m => signPow m / ((fact m : Rat) * ((m + K : Nat) : Rat) * ((m + K : Nat) : Rat)))

/-- `M`-th partial sum of `Ein(1) = ∑_{m=0}^∞ (-1)^m / (m! (m + 1)^2) = ∑_{j=1}^{M+1} (-1)^{j-1} / (j * j!)`. -/
def einPartial (M : Nat) : Rat := BPartial 1 M

/-- Exact base identity: `A(1, M) = 1 - eInvPartial M + (-1)^M / (M + 1)!`. -/
theorem APartial_one (M : Nat) :
    APartial 1 M = 1 - eInvPartial M + signPow M / (fact (M + 1) : Rat) := by
  induction M with
  | zero =>
    unfold APartial eInvPartial sumUpto signPow fact
    change (1 : Rat) / ((1 : Rat) * (1 : Rat)) = 1 - (1 : Rat) / (1 : Rat) + (1 : Rat) / (1 : Rat)
    grind
  | succ M ih =>
    simp only [APartial, eInvPartial, sumUpto] at ih ⊢
    rw [ih, signPow_succ M]
    have hf : (fact (M + 2) : Rat) = ((M + 2 : Nat) : Rat) * (fact (M + 1) : Rat) := by
      simp only [fact, Rat.natCast_mul]
    have hf1 : (fact (M + 1) : Rat) = ((M + 1 : Nat) : Rat) * (fact M : Rat) := by
      simp only [fact, Rat.natCast_mul]
    have hpos1 : (fact M : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos M)
    have hpos2 : ((M + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos M)
    have hpos3 : ((M + 2 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos _)
    have hidx : ((M + 1 + 1 : Nat) : Rat) = ((M + 2 : Nat) : Rat) := rfl
    rw [hf, hf1, hidx]
    grind

/-- Exact finite telescoping step for `A`:
`A(K+1, M) = K * A(K, M) - eInvPartial M + (-1)^M / (M! (M + K + 1))`. -/
theorem APartial_succ (K M : Nat) (hK : 1 ≤ K) :
    APartial (K + 1) M = (K : Rat) * APartial K M - eInvPartial M +
      signPow M / ((fact M : Rat) * ((M + (K + 1) : Nat) : Rat)) := by
  induction M with
  | zero =>
    simp only [APartial, eInvPartial, sumUpto, signPow, fact, Nat.zero_add]
    have hK0 : (K : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hK1 : ((K + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos K)
    grind
  | succ M ih =>
    simp only [APartial, eInvPartial, sumUpto] at ih ⊢
    rw [ih, signPow_succ M]
    have hf1 : (fact (M + 1) : Rat) = ((M + 1 : Nat) : Rat) * (fact M : Rat) := by
      simp only [fact, Rat.natCast_mul]
    have h1 : (fact M : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos M)
    have h2 : ((M + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos M)
    have h3 : ((M + 1 + K : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have h4 : ((M + 1 + (K + 1) : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have h5 : ((M + (K + 1) : Nat) : Rat) = ((M + 1 + K : Nat) : Rat) := by
      rw [show M + (K + 1) = M + 1 + K by omega]
    have h6 : ((M + 1 + K : Nat) : Rat) = ((M + 1 : Nat) : Rat) + (K : Rat) :=
      Rat.natCast_add (M + 1) K
    rw [hf1, h5]
    -- Use h6 for the algebraic cancellation: K/(M+1+K) - 1 = -(M+1)/(M+1+K)
    have hrel : (K : Rat) / ((M + 1 + K : Nat) : Rat) - 1 =
        -((M + 1 : Nat) : Rat) / ((M + 1 + K : Nat) : Rat) := by
      rw [h6]; grind
    grind

/-- Exact finite telescoping step for `B`:
`B(K+1, M) = K * B(K, M) - A(K, M) + (-1)^M / (M! (M + K + 1)^2)`. -/
theorem BPartial_succ (K M : Nat) (hK : 1 ≤ K) :
    BPartial (K + 1) M = (K : Rat) * BPartial K M - APartial K M +
      signPow M / ((fact M : Rat) * ((M + (K + 1) : Nat) : Rat) * ((M + (K + 1) : Nat) : Rat)) := by
  induction M with
  | zero =>
    simp only [BPartial, APartial, sumUpto, signPow, fact, Nat.zero_add]
    have hK0 : (K : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hK1 : ((K + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos K)
    grind
  | succ M ih =>
    simp only [BPartial, APartial, sumUpto] at ih ⊢
    rw [ih, signPow_succ M]
    have hf1 : (fact (M + 1) : Rat) = ((M + 1 : Nat) : Rat) * (fact M : Rat) := by
      simp only [fact, Rat.natCast_mul]
    have h1 : (fact M : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos M)
    have h2 : ((M + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos M)
    have h3 : ((M + 1 + K : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have h4 : ((M + 1 + (K + 1) : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have h5 : ((M + (K + 1) : Nat) : Rat) = ((M + 1 + K : Nat) : Rat) := by
      rw [show M + (K + 1) = M + 1 + K by omega]
    have h6 : ((M + 1 + K : Nat) : Rat) = ((M + 1 : Nat) : Rat) + (K : Rat) :=
      Rat.natCast_add (M + 1) K
    rw [hf1, h5]
    -- Direct algebraic equality on the two new terms:
    have hstep :
        signPow M / ((fact M : Rat) * ((M + 1 + K : Nat) : Rat) * ((M + 1 + K : Nat) : Rat)) =
        (K : Rat) * (-signPow M / (((M + 1 : Nat) : Rat) * (fact M : Rat) * ((M + 1 + K : Nat) : Rat) * ((M + 1 + K : Nat) : Rat))) -
        (-signPow M / (((M + 1 : Nat) : Rat) * (fact M : Rat) * ((M + 1 + K : Nat) : Rat))) := by
      rw [h6] at h3 ⊢
      grind
    grind

/-! ### Section 3: Exact Recursive Coefficients of `A(K)` and `B(K)` -/

/-- Coefficient of `e^{-1}` in `A(K)` (for `K ≥ 1`). -/
def aEinv : Nat → Int
  | 0 => 0
  | 1 => -1
  | K + 1 => (K : Int) * aEinv K - 1

/-- Constant term in `A(K)` (for `K ≥ 1`): equals `(K - 1)!`. -/
def aConst : Nat → Int
  | 0 => 0
  | 1 => 1
  | K + 1 => (K : Int) * aConst K

/-- Coefficient of `Ein(1)` in `B(K)` (for `K ≥ 1`): equals `(K - 1)!`. -/
def bEin : Nat → Int
  | 0 => 0
  | 1 => 1
  | K + 1 => (K : Int) * bEin K

/-- Coefficient of `e^{-1}` in `B(K)` (for `K ≥ 1`). -/
def bEinv : Nat → Int
  | 0 => 0
  | 1 => 0
  | K + 1 => (K : Int) * bEinv K - aEinv K

/-- Constant term in `B(K)` (for `K ≥ 1`): equals `-(K - 1)! * H_{K - 1}`. -/
def bConst : Nat → Int
  | 0 => 0
  | 1 => 0
  | K + 1 => (K : Int) * bConst K - aConst K

theorem aEinv_succ (K : Nat) (hK : 1 ≤ K) : aEinv (K + 1) = (K : Int) * aEinv K - 1 := by
  cases K with | zero => omega | succ K' => rfl

theorem aConst_succ (K : Nat) (hK : 1 ≤ K) : aConst (K + 1) = (K : Int) * aConst K := by
  cases K with | zero => omega | succ K' => rfl

theorem bEin_succ (K : Nat) (hK : 1 ≤ K) : bEin (K + 1) = (K : Int) * bEin K := by
  cases K with | zero => omega | succ K' => rfl

theorem bEinv_succ (K : Nat) (hK : 1 ≤ K) : bEinv (K + 1) = (K : Int) * bEinv K - aEinv K := by
  cases K with | zero => omega | succ K' => rfl

theorem bConst_succ (K : Nat) (hK : 1 ≤ K) : bConst (K + 1) = (K : Int) * bConst K - aConst K := by
  cases K with | zero => omega | succ K' => rfl

theorem aConst_eq_fact (k : Nat) : aConst (k + 1) = (fact k : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [aConst_succ (k + 1) (by omega), ih, fact, Int.natCast_mul]

theorem bEin_eq_fact (k : Nat) : bEin (k + 1) = (fact k : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bEin_succ (k + 1) (by omega), ih, fact, Int.natCast_mul]

/-- Rational harmonic number `H_k = ∑_{j=1}^k 1/j`. -/
def harmonicRat : Nat → Rat
  | 0 => 0
  | k + 1 => harmonicRat k + (1 : Rat) / ((k + 1 : Nat) : Rat)

theorem bConst_eq_neg_fact_harmonic (k : Nat) :
    (bConst (k + 1) : Rat) = -((fact k : Rat) * harmonicRat k) := by
  induction k with
  | zero =>
    change ((0 : Int) : Rat) = -((1 : Rat) * (0 : Rat))
    grind
  | succ k ih =>
    have hrec := bConst_succ (k + 1) (by omega)
    have ha := aConst_eq_fact k
    have hcast : (bConst (k + 2) : Rat) =
        ((k + 1 : Nat) : Rat) * (bConst (k + 1) : Rat) - (aConst (k + 1) : Rat) := by
      rw [hrec, Rat.intCast_sub, Rat.intCast_mul]; rfl
    rw [hcast, ih, ha]
    have hfa : (fact (k + 1) : Rat) = ((k + 1 : Nat) : Rat) * (fact k : Rat) := by
      simp only [fact, Rat.natCast_mul]
    rw [hfa, harmonicRat]
    have hk1 : ((k + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos k)
    change ((k + 1 : Nat) : Rat) * -((fact k : Rat) * harmonicRat k) - (fact k : Rat) = _
    grind

/-- Exact convergence of `APartial K M` to `aEinv K * e^{-1} + aConst K`. -/
theorem APartial_tendsto (K : Nat) (hK : 1 ≤ K) :
    RatTendstoZero (fun M => APartial K M - (aEinv K : Rat) * eInvPartial M - (aConst K : Rat)) := by
  induction K with
  | zero => omega
  | succ K ih =>
    cases K with
    | zero =>
      apply RatTendstoZero.of_le 0 _ RatTendstoZero.inv_fact
      intro M _
      have h1 := APartial_one M
      have hdiff : APartial 1 M - (aEinv 1 : Rat) * eInvPartial M - (aConst 1 : Rat) =
          signPow M / (fact (M + 1) : Rat) := by
        simp only [aEinv, aConst]; rw [h1]; grind
      rw [hdiff, ratAbs_div (rat_natCast_pos (fact_pos (M + 1))), ratAbs_signPow]
      have hle : fact M ≤ fact (M + 1) := by
        rw [fact]
        calc fact M = 1 * fact M := (Nat.one_mul _).symm
          _ ≤ (M + 1) * fact M := Nat.mul_le_mul_right _ (Nat.succ_pos M)
      exact rat_div_le_div_of_nonneg_left (by grind) (rat_natCast_pos (fact_pos M))
        ((rat_natCast_le _ _).mpr hle)
    | succ K' =>
      have hK1 : 1 ≤ K' + 1 := by omega
      have hih := ih hK1
      have htail : RatTendstoZero (fun M =>
          signPow M / ((fact M : Rat) * ((M + (K' + 2) : Nat) : Rat))) := by
        apply RatTendstoZero.of_le 0 _ RatTendstoZero.inv_fact
        intro M _
        have hfm_pos : (0 : Rat) < (fact M : Rat) := rat_natCast_pos (fact_pos M)
        have hmk_pos : (0 : Rat) < ((M + (K' + 2) : Nat) : Rat) := rat_natCast_pos (by omega)
        have hpos : (0 : Rat) < (fact M : Rat) * ((M + (K' + 2) : Nat) : Rat) :=
          Rat.mul_pos hfm_pos hmk_pos
        rw [ratAbs_div hpos, ratAbs_signPow]
        have hge : (fact M : Rat) ≤ (fact M : Rat) * ((M + (K' + 2) : Nat) : Rat) := by
          have h1 : (1 : Rat) ≤ ((M + (K' + 2) : Nat) : Rat) := (rat_natCast_le 1 _).mpr (by omega)
          have := Rat.mul_le_mul_of_nonneg_left h1 (by grind : (0 : Rat) ≤ (fact M : Rat))
          grind
        exact rat_div_le_div_of_nonneg_left (by grind) hfm_pos hge
      have hcomb := (hih.mul_left ((K' + 1 : Nat) : Rat)).add htail
      apply hcomb.congr
      intro M
      have hstep := APartial_succ (K' + 1) M hK1
      have hae := aEinv_succ (K' + 1) hK1
      have hac := aConst_succ (K' + 1) hK1
      have hae_r : (aEinv (K' + 2) : Rat) = ((K' + 1 : Nat) : Rat) * (aEinv (K' + 1) : Rat) - 1 := by
        rw [hae, Rat.intCast_sub, Rat.intCast_mul]; rfl
      have hac_r : (aConst (K' + 2) : Rat) = ((K' + 1 : Nat) : Rat) * (aConst (K' + 1) : Rat) := by
        rw [hac, Rat.intCast_mul]; rfl
      rw [hstep, hae_r, hac_r]
      grind

/-- Exact convergence of `BPartial K M` to `bEin K * Ein(1) + bEinv K * e^{-1} + bConst K`. -/
theorem BPartial_tendsto (K : Nat) (hK : 1 ≤ K) :
    RatTendstoZero (fun M =>
      BPartial K M - (bEin K : Rat) * einPartial M - (bEinv K : Rat) * eInvPartial M - (bConst K : Rat)) := by
  induction K with
  | zero => omega
  | succ K ih =>
    cases K with
    | zero =>
      apply RatTendstoZero.zero.congr
      intro M
      change (0 : Rat) = BPartial 1 M - (1 : Rat) * BPartial 1 M - (0 : Rat) * eInvPartial M - (0 : Rat)
      grind
    | succ K' =>
      have hK1 : 1 ≤ K' + 1 := by omega
      have hih := ih hK1
      have hA := APartial_tendsto (K' + 1) hK1
      have htail : RatTendstoZero (fun M =>
          signPow M / ((fact M : Rat) * ((M + (K' + 2) : Nat) : Rat) * ((M + (K' + 2) : Nat) : Rat))) := by
        apply RatTendstoZero.of_le 0 _ RatTendstoZero.inv_fact
        intro M _
        have hfm_pos : (0 : Rat) < (fact M : Rat) := rat_natCast_pos (fact_pos M)
        have hpos1 : (0 : Rat) < ((M + (K' + 2) : Nat) : Rat) := rat_natCast_pos (by omega)
        have hpos : (0 : Rat) < (fact M : Rat) * ((M + (K' + 2) : Nat) : Rat) * ((M + (K' + 2) : Nat) : Rat) :=
          Rat.mul_pos (Rat.mul_pos hfm_pos hpos1) hpos1
        rw [ratAbs_div hpos, ratAbs_signPow]
        have hge : (fact M : Rat) ≤
            (fact M : Rat) * ((M + (K' + 2) : Nat) : Rat) * ((M + (K' + 2) : Nat) : Rat) := by
          have ha : (1 : Rat) ≤ ((M + (K' + 2) : Nat) : Rat) := (rat_natCast_le 1 _).mpr (by omega)
          have h1 : (1 : Rat) ≤ ((M + (K' + 2) : Nat) : Rat) * ((M + (K' + 2) : Nat) : Rat) := by
            have := Rat.mul_le_mul_of_nonneg_left ha (by grind : (0 : Rat) ≤ ((M + (K' + 2) : Nat) : Rat))
            grind
          have := Rat.mul_le_mul_of_nonneg_left h1 (by grind : (0 : Rat) ≤ (fact M : Rat))
          grind
        exact rat_div_le_div_of_nonneg_left (by grind) hfm_pos hge
      have hcomb := ((hih.mul_left ((K' + 1 : Nat) : Rat)).sub hA).add htail
      apply hcomb.congr
      intro M
      have hstep := BPartial_succ (K' + 1) M hK1
      have hbe := bEin_succ (K' + 1) hK1
      have hbi := bEinv_succ (K' + 1) hK1
      have hbc := bConst_succ (K' + 1) hK1
      have hbe_r : (bEin (K' + 2) : Rat) = ((K' + 1 : Nat) : Rat) * (bEin (K' + 1) : Rat) := by
        rw [hbe, Rat.intCast_mul]; rfl
      have hbi_r : (bEinv (K' + 2) : Rat) = ((K' + 1 : Nat) : Rat) * (bEinv (K' + 1) : Rat) - (aEinv (K' + 1) : Rat) := by
        rw [hbi, Rat.intCast_sub, Rat.intCast_mul]; rfl
      have hbc_r : (bConst (K' + 2) : Rat) = ((K' + 1 : Nat) : Rat) * (bConst (K' + 1) : Rat) - (aConst (K' + 1) : Rat) := by
        rw [hbc, Rat.intCast_sub, Rat.intCast_mul]; rfl
      rw [hstep, hbe_r, hbi_r, hbc_r]
      grind

/-! ### Section 4: Exact Partial-Fraction Decomposition of `R_n(m)` and Pascal Closed Form for `b_{n,k}` -/

/-- Rising product `∏_{k=0}^n (x + k)` in `Rat`. -/
def risingProd (x : Rat) : Nat → Rat
  | 0 => x
  | n + 1 => risingProd x n * (x + ((n + 1 : Nat) : Rat))

theorem risingProd_ne_zero {x : Rat} {n : Nat} (h : ∀ k, k ≤ n → x + (k : Rat) ≠ 0) :
    risingProd x n ≠ 0 := by
  induction n with
  | zero =>
    have h0 := h 0 (Nat.le_refl 0)
    simp only [risingProd]; grind
  | succ n ih =>
    simp only [risingProd]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h (n + 1) (Nat.le_refl _)
    exact fun hzero => by
      rcases Rat.mul_eq_zero.mp hzero with ha | hb
      · exact h1 ha
      · exact h2 hb

theorem risingProd_shift (x : Rat) (n : Nat) :
    risingProd x (n + 1) = x * risingProd (x + 1) n := by
  induction n with
  | zero =>
    simp only [risingProd]
    change x * (x + (1 : Rat)) = x * (x + 1)
    rfl
  | succ n ih =>
    have h1 : x + ((n + 1 + 1 : Nat) : Rat) = (x + 1) + ((n + 1 : Nat) : Rat) := by
      rw [show n + 1 + 1 = 1 + (n + 1) by omega, Rat.natCast_add]
      change x + ((1 : Rat) + ((n + 1 : Nat) : Rat)) = (x + 1) + ((n + 1 : Nat) : Rat)
      grind
    calc risingProd x (n + 1 + 1)
        = risingProd x (n + 1) * (x + ((n + 1 + 1 : Nat) : Rat)) := rfl
      _ = (x * risingProd (x + 1) n) * ((x + 1) + ((n + 1 : Nat) : Rat)) := by rw [ih, h1]
      _ = x * (risingProd (x + 1) n * ((x + 1) + ((n + 1 : Nat) : Rat))) := by grind
      _ = x * risingProd (x + 1) (n + 1) := rfl

/-- Exact simple partial-fraction identity:
`n! / ∏_{k=0}^n (x + k) = ∑_{k=0}^n (-1)^k C(n, k) / (x + k)`. -/
theorem partial_fraction_simple (n : Nat) (x : Rat)
    (hx : ∀ k, k ≤ n → x + (k : Rat) ≠ 0) :
    (fact n : Rat) / risingProd x n =
      sumUpto n (fun k => signPow k * (choose n k : Rat) / (x + (k : Rat))) := by
  induction n generalizing x with
  | zero =>
    simp only [fact, risingProd, sumUpto, signPow, choose]
    have h0 := hx 0 (Nat.le_refl 0)
    grind
  | succ n ih =>
    have hx0 : ∀ k, k ≤ n → x + (k : Rat) ≠ 0 := fun k hk => hx k (by omega)
    have hx1 : ∀ k, k ≤ n → (x + 1) + (k : Rat) ≠ 0 := by
      intro k hk
      have := hx (k + 1) (by omega)
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add]; rfl
      rw [hcast] at this; grind
    have hih0 := ih x hx0
    have hih1 := ih (x + 1) hx1
    have hp0 : risingProd x n ≠ 0 := risingProd_ne_zero hx0
    have hp1 : risingProd (x + 1) n ≠ 0 := risingProd_ne_zero hx1
    have hprod_ne : risingProd x (n + 1) ≠ 0 := risingProd_ne_zero hx
    -- Telescoping identity: (n+1)! / risingProd x (n+1) = n! / risingProd x n - n! / risingProd (x+1) n
    have htele : (fact (n + 1) : Rat) / risingProd x (n + 1) =
        (fact n : Rat) / risingProd x n - (fact n : Rat) / risingProd (x + 1) n := by
      have h1 : risingProd x (n + 1) = risingProd x n * (x + ((n + 1 : Nat) : Rat)) := rfl
      have h2 : risingProd x (n + 1) = x * risingProd (x + 1) n := risingProd_shift x n
      have hfac : (fact (n + 1) : Rat) = ((n + 1 : Nat) : Rat) * (fact n : Rat) := by
        simp only [fact, Rat.natCast_mul]
      have hclear : ((fact n : Rat) / risingProd x n - (fact n : Rat) / risingProd (x + 1) n) *
          risingProd x (n + 1) = (fact (n + 1) : Rat) := by
        have hdist : ((fact n : Rat) / risingProd x n - (fact n : Rat) / risingProd (x + 1) n) *
            risingProd x (n + 1) =
            (fact n : Rat) / risingProd x n * risingProd x (n + 1) -
            (fact n : Rat) / risingProd (x + 1) n * risingProd x (n + 1) := by grind
        rw [hdist, hfac]
        have t1 : (fact n : Rat) / risingProd x n * risingProd x (n + 1) =
            (fact n : Rat) * (x + ((n + 1 : Nat) : Rat)) := by
          rw [h1]; grind
        have t2 : (fact n : Rat) / risingProd (x + 1) n * risingProd x (n + 1) =
            (fact n : Rat) * x := by
          rw [h2]; grind
        rw [t1, t2]; grind
      have := congrArg (· / risingProd x (n + 1)) hclear
      have hcancel : ((fact n : Rat) / risingProd x n - (fact n : Rat) / risingProd (x + 1) n) *
          risingProd x (n + 1) / risingProd x (n + 1) =
          (fact n : Rat) / risingProd x n - (fact n : Rat) / risingProd (x + 1) n := by grind
      rw [hcancel] at this
      exact this.symm
    rw [htele, hih0, hih1]
    have hsplit_rhs : sumUpto (n + 1) (fun k => signPow k * (choose (n + 1) k : Rat) / (x + (k : Rat))) =
        (signPow 0 * (choose n 0 : Rat) / (x + (0 : Rat))) +
        sumUpto n (fun k => signPow (k + 1) * (choose (n + 1) (k + 1) : Rat) / (x + ((k + 1 : Nat) : Rat))) := by
      rw [sumUpto_succ_shift]; simp [choose]
    have hsplit_g0 : sumUpto n (fun k => signPow k * (choose n k : Rat) / (x + (k : Rat))) =
        (signPow 0 * (choose n 0 : Rat) / (x + (0 : Rat))) +
        sumUpto n (fun k => signPow (k + 1) * (choose n (k + 1) : Rat) / (x + ((k + 1 : Nat) : Rat))) := by
      have hlast : signPow (n + 1) * (choose n (n + 1) : Rat) / (x + ((n + 1 : Nat) : Rat)) = 0 := by
        rw [choose_eq_zero_of_lt (by omega : n < n + 1)]
        change signPow (n + 1) * (0 : Rat) / (x + ((n + 1 : Nat) : Rat)) = 0
        grind
      have hfull : sumUpto (n + 1) (fun k => signPow k * (choose n k : Rat) / (x + (k : Rat))) =
          sumUpto n (fun k => signPow k * (choose n k : Rat) / (x + (k : Rat))) := by
        simp only [sumUpto, hlast]; grind
      rw [← hfull]
      exact sumUpto_succ_shift n (fun k => signPow k * (choose n k : Rat) / (x + (k : Rat)))
    rw [hsplit_rhs, hsplit_g0]
    have hcomb : sumUpto n (fun k => signPow (k + 1) * (choose n (k + 1) : Rat) / (x + ((k + 1 : Nat) : Rat))) -
        sumUpto n (fun k => signPow k * (choose n k : Rat) / ((x + 1) + (k : Rat))) =
        sumUpto n (fun k => signPow (k + 1) * (choose (n + 1) (k + 1) : Rat) / (x + ((k + 1 : Nat) : Rat))) := by
      rw [← sumUpto_sub]
      apply sumUpto_congr
      intro k _
      rw [signPow_succ k]
      have hch : (choose (n + 1) (k + 1) : Rat) = (choose n k : Rat) + (choose n (k + 1) : Rat) := by
        simp only [choose, Rat.natCast_add]
      have hden : (x + 1) + (k : Rat) = x + ((k + 1 : Nat) : Rat) := by
        rw [Rat.natCast_add]; grind
      rw [hch, hden]
      grind
    grind

/-- Double-pole coefficient `a_{n,k} = C(n, k)^2`. -/
def aCoeff (n k : Nat) : Rat := (choose n k : Rat) * (choose n k : Rat)

/-- Simple-pole coefficient `b_{n,k} = 2 ∑_{j ≠ k} (-1)^{j+k} C(n,j) C(n,k) / (j - k)`. -/
def bCoeff (n k : Nat) : Rat :=
  2 * sumUpto n (fun j =>
    if j = k then 0
    else signPow (j + k) * (choose n j : Rat) * (choose n k : Rat) / (((j : Int) - (k : Int) : Int) : Rat))

/-- Exact squared partial-fraction decomposition:
`(n! / ∏_{k=0}^n (x + k))^2 = ∑_{k=0}^n (a_{n,k} / (x + k)^2 + b_{n,k} / (x + k))`. -/
theorem partial_fraction_squared (n : Nat) (x : Rat)
    (hx : ∀ k, k ≤ n → x + (k : Rat) ≠ 0) :
    ((fact n : Rat) / risingProd x n) * ((fact n : Rat) / risingProd x n) =
      sumUpto n (fun k =>
        aCoeff n k / ((x + (k : Rat)) * (x + (k : Rat))) + bCoeff n k / (x + (k : Rat))) := by
  rw [partial_fraction_simple n x hx]
  let f : Nat → Rat := fun k => signPow k * (choose n k : Rat) / (x + (k : Rat))
  have hexp : sumUpto n f * sumUpto n f =
      sumUpto n (fun k => sumUpto n (fun j => f k * f j)) := by
    rw [← sumUpto_mul_right]
    apply sumUpto_congr
    intro k _
    rw [← sumUpto_mul_left]
  rw [hexp]
  have hsplit : sumUpto n (fun k => sumUpto n (fun j => f k * f j)) =
      sumUpto n (fun k => aCoeff n k / ((x + (k : Rat)) * (x + (k : Rat)))) +
      sumUpto n (fun k => sumUpto n (fun j => if j = k then 0 else f k * f j)) := by
    rw [← sumUpto_add]
    apply sumUpto_congr
    intro k hk
    have hdiag : sumUpto n (fun j => if j = k then f k * f j else 0) =
        aCoeff n k / ((x + (k : Rat)) * (x + (k : Rat))) := by
      rw [sumUpto_single hk (fun j => if j = k then f k * f j else 0) (fun j _ hne => by simp [hne])]
      simp only [ite_true, f, aCoeff]
      have hss := signPow_mul_self k
      have hxk := hx k hk
      grind
    rw [← hdiag, ← sumUpto_add]
    apply sumUpto_congr
    intro j _
    by_cases hjk : j = k
    · simp only [hjk, ite_true]; grind
    · simp only [hjk, ite_false]; grind
  rw [hsplit, sumUpto_add]
  apply congrArg (sumUpto n (fun k => aCoeff n k / ((x + (k : Rat)) * (x + (k : Rat)))) + ·)
  let T : Nat → Nat → Rat := fun k j =>
    if j = k then 0
    else signPow (j + k) * (choose n j : Rat) * (choose n k : Rat) / (((j : Int) - (k : Int) : Int) : Rat)
  have hpf_pair : ∀ k, k ≤ n → ∀ j, j ≤ n →
      (if j = k then 0 else f k * f j) = T k j / (x + (k : Rat)) - T k j / (x + (j : Rat)) := by
    intro k hk j hj
    by_cases hjk : j = k
    · simp only [hjk, ite_true, T]; grind
    · have hxk := hx k hk
      have hxj := hx j hj
      have hjk_ne : (((j : Int) - (k : Int) : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (by omega)
      have hs : signPow k * signPow j = signPow (j + k) := by
        rw [signPow_add, Rat.mul_comm]
      have hdiff_x : (x + (j : Rat)) - (x + (k : Rat)) = (((j : Int) - (k : Int) : Int) : Rat) := by
        rw [Rat.intCast_sub]
        change (x + (j : Rat)) - (x + (k : Rat)) = (j : Rat) - (k : Rat)
        grind
      change (if j = k then 0 else f k * f j) = T k j / (x + (k : Rat)) - T k j / (x + (j : Rat))
      simp only [hjk, ite_false, T, f]
      rw [← hs]
      grind
  have hsum_off : sumUpto n (fun k => sumUpto n (fun j => if j = k then 0 else f k * f j)) =
      sumUpto n (fun k => sumUpto n (fun j => T k j / (x + (k : Rat)))) -
      sumUpto n (fun k => sumUpto n (fun j => T k j / (x + (j : Rat)))) := by
    rw [← sumUpto_sub]
    apply sumUpto_congr
    intro k hk
    rw [← sumUpto_sub]
    exact sumUpto_congr (fun j hj => hpf_pair k hk j hj)
  rw [hsum_off]
  have hT_anti : ∀ k j, T j k = -(T k j) := by
    intro k j
    by_cases hjk : j = k
    · subst hjk; simp [T]
    · have hkj : k ≠ j := fun h => hjk h.symm
      simp only [T, hjk, hkj, ite_false]
      rw [Nat.add_comm k j]
      have hneg : (((k : Int) - (j : Int) : Int) : Rat) = -(((j : Int) - (k : Int) : Int) : Rat) := by
        rw [Rat.intCast_sub, Rat.intCast_sub]; grind
      have hne : (((j : Int) - (k : Int) : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (by omega)
      rw [hneg]
      grind
  have hswap : sumUpto n (fun k => sumUpto n (fun j => T k j / (x + (j : Rat)))) =
      -(sumUpto n (fun k => sumUpto n (fun j => T k j / (x + (k : Rat))))) := by
    rw [sumUpto_swap, ← sumUpto_neg]
    apply sumUpto_congr
    intro k _
    rw [← sumUpto_neg]
    apply sumUpto_congr
    intro j _
    rw [hT_anti k j]
    grind
  rw [hswap]
  have h2 : sumUpto n (fun k => sumUpto n (fun j => T k j / (x + (k : Rat)))) -
      -(sumUpto n (fun k => sumUpto n (fun j => T k j / (x + (k : Rat))))) =
      sumUpto n (fun k => 2 * sumUpto n (fun j => T k j / (x + (k : Rat)))) := by
    rw [sumUpto_mul_left]; grind
  rw [h2]
  apply sumUpto_congr
  intro k _
  simp only [bCoeff, T]
  have hdiv : sumUpto n (fun j => (if j = k then (0 : Rat) else
      signPow (j + k) * (choose n j : Rat) * (choose n k : Rat) / (((j : Int) - (k : Int) : Int) : Rat)) /
      (x + (k : Rat))) =
      sumUpto n (fun j => if j = k then (0 : Rat) else
        signPow (j + k) * (choose n j : Rat) * (choose n k : Rat) / (((j : Int) - (k : Int) : Int) : Rat)) /
      (x + (k : Rat)) := by
    have h1 := sumUpto_mul_right n ((x + (k : Rat))⁻¹) (fun j => if j = k then (0 : Rat) else
      signPow (j + k) * (choose n j : Rat) * (choose n k : Rat) / (((j : Int) - (k : Int) : Int) : Rat))
    simpa [Rat.div_def] using h1
  rw [hdiv]; grind

/-! ### Section 5: Pascal-Triangle Closed Form `b_{n,k} = 2 C(n,k)^2 (H_k - H_{n-k})` -/

/-- Auxiliary alternating binomial sum `∑_{k=0}^n (-1)^k C(n, k) = 0` for `n ≥ 1`. -/
theorem alternating_choose_sum (n : Nat) (hn : 1 ≤ n) :
    sumUpto n (fun k => signPow k * (choose n k : Rat)) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      change (1 : Rat) * (1 : Rat) + (-1 : Rat) * (1 : Rat) = 0
      grind
    | succ m =>
      rw [sumUpto_succ_shift]
      have h0 : signPow 0 * (choose (m + 2) 0 : Rat) = signPow 0 * (choose (m + 1) 0 : Rat) := by
        simp [choose]
      rw [h0]
      have hsplit : sumUpto (m + 1) (fun k => signPow (k + 1) * (choose (m + 2) (k + 1) : Rat)) =
          sumUpto (m + 1) (fun k => signPow (k + 1) * (choose (m + 1) k : Rat)) +
          sumUpto (m + 1) (fun k => signPow (k + 1) * (choose (m + 1) (k + 1) : Rat)) := by
        rw [← sumUpto_add]
        apply sumUpto_congr
        intro k _
        have hch : (choose (m + 2) (k + 1) : Rat) = (choose (m + 1) k : Rat) + (choose (m + 1) (k + 1) : Rat) := by
          simp only [choose, Rat.natCast_add]
        rw [hch]; grind
      rw [hsplit]
      have hpart1 : sumUpto (m + 1) (fun k => signPow (k + 1) * (choose (m + 1) k : Rat)) =
          -(sumUpto (m + 1) (fun k => signPow k * (choose (m + 1) k : Rat))) := by
        rw [← sumUpto_neg]
        apply sumUpto_congr
        intro k _; rw [signPow_succ]; grind
      have hpart2 : signPow 0 * (choose (m + 1) 0 : Rat) +
          sumUpto (m + 1) (fun k => signPow (k + 1) * (choose (m + 1) (k + 1) : Rat)) =
          sumUpto (m + 1) (fun k => signPow k * (choose (m + 1) k : Rat)) := by
        have hlast : signPow (m + 2) * (choose (m + 1) (m + 2) : Rat) = 0 := by
          rw [choose_eq_zero_of_lt (by omega : m + 1 < m + 2)]
          change signPow (m + 2) * (0 : Rat) = 0
          grind
        have hfull : sumUpto (m + 2) (fun k => signPow k * (choose (m + 1) k : Rat)) =
            sumUpto (m + 1) (fun k => signPow k * (choose (m + 1) k : Rat)) := by
          simp only [sumUpto, hlast]; grind
        rw [← hfull]
        exact (sumUpto_succ_shift (m + 1) (fun k => signPow k * (choose (m + 1) k : Rat))).symm
      have hih := ih (by omega)
      grind

/-- Classical identity: `∑_{j=1}^n (-1)^j C(n, j) / j = -H_n`. -/
theorem alternating_choose_div_eq_neg_harmonic (n : Nat) :
    sumUpto n (fun j => if j = 0 then 0 else signPow j * (choose n j : Rat) / (j : Rat)) =
      -(harmonicRat n) := by
  induction n with
  | zero =>
    change (0 : Rat) = -(0 : Rat)
    grind
  | succ n ih =>
    have hsplit : sumUpto (n + 1) (fun j => if j = 0 then 0 else signPow j * (choose (n + 1) j : Rat) / (j : Rat)) =
        sumUpto n (fun j => if j = 0 then 0 else signPow j * (choose n j : Rat) / (j : Rat)) +
        sumUpto n (fun i => signPow (i + 1) * (choose n i : Rat) / ((i + 1 : Nat) : Rat)) := by
      have hshift_n1 : sumUpto (n + 1) (fun j => if j = 0 then 0 else signPow j * (choose (n + 1) j : Rat) / (j : Rat)) =
          sumUpto n (fun i => signPow (i + 1) * (choose (n + 1) (i + 1) : Rat) / ((i + 1 : Nat) : Rat)) := by
        rw [sumUpto_succ_shift]
        simp only [ite_true, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
        grind
      have hshift_n : sumUpto n (fun j => if j = 0 then 0 else signPow j * (choose n j : Rat) / (j : Rat)) =
          sumUpto n (fun i => signPow (i + 1) * (choose n (i + 1) : Rat) / ((i + 1 : Nat) : Rat)) := by
        have hlast : (if n + 1 = 0 then (0 : Rat) else signPow (n + 1) * (choose n (n + 1) : Rat) / ((n + 1 : Nat) : Rat)) = 0 := by
          rw [choose_eq_zero_of_lt (by omega : n < n + 1)]
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
          change signPow (n + 1) * (0 : Rat) / ((n + 1 : Nat) : Rat) = 0
          grind
        have hfull : sumUpto (n + 1) (fun j => if j = 0 then 0 else signPow j * (choose n j : Rat) / (j : Rat)) =
            sumUpto n (fun j => if j = 0 then 0 else signPow j * (choose n j : Rat) / (j : Rat)) := by
          simp only [sumUpto, hlast]; grind
        rw [← hfull, sumUpto_succ_shift]
        simp only [ite_true, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
        grind
      rw [hshift_n1, hshift_n, ← sumUpto_add]
      apply sumUpto_congr
      intro i _
      have hch : (choose (n + 1) (i + 1) : Rat) = (choose n i : Rat) + (choose n (i + 1) : Rat) := by
        simp only [choose, Rat.natCast_add]
      rw [hch]; grind
    have habsorb : ∀ i, i ≤ n →
        (choose n i : Rat) / ((i + 1 : Nat) : Rat) =
        (choose (n + 1) (i + 1) : Rat) / ((n + 1 : Nat) : Rat) := by
      intro i hi
      have hnat : (i + 1) * choose (n + 1) (i + 1) = (n + 1) * choose n i := by
        have h1 := choose_mul_fact (n := n + 1) (k := i + 1) (by omega)
        have h2 := choose_mul_fact (n := n) (k := i) hi
        have hsub : n + 1 - (i + 1) = n - i := by omega
        rw [hsub] at h1
        have hfac1 : fact (i + 1) = (i + 1) * fact i := rfl
        have hfac2 : fact (n + 1) = (n + 1) * fact n := rfl
        have hmul : ((i + 1) * choose (n + 1) (i + 1)) * (fact i * fact (n - i)) =
            ((n + 1) * choose n i) * (fact i * fact (n - i)) := by
          calc ((i + 1) * choose (n + 1) (i + 1)) * (fact i * fact (n - i))
              = choose (n + 1) (i + 1) * ((i + 1) * fact i) * fact (n - i) := by grind
            _ = fact (n + 1) := by rw [← hfac1, h1]
            _ = (n + 1) * (choose n i * fact i * fact (n - i)) := by rw [hfac2, h2]
            _ = ((n + 1) * choose n i) * (fact i * fact (n - i)) := by grind
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos i) (fact_pos (n - i))) hmul
      have hrat : ((i + 1 : Nat) : Rat) * (choose (n + 1) (i + 1) : Rat) =
          ((n + 1 : Nat) : Rat) * (choose n i : Rat) := by
        have := congrArg (fun m : Nat => (m : Rat)) hnat
        simpa only [Rat.natCast_mul] using this
      have hi1 : ((i + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos i)
      have hn1 : ((n + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos n)
      grind
    have hsec : sumUpto n (fun i => signPow (i + 1) * (choose n i : Rat) / ((i + 1 : Nat) : Rat)) =
        -(1 : Rat) / ((n + 1 : Nat) : Rat) := by
      have h1 : sumUpto n (fun i => signPow (i + 1) * (choose n i : Rat) / ((i + 1 : Nat) : Rat)) =
          sumUpto n (fun i => signPow (i + 1) * (choose (n + 1) (i + 1) : Rat) / ((n + 1 : Nat) : Rat)) := by
        apply sumUpto_congr
        intro i hi
        have ha := habsorb i hi
        grind
      rw [h1]
      have hfactor : sumUpto n (fun i => signPow (i + 1) * (choose (n + 1) (i + 1) : Rat) / ((n + 1 : Nat) : Rat)) =
          sumUpto n (fun i => signPow (i + 1) * (choose (n + 1) (i + 1) : Rat)) / ((n + 1 : Nat) : Rat) := by
        have := sumUpto_mul_right n (((n + 1 : Nat) : Rat)⁻¹)
          (fun i => signPow (i + 1) * (choose (n + 1) (i + 1) : Rat))
        simpa [Rat.div_def] using this
      rw [hfactor]
      have halt := alternating_choose_sum (n + 1) (by omega)
      rw [sumUpto_succ_shift] at halt
      have h0eq : signPow 0 * (choose (n + 1) 0 : Rat) = 1 := by
        change (1 : Rat) * (1 : Rat) = 1; grind
      rw [h0eq] at halt
      have hsum_neg : sumUpto n (fun i => signPow (i + 1) * (choose (n + 1) (i + 1) : Rat)) = -1 := by
        grind
      rw [hsum_neg]
    rw [hsplit, ih, hsec, harmonicRat]
    grind

theorem choose_symm {n k : Nat} (hk : k ≤ n) : choose n (n - k) = choose n k := by
  have h1 := choose_mul_fact hk
  have h2 := choose_mul_fact (n := n) (k := n - k) (by omega)
  have hsub : n - (n - k) = k := by omega
  rw [hsub] at h2
  have hmul : choose n (n - k) * (fact (n - k) * fact k) = choose n k * (fact (n - k) * fact k) := by
    calc choose n (n - k) * (fact (n - k) * fact k)
        = choose n (n - k) * fact (n - k) * fact k := by grind
      _ = fact n := h2
      _ = choose n k * fact k * fact (n - k) := h1.symm
      _ = choose n k * (fact (n - k) * fact k) := by grind
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos (n - k)) (fact_pos k)) hmul

/-- Symmetry of finite sum: `∑_{j=0}^n f(n - j) = ∑_{j=0}^n f(j)`. -/
theorem sumUpto_rev (n : Nat) (f : Nat → Rat) :
    sumUpto n (fun j => f (n - j)) = sumUpto n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sumUpto_succ_shift]
    have h0 : n + 1 - 0 = n + 1 := by omega
    rw [h0]
    have hshift : sumUpto n (fun k => f (n + 1 - (k + 1))) = sumUpto n (fun k => f (n - k)) := by
      apply sumUpto_congr; intro k _; simp only [Nat.succ_sub_succ]
    rw [hshift, ih f, sumUpto]; grind

/-- Pascal-triangle closed form for the inner sum of `bCoeff`:
`∑_{j ≠ k} (-1)^{j+k} C(n, j) / (j - k) = C(n, k) * (H_k - H_{n - k})`. -/
theorem bSum_eq_choose_harmonic (n k : Nat) (hk : k ≤ n) :
    sumUpto n (fun j =>
      if j = k then 0 else signPow (j + k) * (choose n j : Rat) / (((j : Int) - (k : Int) : Int) : Rat)) =
      (choose n k : Rat) * (harmonicRat k - harmonicRat (n - k)) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    change (0 : Rat) = (1 : Rat) * ((0 : Rat) - (0 : Rat))
    grind
  | succ n ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hcongr : sumUpto (n + 1) (fun j =>
          if j = 0 then 0 else signPow (j + 0) * (choose (n + 1) j : Rat) / ((((j : Nat) : Int) - ((0 : Nat) : Int) : Int) : Rat)) =
          sumUpto (n + 1) (fun j => if j = 0 then 0 else signPow j * (choose (n + 1) j : Rat) / (j : Rat)) := by
        apply sumUpto_congr
        intro j _
        by_cases hj : j = 0
        · simp [hj]
        · simp only [hj, ite_false, Nat.add_zero]
          have hsub : ((j : Nat) : Int) - ((0 : Nat) : Int) = (j : Int) := by omega
          rw [hsub]; rfl
      rw [hcongr, alternating_choose_div_eq_neg_harmonic (n + 1)]
      change -(harmonicRat (n + 1)) = (1 : Rat) * ((0 : Rat) - harmonicRat (n + 1))
      grind
    · by_cases hkn : k = n + 1
      · subst hkn
        rw [← sumUpto_rev (n + 1)]
        have hcongr : sumUpto (n + 1) (fun j =>
            if n + 1 - j = n + 1 then (0 : Rat)
            else signPow (n + 1 - j + (n + 1)) * (choose (n + 1) (n + 1 - j) : Rat) /
                 ((((n + 1 - j : Nat) : Int) - ((n + 1 : Nat) : Int) : Int) : Rat)) =
            -(sumUpto (n + 1) (fun j => if j = 0 then 0 else signPow j * (choose (n + 1) j : Rat) / (j : Rat))) := by
          rw [← sumUpto_neg]
          apply sumUpto_congr
          intro j hj
          by_cases hj0 : j = 0
          · subst hj0; simp
          · have hne : n + 1 - j ≠ n + 1 := by omega
            simp only [hj0, hne, ite_false]
            rw [choose_symm hj]
            have hs : signPow (n + 1 - j + (n + 1)) = signPow j := by
              unfold signPow
              have : (n + 1 - j + (n + 1)) % 2 = j % 2 := by omega
              rw [this]
            have hden : ((((n + 1 - j : Nat) : Int) - ((n + 1 : Nat) : Int) : Int) : Rat) = -((j : Rat)) := by
              have : ((n + 1 - j : Nat) : Int) - ((n + 1 : Nat) : Int) = -(j : Int) := by omega
              rw [this, Rat.intCast_neg]; rfl
            rw [hs, hden]
            have hj_ne : (j : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
            grind
        rw [hcongr, alternating_choose_div_eq_neg_harmonic (n + 1)]
        rw [choose_self, Nat.sub_self]
        change -(-(harmonicRat (n + 1))) = (1 : Rat) * (harmonicRat (n + 1) - (0 : Rat))
        grind
      · have hk_le : k ≤ n := by omega
        have hkm1_le : k - 1 ≤ n := by omega
        have ih1 := ih k hk_le
        have ih2 := ih (k - 1) hkm1_le
        have hpascal : sumUpto (n + 1) (fun j =>
            if j = k then 0 else signPow (j + k) * (choose (n + 1) j : Rat) / (((j : Int) - (k : Int) : Int) : Rat)) =
            sumUpto n (fun j =>
              if j = k then 0 else signPow (j + k) * (choose n j : Rat) / (((j : Int) - (k : Int) : Int) : Rat)) +
            sumUpto n (fun j =>
              if j = k - 1 then 0 else signPow (j + (k - 1)) * (choose n j : Rat) / (((j : Int) - ((k - 1 : Nat) : Int) : Int) : Rat)) := by
          rw [sumUpto_succ_shift]
          have h0 : (if 0 = k then (0 : Rat) else signPow (0 + k) * (choose (n + 1) 0 : Rat) / (((0 : Int) - (k : Int) : Int) : Rat)) =
              (if 0 = k then (0 : Rat) else signPow (0 + k) * (choose n 0 : Rat) / (((0 : Int) - (k : Int) : Int) : Rat)) := by
            simp only [choose]
          have h0' : (if 0 = k then (0 : Rat) else signPow (0 + k) * (choose (n + 1) 0 : Rat) / ((((0 : Nat) : Int) - (k : Int) : Int) : Rat)) =
              (if 0 = k then (0 : Rat) else signPow (0 + k) * (choose n 0 : Rat) / ((((0 : Nat) : Int) - (k : Int) : Int) : Rat)) := h0
          rw [h0']
          have hext : sumUpto n (fun j =>
              if j = k then 0 else signPow (j + k) * (choose n j : Rat) / (((j : Int) - (k : Int) : Int) : Rat)) =
              (if 0 = k then (0 : Rat) else signPow (0 + k) * (choose n 0 : Rat) / ((((0 : Nat) : Int) - (k : Int) : Int) : Rat)) +
              sumUpto n (fun i =>
                if i + 1 = k then 0 else signPow (i + 1 + k) * (choose n (i + 1) : Rat) / ((((i + 1 : Nat) : Int) - (k : Int) : Int) : Rat)) := by
            have hlast : (if n + 1 = k then (0 : Rat)
                else signPow (n + 1 + k) * (choose n (n + 1) : Rat) / ((((n + 1 : Nat) : Int) - (k : Int) : Int) : Rat)) = 0 := by
              rw [choose_eq_zero_of_lt (by omega : n < n + 1)]
              by_cases hnk : n + 1 = k
              · simp [hnk]
              · simp only [hnk, ite_false]
                change signPow (n + 1 + k) * (0 : Rat) / _ = 0
                grind
            have hfull : sumUpto (n + 1) (fun j =>
                if j = k then 0 else signPow (j + k) * (choose n j : Rat) / (((j : Int) - (k : Int) : Int) : Rat)) =
                sumUpto n (fun j =>
                  if j = k then 0 else signPow (j + k) * (choose n j : Rat) / (((j : Int) - (k : Int) : Int) : Rat)) := by
              simp only [sumUpto, hlast]; grind
            rw [← hfull, sumUpto_succ_shift]
          rw [hext]
          have hcomb : sumUpto n (fun i =>
              if i + 1 = k then 0 else signPow (i + 1 + k) * (choose (n + 1) (i + 1) : Rat) / ((((i + 1 : Nat) : Int) - (k : Int) : Int) : Rat)) =
              sumUpto n (fun i =>
                if i + 1 = k then 0 else signPow (i + 1 + k) * (choose n (i + 1) : Rat) / ((((i + 1 : Nat) : Int) - (k : Int) : Int) : Rat)) +
              sumUpto n (fun i =>
                if i = k - 1 then 0 else signPow (i + (k - 1)) * (choose n i : Rat) / (((i : Int) - ((k - 1 : Nat) : Int) : Int) : Rat)) := by
            rw [← sumUpto_add]
            apply sumUpto_congr
            intro i _
            by_cases hik : i + 1 = k
            · have hik' : i = k - 1 := by omega
              have h1 : (if i + 1 = k then (0 : Rat) else signPow (i + 1 + k) * (choose (n + 1) (i + 1) : Rat) / ((((i + 1 : Nat) : Int) - (k : Int) : Int) : Rat)) = 0 := by
                rw [ite_eq_left_iff]; intro h; exact absurd hik h
              have h2 : (if i + 1 = k then (0 : Rat) else signPow (i + 1 + k) * (choose n (i + 1) : Rat) / ((((i + 1 : Nat) : Int) - (k : Int) : Int) : Rat)) = 0 := by
                rw [ite_eq_left_iff]; intro h; exact absurd hik h
              have h3 : (if i = k - 1 then (0 : Rat) else signPow (i + (k - 1)) * (choose n i : Rat) / (((i : Int) - ((k - 1 : Nat) : Int) : Int) : Rat)) = 0 := by
                rw [ite_eq_left_iff]; intro h; exact absurd hik' h
              rw [h1, h2, h3]; grind
            · have hik' : i ≠ k - 1 := by omega
              simp only [hik, hik', ite_false]
              have hch : (choose (n + 1) (i + 1) : Rat) = (choose n i : Rat) + (choose n (i + 1) : Rat) := by
                simp only [choose, Rat.natCast_add]
              have hs : signPow (i + 1 + k) = signPow (i + (k - 1)) := by
                unfold signPow
                have : (i + 1 + k) % 2 = (i + (k - 1)) % 2 := by omega
                rw [this]
              have hd : (((i + 1 : Nat) : Int) - (k : Int)) = ((i : Int) - ((k - 1 : Nat) : Int)) := by omega
              rw [hch, hs, hd]
              grind
          rw [hcomb]; grind
        rw [hpascal, ih1, ih2]
        have hch : (choose (n + 1) k : Rat) = (choose n (k - 1) : Rat) + (choose n k : Rat) := by
          cases k with | zero => omega | succ k' => simp only [choose, Nat.add_sub_cancel, Rat.natCast_add]
        have hHk : harmonicRat k = harmonicRat (k - 1) + (1 : Rat) / (k : Rat) := by
          cases k with | zero => omega | succ k' => simp [harmonicRat]
        have hHnk : harmonicRat (n + 1 - k) = harmonicRat (n - k) + (1 : Rat) / ((n + 1 - k : Nat) : Rat) := by
          have heq : n + 1 - k = (n - k) + 1 := by omega
          rw [heq, harmonicRat]
        have hsub_eq : n - (k - 1) = n + 1 - k := by omega
        have hbal : (choose n k : Rat) / ((n + 1 - k : Nat) : Rat) =
            (choose n (k - 1) : Rat) / (k : Rat) := by
          have hnat : k * choose n k = (n + 1 - k) * choose n (k - 1) := by
            have h1 := choose_mul_fact hk_le
            have h2 := choose_mul_fact hkm1_le
            have hfk : fact k = k * fact (k - 1) := by
              cases k with | zero => omega | succ k' => simp [fact]
            have hfnk : fact (n - (k - 1)) = (n + 1 - k) * fact (n - k) := by
              rw [hsub_eq, show n + 1 - k = (n - k) + 1 by omega]; rfl
            have hmul : (k * choose n k) * (fact (k - 1) * fact (n - k)) =
                ((n + 1 - k) * choose n (k - 1)) * (fact (k - 1) * fact (n - k)) := by
              calc (k * choose n k) * (fact (k - 1) * fact (n - k))
                  = choose n k * (k * fact (k - 1)) * fact (n - k) := by grind
                _ = fact n := by rw [← hfk, h1]
                _ = choose n (k - 1) * fact (k - 1) * fact (n - (k - 1)) := h2.symm
                _ = ((n + 1 - k) * choose n (k - 1)) * (fact (k - 1) * fact (n - k)) := by
                      rw [hfnk]; grind
            exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos (k - 1)) (fact_pos (n - k))) hmul
          have hrat : (k : Rat) * (choose n k : Rat) = ((n + 1 - k : Nat) : Rat) * (choose n (k - 1) : Rat) := by
            have := congrArg (fun m : Nat => (m : Rat)) hnat
            simpa only [Rat.natCast_mul] using this
          have hk_ne : (k : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
          have hnk_ne : ((n + 1 - k : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
          grind
        rw [hsub_eq, hch, hHk, hHnk]
        have hk_ne : (k : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
        have hnk_ne : ((n + 1 - k : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
        grind

/-- **Exact Closed Form for `bCoeff`**: `b_{n,k} = 2 C(n,k)^2 (H_k - H_{n-k})`. -/
theorem bCoeff_eq_harmonic (n k : Nat) (hk : k ≤ n) :
    bCoeff n k = 2 * aCoeff n k * (harmonicRat k - harmonicRat (n - k)) := by
  unfold bCoeff aCoeff
  have hfactor : sumUpto n (fun j =>
      if j = k then (0 : Rat)
      else signPow (j + k) * (choose n j : Rat) * (choose n k : Rat) / (((j : Int) - (k : Int) : Int) : Rat)) =
      (choose n k : Rat) * sumUpto n (fun j =>
        if j = k then (0 : Rat)
        else signPow (j + k) * (choose n j : Rat) / (((j : Int) - (k : Int) : Int) : Rat)) := by
    rw [← sumUpto_mul_left]
    apply sumUpto_congr
    intro j _
    by_cases hjk : j = k
    · simp [hjk]
    · simp only [hjk, ite_false]; grind
  rw [hfactor, bSum_eq_choose_harmonic n k hk]
  grind

/-! ### Section 6: Exact Series `S_n` and Aptekarev Linear Form Identity -/

/-- The `m`-th positive hypergeometric term `R_n(m) = ((n+m)! n! / (2n+m+1)!)^2`. -/
def RTerm (n m : Nat) : Rat :=
  let num : Rat := (fact (n + m) : Rat) * (fact n : Rat)
  let den : Rat := (fact (2 * n + m + 1) : Rat)
  (num / den) * (num / den)

/-- `M`-th partial sum of `S_n = ∑_{m=0}^∞ (-1)^m / m! * R_n(m)`. -/
def SPartial (n M : Nat) : Rat :=
  sumUpto M (fun m => signPow m * RTerm n m / (fact m : Rat))

/-- Exact Aptekarev coefficients `q_n, p_n, r_n` (as `Rat`; integrality & `n!`-divisibility proved next). -/
def qApt (n : Nat) : Rat :=
  sumUpto n (fun k => aCoeff n k * (bEin (n + 1 + k) : Rat))

def pApt (n : Nat) : Rat :=
  -(sumUpto n (fun k => aCoeff n k * (bConst (n + 1 + k) : Rat) + bCoeff n k * (aConst (n + 1 + k) : Rat)))

def rApt (n : Nat) : Rat :=
  -(sumUpto n (fun k => aCoeff n k * (bEinv (n + 1 + k) : Rat) + bCoeff n k * (aEinv (n + 1 + k) : Rat)))

theorem risingProd_nat_eq (a n : Nat) :
    (fact a : Rat) * risingProd ((a + 1 : Nat) : Rat) n = (fact (a + n + 1) : Rat) := by
  induction n with
  | zero =>
    simp only [risingProd, fact, Rat.natCast_mul]
    grind
  | succ n ih =>
    simp only [risingProd]
    have h1 : (fact a : Rat) * (risingProd ((a + 1 : Nat) : Rat) n * (((a + 1 : Nat) : Rat) + ((n + 1 : Nat) : Rat))) =
        ((fact a : Rat) * risingProd ((a + 1 : Nat) : Rat) n) * (((a + 1 : Nat) : Rat) + ((n + 1 : Nat) : Rat)) := by
      grind
    rw [h1, ih]
    have hidx : a + (n + 1) + 1 = (a + n + 1) + 1 := by omega
    have hadd : ((a + 1 : Nat) : Rat) + ((n + 1 : Nat) : Rat) = (((a + n + 1) + 1 : Nat) : Rat) := by
      rw [← Rat.natCast_add]; congr 1; omega
    calc (fact (a + n + 1) : Rat) * (((a + 1 : Nat) : Rat) + ((n + 1 : Nat) : Rat))
        = (((a + n + 1) + 1 : Nat) : Rat) * (fact (a + n + 1) : Rat) := by rw [hadd, Rat.mul_comm]
      _ = (fact ((a + n + 1) + 1) : Rat) := (Rat.natCast_mul ((a + n + 1) + 1) (fact (a + n + 1))).symm
      _ = (fact (a + (n + 1) + 1) : Rat) := by rw [hidx]

/-- Exact partial-fraction expansion of `RTerm n m`. -/
theorem RTerm_eq_partial_fractions (n m : Nat) :
    RTerm n m = sumUpto n (fun k =>
      aCoeff n k / (((m + (n + 1 + k) : Nat) : Rat) * ((m + (n + 1 + k) : Nat) : Rat)) +
      bCoeff n k / ((m + (n + 1 + k) : Nat) : Rat)) := by
  have hbase : (fact (n + m) : Rat) * (fact n : Rat) / (fact (2 * n + m + 1) : Rat) =
      (fact n : Rat) / risingProd ((m + n + 1 : Nat) : Rat) n := by
    have hr := risingProd_nat_eq (n + m) n
    have hidx1 : n + m + n + 1 = 2 * n + m + 1 := by omega
    have hidx2 : n + m + 1 = m + n + 1 := by omega
    rw [hidx1, hidx2] at hr
    have hfm : (fact (n + m) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos (n + m))
    have hrp : risingProd ((m + n + 1 : Nat) : Rat) n ≠ 0 :=
      risingProd_ne_zero (fun k _ => by
        rw [← Rat.natCast_add]
        exact rat_natCast_ne_zero (by omega))
    rw [← hr]
    grind
  unfold RTerm
  dsimp only
  rw [hbase, partial_fraction_squared n ((m + n + 1 : Nat) : Rat) (fun k _ => by
    rw [← Rat.natCast_add]
    exact rat_natCast_ne_zero (by omega))]
  apply sumUpto_congr
  intro k _
  have hadd : ((m + n + 1 : Nat) : Rat) + (k : Rat) = ((m + (n + 1 + k) : Nat) : Rat) := by
    rw [← Rat.natCast_add, show m + n + 1 + k = m + (n + 1 + k) by omega]
  rw [hadd]

/-- Exact finite-sum decomposition of `SPartial n M` into `BPartial` and `APartial`. -/
theorem SPartial_eq_sum_BA (n M : Nat) :
    SPartial n M = sumUpto n (fun k =>
      aCoeff n k * BPartial (n + 1 + k) M + bCoeff n k * APartial (n + 1 + k) M) := by
  unfold SPartial
  have h1 : sumUpto M (fun m => signPow m * RTerm n m / (fact m : Rat)) =
      sumUpto M (fun m => sumUpto n (fun k =>
        aCoeff n k * (signPow m / ((fact m : Rat) * ((m + (n + 1 + k) : Nat) : Rat) * ((m + (n + 1 + k) : Nat) : Rat))) +
        bCoeff n k * (signPow m / ((fact m : Rat) * ((m + (n + 1 + k) : Nat) : Rat))))) := by
    apply sumUpto_congr
    intro m _
    rw [RTerm_eq_partial_fractions n m]
    have hmul : signPow m * sumUpto n (fun k =>
        aCoeff n k / (((m + (n + 1 + k) : Nat) : Rat) * ((m + (n + 1 + k) : Nat) : Rat)) +
        bCoeff n k / ((m + (n + 1 + k) : Nat) : Rat)) / (fact m : Rat) =
        sumUpto n (fun k => (signPow m / (fact m : Rat)) *
          (aCoeff n k / (((m + (n + 1 + k) : Nat) : Rat) * ((m + (n + 1 + k) : Nat) : Rat)) +
          bCoeff n k / ((m + (n + 1 + k) : Nat) : Rat))) := by
      rw [sumUpto_mul_left]; grind
    rw [hmul]
    apply sumUpto_congr
    intro k _
    have hfm : (fact m : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos m)
    have hmk : ((m + (n + 1 + k) : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    grind
  rw [h1, sumUpto_swap]
  apply sumUpto_congr
  intro k _
  rw [sumUpto_add, sumUpto_mul_left, sumUpto_mul_left]
  rfl

/-- **Exact Series-to-Linear-Form Theorem (for ALL `n ∈ ℕ`)**:
`S_n = q_n * Ein(1) - r_n * e^{-1} - p_n` (in the exact `RatTendstoZero` sense on partial sums). -/
theorem SPartial_tendsto (n : Nat) :
    RatTendstoZero (fun M => SPartial n M - (qApt n * einPartial M - rApt n * eInvPartial M - pApt n)) := by
  have hterm : ∀ k, k ≤ n → RatTendstoZero (fun M =>
      aCoeff n k * (BPartial (n + 1 + k) M - (bEin (n + 1 + k) : Rat) * einPartial M -
        (bEinv (n + 1 + k) : Rat) * eInvPartial M - (bConst (n + 1 + k) : Rat)) +
      bCoeff n k * (APartial (n + 1 + k) M - (aEinv (n + 1 + k) : Rat) * eInvPartial M -
        (aConst (n + 1 + k) : Rat))) := by
    intro k _
    have hB := (BPartial_tendsto (n + 1 + k) (by omega)).mul_left (aCoeff n k)
    have hA := (APartial_tendsto (n + 1 + k) (by omega)).mul_left (bCoeff n k)
    exact hB.add hA
  have hsum := RatTendstoZero.sumUpto n _ hterm
  apply hsum.congr
  intro M
  rw [SPartial_eq_sum_BA n M]
  unfold qApt pApt rApt
  have hq : sumUpto n (fun k => aCoeff n k * (bEin (n + 1 + k) : Rat)) * einPartial M =
      sumUpto n (fun k => aCoeff n k * (bEin (n + 1 + k) : Rat) * einPartial M) := by
    rw [← sumUpto_mul_right]
  have hr : (-(sumUpto n (fun k => aCoeff n k * (bEinv (n + 1 + k) : Rat) + bCoeff n k * (aEinv (n + 1 + k) : Rat)))) *
      eInvPartial M =
      -(sumUpto n (fun k => (aCoeff n k * (bEinv (n + 1 + k) : Rat) + bCoeff n k * (aEinv (n + 1 + k) : Rat)) *
        eInvPartial M)) := by
    rw [Rat.neg_mul, ← sumUpto_mul_right]
  rw [hq, hr]
  have hsub : sumUpto n (fun k =>
      aCoeff n k * (BPartial (n + 1 + k) M - (bEin (n + 1 + k) : Rat) * einPartial M -
        (bEinv (n + 1 + k) : Rat) * eInvPartial M - (bConst (n + 1 + k) : Rat)) +
      bCoeff n k * (APartial (n + 1 + k) M - (aEinv (n + 1 + k) : Rat) * eInvPartial M -
        (aConst (n + 1 + k) : Rat))) =
      sumUpto n (fun k => aCoeff n k * BPartial (n + 1 + k) M + bCoeff n k * APartial (n + 1 + k) M) -
      sumUpto n (fun k => aCoeff n k * (bEin (n + 1 + k) : Rat) * einPartial M) -
      sumUpto n (fun k => (aCoeff n k * (bEinv (n + 1 + k) : Rat) + bCoeff n k * (aEinv (n + 1 + k) : Rat)) *
        eInvPartial M) -
      sumUpto n (fun k => aCoeff n k * (bConst (n + 1 + k) : Rat) + bCoeff n k * (aConst (n + 1 + k) : Rat)) := by
    rw [← sumUpto_sub, ← sumUpto_sub, ← sumUpto_sub]
    apply sumUpto_congr
    intro k _
    grind
  rw [hsub]
  grind

end EulerGamma
