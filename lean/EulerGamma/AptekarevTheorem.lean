import EulerGamma.SeriesBounds

/-!
# EulerGamma.AptekarevTheorem

**COMPLETE, SELF-CONTAINED, ZERO-`sorry`, ZERO-CUSTOM-AXIOM LEAN 4.36.0 PROOF OF APTEKAREV'S THEOREM
(`¬ (IsRational γ ∧ IsRational δ)`) AND THE `ℚ`-LINEAR INDEPENDENCE OF `{1, e⁻¹, Ein(1)}`.**

Main theorems proved unconditionally for ALL `n ∈ ℕ`:
1. `q_linear_independence_one_eInv_ein1`:
   No rational numbers `γ = a1 / b1` and `δ = a2 / b2` can satisfy
   `RatTendstoZero (fun M => einPartial M - (a1 / b1) - (a2 / b2) * eInvPartial M)`.
2. `aptekarev_gamma_or_delta_irrational`:
   In ANY ordered ring with natural reciprocals `[OrderedNatInvRing F]` (in particular `ℝ`,
   and certified non-vacuous via `instance : OrderedNatInvRing Rat`), if `eInv = lim eInvPartial`,
   `ein1 = lim einPartial`, and `γ + eInv * δ = ein1`, then
   **`¬ (IsRational γ ∧ IsRational δ)`** (at least one of Euler's constant `γ` and the
   Euler–Gompertz constant `δ` is irrational).

Zero Mathlib, zero integrals, zero complex analysis, zero Birkhoff–Trjitzinsky asymptotics,
zero saddle points, zero `sorry`, zero `native_decide`, zero custom axioms!
-/

namespace EulerGamma

/-! ### Section 1: Pure-`Nat` Polynomial-vs-Exponential Decay Lemmas -/

/-- For any `0 < a < b` and `M : Nat`, `M * a^n < b^n` for all sufficiently large `n`. -/
theorem exists_const_mul_pow_lt {a b : Nat} (ha : 0 < a) (hab : a < b) (M : Nat) :
    ∃ N0 : Nat, ∀ n, N0 ≤ n → M * a ^ n < b ^ n := by
  -- Use `(a + 1)^n ≥ a^n + n * a^(n - 1)` for `n ≥ 1`, hence `b^n ≥ (a + 1)^n ≥ (n / a) * a^n`?
  -- Even cleaner: prove `a * (a + 1)^n ≥ (a + n) * a^n` for ALL `n` by 3-line induction!
  have hbern : ∀ n : Nat, (a + n) * a ^ n ≤ a * (a + 1) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_succ a, Nat.pow_succ (a + 1)]
      have h1 : (a + (n + 1)) * (a ^ n * a) ≤ (a + n) * a ^ n * (a + 1) := by
        have hexp : (a + n) * a ^ n * (a + 1) = (a + (n + 1)) * (a ^ n * a) + n * a ^ n := by grind
        omega
      calc (a + (n + 1)) * (a ^ n * a)
          ≤ (a + n) * a ^ n * (a + 1) := h1
        _ ≤ (a * (a + 1) ^ n) * (a + 1) := Nat.mul_le_mul_right _ ih
        _ = a * ((a + 1) ^ n * (a + 1)) := by grind
  refine ⟨M * a + 1, fun n hn => ?_⟩
  have h1 : M * a < a + n := by omega
  have h2 : (M * a) * a ^ n < (a + n) * a ^ n :=
    Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos ha)
  have h3 : (a + n) * a ^ n ≤ a * b ^ n :=
    Nat.le_trans (hbern n) (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega : a + 1 ≤ b) n))
  have h4 : a * (M * a ^ n) < a * b ^ n := by
    have : a * (M * a ^ n) = (M * a) * a ^ n := by grind
    rw [this]; exact Nat.lt_of_lt_of_le h2 h3
  exact Nat.lt_of_mul_lt_mul_left h4

/-- For any `0 < a < b`, `(n + 1) * a^n < b^n` for all sufficiently large `n`. -/
theorem exists_lin_mul_pow_lt {a b : Nat} (ha : 0 < a) (hab : a < b) :
    ∃ N0 : Nat, ∀ n, N0 ≤ n → (n + 1) * a ^ n < b ^ n := by
  -- Use `choose (n + 2) 2 * a^n ≤ (a + 1)^(n + 2)` (from `choose_pow_le_add_pow a 1 n 2`)!
  -- Specifically, `choose (n + 2) 2 = (n + 2)*(n + 1)/2`, so `(n+2)*(n+1) * a^n ≤ 2 * (a + 1)^(n + 2) ≤ 2 * (a+1)^2 * b^n`!
  -- Wait: for `n ≥ 2 * (a + 1)^2`, `(n + 2) > 2 * (a + 1)^2`? Careful: `a + 1 ≤ b` gives `2*(a+1)^2 * b^n`!
  -- So pick `n ≥ 2 * (a + 1)^2` and cancel `2 * (a + 1)^2`?! YES!
  -- Wait: `choose_pow_le_add_pow a 1 n 2` gives `choose (n + 2) n * a^n * 1^2 ≤ (a + 1)^(n + 2)`!
  -- And `2 * choose (n + 2) n = (n + 2) * (n + 1)`!
  have hch2 : ∀ n : Nat, 2 * choose (n + 2) n = (n + 2) * (n + 1) := by
    intro n
    have h := choose_mul_fact (n := n + 2) (k := n) (by omega)
    have hs : n + 2 - n = 2 := by omega
    rw [hs] at h
    have hf2 : fact 2 = 2 := rfl
    have hfn2 : fact (n + 2) = (n + 2) * (n + 1) * fact n := by
      rw [fact, fact]; grind
    rw [hf2, hfn2] at h
    have hmul : (2 * choose (n + 2) n) * fact n = ((n + 2) * (n + 1)) * fact n := by
      calc (2 * choose (n + 2) n) * fact n
          = choose (n + 2) n * fact n * 2 := by grind
        _ = (n + 2) * (n + 1) * fact n := h
    exact Nat.eq_of_mul_eq_mul_right (fact_pos n) hmul
  refine ⟨2 * (a + 1) * (a + 1), fun n hn => ?_⟩
  have hbin := choose_pow_le_add_pow a 1 n 2
  simp only [Nat.one_pow, Nat.mul_one] at hbin
  have hquad : (n + 2) * (n + 1) * a ^ n ≤ 2 * (a + 1) ^ (n + 2) := by
    calc (n + 2) * (n + 1) * a ^ n
        = (2 * choose (n + 2) n) * a ^ n := by rw [hch2 n]
      _ = 2 * (choose (n + 2) n * a ^ n) := by grind
      _ ≤ 2 * (a + 1) ^ (n + 2) := Nat.mul_le_mul_left 2 hbin
  have hpow : (a + 1) ^ (n + 2) = (a + 1) * (a + 1) * (a + 1) ^ n := by
    rw [Nat.pow_succ, Nat.pow_succ]; grind
  have hlt : 2 * (a + 1) * (a + 1) < n + 2 := by omega
  have hstep : (2 * (a + 1) * (a + 1)) * ((n + 1) * a ^ n) < (2 * (a + 1) * (a + 1)) * b ^ n := by
    calc (2 * (a + 1) * (a + 1)) * ((n + 1) * a ^ n)
        < (n + 2) * ((n + 1) * a ^ n) :=
            Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos (Nat.succ_pos n) (Nat.pow_pos ha))
      _ = (n + 2) * (n + 1) * a ^ n := by grind
      _ ≤ 2 * (a + 1) ^ (n + 2) := hquad
      _ = (2 * (a + 1) * (a + 1)) * (a + 1) ^ n := by rw [hpow]; grind
      _ ≤ (2 * (a + 1) * (a + 1)) * b ^ n :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : a + 1 ≤ b) n)
  exact Nat.lt_of_mul_lt_mul_left hstep

/-- **Universal Polynomial-vs-Exponential Decay Theorem**:
For ANY `0 < a < b`, ANY degree `k : Nat`, and ANY constant `M : Nat`,
`M * (n + 1)^k * a^n < b^n` for all sufficiently large `n`! -/
theorem exists_poly_mul_pow_lt (k : Nat) :
    ∀ (a b M : Nat), 0 < a → a < b → ∃ N0 : Nat, ∀ n, N0 ≤ n → M * (n + 1) ^ k * a ^ n < b ^ n := by
  induction k with
  | zero =>
    intro a b M ha hab
    obtain ⟨N0, hN0⟩ := exists_const_mul_pow_lt ha hab M
    refine ⟨N0, fun n hn => ?_⟩
    simp only [Nat.pow_zero, Nat.mul_one]
    exact hN0 n hn
  | succ k ih =>
    intro a b M ha hab
    -- Insert strict midpoint `2a < 2a + 1 < 2b`!
    have h1 : 0 < 2 * a := by omega
    have h2 : 2 * a < 2 * a + 1 := by omega
    have h3 : 0 < 2 * a + 1 := by omega
    have h4 : 2 * a + 1 < 2 * b := by omega
    obtain ⟨N1, hN1⟩ := ih (2 * a) (2 * a + 1) M h1 h2
    obtain ⟨N2, hN2⟩ := exists_lin_mul_pow_lt h3 h4
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have ha1 := hN1 n (by omega)
    have ha2 := hN2 n (by omega)
    -- Multiply `M * (n+1)^k * (2a)^n < (2a+1)^n` and `(n+1) * (2a+1)^n < (2b)^n`!
    have hprod : (M * (n + 1) ^ k * (2 * a) ^ n) * (n + 1) < (2 * b) ^ n := by
      have hmid : (M * (n + 1) ^ k * (2 * a) ^ n) * (n + 1) < (2 * a + 1) ^ n * (n + 1) :=
        Nat.mul_lt_mul_of_pos_right ha1 (Nat.succ_pos n)
      have hcomm : (2 * a + 1) ^ n * (n + 1) = (n + 1) * (2 * a + 1) ^ n := Nat.mul_comm _ _
      rw [hcomm] at hmid
      exact Nat.lt_trans hmid ha2
    have hpow2a : (2 * a) ^ n = 2 ^ n * a ^ n := Nat.mul_pow 2 a n
    have hpow2b : (2 * b) ^ n = 2 ^ n * b ^ n := Nat.mul_pow 2 b n
    rw [hpow2a, hpow2b] at hprod
    have hmul : 2 ^ n * (M * (n + 1) ^ (k + 1) * a ^ n) < 2 ^ n * b ^ n := by
      have hlhs : 2 ^ n * (M * (n + 1) ^ (k + 1) * a ^ n) = (M * (n + 1) ^ k * (2 ^ n * a ^ n)) * (n + 1) := by
        rw [Nat.pow_succ (n + 1)]; grind
      rw [hlhs]; exact hprod
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- Key contraction for our main determinant:
for any `C : Rat`, there exists `N0` such that for ALL `n ≥ N0`:
`C * ((n + 1)^4 : Rat) * (3^(n / 24) : Rat) * (15^n : Rat) < (16^n : Rat)`! -/
theorem exists_main_contraction (C : Rat) :
    ∃ N0 : Nat, ∀ n, N0 ≤ n →
      C * (((n + 1) ^ 4 : Nat) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) * ((15 ^ n : Nat) : Rat) <
        ((16 ^ n : Nat) : Rat) := by
  -- Pick integer bound `M : Nat` with `C ≤ M` and `1 ≤ M`
  let M : Nat := if 0 < C.num then C.num.toNat + 1 else 1
  have hC_le_M : C ≤ (M : Rat) := by
    have h1 : C = (C.num : Rat) / (C.den : Rat) := (rat_eq_num_div_den C).symm
    have hden_ge1 : (1 : Rat) ≤ (C.den : Rat) := (rat_natCast_le 1 C.den).mpr C.den_pos
    by_cases hp : 0 < C.num
    · have hM_eq : M = C.num.toNat + 1 := by simp [M, hp]
      have hnum_le : (C.num : Rat) ≤ (M : Rat) := by
        have : C.num ≤ (M : Int) := by omega
        exact (rat_intCast_le _ _).mpr this
      have hdiv_le : (C.num : Rat) / (C.den : Rat) ≤ (C.num : Rat) / 1 :=
        rat_div_le_div_of_nonneg_left ((rat_intCast_le 0 C.num).mpr (by omega))
          (by grind : (0 : Rat) < 1) hden_ge1
      grind
    · have hnum_le0 : (C.num : Rat) ≤ 0 := (rat_intCast_le C.num 0).mpr (by omega)
      have hC_le0 : C ≤ 0 := by
        rw [h1, Rat.div_def]
        have hinv : (0 : Rat) ≤ (C.den : Rat)⁻¹ := by
          have := Rat.inv_pos.mpr (rat_natCast_pos C.den_pos); grind
        have h := Rat.mul_le_mul_of_nonneg_right hnum_le0 hinv
        grind
      have hM_ge0 : (0 : Rat) ≤ (M : Rat) := rat_natCast_nonneg M
      grind
  -- Raise to the 24th power: `M^24 * (n+1)^96 * (3 * 15^24)^n < (16^24)^n`!
  have hbase_lt : 3 * 15 ^ 24 < 16 ^ 24 := by decide
  have hbase_pos : 0 < 3 * 15 ^ 24 := by decide
  obtain ⟨N0, hN0⟩ := exists_poly_mul_pow_lt 96 (3 * 15 ^ 24) (16 ^ 24) (M ^ 24) hbase_pos hbase_lt
  refine ⟨N0, fun n hn => ?_⟩
  have hnat24 : (M * (n + 1) ^ 4 * 3 ^ (n / 24) * 15 ^ n) ^ 24 < (16 ^ n) ^ 24 := by
    have h3 : (3 ^ (n / 24)) ^ 24 ≤ 3 ^ n := by
      rw [← Nat.pow_mul, Nat.mul_comm (n / 24) 24]
      exact Nat.pow_le_pow_right (by omega) (by omega : 24 * (n / 24) ≤ n)
    have h15 : (15 ^ n) ^ 24 = (15 ^ 24) ^ n := by
      rw [← Nat.pow_mul, Nat.mul_comm n 24, Nat.pow_mul]
    have h16 : (16 ^ n) ^ 24 = (16 ^ 24) ^ n := by
      rw [← Nat.pow_mul, Nat.mul_comm n 24, Nat.pow_mul]
    have hn96 : ((n + 1) ^ 4) ^ 24 = (n + 1) ^ 96 := by rw [← Nat.pow_mul]
    have hmul_pow : (M * (n + 1) ^ 4 * 3 ^ (n / 24) * 15 ^ n) ^ 24 =
        M ^ 24 * (n + 1) ^ 96 * (3 ^ (n / 24)) ^ 24 * (15 ^ 24) ^ n := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, hn96, h15]
    rw [hmul_pow, h16]
    calc M ^ 24 * (n + 1) ^ 96 * (3 ^ (n / 24)) ^ 24 * (15 ^ 24) ^ n
        ≤ M ^ 24 * (n + 1) ^ 96 * 3 ^ n * (15 ^ 24) ^ n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
      _ = M ^ 24 * (n + 1) ^ 96 * (3 * 15 ^ 24) ^ n := by
            rw [Nat.mul_pow, Nat.mul_assoc]
      _ < (16 ^ 24) ^ n := hN0 n hn
  have hnat : M * (n + 1) ^ 4 * 3 ^ (n / 24) * 15 ^ n < 16 ^ n :=
    Classical.byContradiction fun hge => by
      have hle : 16 ^ n ≤ M * (n + 1) ^ 4 * 3 ^ (n / 24) * 15 ^ n := by omega
      have hpow := Nat.pow_le_pow_left hle 24
      omega
  have hrat : (M : Rat) * (((n + 1) ^ 4 : Nat) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) * ((15 ^ n : Nat) : Rat) <
      ((16 ^ n : Nat) : Rat) := by
    have h := (rat_natCast_lt _ _).mpr hnat
    simpa only [Rat.natCast_mul] using h
  have hnn : (0 : Rat) ≤ (((n + 1) ^ 4 : Nat) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) * ((15 ^ n : Nat) : Rat) :=
    Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)) (rat_natCast_nonneg _)
  have hC_step : C * (((n + 1) ^ 4 : Nat) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) * ((15 ^ n : Nat) : Rat) ≤
      (M : Rat) * (((n + 1) ^ 4 : Nat) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) * ((15 ^ n : Nat) : Rat) := by
    have h := Rat.mul_le_mul_of_nonneg_right hC_le_M hnn
    grind
  grind

/-- Trivial factorial contraction: for any `C : Rat`, `∃ N, ∀ n ≥ N, C < (fact n : Rat)`. -/
theorem exists_lt_fact (C : Rat) : ∃ N : Nat, ∀ n, N ≤ n → C < (fact n : Rat) := by
  let M : Nat := if 0 < C.num then C.num.toNat + 1 else 1
  have hC_le_M : C ≤ (M : Rat) := by
    have h1 : C = (C.num : Rat) / (C.den : Rat) := (rat_eq_num_div_den C).symm
    have hden_ge1 : (1 : Rat) ≤ (C.den : Rat) := (rat_natCast_le 1 C.den).mpr C.den_pos
    by_cases hp : 0 < C.num
    · have hM_eq : M = C.num.toNat + 1 := by simp [M, hp]
      have hnum_le : (C.num : Rat) ≤ (M : Rat) := (rat_intCast_le _ _).mpr (by omega)
      have hdiv_le : (C.num : Rat) / (C.den : Rat) ≤ (C.num : Rat) / 1 :=
        rat_div_le_div_of_nonneg_left ((rat_intCast_le 0 C.num).mpr (by omega))
          (by grind : (0 : Rat) < 1) hden_ge1
      grind
    · have hnum_le0 : (C.num : Rat) ≤ 0 := (rat_intCast_le C.num 0).mpr (by omega)
      have hC_le0 : C ≤ 0 := by
        rw [h1, Rat.div_def]
        have hinv : (0 : Rat) ≤ (C.den : Rat)⁻¹ := by
          have := Rat.inv_pos.mpr (rat_natCast_pos C.den_pos); grind
        have h := Rat.mul_le_mul_of_nonneg_right hnum_le0 hinv
        grind
      have hM_ge0 : (0 : Rat) ≤ (M : Rat) := rat_natCast_nonneg M
      grind
  refine ⟨M + 1, fun n hn => ?_⟩
  have hlt : M < fact n := Nat.lt_of_lt_of_le (by omega : M < n) (le_fact n)
  have hlt_r : (M : Rat) < (fact n : Rat) := (rat_natCast_lt _ _).mpr hlt
  grind

/-! ### Section 2: Limit-Bound Extraction & Finite-Intersection Helpers -/

/-- If `a ≤ b + ε` for every `ε > 0`, then `a ≤ b`. -/
theorem rat_le_of_forall_pos_add {a b : Rat} (h : ∀ ε : Rat, 0 < ε → a ≤ b + ε) : a ≤ b :=
  Classical.byContradiction fun hnot => by
    have hgt : b < a := by grind
    have h1 := h ((a - b) / 2) (by grind)
    grind

/-- Finite intersection of threshold properties: if `∀ k ≤ K, ∃ M0, ∀ M ≥ M0, P k M`,
then `∃ M0, ∀ k ≤ K, ∀ M ≥ M0, P k M`. -/
theorem exists_common_threshold (P : Nat → Nat → Prop) (K : Nat)
    (h : ∀ k, k ≤ K → ∃ M0 : Nat, ∀ M, M0 ≤ M → P k M) :
    ∃ M0 : Nat, ∀ k, k ≤ K → ∀ M, M0 ≤ M → P k M := by
  induction K with
  | zero =>
    obtain ⟨M0, hM0⟩ := h 0 (Nat.le_refl 0)
    refine ⟨M0, fun k hk M hM => ?_⟩
    have : k = 0 := by omega
    subst this; exact hM0 M hM
  | succ K ih =>
    obtain ⟨M1, hM1⟩ := ih (fun k hk => h k (by omega))
    obtain ⟨M2, hM2⟩ := h (K + 1) (Nat.le_refl _)
    refine ⟨max M1 M2, fun k hk M hM => ?_⟩
    by_cases heq : k = K + 1
    · subst heq; exact hM2 M (by omega)
    · exact hM1 k (by omega) M (by omega)

/-- Discreteness of `Int` inside `Rat`: if `|Z| < 1` for `Z : Int`, then `Z = 0`. -/
theorem int_eq_zero_of_ratAbs_lt_one {Z : Int} (h : ratAbs (Z : Rat) < 1) : Z = 0 := by
  rw [ratAbs_lt_iff] at h
  have h1 : -1 < Z := (rat_intCast_lt (-1) Z).mp h.1
  have h2 : Z < 1 := (rat_intCast_lt Z 1).mp h.2
  omega

/-- Discreteness of `Int` inside `Rat`: no `Z : Int` satisfies `0 < Z < 1`. -/
theorem not_int_between_zero_and_one_rat {Z : Int} (h0 : (0 : Rat) < (Z : Rat)) (h1 : (Z : Rat) < 1) : False := by
  have hz0 : 0 < Z := (rat_intCast_lt 0 Z).mp h0
  have hz1 : Z < 1 := (rat_intCast_lt Z 1).mp h1
  omega

/-! ### Section 3: Main Pure-`Rat` Theorem — `ℚ`-Linear Independence of `{1, e⁻¹, Ein(1)}` -/

set_option maxHeartbeats 400000 in
/-- **MAIN PURE-`Rat` THEOREM (Aptekarev 2009 / Mahler 1968 — Zero-Integral Proof)**:
There do NOT exist rational numbers `γ = a1 / b1` and `δ = a2 / b2` such that
`Ein(1) = γ + δ * e⁻¹` (in the exact limit sense on partial sums)! -/
theorem q_linear_independence_one_eInv_ein1
    (a1 a2 : Int) (b1 b2 : Nat) (hb1 : 0 < b1) (hb2 : 0 < b2) :
    ¬ RatTendstoZero (fun M =>
        einPartial M - ((a1 : Rat) / (b1 : Rat)) - ((a2 : Rat) / (b2 : Rat)) * eInvPartial M) := by
  intro hlim
  let γq : Rat := (a1 : Rat) / (b1 : Rat)
  let δq : Rat := (a2 : Rat) / (b2 : Rat)
  let f : Nat → Rat := fun n => pApt n - γq * qApt n
  let h : Nat → Rat := fun n => δq * qApt n - rApt n
  let s : Nat → Nat → Rat := fun n M => -f n + h n * eInvPartial M
  let Δ : Nat → Rat := fun n => f (n + 1) * h n - f n * h (n + 1)
  have hb1_pos : (0 : Rat) < (b1 : Rat) := rat_natCast_pos hb1
  have hb2_pos : (0 : Rat) < (b2 : Rat) := rat_natCast_pos hb2
  have hb1_ne : (b1 : Rat) ≠ 0 := rat_natCast_ne_zero hb1
  have hb2_ne : (b2 : Rat) ≠ 0 := rat_natCast_ne_zero hb2

  -- STEP 1: For every n, `SPartial n M - s n M → 0` as `M → ∞`!
  have hs_tendsto : ∀ n : Nat, RatTendstoZero (fun M => SPartial n M - s n M) := by
    intro n
    have h1 := SPartial_tendsto n
    have h2 := hlim.mul_left (qApt n)
    have h3 := h1.add h2
    apply h3.congr
    intro M
    dsimp only [s, f, h]
    grind

  -- STEP 2: For every n and every ε > 0, eventually `(3/4) * RTerm n 0 - ε < s n M < 1/16^n + ε`!
  have hs_asymp : ∀ (n : Nat) (ε : Rat), 0 < ε →
      ∃ M0 : Nat, ∀ M, M0 ≤ M →
        ((3 : Rat) / 4) * RTerm n 0 - ε < s n M ∧ s n M < (1 : Rat) / ((16 ^ n : Nat) : Rat) + ε := by
    intro n ε hε
    obtain ⟨M0, hM0⟩ := hs_tendsto n ε hε
    refine ⟨max 1 M0, fun M hM => ?_⟩
    have hclose := hM0 M (by omega)
    rw [ratAbs_lt_iff] at hclose
    have hSb := SPartial_bounds n M (by omega)
    constructor <;> grind

  -- STEP 3: Exact Casoratian upper bound `|Δ n| ≤ 3 * (|f (n+1)| / 16^n + |f n| / 16^(n+1))`!
  have hΔ_bound : ∀ n : Nat,
      ratAbs (Δ n) ≤ 3 * (ratAbs (f (n + 1)) / ((16 ^ n : Nat) : Rat) +
        ratAbs (f n) / ((16 ^ (n + 1) : Nat) : Rat)) := by
    intro n
    -- First show `(1/3) * |Δ n| ≤ |f(n+1)| / 16^n + |f n| / 16^(n+1) + ε'` for all `ε' > 0`!
    have hthird : ((1 : Rat) / 3) * ratAbs (Δ n) ≤
        ratAbs (f (n + 1)) / ((16 ^ n : Nat) : Rat) + ratAbs (f n) / ((16 ^ (n + 1) : Nat) : Rat) := by
      apply rat_le_of_forall_pos_add
      intro ε hε
      let K : Rat := ratAbs (f (n + 1)) + ratAbs (f n) + 1
      have hK_pos : 0 < K := by
        have := ratAbs_nonneg (f (n + 1)); have := ratAbs_nonneg (f n); grind
      have hδ_pos : 0 < ε / K := by
        rw [Rat.div_def]; exact Rat.mul_pos hε (Rat.inv_pos.mpr hK_pos)
      obtain ⟨M1, hM1⟩ := hs_asymp n (ε / K) hδ_pos
      obtain ⟨M2, hM2⟩ := hs_asymp (n + 1) (ε / K) hδ_pos
      let M := max 3 (max M1 M2)
      have he_b := eInvPartial_bounds M (by omega)
      have hs1 := hM1 M (by omega)
      have hs2 := hM2 M (by omega)
      -- Key algebraic identity: `Δ n * eInvPartial M = f (n + 1) * s n M - f n * s (n + 1) M`!
      have hid : Δ n * eInvPartial M = f (n + 1) * s n M - f n * s (n + 1) M := by
        dsimp only [Δ, s]; grind
      have hsn_abs : ratAbs (s n M) ≤ (1 : Rat) / ((16 ^ n : Nat) : Rat) + ε / K := by
        have hpos_low : 0 < ((3 : Rat) / 4) * RTerm n 0 := Rat.mul_pos (by grind) (RTerm_pos n 0)
        have h16_pos : (0 : Rat) < (1 : Rat) / ((16 ^ n : Nat) : Rat) := by
          rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (rat_natCast_pos (Nat.pow_pos (by omega)))
        rw [ratAbs_le_iff]; constructor <;> grind
      have hsn1_abs : ratAbs (s (n + 1) M) ≤ (1 : Rat) / ((16 ^ (n + 1) : Nat) : Rat) + ε / K := by
        have hpos_low : 0 < ((3 : Rat) / 4) * RTerm (n + 1) 0 := Rat.mul_pos (by grind) (RTerm_pos (n + 1) 0)
        have h16_pos : (0 : Rat) < (1 : Rat) / ((16 ^ (n + 1) : Nat) : Rat) := by
          rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (rat_natCast_pos (Nat.pow_pos (by omega)))
        rw [ratAbs_le_iff]; constructor <;> grind
      have h1 : ((1 : Rat) / 3) * ratAbs (Δ n) ≤ ratAbs (Δ n * eInvPartial M) := by
        rw [ratAbs_mul, ratAbs_of_nonneg (by grind : 0 ≤ eInvPartial M)]
        have := Rat.mul_le_mul_of_nonneg_left he_b.1 (ratAbs_nonneg (Δ n))
        grind
      have h2 : ratAbs (Δ n * eInvPartial M) ≤
          ratAbs (f (n + 1)) * ratAbs (s n M) + ratAbs (f n) * ratAbs (s (n + 1) M) := by
        rw [hid]
        have htri := ratAbs_sub_le (f (n + 1) * s n M) (f n * s (n + 1) M)
        rw [ratAbs_mul, ratAbs_mul] at htri
        exact htri
      have h3 : ratAbs (f (n + 1)) * ratAbs (s n M) ≤
          ratAbs (f (n + 1)) * ((1 : Rat) / ((16 ^ n : Nat) : Rat) + ε / K) :=
        Rat.mul_le_mul_of_nonneg_left hsn_abs (ratAbs_nonneg _)
      have h4 : ratAbs (f n) * ratAbs (s (n + 1) M) ≤
          ratAbs (f n) * ((1 : Rat) / ((16 ^ (n + 1) : Nat) : Rat) + ε / K) :=
        Rat.mul_le_mul_of_nonneg_left hsn1_abs (ratAbs_nonneg _)
      have hK_eps : (ratAbs (f (n + 1)) + ratAbs (f n)) * (ε / K) ≤ ε := by
        have hltK : ratAbs (f (n + 1)) + ratAbs (f n) ≤ K := by dsimp only [K]; grind
        have hmul := Rat.mul_le_mul_of_nonneg_right hltK (by grind : 0 ≤ ε / K)
        have hcancel : K * (ε / K) = ε := by grind
        grind
      have hdiv1 : ratAbs (f (n + 1)) * ((1 : Rat) / ((16 ^ n : Nat) : Rat)) =
          ratAbs (f (n + 1)) / ((16 ^ n : Nat) : Rat) := by grind
      have hdiv2 : ratAbs (f n) * ((1 : Rat) / ((16 ^ (n + 1) : Nat) : Rat)) =
          ratAbs (f n) / ((16 ^ (n + 1) : Nat) : Rat) := by grind
      grind
    grind

  -- STEP 4: Exact integrality of `b1 * b2 * lcmUpTo (n + 1) / (n!)^2 * Δ n`!
  have hΔ_int : ∀ n : Nat,
      ∃ Z : Int, (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) * Δ n =
        (fact n : Rat) * (fact n : Rat) * (Z : Rat) := by
    intro n
    obtain ⟨Zq0, hZq0⟩ := qApt_div_fact_int n
    obtain ⟨Zq1, hZq1⟩ := qApt_div_fact_int (n + 1)
    obtain ⟨Zp0, hZp0⟩ := pApt_scaled_div_fact_int n
    obtain ⟨Zp1, hZp1⟩ := pApt_scaled_div_fact_int (n + 1)
    obtain ⟨Zr0, hZr0⟩ := rApt_div_fact_int n
    obtain ⟨Zr1, hZr1⟩ := rApt_div_fact_int (n + 1)
    obtain ⟨kD, hkD⟩ : lcmUpTo n ∣ lcmUpTo (n + 1) := Nat.dvd_lcm_left (lcmUpTo n) (n + 1)
    have hfac1 : (fact (n + 1) : Rat) = ((n + 1 : Nat) : Rat) * (fact n : Rat) := by
      simp only [fact, Rat.natCast_mul]
    have hD1 : (lcmUpTo (n + 1) : Rat) = (lcmUpTo n : Rat) * (kD : Rat) := by
      rw [hkD, Rat.natCast_mul]
    have hD1p0 : (lcmUpTo (n + 1) : Rat) * pApt n = (fact n : Rat) * ((kD : Rat) * (Zp0 : Rat)) := by
      rw [hD1]
      calc (lcmUpTo n : Rat) * (kD : Rat) * pApt n
          = (kD : Rat) * ((lcmUpTo n : Rat) * pApt n) := by grind
        _ = (kD : Rat) * ((fact n : Rat) * (Zp0 : Rat)) := by rw [hZp0]
        _ = (fact n : Rat) * ((kD : Rat) * (Zp0 : Rat)) := by grind
    let n1 : Int := ((n + 1 : Nat) : Int)
    let d1 : Int := (lcmUpTo (n + 1) : Int)
    let U : Int := n1 * Zp1 * Zq0 - (kD : Int) * Zp0 * (n1 * Zq1)
    let V : Int := d1 * (n1 * Zq1 * Zr0 - Zq0 * (n1 * Zr1))
    let W : Int := (kD : Int) * Zp0 * (n1 * Zr1) - n1 * Zp1 * Zr0
    refine ⟨(b1 : Int) * a2 * U + a1 * (b2 : Int) * V + (b1 : Int) * (b2 : Int) * W, ?_⟩
    -- Expand `Δ n = (p1 q0 - p0 q1) δq + (q1 r0 - q0 r1) γq + (p0 r1 - p1 r0)`
    have hΔ_exp : Δ n = (pApt (n + 1) * qApt n - pApt n * qApt (n + 1)) * δq +
        (qApt (n + 1) * rApt n - qApt n * rApt (n + 1)) * γq +
        (pApt n * rApt (n + 1) - pApt (n + 1) * rApt n) := by
      dsimp only [Δ, f, h]; grind
    rw [hΔ_exp]
    have hb1γ : (b1 : Rat) * γq = (a1 : Rat) := by dsimp only [γq]; grind
    have hb2δ : (b2 : Rat) * δq = (a2 : Rat) := by dsimp only [δq]; grind
    -- Multiply each of the three terms by `b1 * b2 * d_{n+1}`!
    have ht1 : (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
        ((pApt (n + 1) * qApt n - pApt n * qApt (n + 1)) * δq) =
        (fact n : Rat) * (fact n : Rat) * (((b1 : Int) * a2 * U : Int) : Rat) := by
      have hprep : (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
          ((pApt (n + 1) * qApt n - pApt n * qApt (n + 1)) * δq) =
          (b1 : Rat) * ((b2 : Rat) * δq) *
            (((lcmUpTo (n + 1) : Rat) * pApt (n + 1)) * qApt n -
             ((lcmUpTo (n + 1) : Rat) * pApt n) * qApt (n + 1)) := by grind
      rw [hprep, hb2δ, hZp1, hD1p0, hZq0, hZq1, hfac1]
      dsimp only [U, n1]
      simp only [Rat.intCast_mul, Rat.intCast_sub]
      change (b1 : Rat) * (a2 : Rat) *
          (((n + 1 : Nat) : Rat) * (fact n : Rat) * (Zp1 : Rat) * ((fact n : Rat) * (Zq0 : Rat)) -
           (fact n : Rat) * ((kD : Rat) * (Zp0 : Rat)) * (((n + 1 : Nat) : Rat) * (fact n : Rat) * (Zq1 : Rat))) =
        (fact n : Rat) * (fact n : Rat) *
          ((b1 : Rat) * (a2 : Rat) *
            (((n + 1 : Nat) : Rat) * (Zp1 : Rat) * (Zq0 : Rat) - (kD : Rat) * (Zp0 : Rat) * (((n + 1 : Nat) : Rat) * (Zq1 : Rat))))
      grind
    have ht2 : (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
        ((qApt (n + 1) * rApt n - qApt n * rApt (n + 1)) * γq) =
        (fact n : Rat) * (fact n : Rat) * ((a1 * (b2 : Int) * V : Int) : Rat) := by
      have hprep : (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
          ((qApt (n + 1) * rApt n - qApt n * rApt (n + 1)) * γq) =
          ((b1 : Rat) * γq) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
            (qApt (n + 1) * rApt n - qApt n * rApt (n + 1)) := by grind
      rw [hprep, hb1γ, hZq1, hZr0, hZq0, hZr1, hfac1]
      dsimp only [V, d1, n1]
      simp only [Rat.intCast_mul, Rat.intCast_sub]
      change (a1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
          (((n + 1 : Nat) : Rat) * (fact n : Rat) * (Zq1 : Rat) * ((fact n : Rat) * (Zr0 : Rat)) -
           (fact n : Rat) * (Zq0 : Rat) * (((n + 1 : Nat) : Rat) * (fact n : Rat) * (Zr1 : Rat))) =
        (fact n : Rat) * (fact n : Rat) *
          ((a1 : Rat) * (b2 : Rat) *
            ((lcmUpTo (n + 1) : Rat) * (((n + 1 : Nat) : Rat) * (Zq1 : Rat) * (Zr0 : Rat) - (Zq0 : Rat) * (((n + 1 : Nat) : Rat) * (Zr1 : Rat)))))
      grind
    have ht3 : (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
        (pApt n * rApt (n + 1) - pApt (n + 1) * rApt n) =
        (fact n : Rat) * (fact n : Rat) * (((b1 : Int) * (b2 : Int) * W : Int) : Rat) := by
      have hprep : (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
          (pApt n * rApt (n + 1) - pApt (n + 1) * rApt n) =
          (b1 : Rat) * (b2 : Rat) *
            (((lcmUpTo (n + 1) : Rat) * pApt n) * rApt (n + 1) -
             ((lcmUpTo (n + 1) : Rat) * pApt (n + 1)) * rApt n) := by grind
      rw [hprep, hD1p0, hZp1, hZr1, hZr0, hfac1]
      dsimp only [W, n1]
      simp only [Rat.intCast_mul, Rat.intCast_sub]
      change (b1 : Rat) * (b2 : Rat) *
          ((fact n : Rat) * ((kD : Rat) * (Zp0 : Rat)) * (((n + 1 : Nat) : Rat) * (fact n : Rat) * (Zr1 : Rat)) -
           ((n + 1 : Nat) : Rat) * (fact n : Rat) * (Zp1 : Rat) * ((fact n : Rat) * (Zr0 : Rat))) =
        (fact n : Rat) * (fact n : Rat) *
          ((b1 : Rat) * (b2 : Rat) *
            ((kD : Rat) * (Zp0 : Rat) * (((n + 1 : Nat) : Rat) * (Zr1 : Rat)) - ((n + 1 : Nat) : Rat) * (Zp1 : Rat) * (Zr0 : Rat)))
      grind
    have hdist : (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
        ((pApt (n + 1) * qApt n - pApt n * qApt (n + 1)) * δq +
         (qApt (n + 1) * rApt n - qApt n * rApt (n + 1)) * γq +
         (pApt n * rApt (n + 1) - pApt (n + 1) * rApt n)) =
        (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) * ((pApt (n + 1) * qApt n - pApt n * qApt (n + 1)) * δq) +
        (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) * ((qApt (n + 1) * rApt n - qApt n * rApt (n + 1)) * γq) +
        (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) * (pApt n * rApt (n + 1) - pApt (n + 1) * rApt n) := by grind
    rw [hdist, ht1, ht2, ht3]
    simp only [Rat.intCast_add]
    grind

  -- STEP 5: Growth bound on `|f n|` and vanishing of `Δ n` for all `n ≥ N0`!
  -- First bound `|f m| ≤ (4*(2m+1) + |γq|) * qApt m ≤ C_f * (m + 1) * (2m)! * 3^(m / 24)`!
  let Cf : Rat := (8 + ratAbs γq) * ((3 ^ 13 : Nat) : Rat)
  have hCf_pos : 0 < Cf := by
    have := ratAbs_nonneg γq
    have h3 : (0 : Rat) < ((3 ^ 13 : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by omega))
    exact Rat.mul_pos (by grind) h3
  have hf_bound : ∀ m : Nat,
      ratAbs (f m) ≤ Cf * ((m + 1 : Nat) : Rat) * (fact (2 * m) : Rat) * ((3 ^ (m / 24) : Nat) : Rat) := by
    intro m
    have htri := ratAbs_sub_le (pApt m) (γq * qApt m)
    rw [ratAbs_mul, ratAbs_of_nonneg (qApt_nonneg m)] at htri
    have hp := ratAbs_pApt_le m
    have hq := qApt_le m
    have hlin : 4 * ((2 * m + 1 : Nat) : Rat) + ratAbs γq ≤ (8 + ratAbs γq) * ((m + 1 : Nat) : Rat) := by
      have h2m : ((2 * m + 1 : Nat) : Rat) ≤ 2 * ((m + 1 : Nat) : Rat) := by
        have hnat : 2 * m + 1 ≤ 2 * (m + 1) := by omega
        have hrat := (rat_natCast_le _ _).mpr hnat
        simp only [Rat.natCast_mul] at hrat; grind
      have hm1 : (1 : Rat) ≤ ((m + 1 : Nat) : Rat) := (rat_natCast_le 1 _).mpr (by omega)
      have hγ_nn := ratAbs_nonneg γq
      have hγ_le : ratAbs γq ≤ ratAbs γq * ((m + 1 : Nat) : Rat) := by
        have := Rat.mul_le_mul_of_nonneg_left hm1 hγ_nn; grind
      grind
    have hstep1 : ratAbs (f m) ≤ ((8 + ratAbs γq) * ((m + 1 : Nat) : Rat)) * qApt m := by
      have hsum : ratAbs (pApt m) + ratAbs γq * qApt m ≤
          (4 * ((2 * m + 1 : Nat) : Rat) + ratAbs γq) * qApt m := by grind
      have hmul := Rat.mul_le_mul_of_nonneg_right hlin (qApt_nonneg m)
      exact Rat.le_trans htri (Rat.le_trans hsum hmul)
    have hnn_c : (0 : Rat) ≤ (8 + ratAbs γq) * ((m + 1 : Nat) : Rat) := by
      have := ratAbs_nonneg γq; exact Rat.mul_nonneg (by grind) (rat_natCast_nonneg _)
    have hstep2 := Rat.le_trans hstep1 (Rat.mul_le_mul_of_nonneg_left hq hnn_c)
    dsimp only [Cf]; grind

  -- Bound `fact (2 * n + 2) / (fact n)^2 ≤ 4 * (n + 1)^2 * 4^n`!
  have hfac_ratio : ∀ n : Nat,
      (fact (2 * n + 2) : Rat) ≤ 4 * (((n + 1) ^ 2 : Nat) : Rat) * ((4 ^ n : Nat) : Rat) *
        ((fact n : Rat) * (fact n : Rat)) := by
    intro n
    have hch := choose_mul_fact (n := 2 * n) (k := n) (by omega)
    have hs : 2 * n - n = n := by omega
    rw [hs] at hch
    have h2n : fact (2 * n) ≤ 4 ^ n * (fact n * fact n) := by
      rw [← hch]
      calc choose (2 * n) n * fact n * fact n
          = choose (2 * n) n * (fact n * fact n) := by grind
        _ ≤ 4 ^ n * (fact n * fact n) := Nat.mul_le_mul_right _ (central_choose_le_pow4 n)
    have h2n2 : fact (2 * n + 2) = (2 * n + 2) * (2 * n + 1) * fact (2 * n) := by
      rw [fact, fact]; grind
    have hquad : (2 * n + 2) * (2 * n + 1) ≤ 4 * (n + 1) ^ 2 := by
      rw [Nat.pow_two]; grind
    have hnat : fact (2 * n + 2) ≤ 4 * (n + 1) ^ 2 * 4 ^ n * (fact n * fact n) := by
      rw [h2n2]
      calc (2 * n + 2) * (2 * n + 1) * fact (2 * n)
          ≤ (4 * (n + 1) ^ 2) * (4 ^ n * (fact n * fact n)) := Nat.mul_le_mul hquad h2n
        _ = 4 * (n + 1) ^ 2 * 4 ^ n * (fact n * fact n) := by grind
    have hrat := (rat_natCast_le _ _).mpr hnat
    simp only [Rat.natCast_mul] at hrat; grind

  -- Combine everything to get `N0` such that `Δ n = 0` for ALL `n ≥ N0`!
  -- Master constant: `C_master := 90 * b1 * b2 * Cf * 12` (generous slack so algebra is effortless!)
  let Cmaster : Rat := 5000 * (b1 : Rat) * (b2 : Rat) * Cf
  obtain ⟨N0, hN0⟩ := exists_main_contraction Cmaster
  have hΔ_zero : ∀ n, N0 ≤ n → Δ n = 0 := by
    intro n hn
    obtain ⟨Z, hZ⟩ := hΔ_int n
    -- Show `ratAbs (Z : Rat) < 1`, hence `Z = 0`, hence `Δ n = 0`!
    have hZ_lt : ratAbs (Z : Rat) < 1 := by
      have hfn2_pos : (0 : Rat) < (fact n : Rat) * (fact n : Rat) :=
        Rat.mul_pos (rat_natCast_pos (fact_pos n)) (rat_natCast_pos (fact_pos n))
      -- Bound `(fact n)^2 * |Z| = b1 * b2 * d_{n+1} * |Δ n|`!
      have hZ_eq : (fact n : Rat) * (fact n : Rat) * ratAbs (Z : Rat) =
          (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) * ratAbs (Δ n) := by
        have h1 := congrArg ratAbs hZ
        rw [ratAbs_mul, ratAbs_mul, ratAbs_mul, ratAbs_mul, ratAbs_mul,
            ratAbs_of_nonneg (rat_natCast_nonneg b1),
            ratAbs_of_nonneg (rat_natCast_nonneg b2),
            ratAbs_of_nonneg (rat_natCast_nonneg (lcmUpTo (n + 1))),
            ratAbs_of_nonneg (rat_natCast_nonneg (fact n))] at h1
        exact h1.symm
      -- Bound `|f(n+1)| / 16^n + |f n| / 16^(n+1) ≤ 16 * Cf * (n+1) * (2n+2)! * 3^(n/24) / 16^n`!
      have h3step : ((3 ^ ((n + 1) / 24) : Nat) : Rat) ≤ 3 * ((3 ^ (n / 24) : Nat) : Rat) := by
        have hnat : 3 ^ ((n + 1) / 24) ≤ 3 * 3 ^ (n / 24) := by
          rw [Nat.mul_comm 3, ← Nat.pow_succ]
          exact Nat.pow_le_pow_right (by omega) (by omega : (n + 1) / 24 ≤ n / 24 + 1)
        have hrat := (rat_natCast_le _ _).mpr hnat
        simp only [Rat.natCast_mul] at hrat; grind
      have hfn1_le : ratAbs (f (n + 1)) ≤
          6 * Cf * ((n + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) := by
        have hb := hf_bound (n + 1)
        have hidx : 2 * (n + 1) = 2 * n + 2 := by omega
        rw [hidx] at hb
        have hn2 : ((n + 1 + 1 : Nat) : Rat) ≤ 2 * ((n + 1 : Nat) : Rat) := by
          have hrat := (rat_natCast_le _ _).mpr (by omega : n + 1 + 1 ≤ 2 * (n + 1))
          simp only [Rat.natCast_mul] at hrat; grind
        have hnn1 : 0 ≤ Cf * ((n + 1 + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) :=
          Rat.mul_nonneg (Rat.mul_nonneg (by grind) (rat_natCast_nonneg _)) (rat_natCast_nonneg _)
        have hs1 := Rat.le_trans hb (Rat.mul_le_mul_of_nonneg_left h3step hnn1)
        have hnn2 : 0 ≤ Cf * (fact (2 * n + 2) : Rat) * (3 * ((3 ^ (n / 24) : Nat) : Rat)) :=
          Rat.mul_nonneg (Rat.mul_nonneg (by grind) (rat_natCast_nonneg _))
            (Rat.mul_nonneg (by grind) (rat_natCast_nonneg _))
        have hs2 := Rat.mul_le_mul_of_nonneg_right hn2 hnn2
        grind
      have hfn0_le : ratAbs (f n) ≤
          Cf * ((n + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) := by
        have hb := hf_bound n
        have hfac_le : (fact (2 * n) : Rat) ≤ (fact (2 * n + 2) : Rat) :=
          (rat_natCast_le _ _).mpr (Nat.le_of_dvd (fact_pos _) (fact_dvd_fact (by omega)))
        have h1 : Cf * ((n + 1 : Nat) : Rat) * (fact (2 * n) : Rat) ≤
            Cf * ((n + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) :=
          Rat.mul_le_mul_of_nonneg_left hfac_le (Rat.mul_nonneg (by grind) (rat_natCast_nonneg _))
        exact Rat.le_trans hb (Rat.mul_le_mul_of_nonneg_right h1 (rat_natCast_nonneg _))
      have h16_pos : (0 : Rat) < ((16 ^ n : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by omega))
      have h16_le : ((16 ^ n : Nat) : Rat) ≤ ((16 ^ (n + 1) : Nat) : Rat) :=
        (rat_natCast_le _ _).mpr (Nat.pow_le_pow_right (by omega) (by omega))
      have hterm_sum : ratAbs (Δ n) ≤
          21 * Cf * ((n + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) /
            ((16 ^ n : Nat) : Rat) := by
        have hA := rat_div_le_div_of_pos_right hfn1_le h16_pos
        have hB := Rat.le_trans
          (rat_div_le_div_of_nonneg_left (ratAbs_nonneg (f n)) h16_pos h16_le)
          (rat_div_le_div_of_pos_right hfn0_le h16_pos)
        have hΔb := hΔ_bound n
        grind
      -- Substitute `hfac_ratio n`: `fact (2n+2) ≤ 4 * (n+1)^2 * 4^n * (n!)^2`
      -- and `lcmUpTo_bound (n + 1)`: `4^(n+1) * lcmUpTo (n+1) ≤ 15^(n+1)`, so `lcmUpTo (n+1) * 4^n ≤ 15 * 15^n`!
      have hD4 : (lcmUpTo (n + 1) : Rat) * ((4 ^ n : Nat) : Rat) ≤ 15 * ((15 ^ n : Nat) : Rat) := by
        have hb := lcmUpTo_bound (n + 1)
        have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
        have h15 : 15 ^ (n + 1) = 15 * 15 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h4, h15] at hb
        have hnat : lcmUpTo (n + 1) * 4 ^ n ≤ 15 * 15 ^ n := by
          have : 1 * (lcmUpTo (n + 1) * 4 ^ n) ≤ 4 * (lcmUpTo (n + 1) * 4 ^ n) :=
            Nat.mul_le_mul_right _ (by omega)
          have hcomm : 4 * (lcmUpTo (n + 1) * 4 ^ n) = 4 * 4 ^ n * lcmUpTo (n + 1) := by grind
          omega
        have hrat := (rat_natCast_le _ _).mpr hnat
        simp only [Rat.natCast_mul] at hrat; grind
      -- Put together `(n!)^2 * |Z| * 16^n < (n!)^2 * 16^n`!
      have hpow_n4 : ((n + 1 : Nat) : Rat) * (((n + 1) ^ 2 : Nat) : Rat) ≤ (((n + 1) ^ 4 : Nat) : Rat) := by
        have hnat : (n + 1) * (n + 1) ^ 2 ≤ (n + 1) ^ 4 := by
          calc (n + 1) * (n + 1) ^ 2 = (n + 1) ^ 2 * (n + 1) := Nat.mul_comm _ _
            _ = (n + 1) ^ 3 := (Nat.pow_succ (n + 1) 2).symm
            _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
        have := (rat_natCast_le _ _).mpr hnat
        simpa only [Rat.natCast_mul] using this
      have hstep_full : (fact n : Rat) * (fact n : Rat) * ratAbs (Z : Rat) * ((16 ^ n : Nat) : Rat) ≤
          (fact n : Rat) * (fact n : Rat) *
            (Cmaster * (((n + 1) ^ 4 : Nat) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) * ((15 ^ n : Nat) : Rat)) := by
        rw [hZ_eq]
        have h1 : (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) * ratAbs (Δ n) * ((16 ^ n : Nat) : Rat) ≤
            (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
              (21 * Cf * ((n + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) * ((3 ^ (n / 24) : Nat) : Rat)) := by
          have hnn := Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg b1) (rat_natCast_nonneg b2))
            (rat_natCast_nonneg (lcmUpTo (n + 1)))
          have hm1 := Rat.mul_le_mul_of_nonneg_left hterm_sum hnn
          have hm2 := Rat.mul_le_mul_of_nonneg_right hm1 (by grind : (0 : Rat) ≤ ((16 ^ n : Nat) : Rat))
          have h16_ne : ((16 ^ n : Nat) : Rat) ≠ 0 := by grind
          have hcancel : (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
              (21 * Cf * ((n + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) /
                ((16 ^ n : Nat) : Rat)) * ((16 ^ n : Nat) : Rat) =
              (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
              (21 * Cf * ((n + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) * ((3 ^ (n / 24) : Nat) : Rat)) := by grind
          rw [hcancel] at hm2
          exact hm2
        have h2 : (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
            (21 * Cf * ((n + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) * ((3 ^ (n / 24) : Nat) : Rat)) ≤
            (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
            (21 * Cf * ((n + 1 : Nat) : Rat) *
              (4 * (((n + 1) ^ 2 : Nat) : Rat) * ((4 ^ n : Nat) : Rat) * ((fact n : Rat) * (fact n : Rat))) *
              ((3 ^ (n / 24) : Nat) : Rat)) := by
          have hnnA : 0 ≤ (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) * (21 * Cf * ((n + 1 : Nat) : Rat)) :=
            Rat.mul_nonneg
              (Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)) (rat_natCast_nonneg _))
              (Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (rat_natCast_nonneg _))
          have hmul := Rat.mul_le_mul_of_nonneg_right
            (Rat.mul_le_mul_of_nonneg_left (hfac_ratio n) hnnA)
            (rat_natCast_nonneg (3 ^ (n / 24)))
          grind
        -- Now apply `hD4` and `hpow_n4` (`21 * 4 * 15 = 1260 ≤ 5000`)!
        have h3 : (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
            (21 * Cf * ((n + 1 : Nat) : Rat) *
              (4 * (((n + 1) ^ 2 : Nat) : Rat) * ((4 ^ n : Nat) : Rat) * ((fact n : Rat) * (fact n : Rat))) *
              ((3 ^ (n / 24) : Nat) : Rat)) ≤
            (fact n : Rat) * (fact n : Rat) *
              (1260 * (b1 : Rat) * (b2 : Rat) * Cf * (((n + 1) ^ 4 : Nat) : Rat) *
                ((3 ^ (n / 24) : Nat) : Rat) * ((15 ^ n : Nat) : Rat)) := by
          have hnn1 : 0 ≤ 84 * (b1 : Rat) * (b2 : Rat) * Cf * ((fact n : Rat) * (fact n : Rat)) *
              ((3 ^ (n / 24) : Nat) : Rat) :=
            Rat.mul_nonneg
              (Rat.mul_nonneg
                (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind) (rat_natCast_nonneg _)) (rat_natCast_nonneg _))
                  (by grind))
                (by grind))
              (rat_natCast_nonneg _)
          have hprod_le : (((n + 1 : Nat) : Rat) * (((n + 1) ^ 2 : Nat) : Rat)) * ((lcmUpTo (n + 1) : Rat) * ((4 ^ n : Nat) : Rat)) ≤
              (((n + 1) ^ 4 : Nat) : Rat) * (15 * ((15 ^ n : Nat) : Rat)) :=
            Rat.le_trans
              (Rat.mul_le_mul_of_nonneg_left hD4 (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)))
              (Rat.mul_le_mul_of_nonneg_right hpow_n4 (Rat.mul_nonneg (by grind) (rat_natCast_nonneg _)))
          have hm := Rat.mul_le_mul_of_nonneg_left hprod_le hnn1
          grind
        have h4 : (fact n : Rat) * (fact n : Rat) *
            (1260 * (b1 : Rat) * (b2 : Rat) * Cf * (((n + 1) ^ 4 : Nat) : Rat) *
              ((3 ^ (n / 24) : Nat) : Rat) * ((15 ^ n : Nat) : Rat)) ≤
            (fact n : Rat) * (fact n : Rat) *
            (Cmaster * (((n + 1) ^ 4 : Nat) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) * ((15 ^ n : Nat) : Rat)) := by
          dsimp only [Cmaster]
          have hnn : 0 ≤ (fact n : Rat) * (fact n : Rat) * ((b1 : Rat) * (b2 : Rat) * Cf *
              (((n + 1) ^ 4 : Nat) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) * ((15 ^ n : Nat) : Rat)) :=
            Rat.mul_nonneg (by grind)
              (Rat.mul_nonneg
                (Rat.mul_nonneg
                  (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)) (by grind))
                    (rat_natCast_nonneg _))
                  (rat_natCast_nonneg _))
                (rat_natCast_nonneg _))
          have hm := Rat.mul_le_mul_of_nonneg_right (by grind : (1260 : Rat) ≤ 5000) hnn
          grind
        exact Rat.le_trans h1 (Rat.le_trans h2 (Rat.le_trans h3 h4))
      have hstrict : (fact n : Rat) * (fact n : Rat) *
          (Cmaster * (((n + 1) ^ 4 : Nat) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) * ((15 ^ n : Nat) : Rat)) <
          (fact n : Rat) * (fact n : Rat) * ((16 ^ n : Nat) : Rat) := by
        have hlt := hN0 n hn
        have hdiff : 0 < (fact n : Rat) * (fact n : Rat) *
            (((16 ^ n : Nat) : Rat) - Cmaster * (((n + 1) ^ 4 : Nat) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) * ((15 ^ n : Nat) : Rat)) :=
          Rat.mul_pos hfn2_pos (by grind)
        grind
      have htot : (fact n : Rat) * (fact n : Rat) * ratAbs (Z : Rat) * ((16 ^ n : Nat) : Rat) <
          (fact n : Rat) * (fact n : Rat) * ((16 ^ n : Nat) : Rat) := by grind
      -- Cancel `(fact n)^2 * 16^n > 0`!
      have hpos_all : (0 : Rat) < (fact n : Rat) * (fact n : Rat) * ((16 ^ n : Nat) : Rat) :=
        Rat.mul_pos hfn2_pos h16_pos
      have hdiv := rat_div_lt_div_of_pos_right htot hpos_all
      have hne_all : (fact n : Rat) * (fact n : Rat) * ((16 ^ n : Nat) : Rat) ≠ 0 := by grind
      have hL : (fact n : Rat) * (fact n : Rat) * ratAbs (Z : Rat) * ((16 ^ n : Nat) : Rat) /
          ((fact n : Rat) * (fact n : Rat) * ((16 ^ n : Nat) : Rat)) = ratAbs (Z : Rat) := by grind
      have hR : (fact n : Rat) * (fact n : Rat) * ((16 ^ n : Nat) : Rat) /
          ((fact n : Rat) * (fact n : Rat) * ((16 ^ n : Nat) : Rat)) = 1 := by grind
      rw [hL, hR] at hdiv
      exact hdiv
    have hZ0 : Z = 0 := int_eq_zero_of_ratAbs_lt_one hZ_lt
    rw [hZ0] at hZ
    have hD_ne : (lcmUpTo (n + 1) : Rat) ≠ 0 := rat_natCast_ne_zero (lcmUpTo_pos _)
    have hZ0_r : ((0 : Int) : Rat) = 0 := rfl
    rw [hZ0_r] at hZ
    grind

  -- STEP 6: From `Δ n = 0` for all `n ≥ N0`, deduce `|f n| ≤ C0 / 16^n` for all `n ≥ N0`!
  let C0 : Rat := 4 * ratAbs (f N0) / RTerm N0 0
  have hf_tiny : ∀ n, N0 ≤ n → ratAbs (f n) ≤ C0 / ((16 ^ n : Nat) : Rat) := by
    intro n hn
    clear hlim hs_tendsto hΔ_bound hΔ_int hCf_pos hf_bound hfac_ratio hN0
    -- Pick a single large `M` where `s k M ∈ [(1/2) RTerm k 0, 2 / 16^k]` for ALL `k ≤ n`!
    have hex_each : ∀ k, k ≤ n →
        ∃ M0 : Nat, ∀ M, M0 ≤ M →
          ((1 : Rat) / 2) * RTerm k 0 < s k M ∧ s k M < 2 / ((16 ^ k : Nat) : Rat) := by
      intro k _
      let εk : Rat := if ((1 : Rat) / 4) * RTerm k 0 ≤ (1 : Rat) / ((16 ^ k : Nat) : Rat)
                      then ((1 : Rat) / 4) * RTerm k 0
                      else (1 : Rat) / ((16 ^ k : Nat) : Rat)
      have hεk_pos : 0 < εk := by
        dsimp only [εk]
        have h1 : 0 < ((1 : Rat) / 4) * RTerm k 0 := Rat.mul_pos (by grind) (RTerm_pos k 0)
        have h2 : (0 : Rat) < (1 : Rat) / ((16 ^ k : Nat) : Rat) := by
          rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (rat_natCast_pos (Nat.pow_pos (by omega)))
        split <;> assumption
      obtain ⟨M0, hM0⟩ := hs_asymp k εk hεk_pos
      refine ⟨M0, fun M hM => ?_⟩
      have hb := hM0 M hM
      have hε1 : εk ≤ ((1 : Rat) / 4) * RTerm k 0 := by dsimp only [εk]; split <;> grind
      have hε2 : εk ≤ (1 : Rat) / ((16 ^ k : Nat) : Rat) := by dsimp only [εk]; split <;> grind
      constructor <;> grind
    obtain ⟨M, hM⟩ := exists_common_threshold
      (fun k m => ((1 : Rat) / 2) * RTerm k 0 < s k m ∧ s k m < 2 / ((16 ^ k : Nat) : Rat))
      n hex_each
    -- Show by induction on `d` that `f (N0 + d) * s N0 M = f N0 * s (N0 + d) M` for `N0 + d ≤ n`!
    have hprop : ∀ d : Nat, N0 + d ≤ n → f (N0 + d) * s N0 M = f N0 * s (N0 + d) M := by
      intro d
      induction d with
      | zero => intro _; simp only [Nat.add_zero]
      | succ d ihd =>
        intro hd
        have hih := ihd (by omega)
        have hΔ0 := hΔ_zero (N0 + d) (by omega)
        have hstep_s : f (N0 + d + 1) * s (N0 + d) M = f (N0 + d) * s (N0 + d + 1) M := by
          have hid : Δ (N0 + d) * eInvPartial M =
              f (N0 + d + 1) * s (N0 + d) M - f (N0 + d) * s (N0 + d + 1) M := by
            dsimp only [Δ, s]; grind
          rw [hΔ0] at hid; grind
        have hsk_pos : 0 < s (N0 + d) M := by
          have h1 := (hM (N0 + d) (by omega) M (Nat.le_refl M)).1
          have h2 : 0 < ((1 : Rat) / 2) * RTerm (N0 + d) 0 := Rat.mul_pos (by grind) (RTerm_pos _ 0)
          grind
        -- Multiply `hstep_s` by `s N0 M` and substitute `hih`!
        have hmul : (f (N0 + d + 1) * s N0 M) * s (N0 + d) M = (f N0 * s (N0 + d + 1) M) * s (N0 + d) M := by
          calc (f (N0 + d + 1) * s N0 M) * s (N0 + d) M
              = (f (N0 + d + 1) * s (N0 + d) M) * s N0 M := by grind
            _ = (f (N0 + d) * s (N0 + d + 1) M) * s N0 M := by rw [hstep_s]
            _ = (f (N0 + d) * s N0 M) * s (N0 + d + 1) M := by grind
            _ = (f N0 * s (N0 + d) M) * s (N0 + d + 1) M := by rw [hih]
            _ = (f N0 * s (N0 + d + 1) M) * s (N0 + d) M := by grind
        have hne : s (N0 + d) M ≠ 0 := by grind
        have hidx : N0 + (d + 1) = N0 + d + 1 := by omega
        rw [hidx]; grind
    have hrel := hprop (n - N0) (by omega)
    have heqn : N0 + (n - N0) = n := by omega
    rw [heqn] at hrel
    have hsN0_lo := (hM N0 hn M (Nat.le_refl M)).1
    have hsn_hi := (hM n (Nat.le_refl n) M (Nat.le_refl M)).2
    have hsn_lo := (hM n (Nat.le_refl n) M (Nat.le_refl M)).1
    clear hex_each hM hprop hΔ_zero hs_asymp
    have hRT0_pos : 0 < RTerm N0 0 := RTerm_pos N0 0
    have hRTn_pos : 0 < RTerm n 0 := RTerm_pos n 0
    have hsN0_pos : 0 < s N0 M := by
      have : 0 < ((1 : Rat) / 2) * RTerm N0 0 := Rat.mul_pos (by grind) hRT0_pos; grind
    have hsn_pos : 0 < s n M := by
      have : 0 < ((1 : Rat) / 2) * RTerm n 0 := Rat.mul_pos (by grind) hRTn_pos; grind
    have habs_eq := congrArg ratAbs hrel
    rw [ratAbs_mul, ratAbs_mul,
        ratAbs_of_nonneg (x := s N0 M) (by grind),
        ratAbs_of_nonneg (x := s n M) (by grind)] at habs_eq
    have hlo : ratAbs (f n) * (((1 : Rat) / 2) * RTerm N0 0) ≤ ratAbs (f n) * s N0 M :=
      Rat.mul_le_mul_of_nonneg_left (by grind) (ratAbs_nonneg _)
    have hhi : ratAbs (f N0) * s n M ≤ ratAbs (f N0) * (2 / ((16 ^ n : Nat) : Rat)) :=
      Rat.mul_le_mul_of_nonneg_left (by grind) (ratAbs_nonneg _)
    have hcomb : ratAbs (f n) * (((1 : Rat) / 2) * RTerm N0 0) ≤
        ratAbs (f N0) * (2 / ((16 ^ n : Nat) : Rat)) := by rw [← habs_eq] at hhi; grind
    have hdiv := rat_div_le_div_of_pos_right hcomb (Rat.mul_pos (by grind : (0 : Rat) < (1 : Rat) / 2) hRT0_pos)
    have hne : ((1 : Rat) / 2) * RTerm N0 0 ≠ 0 := by
      have : 0 < ((1 : Rat) / 2) * RTerm N0 0 := Rat.mul_pos (by grind) hRT0_pos; grind
    dsimp only [C0]
    have hL : ratAbs (f n) * (((1 : Rat) / 2) * RTerm N0 0) / (((1 : Rat) / 2) * RTerm N0 0) = ratAbs (f n) := by grind
    have hR : ratAbs (f N0) * (2 / ((16 ^ n : Nat) : Rat)) / (((1 : Rat) / 2) * RTerm N0 0) =
        4 * ratAbs (f N0) / RTerm N0 0 / ((16 ^ n : Nat) : Rat) := by
      have h16_ne : ((16 ^ n : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.pow_pos (by omega))
      have hRT_ne : RTerm N0 0 ≠ 0 := by grind
      grind
    rw [hL, hR] at hdiv
    exact hdiv

  -- STEP 7: From `|f n| ≤ C0 / 16^n` and `b1 * d_n * f n ∈ n! * ℤ`, deduce `f n = 0` for all `n ≥ N1`!
  obtain ⟨Nf, hNf⟩ := exists_lt_fact ((b1 : Rat) * C0 + 1)
  let N1 := max N0 Nf
  have hf_zero : ∀ n, N1 ≤ n → f n = 0 := by
    intro n hn
    clear hlim hs_tendsto hs_asymp hΔ_bound hΔ_int hCf_pos hf_bound hfac_ratio hN0 hΔ_zero
    obtain ⟨Zq, hZq⟩ := qApt_div_fact_int n
    obtain ⟨Zp, hZp⟩ := pApt_scaled_div_fact_int n
    let Zf : Int := (b1 : Int) * Zp - a1 * (lcmUpTo n : Int) * Zq
    have hZf : (b1 : Rat) * (lcmUpTo n : Rat) * f n = (fact n : Rat) * (Zf : Rat) := by
      have hb1γ : (b1 : Rat) * γq = (a1 : Rat) := by dsimp only [γq]; grind
      have hprep : (b1 : Rat) * (lcmUpTo n : Rat) * f n =
          (b1 : Rat) * ((lcmUpTo n : Rat) * pApt n) - ((b1 : Rat) * γq) * (lcmUpTo n : Rat) * qApt n := by
        dsimp only [f]; grind
      rw [hprep, hb1γ, hZp, hZq]
      dsimp only [Zf]
      simp only [Rat.intCast_sub, Rat.intCast_mul]
      change (b1 : Rat) * ((fact n : Rat) * (Zp : Rat)) - (a1 : Rat) * (lcmUpTo n : Rat) * ((fact n : Rat) * (Zq : Rat)) =
        (fact n : Rat) * ((b1 : Rat) * (Zp : Rat) - (a1 : Rat) * (lcmUpTo n : Rat) * (Zq : Rat))
      grind
    -- Show `|Zf| < 1` using `d_n ≤ 15^n / 4^n ≤ 16^n` and `b1 * C0 < n!`!
    have hD_le_16 : (lcmUpTo n : Rat) ≤ ((16 ^ n : Nat) : Rat) := by
      have hb := lcmUpTo_bound n
      have hnat : lcmUpTo n ≤ 16 ^ n := by
        have h1 : 1 * lcmUpTo n ≤ 4 ^ n * lcmUpTo n := Nat.mul_le_mul_right _ (Nat.pow_pos (by omega))
        have h2 : 15 ^ n ≤ 16 ^ n := Nat.pow_le_pow_left (by omega) n
        omega
      exact (rat_natCast_le _ _).mpr hnat
    have hC0_nn : 0 ≤ C0 := by
      dsimp only [C0]; rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) (ratAbs_nonneg _))
        (by have := Rat.inv_pos.mpr (RTerm_pos N0 0); grind)
    have hZf_abs : (fact n : Rat) * ratAbs (Zf : Rat) ≤ (b1 : Rat) * C0 := by
      have h1 := congrArg ratAbs hZf
      rw [ratAbs_mul, ratAbs_mul, ratAbs_mul,
          ratAbs_of_nonneg (rat_natCast_nonneg b1),
          ratAbs_of_nonneg (rat_natCast_nonneg (lcmUpTo n)),
          ratAbs_of_nonneg (rat_natCast_nonneg (fact n))] at h1
      rw [← h1]
      have hft := hf_tiny n (by omega)
      have hnn := Rat.mul_nonneg (rat_natCast_nonneg b1) (rat_natCast_nonneg (lcmUpTo n))
      have hs1 := Rat.mul_le_mul_of_nonneg_left hft hnn
      have h16_pos : (0 : Rat) < ((16 ^ n : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by omega))
      have hs2 : (lcmUpTo n : Rat) / ((16 ^ n : Nat) : Rat) ≤ 1 := by
        have hd := rat_div_le_div_of_pos_right hD_le_16 h16_pos
        have hself : ((16 ^ n : Nat) : Rat) / ((16 ^ n : Nat) : Rat) = 1 := by grind
        rw [hself] at hd; exact hd
      have hs3 : (b1 : Rat) * C0 * ((lcmUpTo n : Rat) / ((16 ^ n : Nat) : Rat)) ≤ (b1 : Rat) * C0 := by
        have := Rat.mul_le_mul_of_nonneg_left hs2 (Rat.mul_nonneg (rat_natCast_nonneg b1) hC0_nn)
        grind
      have hre : (b1 : Rat) * (lcmUpTo n : Rat) * (C0 / ((16 ^ n : Nat) : Rat)) =
          (b1 : Rat) * C0 * ((lcmUpTo n : Rat) / ((16 ^ n : Nat) : Rat)) := by grind
      rw [hre] at hs1
      exact Rat.le_trans hs1 hs3
    have hfac_gt : (b1 : Rat) * C0 < (fact n : Rat) := by
      have := hNf n (by omega); grind
    have hZf_lt1 : ratAbs (Zf : Rat) < 1 := by
      have hfn_pos : (0 : Rat) < (fact n : Rat) := rat_natCast_pos (fact_pos n)
      have hlt : (fact n : Rat) * ratAbs (Zf : Rat) < (fact n : Rat) * 1 := by grind
      have hd := rat_div_lt_div_of_pos_right hlt hfn_pos
      have hne : (fact n : Rat) ≠ 0 := by grind
      have hL : (fact n : Rat) * ratAbs (Zf : Rat) / (fact n : Rat) = ratAbs (Zf : Rat) := by grind
      have hR : (fact n : Rat) * 1 / (fact n : Rat) = 1 := by grind
      rw [hL, hR] at hd; exact hd
    have hZf0 : Zf = 0 := int_eq_zero_of_ratAbs_lt_one hZf_lt1
    rw [hZf0] at hZf
    have hD_ne : (lcmUpTo n : Rat) ≠ 0 := rat_natCast_ne_zero (lcmUpTo_pos n)
    have h0r : ((0 : Int) : Rat) = 0 := rfl
    rw [h0r] at hZf
    grind

  -- STEP 8 (FINAL KILL SHOT): At `n ≥ N1` with `6 * b2 < n!`, `f n = 0` forces `0 < Zh < 1`!!
  clear hlim hs_tendsto hΔ_bound hΔ_int hCf_pos hf_bound hfac_ratio hN0 hΔ_zero hf_tiny hNf
  obtain ⟨Nh, hNh⟩ := exists_lt_fact (6 * (b2 : Rat) + 1)
  let n := max N1 Nh
  have hfn0 : f n = 0 := hf_zero n (by omega)
  clear hf_zero
  -- Pick `M ≥ 3` so that `(1/2) RTerm n 0 < s n M < 2 / 16^n`!
  let εn : Rat := if ((1 : Rat) / 4) * RTerm n 0 ≤ (1 : Rat) / ((16 ^ n : Nat) : Rat)
                  then ((1 : Rat) / 4) * RTerm n 0
                  else (1 : Rat) / ((16 ^ n : Nat) : Rat)
  have hεn_pos : 0 < εn := by
    dsimp only [εn]
    have h1 : 0 < ((1 : Rat) / 4) * RTerm n 0 := Rat.mul_pos (by grind) (RTerm_pos n 0)
    have h2 : (0 : Rat) < (1 : Rat) / ((16 ^ n : Nat) : Rat) := by
      rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (rat_natCast_pos (Nat.pow_pos (by omega)))
    split <;> assumption
  obtain ⟨M0, hM0⟩ := hs_asymp n εn hεn_pos
  let M := max 3 M0
  have hsn_b := hM0 M (by omega)
  clear hs_asymp hM0
  have he_b := eInvPartial_bounds M (by omega)
  have hε1 : εn ≤ ((1 : Rat) / 4) * RTerm n 0 := by dsimp only [εn]; split <;> grind
  have hε2 : εn ≤ (1 : Rat) / ((16 ^ n : Nat) : Rat) := by dsimp only [εn]; split <;> grind
  have hsn_eq : s n M = h n * eInvPartial M := by dsimp only [s]; rw [hfn0]; grind
  have hsn_pos : 0 < h n * eInvPartial M := by
    have : 0 < ((1 : Rat) / 2) * RTerm n 0 := Rat.mul_pos (by grind) (RTerm_pos n 0)
    rw [← hsn_eq]; grind
  have hsn_hi : h n * eInvPartial M < 2 / ((16 ^ n : Nat) : Rat) := by
    rw [← hsn_eq]; grind
  -- Since `1/3 ≤ eInvPartial M`, we get `0 < h n` and `h n < 6 / 16^n`!
  have hh_pos : 0 < h n := by
    by_cases hle : h n ≤ 0
    · exfalso
      have hneg := Rat.mul_le_mul_of_nonneg_right hle (by grind : 0 ≤ eInvPartial M)
      grind
    · grind
  have hh_lt : h n < 6 / ((16 ^ n : Nat) : Rat) := by
    have h1 : ((1 : Rat) / 3) * h n ≤ h n * eInvPartial M := by
      have := Rat.mul_le_mul_of_nonneg_left he_b.1 (by grind : 0 ≤ h n); grind
    grind
  -- Integer witness `b2 * h n = n! * Zh`!
  obtain ⟨Zq, hZq⟩ := qApt_div_fact_int n
  obtain ⟨Zr, hZr⟩ := rApt_div_fact_int n
  let Zh : Int := a2 * Zq - (b2 : Int) * Zr
  have hZh : (b2 : Rat) * h n = (fact n : Rat) * (Zh : Rat) := by
    have hb2δ : (b2 : Rat) * δq = (a2 : Rat) := by dsimp only [δq]; grind
    have hprep : (b2 : Rat) * h n = ((b2 : Rat) * δq) * qApt n - (b2 : Rat) * rApt n := by
      dsimp only [h]; grind
    rw [hprep, hb2δ, hZq, hZr]
    dsimp only [Zh]
    simp only [Rat.intCast_sub, Rat.intCast_mul]
    change (a2 : Rat) * ((fact n : Rat) * (Zq : Rat)) - (b2 : Rat) * ((fact n : Rat) * (Zr : Rat)) =
      (fact n : Rat) * ((a2 : Rat) * (Zq : Rat) - (b2 : Rat) * (Zr : Rat))
    grind
  -- `0 < Zh` and `Zh < 1`!!
  have hfn_pos : (0 : Rat) < (fact n : Rat) := rat_natCast_pos (fact_pos n)
  have hZh_pos : (0 : Rat) < (Zh : Rat) := by
    have hprod : 0 < (fact n : Rat) * (Zh : Rat) := by rw [← hZh]; exact Rat.mul_pos hb2_pos hh_pos
    by_cases hle : (Zh : Rat) ≤ 0
    · exfalso
      have := Rat.mul_le_mul_of_nonneg_left hle (by grind : (0 : Rat) ≤ (fact n : Rat))
      grind
    · grind
  have hZh_lt1 : (Zh : Rat) < 1 := by
    have h1 : (fact n : Rat) * (Zh : Rat) < (b2 : Rat) * (6 / ((16 ^ n : Nat) : Rat)) := by
      rw [← hZh]
      have hdiff := Rat.mul_pos hb2_pos (by grind : 0 < 6 / ((16 ^ n : Nat) : Rat) - h n)
      grind
    have h16_ge1 : (1 : Rat) ≤ ((16 ^ n : Nat) : Rat) := (rat_natCast_le 1 _).mpr (Nat.pow_pos (by omega))
    have h6le : 6 / ((16 ^ n : Nat) : Rat) ≤ 6 := by
      have := rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 6) (by grind : (0 : Rat) < 1) h16_ge1
      grind
    have h2 : (b2 : Rat) * (6 / ((16 ^ n : Nat) : Rat)) ≤ 6 * (b2 : Rat) := by
      have := Rat.mul_le_mul_of_nonneg_left h6le (rat_natCast_nonneg b2); grind
    have h3 : 6 * (b2 : Rat) < (fact n : Rat) := by
      have := hNh n (by omega); grind
    have h4 : (fact n : Rat) * (Zh : Rat) < (fact n : Rat) * 1 := by grind
    have hd := rat_div_lt_div_of_pos_right h4 hfn_pos
    have hne : (fact n : Rat) ≠ 0 := by grind
    have hL : (fact n : Rat) * (Zh : Rat) / (fact n : Rat) = (Zh : Rat) := by grind
    have hR : (fact n : Rat) * 1 / (fact n : Rat) = 1 := by grind
    rw [hL, hR] at hd; exact hd
  exact not_int_between_zero_and_one_rat hZh_pos hZh_lt1

/-! ### Section 4: Non-Vacuity (`OrderedNatInvRing Rat`) & Full Aptekarev Theorem in Any Ordered Ring `F` -/

/-- Non-vacuity witness: `Rat` itself is an instance of `OrderedIntRing` and `OrderedNatInvRing`! -/
instance : OrderedIntRing Rat where
  ofInt := fun z => (z : Rat)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg_cancel := Rat.add_neg_cancel
  sub_eq_add_neg := Rat.sub_eq_add_neg
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := Rat.intCast_add
  ofInt_neg := Rat.intCast_neg
  ofInt_mul := Rat.intCast_mul
  ofInt_lt_iff := rat_intCast_lt
  lt_trans := fun h1 h2 => by grind
  lt_irrefl := fun a => by grind
  add_lt_add_left := fun h => by grind
  mul_pos := fun ha hb => Rat.mul_pos ha hb
  mul_lt_mul_of_pos_left := fun {a b c} hbc ha => by
    have h := Rat.mul_pos ha (by grind : 0 < c - b); grind
  neg_pos_of_neg := fun h => by grind
  lt_trichotomy := fun a b => by
    by_cases h1 : a < b
    · left; exact h1
    · by_cases h2 : a = b
      · right; left; exact h2
      · right; right; grind

instance : OrderedNatInvRing Rat where
  invNat := fun k => (1 : Rat) / (k : Rat)
  mul_invNat := fun k hk => by
    change (k : Rat) * ((1 : Rat) / (k : Rat)) = 1
    have hne : (k : Rat) ≠ 0 := rat_natCast_ne_zero hk
    grind

section GeneralRing

variable {F : Type u} [OrderedNatInvRing F]

/-- Canonical embedding `ℚ ↪ F` for any `[OrderedNatInvRing F]`. -/
def ofRat (q : Rat) : F :=
  OrderedIntRing.ofInt q.num * OrderedNatInvRing.invNat q.den

theorem ofNat_mul_ofRat_den (q : Rat) :
    ofNat q.den * (ofRat q : F) = OrderedIntRing.ofInt q.num := by
  unfold ofRat
  calc (ofNat q.den : F) * (OrderedIntRing.ofInt q.num * OrderedNatInvRing.invNat q.den)
      = OrderedIntRing.ofInt q.num * ((ofNat q.den : F) * OrderedNatInvRing.invNat q.den) := by
          rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat q.den : F), OrderedIntRing.mul_assoc]
    _ = OrderedIntRing.ofInt q.num * 1 := by rw [OrderedNatInvRing.mul_invNat q.den q.den_pos]
    _ = OrderedIntRing.ofInt q.num := mul_one _

/-- Order preservation of `ofRat : ℚ ↪ F`. -/
theorem ofRat_lt_iff (p q : Rat) : (ofRat p : F) < ofRat q ↔ p < q := by
  have hd_pos : (0 : F) < ofNat (p.den * q.den) := ofNat_pos (Nat.mul_pos p.den_pos q.den_pos)
  have hL : ofNat (p.den * q.den) * (ofRat p : F) = OrderedIntRing.ofInt (p.num * (q.den : Int)) := by
    rw [ofNat_mul, OrderedIntRing.mul_comm (ofNat p.den) (ofNat q.den),
        OrderedIntRing.mul_assoc, ofNat_mul_ofRat_den p]
    unfold ofNat
    rw [OrderedIntRing.mul_comm, ← OrderedIntRing.ofInt_mul]
  have hR : ofNat (p.den * q.den) * (ofRat q : F) = OrderedIntRing.ofInt (q.num * (p.den : Int)) := by
    rw [ofNat_mul, OrderedIntRing.mul_assoc, ofNat_mul_ofRat_den q]
    unfold ofNat
    rw [OrderedIntRing.mul_comm, ← OrderedIntRing.ofInt_mul]
  rw [Rat.lt_iff, ← OrderedIntRing.ofInt_lt_iff (F := F), ← hL, ← hR]
  constructor
  · intro hlt
    exact OrderedIntRing.mul_lt_mul_of_pos_left hlt hd_pos
  · intro hmul
    rcases OrderedIntRing.lt_trichotomy (ofRat p : F) (ofRat q) with h1 | h2 | h3
    · exact h1
    · exfalso; rw [h2] at hmul; exact OrderedIntRing.lt_irrefl _ hmul
    · exfalso
      have hrev := OrderedIntRing.mul_lt_mul_of_pos_left h3 hd_pos
      exact OrderedIntRing.lt_irrefl _ (OrderedIntRing.lt_trans hmul hrev)

theorem ofRat_eq_of_mul_pos {a b : F} {c : Nat} (hc : 0 < c) (h : ofNat c * a = ofNat c * b) : a = b := by
  have hc_pos : (0 : F) < ofNat c := ofNat_pos hc
  rcases OrderedIntRing.lt_trichotomy a b with h1 | h2 | h3
  · exfalso
    have hlt := OrderedIntRing.mul_lt_mul_of_pos_left h1 hc_pos
    rw [h] at hlt; exact OrderedIntRing.lt_irrefl _ hlt
  · exact h2
  · exfalso
    have hlt := OrderedIntRing.mul_lt_mul_of_pos_left h3 hc_pos
    rw [h] at hlt; exact OrderedIntRing.lt_irrefl _ hlt

theorem ofRat_add (p q : Rat) : (ofRat (p + q) : F) = ofRat p + ofRat q := by
  apply ofRat_eq_of_mul_pos (c := (p + q).den * (p.den * q.den))
    (Nat.mul_pos (p + q).den_pos (Nat.mul_pos p.den_pos q.den_pos))
  -- Both sides equal `ofInt ((p + q).num * p.den * q.den)` vs `ofInt ((p+q).den * (p.num * q.den + q.num * p.den))`!
  have hrat_eq : ((p + q).num : Int) * ((p.den : Int) * (q.den : Int)) =
      ((p + q).den : Int) * (p.num * (q.den : Int) + q.num * (p.den : Int)) := by
    have h1 : (p + q) * (((p + q).den : Rat) * ((p.den : Rat) * (q.den : Rat))) =
        ((p + q).num : Rat) * ((p.den : Rat) * (q.den : Rat)) := by
      have hpq := rat_eq_num_div_den (p + q)
      have hne : ((p + q).den : Rat) ≠ 0 := rat_natCast_ne_zero (p + q).den_pos
      rw [← hpq]; grind
    have h2 : (p + q) * (((p + q).den : Rat) * ((p.den : Rat) * (q.den : Rat))) =
        ((p + q).den : Rat) * ((p.num : Rat) * (q.den : Rat) + (q.num : Rat) * (p.den : Rat)) := by
      have hp := rat_eq_num_div_den p
      have hq := rat_eq_num_div_den q
      have hnp : (p.den : Rat) ≠ 0 := rat_natCast_ne_zero p.den_pos
      have hnq : (q.den : Rat) ≠ 0 := rat_natCast_ne_zero q.den_pos
      conv => lhs; arg 1; rw [← hp, ← hq]
      grind
    have hrat : (((p + q).num * ((p.den : Int) * (q.den : Int)) : Int) : Rat) =
        ((((p + q).den : Int) * (p.num * (q.den : Int) + q.num * (p.den : Int)) : Int) : Rat) := by
      simp only [Rat.intCast_mul, Rat.intCast_add]
      change ((p + q).num : Rat) * ((p.den : Rat) * (q.den : Rat)) =
        ((p + q).den : Rat) * ((p.num : Rat) * (q.den : Rat) + (q.num : Rat) * (p.den : Rat))
      rw [← h1, h2]
    by_cases hlt : (p + q).num * ((p.den : Int) * (q.den : Int)) <
        ((p + q).den : Int) * (p.num * (q.den : Int) + q.num * (p.den : Int))
    · have := (rat_intCast_lt _ _).mpr hlt; grind
    · by_cases hgt : ((p + q).den : Int) * (p.num * (q.den : Int) + q.num * (p.den : Int)) <
          (p + q).num * ((p.den : Int) * (q.den : Int))
      · have := (rat_intCast_lt _ _).mpr hgt; grind
      · omega
  have hL : ofNat ((p + q).den * (p.den * q.den)) * (ofRat (p + q) : F) =
      OrderedIntRing.ofInt ((p + q).num * ((p.den : Int) * (q.den : Int))) := by
    rw [ofNat_mul, OrderedIntRing.mul_comm (ofNat (p + q).den), OrderedIntRing.mul_assoc,
        ofNat_mul_ofRat_den (p + q)]
    unfold ofNat
    rw [OrderedIntRing.mul_comm, Int.natCast_mul, ← OrderedIntRing.ofInt_mul]
  have hR : ofNat ((p + q).den * (p.den * q.den)) * ((ofRat p : F) + ofRat q) =
      OrderedIntRing.ofInt (((p + q).den : Int) * (p.num * (q.den : Int) + q.num * (p.den : Int))) := by
    rw [OrderedIntRing.left_distrib]
    have hP : ofNat ((p + q).den * (p.den * q.den)) * (ofRat p : F) =
        OrderedIntRing.ofInt (((p + q).den : Int) * (p.num * (q.den : Int))) := by
      rw [ofNat_mul, ofNat_mul]
      calc (ofNat (p + q).den * (ofNat p.den * ofNat q.den)) * (ofRat p : F)
          = (ofNat (p + q).den * ofNat q.den) * (ofNat p.den * ofRat p) := by
              rw [OrderedIntRing.mul_comm (ofNat p.den : F) (ofNat q.den : F),
                  ← OrderedIntRing.mul_assoc (ofNat (p + q).den : F) (ofNat q.den : F) (ofNat p.den : F),
                  OrderedIntRing.mul_assoc]
        _ = (ofNat (p + q).den * ofNat q.den) * OrderedIntRing.ofInt p.num := by rw [ofNat_mul_ofRat_den p]
        _ = OrderedIntRing.ofInt (((p + q).den : Int) * (p.num * (q.den : Int))) := by
              unfold ofNat
              rw [OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (OrderedIntRing.ofInt (q.den : Int)),
                  ← OrderedIntRing.ofInt_mul, ← OrderedIntRing.ofInt_mul]
    have hQ : ofNat ((p + q).den * (p.den * q.den)) * (ofRat q : F) =
        OrderedIntRing.ofInt (((p + q).den : Int) * (q.num * (p.den : Int))) := by
      rw [ofNat_mul, ofNat_mul]
      calc (ofNat (p + q).den * (ofNat p.den * ofNat q.den)) * (ofRat q : F)
          = (ofNat (p + q).den * ofNat p.den) * (ofNat q.den * ofRat q) := by
              rw [OrderedIntRing.mul_assoc, OrderedIntRing.mul_assoc,
                  ← OrderedIntRing.mul_assoc (ofNat (p + q).den) (ofNat p.den)]
        _ = (ofNat (p + q).den * ofNat p.den) * OrderedIntRing.ofInt q.num := by rw [ofNat_mul_ofRat_den q]
        _ = OrderedIntRing.ofInt (((p + q).den : Int) * (q.num * (p.den : Int))) := by
              unfold ofNat
              rw [OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (OrderedIntRing.ofInt (p.den : Int)),
                  ← OrderedIntRing.ofInt_mul, ← OrderedIntRing.ofInt_mul]
    rw [hP, hQ, ← OrderedIntRing.ofInt_add, ← Int.mul_add]
  rw [hL, hR, hrat_eq]

theorem ofRat_neg (q : Rat) : (ofRat (-q) : F) = -(ofRat q) := by
  have h := ofRat_add (F := F) q (-q)
  have h0 : (ofRat 0 : F) = 0 := by
    unfold ofRat
    have h0num : (0 : Rat).num = 0 := rfl
    rw [h0num, OrderedIntRing.ofInt_zero, zero_mul]
  rw [Rat.add_neg_cancel, h0] at h
  have h2 := congrArg (-(ofRat q : F) + ·) h
  rw [add_zero, ← OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-(ofRat q : F)) (ofRat q),
      OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add] at h2
  exact h2.symm

theorem ofRat_sub (p q : Rat) : (ofRat (p - q) : F) = ofRat p - ofRat q := by
  rw [Rat.sub_eq_add_neg, ofRat_add, ofRat_neg, OrderedIntRing.sub_eq_add_neg]

theorem ofRat_mul (p q : Rat) : (ofRat (p * q) : F) = ofRat p * ofRat q := by
  apply ofRat_eq_of_mul_pos (c := (p * q).den * (p.den * q.den))
    (Nat.mul_pos (p * q).den_pos (Nat.mul_pos p.den_pos q.den_pos))
  have hrat_eq : (p * q).num * ((p.den : Int) * (q.den : Int)) =
      ((p * q).den : Int) * (p.num * q.num) := by
    have h1 : (p * q) * (((p * q).den : Rat) * ((p.den : Rat) * (q.den : Rat))) =
        ((p * q).num : Rat) * ((p.den : Rat) * (q.den : Rat)) := by
      have hpq := rat_eq_num_div_den (p * q)
      have hne : ((p * q).den : Rat) ≠ 0 := rat_natCast_ne_zero (p * q).den_pos
      rw [← hpq]; grind
    have h2 : (p * q) * (((p * q).den : Rat) * ((p.den : Rat) * (q.den : Rat))) =
        ((p * q).den : Rat) * ((p.num : Rat) * (q.num : Rat)) := by
      have hp := rat_eq_num_div_den p
      have hq := rat_eq_num_div_den q
      have hnp : (p.den : Rat) ≠ 0 := rat_natCast_ne_zero p.den_pos
      have hnq : (q.den : Rat) ≠ 0 := rat_natCast_ne_zero q.den_pos
      conv => lhs; arg 1; rw [← hp, ← hq]
      grind
    have hrat : (((p * q).num * ((p.den : Int) * (q.den : Int)) : Int) : Rat) =
        ((((p * q).den : Int) * (p.num * q.num) : Int) : Rat) := by
      simp only [Rat.intCast_mul]
      change ((p * q).num : Rat) * ((p.den : Rat) * (q.den : Rat)) =
        ((p * q).den : Rat) * ((p.num : Rat) * (q.num : Rat))
      rw [← h1, h2]
    by_cases hlt : (p * q).num * ((p.den : Int) * (q.den : Int)) < ((p * q).den : Int) * (p.num * q.num)
    · have := (rat_intCast_lt _ _).mpr hlt; grind
    · by_cases hgt : ((p * q).den : Int) * (p.num * q.num) < (p * q).num * ((p.den : Int) * (q.den : Int))
      · have := (rat_intCast_lt _ _).mpr hgt; grind
      · omega
  have hL : ofNat ((p * q).den * (p.den * q.den)) * (ofRat (p * q) : F) =
      OrderedIntRing.ofInt ((p * q).num * ((p.den : Int) * (q.den : Int))) := by
    rw [ofNat_mul, OrderedIntRing.mul_comm (ofNat (p * q).den), OrderedIntRing.mul_assoc,
        ofNat_mul_ofRat_den (p * q)]
    unfold ofNat
    rw [OrderedIntRing.mul_comm, Int.natCast_mul, ← OrderedIntRing.ofInt_mul]
  have hR : ofNat ((p * q).den * (p.den * q.den)) * ((ofRat p : F) * ofRat q) =
      OrderedIntRing.ofInt (((p * q).den : Int) * (p.num * q.num)) := by
    rw [ofNat_mul, ofNat_mul]
    calc (ofNat (p * q).den * (ofNat p.den * ofNat q.den)) * ((ofRat p : F) * ofRat q)
        = ofNat (p * q).den * ((ofNat p.den * ofRat p) * (ofNat q.den * ofRat q)) := by
            rw [OrderedIntRing.mul_assoc, OrderedIntRing.mul_assoc,
                ← OrderedIntRing.mul_assoc (ofNat q.den) (ofRat p) (ofRat q),
                OrderedIntRing.mul_comm (ofNat q.den) (ofRat p),
                OrderedIntRing.mul_assoc (ofRat p) (ofNat q.den) (ofRat q),
                ← OrderedIntRing.mul_assoc (ofNat p.den) (ofRat p)]
      _ = ofNat (p * q).den * (OrderedIntRing.ofInt p.num * OrderedIntRing.ofInt q.num) := by
            rw [ofNat_mul_ofRat_den p, ofNat_mul_ofRat_den q]
      _ = OrderedIntRing.ofInt (((p * q).den : Int) * (p.num * q.num)) := by
            unfold ofNat
            rw [← OrderedIntRing.ofInt_mul, ← OrderedIntRing.ofInt_mul]
  rw [hL, hR, hrat_eq]

theorem ofRat_div_int_nat (a : Int) (b : Nat) (hb : 0 < b) :
    ofNat b * (ofRat ((a : Rat) / (b : Rat)) : F) = OrderedIntRing.ofInt a := by
  have h1 : (ofRat (b : Rat) : F) = ofNat b := by
    unfold ofRat ofNat
    have hnum : ((b : Rat)).num = (b : Int) := rfl
    have hden : ((b : Rat)).den = 1 := rfl
    rw [hnum, hden]
    have hinv1 : (OrderedNatInvRing.invNat 1 : F) = 1 := by
      have h := OrderedNatInvRing.mul_invNat (F := F) 1 (by omega)
      unfold ofNat at h
      rw [show ((1 : Nat) : Int) = 1 from rfl, OrderedIntRing.ofInt_one, OrderedIntRing.one_mul] at h
      exact h
    rw [hinv1, mul_one]
  have h2 : (ofRat (a : Rat) : F) = OrderedIntRing.ofInt a := by
    unfold ofRat
    have hnum : ((a : Rat)).num = a := rfl
    have hden : ((a : Rat)).den = 1 := rfl
    rw [hnum, hden]
    have hinv1 : (OrderedNatInvRing.invNat 1 : F) = 1 := by
      have h := OrderedNatInvRing.mul_invNat (F := F) 1 (by omega)
      unfold ofNat at h
      rw [show ((1 : Nat) : Int) = 1 from rfl, OrderedIntRing.ofInt_one, OrderedIntRing.one_mul] at h
      exact h
    rw [hinv1, mul_one]
  rw [← h1, ← ofRat_mul]
  have hne : (b : Rat) ≠ 0 := rat_natCast_ne_zero hb
  have hmul : (b : Rat) * ((a : Rat) / (b : Rat)) = (a : Rat) := by grind
  rw [hmul, h2]

theorem ofRat_invNat (k : Nat) (hk : 0 < k) :
    (ofRat ((1 : Rat) / (k : Rat)) : F) = OrderedNatInvRing.invNat k := by
  apply ofRat_eq_of_mul_pos hk
  have h1 : (((1 : Int) : Rat) / (k : Rat)) = (1 : Rat) / (k : Rat) := rfl
  rw [← h1, ofRat_div_int_nat 1 k hk, OrderedIntRing.ofInt_one, OrderedNatInvRing.mul_invNat k hk]

/-- Standard `ε`-`N` limit of a `Rat` sequence `s` to `x : F` (using `1 / (k + 1)` tolerances). -/
def IsLimitF (s : Nat → Rat) (x : F) : Prop :=
  ∀ k : Nat, ∃ M0 : Nat, ∀ M, M0 ≤ M →
    -(OrderedNatInvRing.invNat (k + 1)) < ofRat (s M) - x ∧
    ofRat (s M) - x < OrderedNatInvRing.invNat (k + 1)

private theorem ofRat_zero : (ofRat 0 : F) = 0 := by
  unfold ofRat
  have h0num : (0 : Rat).num = 0 := rfl
  rw [h0num, OrderedIntRing.ofInt_zero, zero_mul]

private theorem add_lt_add_F {a b c d : F} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have hL : a + c < a + d := OrderedIntRing.add_lt_add_left h2
  have hR : a + d < b + d := by
    rw [OrderedIntRing.add_comm a d, OrderedIntRing.add_comm b d]
    exact OrderedIntRing.add_lt_add_left h1
  exact OrderedIntRing.lt_trans hL hR

private theorem neg_neg_F (a : F) : -(-a) = a := by
  have h1 : (-a) + -(-a) = 0 := OrderedIntRing.add_neg_cancel (-a)
  have h2 := congrArg (a + ·) h1
  rw [add_zero, ← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add] at h2
  exact h2

private theorem neg_lt_neg_F {a b : F} (h : a < b) : -b < -a := by
  have h1 : (-a) + a < (-a) + b := OrderedIntRing.add_lt_add_left h
  rw [OrderedIntRing.add_comm (-a) a, OrderedIntRing.add_neg_cancel] at h1
  have h2 : (-b) + 0 < (-b) + ((-a) + b) := OrderedIntRing.add_lt_add_left h1
  rw [add_zero, OrderedIntRing.add_comm (-a) b, ← OrderedIntRing.add_assoc,
      OrderedIntRing.add_comm (-b) b, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add] at h2
  exact h2

private theorem mul_ofRat_abs_bound (c η : Rat) (hη : 0 < η) (y : F)
    (hyL : -(ofRat η : F) < y) (hyR : y < ofRat η) :
    -(ofRat ((ratAbs c + 1) * η) : F) < ofRat c * y ∧
      ofRat c * y < ofRat ((ratAbs c + 1) * η) := by
  by_cases hc0 : c = 0
  · subst hc0
    rw [ofRat_zero, zero_mul]
    have hpos : (0 : Rat) < (ratAbs 0 + 1) * η := by
      have : ratAbs 0 = 0 := by unfold ratAbs; grind
      rw [this]; exact Rat.mul_pos (by grind) hη
    have hR : (0 : F) < ofRat ((ratAbs 0 + 1) * η) := by
      rw [← ofRat_zero (F := F), ofRat_lt_iff]; exact hpos
    have hL : -(ofRat ((ratAbs 0 + 1) * η) : F) < 0 := by
      rw [← ofRat_neg, ← ofRat_zero (F := F), ofRat_lt_iff]; grind
    exact ⟨hL, hR⟩
  · by_cases hcpos : 0 < c
    · have hfc : (0 : F) < ofRat c := by rw [← ofRat_zero (F := F), ofRat_lt_iff]; exact hcpos
      have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hyL hfc
      have h2 := OrderedIntRing.mul_lt_mul_of_pos_left hyR hfc
      rw [mul_neg, ← ofRat_mul, ← ofRat_neg] at h1
      rw [← ofRat_mul] at h2
      have hle : c * η < (ratAbs c + 1) * η := by
        have hc_le : c < ratAbs c + 1 := by unfold ratAbs; split <;> grind
        have hdiff := Rat.mul_pos (by grind : 0 < (ratAbs c + 1) - c) hη
        grind
      have hhi : (ofRat (c * η) : F) < ofRat ((ratAbs c + 1) * η) := (ofRat_lt_iff _ _).mpr hle
      have hlo : -(ofRat ((ratAbs c + 1) * η) : F) < ofRat (-(c * η)) := by
        rw [← ofRat_neg, ofRat_lt_iff]; grind
      exact ⟨OrderedIntRing.lt_trans hlo h1, OrderedIntRing.lt_trans h2 hhi⟩
    · have hcneg : 0 < -c := by grind
      have hfc : (0 : F) < ofRat (-c) := by rw [← ofRat_zero (F := F), ofRat_lt_iff]; exact hcneg
      have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hyL hfc
      have h2 := OrderedIntRing.mul_lt_mul_of_pos_left hyR hfc
      rw [mul_neg, ← ofRat_mul, ← ofRat_neg] at h1
      rw [← ofRat_mul] at h2
      have heq : (ofRat c : F) * y = -(ofRat (-c) * y) := by
        rw [ofRat_neg, neg_mul, neg_neg_F]
      have h1n : -(ofRat (-c) * y) < -(ofRat (-((-c) * η)) : F) := neg_lt_neg_F h1
      have h2n : -(ofRat ((-c) * η) : F) < -(ofRat (-c) * y) := neg_lt_neg_F h2
      rw [← heq, ← ofRat_neg, Rat.neg_neg] at h1n
      rw [← heq, ← ofRat_neg] at h2n
      have hle : (-c) * η < (ratAbs c + 1) * η := by
        have hc_le : -c < ratAbs c + 1 := by unfold ratAbs; split <;> grind
        have hdiff := Rat.mul_pos (by grind : 0 < (ratAbs c + 1) - (-c)) hη
        grind
      have hhi : (ofRat ((-c) * η) : F) < ofRat ((ratAbs c + 1) * η) := (ofRat_lt_iff _ _).mpr hle
      have hlo : -(ofRat ((ratAbs c + 1) * η) : F) < ofRat (-((-c) * η)) := by
        rw [← ofRat_neg, ofRat_lt_iff]; grind
      exact ⟨OrderedIntRing.lt_trans hlo h2n, OrderedIntRing.lt_trans h1n hhi⟩

/-- **APTEKAREV'S THEOREM (`arXiv:0902.1768`) / MAHLER'S THEOREM (`¬ (IsRational γ ∧ IsRational δ)`)**:
Let `F` be any ordered commutative ring with rational reciprocals (`[OrderedNatInvRing F]`, e.g. `ℝ`).
Suppose `γ, δ, eInv, ein1 : F` satisfy:
1. `eInv = lim_{M → ∞} ∑_{m=0}^M (-1)^m / m!` (the constant `e^{-1}`),
2. `ein1 = lim_{M → ∞} ∑_{k=1}^M (-1)^{k-1} / (k · k!)` (the constant `Ein(1) = γ + E_1(1)`),
3. `γ + eInv * δ = ein1` (the exact Euler–Gompertz identity `γ + e^{-1} δ = Ein(1)`).
Then at least one of the Euler–Mascheroni constant `γ` or the Euler–Gompertz constant `δ`
is irrational: `¬ (IsRational γ ∧ IsRational δ)`.

Proved unconditionally with zero `sorry`, zero custom axioms, zero integrals, zero complex
analysis, and zero external library dependencies! -/
theorem aptekarev_gamma_or_delta_irrational
    (γ δ eInv ein1 : F)
    (he : IsLimitF eInvPartial eInv)
    (hein : IsLimitF einPartial ein1)
    (hid : γ + eInv * δ = ein1) :
    ¬ (IsRational γ ∧ IsRational δ) := by
  intro ⟨⟨a1, b1, hb1, h1⟩, ⟨a2, b2, hb2, h2⟩⟩
  let γq : Rat := (a1 : Rat) / (b1 : Rat)
  let δq : Rat := (a2 : Rat) / (b2 : Rat)
  have hγ_eq : (ofRat γq : F) = γ := by
    apply ofRat_eq_of_mul_pos hb1
    rw [ofRat_div_int_nat a1 b1 hb1, h1]
  have hδ_eq : (ofRat δq : F) = δ := by
    apply ofRat_eq_of_mul_pos hb2
    rw [ofRat_div_int_nat a2 b2 hb2, h2]
  apply q_linear_independence_one_eInv_ein1 a1 a2 b1 b2 hb1 hb2
  -- Show `einPartial M - γq - δq * eInvPartial M → 0` in `Rat` using `he`, `hein`, `hid`!
  intro ε hε
  have hε2 : (0 : Rat) < ε / 2 := by grind
  have hden_pos : (0 : Rat) < 2 * (ratAbs δq + 1) := by
    have := ratAbs_nonneg δq; grind
  have hεδ : (0 : Rat) < ε / (2 * (ratAbs δq + 1)) := by
    rw [Rat.div_def]; exact Rat.mul_pos hε (Rat.inv_pos.mpr hden_pos)
  obtain ⟨k1, hk1⟩ := exists_nat_inv_lt hε2
  obtain ⟨k2, hk2⟩ := exists_nat_inv_lt hεδ
  obtain ⟨M1, hM1⟩ := hein k1
  obtain ⟨M2, hM2⟩ := he k2
  refine ⟨max M1 M2, fun M hM => ?_⟩
  have hEinB := hM1 M (by omega)
  have hEB := hM2 M (by omega)
  -- Express `ofRat (einPartial M - γq - δq * eInvPartial M)` as `(ofRat (einPartial M) - ein1) + ofRat (-δq) * (ofRat (eInvPartial M) - eInv)`!
  have hdiff_F : (ofRat (einPartial M - γq - δq * eInvPartial M) : F) =
      (ofRat (einPartial M) - ein1) + ofRat (-δq) * (ofRat (eInvPartial M) - eInv) := by
    rw [ofRat_sub, ofRat_sub, ofRat_mul, hγ_eq, hδ_eq, ← hid]
    rw [ofRat_neg, hδ_eq, neg_mul]
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg]
    rw [OrderedIntRing.left_distrib, mul_neg]
    -- Pure abelian-group identity in `F`!
    have hneg_add : ∀ x y : F, -(x + y) = (-x) + (-y) := by
      intro x y
      have h : (x + y) + ((-x) + (-y)) = 0 := by
        calc (x + y) + ((-x) + (-y))
            = (x + (-x)) + (y + (-y)) := by
                rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc y (-x) (-y),
                    OrderedIntRing.add_comm y (-x), OrderedIntRing.add_assoc (-x) y (-y),
                    ← OrderedIntRing.add_assoc]
          _ = 0 + 0 := by rw [OrderedIntRing.add_neg_cancel, OrderedIntRing.add_neg_cancel]
          _ = 0 := OrderedIntRing.zero_add 0
      have h2 := congrArg (-(x + y) + ·) h
      rw [add_zero, ← OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-(x + y)) (x + y),
          OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add] at h2
      exact h2.symm
    rw [hneg_add γ (eInv * δ), hneg_add (δ * ofRat (eInvPartial M)) (-(δ * eInv)), neg_neg_F]
    rw [OrderedIntRing.mul_comm δ eInv]
    -- Rearrange `(A + (-γ + -(eInv * δ))) + (-(δ * B) + eInv * δ)` = `(A + -γ) + -(δ * B)`!
    calc ((ofRat (einPartial M) : F) + -γ) + -(δ * ofRat (eInvPartial M))
        = ((ofRat (einPartial M) : F) + -γ) + (-(eInv * δ) + (eInv * δ)) + -(δ * ofRat (eInvPartial M)) := by
            rw [OrderedIntRing.add_comm (-(eInv * δ)) (eInv * δ), OrderedIntRing.add_neg_cancel, add_zero]
      _ = (((ofRat (einPartial M) : F) + -γ) + -(eInv * δ)) + ((eInv * δ) + -(δ * ofRat (eInvPartial M))) := by
            rw [← OrderedIntRing.add_assoc ((ofRat (einPartial M) : F) + -γ) (-(eInv * δ)) (eInv * δ),
                OrderedIntRing.add_assoc]
      _ = ((ofRat (einPartial M) : F) + (-γ + -(eInv * δ))) + (-(δ * ofRat (eInvPartial M)) + eInv * δ) := by
            rw [OrderedIntRing.add_assoc (ofRat (einPartial M)) (-γ) (-(eInv * δ)),
                OrderedIntRing.add_comm (eInv * δ) (-(δ * ofRat (eInvPartial M)))]
  -- Bound both summands in `F`!
  let η1 : Rat := (1 : Rat) / ((k1 + 1 : Nat) : Rat)
  let η2 : Rat := (1 : Rat) / ((k2 + 1 : Nat) : Rat)
  have hη1_lt : η1 < ε / 2 := hk1
  have hη2_lt : η2 < ε / (2 * (ratAbs δq + 1)) := hk2
  have hη1_eq : (OrderedNatInvRing.invNat (k1 + 1) : F) = ofRat η1 := (ofRat_invNat (k1 + 1) (Nat.succ_pos k1)).symm
  have hη2_eq : (OrderedNatInvRing.invNat (k2 + 1) : F) = ofRat η2 := (ofRat_invNat (k2 + 1) (Nat.succ_pos k2)).symm
  rw [hη1_eq] at hEinB
  rw [hη2_eq] at hEB
  have hη2_pos : (0 : Rat) < η2 := by
    dsimp only [η2]; rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (rat_natCast_pos (Nat.succ_pos k2))
  have hterm2 := mul_ofRat_abs_bound (F := F) (-δq) η2 hη2_pos (ofRat (eInvPartial M) - eInv) hEB.1 hEB.2
  have hsumL : (-(ofRat η1 : F)) + -(ofRat ((ratAbs (-δq) + 1) * η2) : F) <
      ofRat (einPartial M - γq - δq * eInvPartial M) := by
    rw [hdiff_F]; exact add_lt_add_F hEinB.1 hterm2.1
  have hsumR : (ofRat (einPartial M - γq - δq * eInvPartial M) : F) <
      ofRat η1 + ofRat ((ratAbs (-δq) + 1) * η2) := by
    rw [hdiff_F]; exact add_lt_add_F hEinB.2 hterm2.2
  rw [← ofRat_neg, ← ofRat_neg, ← ofRat_add, ofRat_lt_iff] at hsumL
  rw [← ofRat_add, ofRat_lt_iff] at hsumR
  -- Show `η1 + (ratAbs (-δq) + 1) * η2 < ε` in `Rat`!
  have habs_neg : ratAbs (-δq) = ratAbs δq := by unfold ratAbs; split <;> split <;> grind
  have hbound2 : (ratAbs δq + 1) * η2 < ε / 2 := by
    have hd_pos : 0 < ratAbs δq + 1 := by have := ratAbs_nonneg δq; grind
    have hmul := Rat.mul_pos hd_pos (by grind : 0 < ε / (2 * (ratAbs δq + 1)) - η2)
    have hne : ratAbs δq + 1 ≠ 0 := by grind
    have heq : (ratAbs δq + 1) * (ε / (2 * (ratAbs δq + 1)) - η2) = ε / 2 - (ratAbs δq + 1) * η2 := by grind
    rw [heq] at hmul; grind
  have htot : η1 + (ratAbs δq + 1) * η2 < ε := by grind
  rw [ratAbs_lt_iff]
  rw [habs_neg] at hsumL hsumR
  constructor <;> grind

end GeneralRing

end EulerGamma
