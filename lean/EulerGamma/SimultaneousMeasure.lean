import EulerGamma.AptekarevTheorem

/-!
# EulerGamma.SimultaneousMeasure

**COMPLETE, SELF-CONTAINED, ZERO-`sorry`, ZERO-CUSTOM-AXIOM LEAN 4.36.0 PROOF OF AN EXPLICIT,
UNCONDITIONAL EFFECTIVE QUANTITATIVE LINEAR-INDEPENDENCE MEASURE FOR `{1, e⁻¹, Ein(1)}` AND
SIMULTANEOUS IRRATIONALITY MEASURE FOR `(γ, δ)` OF RIVOAL (2012) TYPE `exp(-O(ln B · ln ln B))`!**

Every threshold (`effN0`, `effN1`) and every lower-bound denominator (`effDenom`, `rivoalDenom`)
is a **100% explicit, computable `Nat` function** with ZERO non-constructive existence constants!

### Main Theorems (Zero `sorry`, Zero `native_decide`, Zero Custom Axioms, Zero Mathlib)
1. `effective_rat_linear_form_lower_bound`:
   Pure-`Rat` quantitative core: for all `a1 a2 : Int`, `b1 b2 : Nat` (`0 < b1`, `0 < b2`),
   there is NO `M_init : Nat` such that for all `M ≥ M_init`,
   `|einPartial M - a1/b1 - (a2/b2) * eInvPartial M| ≤ 1 / effDenom a1 b1 b2`.
2. `effective_linear_independence_measure_one_eInv_ein1`:
   In ANY ordered commutative ring with natural reciprocals `[OrderedNatInvRing F]` (e.g. `ℝ`),
   if `eInv = lim eInvPartial` and `ein1 = lim einPartial`, then for ALL `a1 a2 : Int`,
   `b1 b2 : Nat` (`0 < b1`, `0 < b2`), setting `D := effDenom a1 b1 b2`:
   `¬ (-(invNat (2 * D)) < ein1 - ofRat (a1/b1) - ofRat (a2/b2) * eInv ∧`
   `     ein1 - ofRat (a1/b1) - ofRat (a2/b2) * eInv < invNat (2 * D))`.
3. `effective_simultaneous_irrationality_measure_gamma_delta`:
   Under `γ + eInv * δ = ein1`, for ALL `a1 a2 : Int`, `b1 b2 : Nat` (`0 < b1`, `0 < b2`):
   `¬ (-(invNat (4 * D)) < γ - ofRat (a1/b1) ∧ γ - ofRat (a1/b1) < invNat (4 * D) ∧`
   `    -(invNat (4 * D)) < δ - ofRat (a2/b2) ∧ δ - ofRat (a2/b2) < invNat (4 * D))`.
4. `effective_simultaneous_irrationality_measure_rivoal`:
   **Pure denominator-only Rivoal-type simultaneous irrationality measure**!
   If `-(ofNat K) < γ < ofNat K` (e.g. `K = 1` for Euler's constant `γ ≈ 0.5772`; NO bound
   required on `δ`, `a1`, or `a2`!), then for ALL `a1 a2 : Int` and ALL `b1 b2 : Nat`
   (`0 < b1`, `0 < b2`), setting `R := rivoalDenom K (b1 * b2)`:
   `¬ (-(invNat (4 * R)) < γ - ofRat (a1/b1) ∧ γ - ofRat (a1/b1) < invNat (4 * R) ∧`
   `    -(invNat (4 * R)) < δ - ofRat (a2/b2) ∧ δ - ofRat (a2/b2) < invNat (4 * R))`.
5. `rivoalDenom_asymptotic_upper_bound`:
   Pure-`Nat` Rivoal-exponent certificate:
   `4 * rivoalDenom K B ≤ (2 * N1 + 2) ^ (5 * N1 + 4)`
   where `N1 = 3 * (96 * bitLen (3000 * B * ((9 + K) * 3^13)) + 5088)`, certifying
   `log(4 * rivoalDenom K B) = O(log(b1 * b2) * log log(b1 * b2))`!
-/

namespace EulerGamma

/-! ### Section 1: Computable `bitLen` and Pure-`Nat` Explicit Contraction Lemmas -/

/-- Binary bit-length of a natural number (`bitLen 0 = 0`, `bitLen n = ⌊log₂ n⌋ + 1` for `n > 0`). -/
def bitLen : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + bitLen ((n + 1) / 2)

/-- Strict power-of-two upper bound: `n < 2 ^ bitLen n` for ALL `n : Nat`. -/
theorem lt_pow_two_bitLen (n : Nat) : n < 2 ^ bitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [bitLen]
    | m + 1 =>
      unfold bitLen
      have hhalf_lt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      have hih : (m + 1) / 2 < 2 ^ bitLen ((m + 1) / 2) := ih ((m + 1) / 2) hhalf_lt
      have hpow : 2 ^ (1 + bitLen ((m + 1) / 2)) = 2 * 2 ^ bitLen ((m + 1) / 2) := by
        rw [Nat.pow_add, Nat.pow_one]
      rw [hpow]
      omega

/-- Monotonicity of `bitLen`: `a ≤ b → bitLen a ≤ bitLen b`. -/
theorem bitLen_mono : ∀ {a b : Nat}, a ≤ b → bitLen a ≤ bitLen b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    match a with
    | 0 => simp [bitLen]
    | a' + 1 =>
      match b with
      | 0 => omega
      | b' + 1 =>
        unfold bitLen
        have hlt : (a' + 1) / 2 < a' + 1 := Nat.div_lt_self (Nat.succ_pos a') (by omega)
        have hle : (a' + 1) / 2 ≤ (b' + 1) / 2 := Nat.div_le_div_right hab
        have hsub := ih ((a' + 1) / 2) hlt hle
        omega

/-- Pure-kernel numeric contraction: `18 * 15^48 < 16^48`
(derived from the small 12th-power inequality `13 * 15^12 < 6 * 16^12`). -/
theorem pow_48_contraction : 18 * 15 ^ 48 < 16 ^ 48 := by
  have h12 : 13 * 15 ^ 12 < 6 * 16 ^ 12 := by decide
  have h4 : (13 * 15 ^ 12) ^ 4 < (6 * 16 ^ 12) ^ 4 :=
    Nat.pow_lt_pow_left h12 (by omega)
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h4
  have h18 : 18 * 6 ^ 4 ≤ 13 ^ 4 := by decide
  have hmul : 6 ^ 4 * (18 * 15 ^ 48) < 6 ^ 4 * 16 ^ 48 := by
    calc 6 ^ 4 * (18 * 15 ^ 48)
        = (18 * 6 ^ 4) * 15 ^ 48 := by grind
      _ ≤ 13 ^ 4 * 15 ^ 48 := Nat.mul_le_mul_right _ h18
      _ < 6 ^ 4 * 16 ^ 48 := h4
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Exponential master inequality for ALL `n : Nat`:
`2^(n / 48) * 3^(n / 24) * 15^n ≤ 3 * 16^n`. -/
theorem pow2_mul_pow3_pow15_le_pow16 (n : Nat) :
    2 ^ (n / 48) * 3 ^ (n / 24) * 15 ^ n ≤ 3 * 16 ^ n := by
  let q := n / 48
  let r := n % 48
  have hn : n = 48 * q + r := (Nat.div_add_mod n 48).symm
  have hr : r < 48 := Nat.mod_lt n (by omega)
  have h24 : n / 24 ≤ 2 * q + 1 := by omega
  have h3_le : 3 ^ (n / 24) ≤ 3 * 9 ^ q := by
    calc 3 ^ (n / 24)
        ≤ 3 ^ (2 * q + 1) := Nat.pow_le_pow_right (by omega) h24
      _ = 3 ^ (2 * q) * 3 := Nat.pow_succ 3 (2 * q)
      _ = (3 ^ 2) ^ q * 3 := by rw [Nat.pow_mul]
      _ = 3 * 9 ^ q := by rw [show 3 ^ 2 = 9 from rfl, Nat.mul_comm]
  have h15_split : 15 ^ n = (15 ^ 48) ^ q * 15 ^ r := by
    conv => lhs; rw [hn]
    rw [Nat.pow_add, Nat.pow_mul]
  have h16_split : 16 ^ n = (16 ^ 48) ^ q * 16 ^ r := by
    conv => lhs; rw [hn]
    rw [Nat.pow_add, Nat.pow_mul]
  have h15r_le : 15 ^ r ≤ 16 ^ r := Nat.pow_le_pow_left (by omega) r
  have h18_pow : (18 * 15 ^ 48) ^ q ≤ (16 ^ 48) ^ q :=
    Nat.pow_le_pow_left (Nat.le_of_lt pow_48_contraction) q
  have h2q_9q : 2 ^ q * 9 ^ q = 18 ^ q := (Nat.mul_pow 2 9 q).symm
  have h18q : 18 ^ q * (15 ^ 48) ^ q = (18 * 15 ^ 48) ^ q := (Nat.mul_pow 18 (15 ^ 48) q).symm
  calc 2 ^ q * 3 ^ (n / 24) * 15 ^ n
      ≤ 2 ^ q * (3 * 9 ^ q) * ((15 ^ 48) ^ q * 16 ^ r) := by
          rw [h15_split]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h3_le) (Nat.mul_le_mul_left _ h15r_le)
    _ = 3 * (2 ^ q * 9 ^ q * (15 ^ 48) ^ q) * 16 ^ r := by grind
    _ = 3 * (18 * 15 ^ 48) ^ q * 16 ^ r := by rw [h2q_9q, h18q]
    _ ≤ 3 * (16 ^ 48) ^ q * 16 ^ r :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h18_pow)
    _ = 3 * 16 ^ n := by rw [h16_split]; grind

/-- Pure-`Nat` quartic-vs-exponential bound: `3 * (96 * (k + 1))^4 ≤ 2^k` for ALL `k ≥ 53`. -/
theorem quartic_le_pow2 (k : Nat) (hk : 53 ≤ k) :
    3 * (96 * (k + 1)) ^ 4 ≤ 2 ^ k := by
  have hbase : 3 * (96 * (53 + 1)) ^ 4 ≤ 2 ^ 53 := by
    have h1 : 96 * (53 + 1) ≤ 3 * 2 ^ 11 := by decide
    have h2 : 3 * 3 ^ 4 ≤ 2 ^ 9 := by decide
    calc 3 * (96 * (53 + 1)) ^ 4
        ≤ 3 * (3 * 2 ^ 11) ^ 4 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h1 4)
      _ = (3 * 3 ^ 4) * 2 ^ 44 := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
      _ ≤ 2 ^ 9 * 2 ^ 44 := Nat.mul_le_mul_right _ h2
      _ = 2 ^ 53 := (Nat.pow_add 2 9 44).symm
  have hstep_ratio : ∀ m : Nat, 53 ≤ m → (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 := by
    intro m hm
    have hlin : 6 * (m + 2) ≤ 7 * (m + 1) := by omega
    have hpow4 := Nat.pow_le_pow_left hlin 4
    rw [Nat.mul_pow, Nat.mul_pow] at hpow4
    have h74 : 7 ^ 4 ≤ 2 * 6 ^ 4 := by decide
    have hmul : 6 ^ 4 * (m + 2) ^ 4 ≤ 6 ^ 4 * (2 * (m + 1) ^ 4) := by
      calc 6 ^ 4 * (m + 2) ^ 4
          ≤ 7 ^ 4 * (m + 1) ^ 4 := hpow4
        _ ≤ (2 * 6 ^ 4) * (m + 1) ^ 4 := Nat.mul_le_mul_right _ h74
        _ = 6 ^ 4 * (2 * (m + 1) ^ 4) := by grind
    exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 6 ^ 4)
  suffices ∀ d : Nat, 3 * (96 * (53 + d + 1)) ^ 4 ≤ 2 ^ (53 + d) by
    have hd : 53 + (k - 53) = k := by omega
    have h := this (k - 53)
    rw [hd] at h; exact h
  intro d
  induction d with
  | zero => exact hbase
  | succ d ih =>
    have hidx : 53 + (d + 1) = (53 + d) + 1 := by omega
    rw [hidx]
    have hmul : 96 * (53 + d + 1 + 1) = 96 * ((53 + d) + 2) := by omega
    rw [hmul, Nat.mul_pow]
    have h96 : 3 * (96 ^ 4 * (53 + d + 1) ^ 4) = 3 * (96 * (53 + d + 1)) ^ 4 := by
      rw [Nat.mul_pow]
    have hr := hstep_ratio (53 + d) (by omega)
    calc 3 * (96 ^ 4 * (53 + d + 2) ^ 4)
        ≤ 3 * (96 ^ 4 * (2 * (53 + d + 1) ^ 4)) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (96 ^ 4) hr)
      _ = 2 * (3 * (96 ^ 4 * (53 + d + 1) ^ 4)) := by grind
      _ = 2 * (3 * (96 * (53 + d + 1)) ^ 4) := by rw [h96]
      _ ≤ 2 * 2 ^ (53 + d) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ ((53 + d) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- For ALL `n ≥ 5088`, `3 * (n + 1)^4 ≤ 2^(n / 96)`. -/
theorem poly4_le_pow2_div96 (n : Nat) (hn : 5088 ≤ n) :
    3 * (n + 1) ^ 4 ≤ 2 ^ (n / 96) := by
  have hk : 53 ≤ n / 96 := by omega
  have hle : n + 1 ≤ 96 * (n / 96 + 1) := by omega
  exact Nat.le_trans
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hle 4))
    (quartic_le_pow2 (n / 96) hk)

/-- **Explicit Effective Master Contraction Theorem (Pure `Nat`, Zero Existence Quantifiers!)**:
For EVERY `M : Nat` and EVERY `n ≥ 96 * bitLen M + 5088`:
`M * (n + 1)^4 * 3^(n / 24) * 15^n < 16^n`! -/
theorem explicit_main_contraction_nat (M n : Nat) (hn : 96 * bitLen M + 5088 ≤ n) :
    M * (n + 1) ^ 4 * 3 ^ (n / 24) * 15 ^ n < 16 ^ n := by
  have hM : M < 2 ^ bitLen M := lt_pow_two_bitLen M
  have hpoly : 3 * (n + 1) ^ 4 ≤ 2 ^ (n / 96) := poly4_le_pow2_div96 n (by omega)
  have hexp : bitLen M + n / 96 ≤ n / 48 := by omega
  have hpos_poly : 0 < 3 * (n + 1) ^ 4 :=
    Nat.mul_pos (by omega) (Nat.pow_pos (Nat.succ_pos n))
  have hprod : M * (3 * (n + 1) ^ 4) < 2 ^ (n / 48) := by
    calc M * (3 * (n + 1) ^ 4)
        < 2 ^ bitLen M * (3 * (n + 1) ^ 4) := Nat.mul_lt_mul_of_pos_right hM hpos_poly
      _ ≤ 2 ^ bitLen M * 2 ^ (n / 96) := Nat.mul_le_mul_left _ hpoly
      _ = 2 ^ (bitLen M + n / 96) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (n / 48) := Nat.pow_le_pow_right (by omega) hexp
  have hpos_tail : 0 < 3 ^ (n / 24) * 15 ^ n :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have h3lt : 3 * (M * (n + 1) ^ 4 * 3 ^ (n / 24) * 15 ^ n) < 3 * 16 ^ n := by
    calc 3 * (M * (n + 1) ^ 4 * 3 ^ (n / 24) * 15 ^ n)
        = (M * (3 * (n + 1) ^ 4)) * (3 ^ (n / 24) * 15 ^ n) := by grind
      _ < 2 ^ (n / 48) * (3 ^ (n / 24) * 15 ^ n) := Nat.mul_lt_mul_of_pos_right hprod hpos_tail
      _ = 2 ^ (n / 48) * 3 ^ (n / 24) * 15 ^ n := by grind
      _ ≤ 3 * 16 ^ n := pow2_mul_pow3_pow15_le_pow16 n
  exact Nat.lt_of_mul_lt_mul_left h3lt

/-- Elementary shifted factorial lower bound: `(m + 1)^k * m! ≤ (m + k)!`. -/
theorem pow_mul_fact_le_fact_add (m k : Nat) :
    (m + 1) ^ k * fact m ≤ fact (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hidx : m + (k + 1) = (m + k) + 1 := by omega
    rw [hidx, fact, Nat.pow_succ]
    calc (m + 1) ^ k * (m + 1) * fact m
        = (m + 1) * ((m + 1) ^ k * fact m) := by grind
      _ ≤ (m + k + 1) * fact (m + k) := Nat.mul_le_mul (by omega) ih

/-- Elementary factorial upper bound: `m! ≤ (m + 1)^m` for ALL `m : Nat`. -/
theorem fact_le_succ_pow (m : Nat) : fact m ≤ (m + 1) ^ m := by
  induction m with
  | zero => simp [fact]
  | succ m ih =>
    rw [fact, Nat.pow_succ, Nat.mul_comm ((m + 1 + 1) ^ m) (m + 1 + 1)]
    have hpow : (m + 1) ^ m ≤ (m + 1 + 1) ^ m := Nat.pow_le_pow_left (by omega) m
    exact Nat.mul_le_mul (by omega : m + 1 ≤ m + 1 + 1) (Nat.le_trans ih hpow)

/-- Explicit upper bound on `1 / RTerm k 0` for ALL `k : Nat`:
`1 / RTerm k 0 ≤ 4 * (k + 1)^2 * 16^k`. -/
theorem inv_RTerm_zero_le (k : Nat) :
    (1 : Rat) / RTerm k 0 ≤ (4 * (((k + 1) ^ 2 : Nat) : Rat)) * ((16 ^ k : Nat) : Rat) := by
  have hfac_eq : fact (2 * k + 1) = (2 * k + 1) * choose (2 * k) k * (fact k * fact k) := by
    have hch := choose_mul_fact (n := 2 * k) (k := k) (by omega)
    have hsub : 2 * k - k = k := by omega
    rw [hsub] at hch
    rw [fact, ← hch]; grind
  have hfac_le : fact (2 * k + 1) ≤ (2 * (k + 1) * 4 ^ k) * (fact k * fact k) := by
    rw [hfac_eq]
    have h1 : (2 * k + 1) * choose (2 * k) k ≤ 2 * (k + 1) * 4 ^ k :=
      Nat.mul_le_mul (by omega) (central_choose_le_pow4 k)
    exact Nat.mul_le_mul_right _ h1
  have hfac_rat : (fact (2 * k + 1) : Rat) ≤
      ((2 * (k + 1) * 4 ^ k : Nat) : Rat) * ((fact k : Rat) * (fact k : Rat)) := by
    have h := (rat_natCast_le _ _).mpr hfac_le
    simpa only [Rat.natCast_mul] using h
  have hfk2_pos : (0 : Rat) < (fact k : Rat) * (fact k : Rat) :=
    Rat.mul_pos (rat_natCast_pos (fact_pos k)) (rat_natCast_pos (fact_pos k))
  have hdiv : (fact (2 * k + 1) : Rat) / ((fact k : Rat) * (fact k : Rat)) ≤
      ((2 * (k + 1) * 4 ^ k : Nat) : Rat) := by
    have h1 := rat_div_le_div_of_pos_right hfac_rat hfk2_pos
    have hne : (fact k : Rat) * (fact k : Rat) ≠ 0 := by grind
    have hcancel : ((2 * (k + 1) * 4 ^ k : Nat) : Rat) * ((fact k : Rat) * (fact k : Rat)) /
        ((fact k : Rat) * (fact k : Rat)) = ((2 * (k + 1) * 4 ^ k : Nat) : Rat) := by grind
    rw [hcancel] at h1; exact h1
  have hratio_nn : (0 : Rat) ≤ (fact (2 * k + 1) : Rat) / ((fact k : Rat) * (fact k : Rat)) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (rat_natCast_nonneg _) (by have := Rat.inv_pos.mpr hfk2_pos; grind)
  have hsq : ((fact (2 * k + 1) : Rat) / ((fact k : Rat) * (fact k : Rat))) *
      ((fact (2 * k + 1) : Rat) / ((fact k : Rat) * (fact k : Rat))) ≤
      ((2 * (k + 1) * 4 ^ k : Nat) : Rat) * ((2 * (k + 1) * 4 ^ k : Nat) : Rat) :=
    Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left hdiv hratio_nn)
      (Rat.mul_le_mul_of_nonneg_right hdiv (rat_natCast_nonneg _))
  have hinv_eq : (1 : Rat) / RTerm k 0 =
      ((fact (2 * k + 1) : Rat) / ((fact k : Rat) * (fact k : Rat))) *
      ((fact (2 * k + 1) : Rat) / ((fact k : Rat) * (fact k : Rat))) := by
    unfold RTerm; simp only [Nat.add_zero]
    have hne1 : (fact k : Rat) * (fact k : Rat) ≠ 0 := by grind
    have hne2 : (fact (2 * k + 1) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos _)
    grind
  have hrhs_eq : ((2 * (k + 1) * 4 ^ k : Nat) : Rat) * ((2 * (k + 1) * 4 ^ k : Nat) : Rat) =
      (4 * (((k + 1) ^ 2 : Nat) : Rat)) * ((16 ^ k : Nat) : Rat) := by
    have hnat : (2 * (k + 1) * 4 ^ k) * (2 * (k + 1) * 4 ^ k) = 4 * (k + 1) ^ 2 * 16 ^ k := by
      have h16 : 4 ^ k * 4 ^ k = 16 ^ k := (Nat.mul_pow 4 4 k).symm
      rw [Nat.pow_two]; calc (2 * (k + 1) * 4 ^ k) * (2 * (k + 1) * 4 ^ k)
          = 4 * ((k + 1) * (k + 1)) * (4 ^ k * 4 ^ k) := by grind
        _ = 4 * ((k + 1) * (k + 1)) * 16 ^ k := by rw [h16]
    have hrat := congrArg (fun t : Nat => (t : Rat)) hnat
    rw [Rat.natCast_mul (2 * (k + 1) * 4 ^ k), Rat.natCast_mul (4 * (k + 1) ^ 2), Rat.natCast_mul 4] at hrat
    exact hrat
  rw [hinv_eq, ← hrhs_eq]
  exact hsq

/-! ### Section 2: Explicit Computable Thresholds, `effDenom`, `rivoalDenom` & Rivoal Exponent Bound -/

/-- Explicit computable upper bound for `Cf = (8 + |a1 / b1|) * 3^13`. -/
def effCfNat (a1 : Int) (b1 : Nat) : Nat :=
  (9 + a1.natAbs / b1) * 3 ^ 13

/-- Explicit computable master constant `M = 3000 * b1 * b2 * effCfNat a1 b1`. -/
def effMnat (a1 : Int) (b1 b2 : Nat) : Nat :=
  3000 * b1 * b2 * effCfNat a1 b1

/-- Explicit computable Casoratian vanishing threshold `N0 = 96 * bitLen M + 5088`. -/
def effN0 (a1 : Int) (b1 b2 : Nat) : Nat :=
  96 * bitLen (effMnat a1 b1 b2) + 5088

/-- Explicit computable kill-shot index `N1 = 3 * N0`. -/
def effN1 (a1 : Int) (b1 b2 : Nat) : Nat :=
  3 * effN0 a1 b1 b2

/-- **Explicit Computable Lower-Bound Denominator** for `|Ein(1) - a1/b1 - (a2/b2) e⁻¹|`
and `max(|γ - a1/b1|, |δ - a2/b2|)`. -/
def effDenom (a1 : Int) (b1 b2 : Nat) : Nat :=
  effMnat a1 b1 b2 * 3 ^ 13 * (effN1 a1 b1 b2 + 1) * 144 ^ (effN1 a1 b1 b2) *
    (fact (2 * effN1 a1 b1 b2)) ^ 2 + 1

/-- **Pure Denominator-Only Rivoal Function**: depends ONLY on a height bound `K` on `|γ|`
(e.g. `K = 1` for Euler's constant `γ ≈ 0.5772`) and the denominator product `B = b1 * b2`! -/
def rivoalMnat (K B : Nat) : Nat :=
  3000 * B * ((9 + K) * 3 ^ 13)

def rivoalN1 (K B : Nat) : Nat :=
  3 * (96 * bitLen (rivoalMnat K B) + 5088)

def rivoalDenom (K B : Nat) : Nat :=
  let M := rivoalMnat K B
  let N1 := rivoalN1 K B
  M * 3 ^ 13 * (N1 + 1) * 144 ^ N1 * (fact (2 * N1)) ^ 2 + 1

theorem effCfNat_pos (a1 : Int) (b1 : Nat) : 0 < effCfNat a1 b1 := by
  unfold effCfNat
  exact Nat.mul_pos (Nat.add_pos_left (by omega : 0 < 9) _) (Nat.pow_pos (by omega))

theorem effMnat_pos (a1 : Int) (b1 b2 : Nat) (hb1 : 0 < b1) (hb2 : 0 < b2) :
    0 < effMnat a1 b1 b2 := by
  unfold effMnat
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hb1) hb2) (effCfNat_pos a1 b1)

theorem effDenom_pos (a1 : Int) (b1 b2 : Nat) : 0 < effDenom a1 b1 b2 := by
  unfold effDenom; exact Nat.succ_pos _

theorem rivoalDenom_pos (K B : Nat) : 0 < rivoalDenom K B := by
  unfold rivoalDenom; dsimp only; exact Nat.succ_pos _

/-- Monotonicity connecting `effDenom a1 b1 b2` to the pure denominator-only `rivoalDenom K B`:
whenever `a1.natAbs / b1 ≤ K` and `b1 * b2 ≤ B`, `effDenom a1 b1 b2 ≤ rivoalDenom K B`! -/
theorem effDenom_le_rivoalDenom (a1 : Int) (b1 b2 K B : Nat)
    (hK : a1.natAbs / b1 ≤ K) (hB : b1 * b2 ≤ B) :
    effDenom a1 b1 b2 ≤ rivoalDenom K B := by
  have hCf : effCfNat a1 b1 ≤ (9 + K) * 3 ^ 13 :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_left hK 9)
  have hM : effMnat a1 b1 b2 ≤ rivoalMnat K B := by
    unfold effMnat rivoalMnat
    have h1 : 3000 * b1 * b2 = 3000 * (b1 * b2) := by grind
    rw [h1]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 3000 hB) hCf
  have hL : bitLen (effMnat a1 b1 b2) ≤ bitLen (rivoalMnat K B) := bitLen_mono hM
  have hN1 : effN1 a1 b1 b2 ≤ rivoalN1 K B := by
    unfold effN1 effN0 rivoalN1; omega
  have hpow144 : 144 ^ effN1 a1 b1 b2 ≤ 144 ^ rivoalN1 K B :=
    Nat.pow_le_pow_right (by omega) hN1
  have hfac : fact (2 * effN1 a1 b1 b2) ≤ fact (2 * rivoalN1 K B) :=
    Nat.le_of_dvd (fact_pos _) (fact_dvd_fact (by omega))
  have hfac2 : (fact (2 * effN1 a1 b1 b2)) ^ 2 ≤ (fact (2 * rivoalN1 K B)) ^ 2 :=
    Nat.pow_le_pow_left hfac 2
  unfold effDenom rivoalDenom
  dsimp only
  have hprod : effMnat a1 b1 b2 * 3 ^ 13 * (effN1 a1 b1 b2 + 1) * 144 ^ effN1 a1 b1 b2 *
      (fact (2 * effN1 a1 b1 b2)) ^ 2 ≤
      rivoalMnat K B * 3 ^ 13 * (rivoalN1 K B + 1) * 144 ^ rivoalN1 K B *
      (fact (2 * rivoalN1 K B)) ^ 2 :=
    Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hM) (by omega))
        hpow144)
      hfac2
  omega

/-- **Explicit Pure-`Nat` Rivoal Asymptotic Upper Bound Certificate**:
For ALL `K, B : Nat`, setting `N1 := rivoalN1 K B = 3 * (96 * bitLen (3000 * B * ((9 + K) * 3^13)) + 5088)`:
`4 * rivoalDenom K B ≤ (2 * N1 + 2) ^ (5 * N1 + 4)`!
Since `N1 = O(log B)`, this certifies `log(4 * rivoalDenom K B) = O(log B · log log B)`,
matching Rivoal (2012, *Michigan Math. J.* 61, Theorem 1) with 100% explicit constants! -/
theorem rivoalDenom_asymptotic_upper_bound (K B : Nat) :
    4 * rivoalDenom K B ≤ (2 * rivoalN1 K B + 2) ^ (5 * rivoalN1 K B + 4) := by
  let M := rivoalMnat K B
  let N1 := rivoalN1 K B
  have hN1_ge : 15264 ≤ N1 := by dsimp only [N1]; unfold rivoalN1; omega
  have hL_le_N1 : bitLen M ≤ N1 := by dsimp only [M, N1]; unfold rivoalN1; omega
  have hM_lt : M < 2 ^ N1 :=
    Nat.lt_of_lt_of_le (lt_pow_two_bitLen M) (Nat.pow_le_pow_right (by omega) hL_le_N1)
  have h3_13 : 3 ^ 13 ≤ (2 * N1 + 2) ^ 2 := by
    have hnum : 3 ^ 13 ≤ 30530 ^ 2 := by decide
    exact Nat.le_trans hnum (Nat.pow_le_pow_left (by omega : 30530 ≤ 2 * N1 + 2) 2)
  have hN1_1 : N1 + 1 ≤ 2 * N1 + 2 := by omega
  have h288 : 2 ^ N1 * 144 ^ N1 ≤ (2 * N1 + 2) ^ N1 := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega : 2 * 144 ≤ 2 * N1 + 2) N1
  have hfac2 : (fact (2 * N1)) ^ 2 ≤ (2 * N1 + 2) ^ (4 * N1) := by
    have hf1 : fact (2 * N1) ≤ (2 * N1 + 2) ^ (2 * N1) :=
      Nat.le_trans (fact_le_succ_pow (2 * N1)) (Nat.pow_le_pow_left (by omega) (2 * N1))
    calc (fact (2 * N1)) ^ 2
        ≤ ((2 * N1 + 2) ^ (2 * N1)) ^ 2 := Nat.pow_le_pow_left hf1 2
      _ = (2 * N1 + 2) ^ (2 * N1 * 2) := (Nat.pow_mul _ _ _).symm
      _ = (2 * N1 + 2) ^ (4 * N1) := by rw [show 2 * N1 * 2 = 4 * N1 by omega]
  have hpos_rest : 0 < 3 ^ 13 * (N1 + 1) * 144 ^ N1 * (fact (2 * N1)) ^ 2 :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos N1)) (Nat.pow_pos (by omega)))
      (Nat.pow_pos (fact_pos _))
  have hre1 : ∀ a b c d e : Nat, a * b * c * d * e = a * (b * c * d * e) := fun a b c d e => by grind
  have hre2 : ∀ a b c d e : Nat, a * (b * c * d * e) = (a * d) * b * c * e := fun a b c d e => by grind
  have hstrict : M * 3 ^ 13 * (N1 + 1) * 144 ^ N1 * (fact (2 * N1)) ^ 2 <
      (2 * N1 + 2) ^ (5 * N1 + 3) := by
    calc M * 3 ^ 13 * (N1 + 1) * 144 ^ N1 * (fact (2 * N1)) ^ 2
        = M * (3 ^ 13 * (N1 + 1) * 144 ^ N1 * (fact (2 * N1)) ^ 2) := hre1 _ _ _ _ _
      _ < 2 ^ N1 * (3 ^ 13 * (N1 + 1) * 144 ^ N1 * (fact (2 * N1)) ^ 2) :=
            Nat.mul_lt_mul_of_pos_right hM_lt hpos_rest
      _ = (2 ^ N1 * 144 ^ N1) * 3 ^ 13 * (N1 + 1) * (fact (2 * N1)) ^ 2 := hre2 _ _ _ _ _
      _ ≤ (2 * N1 + 2) ^ N1 * (2 * N1 + 2) ^ 2 * (2 * N1 + 2) * (2 * N1 + 2) ^ (4 * N1) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h288 h3_13) hN1_1) hfac2
      _ = (2 * N1 + 2) ^ (5 * N1 + 3) := by
            have h1 : (2 * N1 + 2) ^ N1 * (2 * N1 + 2) ^ 2 = (2 * N1 + 2) ^ (N1 + 2) :=
              (Nat.pow_add _ _ _).symm
            have h2 : (2 * N1 + 2) ^ (N1 + 2) * (2 * N1 + 2) = (2 * N1 + 2) ^ (N1 + 3) :=
              (Nat.pow_succ _ _).symm
            have h3 : (2 * N1 + 2) ^ (N1 + 3) * (2 * N1 + 2) ^ (4 * N1) =
                (2 * N1 + 2) ^ (N1 + 3 + 4 * N1) := (Nat.pow_add _ _ _).symm
            rw [h1, h2, h3, show N1 + 3 + 4 * N1 = 5 * N1 + 3 by omega]
  have hden_le : rivoalDenom K B ≤ (2 * N1 + 2) ^ (5 * N1 + 3) := by
    change M * 3 ^ 13 * (N1 + 1) * 144 ^ N1 * (fact (2 * N1)) ^ 2 + 1 ≤ (2 * N1 + 2) ^ (5 * N1 + 3)
    exact Nat.succ_le_of_lt hstrict
  calc 4 * rivoalDenom K B
      ≤ (2 * N1 + 2) * (2 * N1 + 2) ^ (5 * N1 + 3) :=
          Nat.mul_le_mul (by omega : 4 ≤ 2 * N1 + 2) hden_le
    _ = (2 * N1 + 2) ^ (5 * N1 + 4) := by
          rw [Nat.pow_succ (2 * N1 + 2) (5 * N1 + 3), Nat.mul_comm]

/-! ### Section 3: Modular Pure-`Rat` Quantitative Core (Abstract Parameters — Zero Unfolding!) -/

/-- Modular helper: exact integrality of `b1 * b2 * lcmUpTo (n + 1) / (n!)^2 * Δ n`. -/
private theorem eff_casoratian_int
    (a1 a2 : Int) (b1 b2 : Nat) (hb1 : 0 < b1) (hb2 : 0 < b2) (n : Nat) :
    ∃ Z : Int,
      (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
        ((pApt (n + 1) - ((a1 : Rat) / (b1 : Rat)) * qApt (n + 1)) *
          (((a2 : Rat) / (b2 : Rat)) * qApt n - rApt n) -
         (pApt n - ((a1 : Rat) / (b1 : Rat)) * qApt n) *
          (((a2 : Rat) / (b2 : Rat)) * qApt (n + 1) - rApt (n + 1))) =
        (fact n : Rat) * (fact n : Rat) * (Z : Rat) := by
  let γq : Rat := (a1 : Rat) / (b1 : Rat)
  let δq : Rat := (a2 : Rat) / (b2 : Rat)
  have hb1_ne : (b1 : Rat) ≠ 0 := rat_natCast_ne_zero hb1
  have hb2_ne : (b2 : Rat) ≠ 0 := rat_natCast_ne_zero hb2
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
  have hΔ_exp : (pApt (n + 1) - γq * qApt (n + 1)) * (δq * qApt n - rApt n) -
      (pApt n - γq * qApt n) * (δq * qApt (n + 1) - rApt (n + 1)) =
      (pApt (n + 1) * qApt n - pApt n * qApt (n + 1)) * δq +
      (qApt (n + 1) * rApt n - qApt n * rApt (n + 1)) * γq +
      (pApt n * rApt (n + 1) - pApt (n + 1) * rApt n) := by grind
  change (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
      ((pApt (n + 1) - γq * qApt (n + 1)) * (δq * qApt n - rApt n) -
       (pApt n - γq * qApt n) * (δq * qApt (n + 1) - rApt (n + 1))) = _
  rw [hΔ_exp]
  have hb1γ : (b1 : Rat) * γq = (a1 : Rat) := by dsimp only [γq]; grind
  have hb2δ : (b2 : Rat) * δq = (a2 : Rat) := by dsimp only [δq]; grind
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

/-- Modular helper: explicit growth bound on `|pApt m - (a1/b1) * qApt m|` using `CfN = effCfNat a1 b1`. -/
private theorem eff_f_bound (a1 : Int) (b1 CfN : Nat) (hb1 : 0 < b1)
    (hCf : CfN = (9 + a1.natAbs / b1) * 3 ^ 13) (m : Nat) :
    ratAbs (pApt m - ((a1 : Rat) / (b1 : Rat)) * qApt m) ≤
      (CfN : Rat) * ((m + 1 : Nat) : Rat) * (fact (2 * m) : Rat) * ((3 ^ (m / 24) : Nat) : Rat) := by
  let γq : Rat := (a1 : Rat) / (b1 : Rat)
  have hb1_pos : (0 : Rat) < (b1 : Rat) := rat_natCast_pos hb1
  have hb1_ne : (b1 : Rat) ≠ 0 := rat_natCast_ne_zero hb1
  have hγq_le : ratAbs γq ≤ ((a1.natAbs / b1 + 1 : Nat) : Rat) := by
    have hnat : a1.natAbs ≤ b1 * (a1.natAbs / b1 + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have hdm := Nat.div_add_mod a1.natAbs b1
      have hmod := Nat.mod_lt a1.natAbs hb1
      omega
    have hrat_a1 : ratAbs (a1 : Rat) = (a1.natAbs : Rat) := by
      unfold ratAbs
      split
      · rename_i hge
        have hi : 0 ≤ a1 := by
          by_cases hlt : a1 < 0
          · exfalso
            have hlt_r : (a1 : Rat) < 0 := (rat_intCast_lt a1 0).mpr hlt
            grind
          · omega
        have hna : ((a1.natAbs : Nat) : Int) = a1 := by omega
        have := congrArg (fun z : Int => (z : Rat)) hna
        exact this.symm
      · rename_i hneg
        have hi : a1 < 0 := by
          have hlt_r : (a1 : Rat) < 0 := by grind
          exact (rat_intCast_lt a1 0).mp hlt_r
        have hna : ((a1.natAbs : Nat) : Int) = -a1 := by omega
        have h := congrArg (fun z : Int => (z : Rat)) hna
        rw [Rat.intCast_neg] at h
        exact h.symm
    have habs_γq : ratAbs γq = (a1.natAbs : Rat) / (b1 : Rat) := by
      dsimp only [γq]
      rw [Rat.div_def, ratAbs_mul, hrat_a1,
          ratAbs_of_nonneg (by have := Rat.inv_pos.mpr hb1_pos; grind), ← Rat.div_def]
    rw [habs_γq]
    have hrat : (a1.natAbs : Rat) ≤ (b1 : Rat) * ((a1.natAbs / b1 + 1 : Nat) : Rat) := by
      have h := (rat_natCast_le _ _).mpr hnat
      simpa only [Rat.natCast_mul] using h
    have hdiv := rat_div_le_div_of_pos_right hrat hb1_pos
    have hcancel : (b1 : Rat) * ((a1.natAbs / b1 + 1 : Nat) : Rat) / (b1 : Rat) =
        ((a1.natAbs / b1 + 1 : Nat) : Rat) := by grind
    rw [hcancel] at hdiv; exact hdiv
  have htri := ratAbs_sub_le (pApt m) (γq * qApt m)
  rw [ratAbs_mul, ratAbs_of_nonneg (qApt_nonneg m)] at htri
  have hp := ratAbs_pApt_le m
  have hq := qApt_le m
  have h8_le : 8 + ratAbs γq ≤ ((9 + a1.natAbs / b1 : Nat) : Rat) := by
    have hnat_eq : ((9 + a1.natAbs / b1 : Nat) : Rat) = 8 + ((a1.natAbs / b1 + 1 : Nat) : Rat) := by
      have h1 : 9 + a1.natAbs / b1 = 8 + (a1.natAbs / b1 + 1) := by omega
      rw [h1, Rat.natCast_add]; rfl
    rw [hnat_eq]; grind
  have hlin : 4 * ((2 * m + 1 : Nat) : Rat) + ratAbs γq ≤
      ((9 + a1.natAbs / b1 : Nat) : Rat) * ((m + 1 : Nat) : Rat) := by
    have h2m : ((2 * m + 1 : Nat) : Rat) ≤ 2 * ((m + 1 : Nat) : Rat) := by
      have hrat := (rat_natCast_le _ _).mpr (by omega : 2 * m + 1 ≤ 2 * (m + 1))
      simp only [Rat.natCast_mul] at hrat; grind
    have hm1 : (1 : Rat) ≤ ((m + 1 : Nat) : Rat) := (rat_natCast_le 1 _).mpr (by omega)
    have hγ_le : ratAbs γq ≤ ratAbs γq * ((m + 1 : Nat) : Rat) := by
      have := Rat.mul_le_mul_of_nonneg_left hm1 (ratAbs_nonneg γq); grind
    have hmul8 := Rat.mul_le_mul_of_nonneg_right h8_le (rat_natCast_nonneg (m + 1))
    grind
  have hstep1 : ratAbs (pApt m - γq * qApt m) ≤ (((9 + a1.natAbs / b1 : Nat) : Rat) * ((m + 1 : Nat) : Rat)) * qApt m := by
    have hsum : ratAbs (pApt m) + ratAbs γq * qApt m ≤
        (4 * ((2 * m + 1 : Nat) : Rat) + ratAbs γq) * qApt m := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_right hlin (qApt_nonneg m)
    exact Rat.le_trans htri (Rat.le_trans hsum hmul)
  have hnn_c : (0 : Rat) ≤ ((9 + a1.natAbs / b1 : Nat) : Rat) * ((m + 1 : Nat) : Rat) :=
    Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)
  have hstep2 := Rat.le_trans hstep1 (Rat.mul_le_mul_of_nonneg_left hq hnn_c)
  have hCfN_eq : (CfN : Rat) = ((9 + a1.natAbs / b1 : Nat) : Rat) * ((3 ^ 13 : Nat) : Rat) := by
    rw [hCf, Rat.natCast_mul]
  rw [hCfN_eq]; grind

/-- Modular helper: `(2n + 2)! ≤ 4 * (n + 1)^2 * 4^n * (n!)^2`. -/
private theorem eff_fact_ratio (n : Nat) :
    (fact (2 * n + 2) : Rat) ≤ 4 * (((n + 1) ^ 2 : Nat) : Rat) * ((4 ^ n : Nat) : Rat) *
      ((fact n : Rat) * (fact n : Rat)) := by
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

/-- Modular helper: Step 5 main-term bound (`2 * Tmain < (fact n)^2`), completely abstract in `CfN, MN`! -/
private theorem eff_Tmain_lt (a1 : Int) (b1 b2 CfN MN n : Nat) (hb1 : 0 < b1)
    (hCf : CfN = (9 + a1.natAbs / b1) * 3 ^ 13)
    (hMN : MN = 3000 * b1 * b2 * CfN)
    (hcontr : MN * (n + 1) ^ 4 * 3 ^ (n / 24) * 15 ^ n < 16 ^ n) :
    2 * ((b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
      (3 * (ratAbs (pApt (n + 1) - ((a1 : Rat) / (b1 : Rat)) * qApt (n + 1)) / ((16 ^ n : Nat) : Rat) +
            ratAbs (pApt n - ((a1 : Rat) / (b1 : Rat)) * qApt n) / ((16 ^ (n + 1) : Nat) : Rat)))) <
      (fact n : Rat) * (fact n : Rat) := by
  let f : Nat → Rat := fun m => pApt m - ((a1 : Rat) / (b1 : Rat)) * qApt m
  have hfn2_pos : (0 : Rat) < (fact n : Rat) * (fact n : Rat) :=
    Rat.mul_pos (rat_natCast_pos (fact_pos n)) (rat_natCast_pos (fact_pos n))
  have h3step : ((3 ^ ((n + 1) / 24) : Nat) : Rat) ≤ 3 * ((3 ^ (n / 24) : Nat) : Rat) := by
    have hnat : 3 ^ ((n + 1) / 24) ≤ 3 * 3 ^ (n / 24) := by
      rw [Nat.mul_comm 3, ← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by omega : (n + 1) / 24 ≤ n / 24 + 1)
    have hrat := (rat_natCast_le _ _).mpr hnat
    simp only [Rat.natCast_mul] at hrat; grind
  have hfn1_le : ratAbs (f (n + 1)) ≤
      6 * (CfN : Rat) * ((n + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) := by
    have hb := eff_f_bound a1 b1 CfN hb1 hCf (n + 1)
    rw [show 2 * (n + 1) = 2 * n + 2 by omega] at hb
    have hn2 : ((n + 1 + 1 : Nat) : Rat) ≤ 2 * ((n + 1 : Nat) : Rat) := by
      have hrat := (rat_natCast_le _ _).mpr (by omega : n + 1 + 1 ≤ 2 * (n + 1))
      simp only [Rat.natCast_mul] at hrat; grind
    have hnn1 : 0 ≤ (CfN : Rat) * ((n + 1 + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) :=
      Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)) (rat_natCast_nonneg _)
    have hs1 := Rat.le_trans hb (Rat.mul_le_mul_of_nonneg_left h3step hnn1)
    have hnn2 : 0 ≤ (CfN : Rat) * (fact (2 * n + 2) : Rat) * (3 * ((3 ^ (n / 24) : Nat) : Rat)) :=
      Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _))
        (Rat.mul_nonneg (by grind) (rat_natCast_nonneg _))
    have hs2 := Rat.mul_le_mul_of_nonneg_right hn2 hnn2
    dsimp only [f]; grind
  have hfn0_le : ratAbs (f n) ≤
      (CfN : Rat) * ((n + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) := by
    have hb := eff_f_bound a1 b1 CfN hb1 hCf n
    have hfac_le : (fact (2 * n) : Rat) ≤ (fact (2 * n + 2) : Rat) :=
      (rat_natCast_le _ _).mpr (Nat.le_of_dvd (fact_pos _) (fact_dvd_fact (by omega)))
    have h1 := Rat.mul_le_mul_of_nonneg_left hfac_le
      (Rat.mul_nonneg (rat_natCast_nonneg CfN) (rat_natCast_nonneg (n + 1)))
    exact Rat.le_trans hb (Rat.mul_le_mul_of_nonneg_right h1 (rat_natCast_nonneg _))
  have h16_pos : (0 : Rat) < ((16 ^ n : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by omega))
  have h16_ne : ((16 ^ n : Nat) : Rat) ≠ 0 := by grind
  have h16_le : ((16 ^ n : Nat) : Rat) ≤ ((16 ^ (n + 1) : Nat) : Rat) :=
    (rat_natCast_le _ _).mpr (Nat.pow_le_pow_right (by omega) (by omega))
  have hsum3 : 3 * (ratAbs (f (n + 1)) / ((16 ^ n : Nat) : Rat) +
      ratAbs (f n) / ((16 ^ (n + 1) : Nat) : Rat)) ≤
      21 * (CfN : Rat) * ((n + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) /
        ((16 ^ n : Nat) : Rat) := by
    have hA := rat_div_le_div_of_pos_right hfn1_le h16_pos
    have hB := Rat.le_trans
      (rat_div_le_div_of_nonneg_left (ratAbs_nonneg (f n)) h16_pos h16_le)
      (rat_div_le_div_of_pos_right hfn0_le h16_pos)
    grind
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
  have hpow_n4 : ((n + 1 : Nat) : Rat) * (((n + 1) ^ 2 : Nat) : Rat) ≤ (((n + 1) ^ 4 : Nat) : Rat) := by
    have hnat : (n + 1) * (n + 1) ^ 2 ≤ (n + 1) ^ 4 := by
      calc (n + 1) * (n + 1) ^ 2 = (n + 1) ^ 2 * (n + 1) := Nat.mul_comm _ _
        _ = (n + 1) ^ 3 := (Nat.pow_succ (n + 1) 2).symm
        _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    have := (rat_natCast_le _ _).mpr hnat
    simpa only [Rat.natCast_mul] using this
  let Tmain : Rat := (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
      (3 * (ratAbs (f (n + 1)) / ((16 ^ n : Nat) : Rat) + ratAbs (f n) / ((16 ^ (n + 1) : Nat) : Rat)))
  have hnnB := Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg b1) (rat_natCast_nonneg b2))
    (rat_natCast_nonneg (lcmUpTo (n + 1)))
  have h1 : Tmain * ((16 ^ n : Nat) : Rat) ≤
      (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
        (21 * (CfN : Rat) * ((n + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) * ((3 ^ (n / 24) : Nat) : Rat)) := by
    dsimp only [Tmain]
    have hm1 := Rat.mul_le_mul_of_nonneg_left hsum3 hnnB
    have hm2 := Rat.mul_le_mul_of_nonneg_right hm1 (by grind : (0 : Rat) ≤ ((16 ^ n : Nat) : Rat))
    have hcancel : (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
        (21 * (CfN : Rat) * ((n + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) /
          ((16 ^ n : Nat) : Rat)) * ((16 ^ n : Nat) : Rat) =
        (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
        (21 * (CfN : Rat) * ((n + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) * ((3 ^ (n / 24) : Nat) : Rat)) := by grind
    rw [hcancel] at hm2; exact hm2
  have h2 : (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
      (21 * (CfN : Rat) * ((n + 1 : Nat) : Rat) * (fact (2 * n + 2) : Rat) * ((3 ^ (n / 24) : Nat) : Rat)) ≤
      (fact n : Rat) * (fact n : Rat) *
        (1260 * (b1 : Rat) * (b2 : Rat) * (CfN : Rat) * (((n + 1) ^ 4 : Nat) : Rat) *
          ((3 ^ (n / 24) : Nat) : Rat) * ((15 ^ n : Nat) : Rat)) := by
    have hnnA : 0 ≤ (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) * (21 * (CfN : Rat) * ((n + 1 : Nat) : Rat)) :=
      Rat.mul_nonneg hnnB (Rat.mul_nonneg (Rat.mul_nonneg (by grind) (rat_natCast_nonneg _)) (rat_natCast_nonneg _))
    have ha := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left (eff_fact_ratio n) hnnA) (rat_natCast_nonneg (3 ^ (n / 24)))
    have hnn1 : 0 ≤ 84 * (b1 : Rat) * (b2 : Rat) * (CfN : Rat) * ((fact n : Rat) * (fact n : Rat)) *
        ((3 ^ (n / 24) : Nat) : Rat) :=
      Rat.mul_nonneg
        (Rat.mul_nonneg
          (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind) (rat_natCast_nonneg _)) (rat_natCast_nonneg _))
            (rat_natCast_nonneg _)) (by grind))
        (rat_natCast_nonneg _)
    have hprod_le : (((n + 1 : Nat) : Rat) * (((n + 1) ^ 2 : Nat) : Rat)) * ((lcmUpTo (n + 1) : Rat) * ((4 ^ n : Nat) : Rat)) ≤
        (((n + 1) ^ 4 : Nat) : Rat) * (15 * ((15 ^ n : Nat) : Rat)) :=
      Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_left hD4 (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)))
        (Rat.mul_le_mul_of_nonneg_right hpow_n4 (Rat.mul_nonneg (by grind) (rat_natCast_nonneg _)))
    have hb := Rat.mul_le_mul_of_nonneg_left hprod_le hnn1
    grind
  have hMN_eq : (MN : Rat) = 3000 * (b1 : Rat) * (b2 : Rat) * (CfN : Rat) := by
    rw [hMN]; simp only [Rat.natCast_mul]; rfl
  have hnnC : 0 ≤ (fact n : Rat) * (fact n : Rat) * ((b1 : Rat) * (b2 : Rat) * (CfN : Rat) *
      (((n + 1) ^ 4 : Nat) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) * ((15 ^ n : Nat) : Rat)) :=
    Rat.mul_nonneg (by grind)
      (Rat.mul_nonneg
        (Rat.mul_nonneg
          (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _))
            (rat_natCast_nonneg _)) (rat_natCast_nonneg _)) (rat_natCast_nonneg _))
        (rat_natCast_nonneg _))
  have h2520 := Rat.mul_le_mul_of_nonneg_right (by grind : (2520 : Rat) ≤ 3000) hnnC
  have hcontr_r : (MN : Rat) * (((n + 1) ^ 4 : Nat) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) * ((15 ^ n : Nat) : Rat) <
      ((16 ^ n : Nat) : Rat) := by
    have h := (rat_natCast_lt _ _).mpr hcontr
    simpa only [Rat.natCast_mul] using h
  have hstrict : 2 * Tmain * ((16 ^ n : Nat) : Rat) < (fact n : Rat) * (fact n : Rat) * ((16 ^ n : Nat) : Rat) := by
    have hdiff := Rat.mul_pos hfn2_pos
      (by grind : 0 < ((16 ^ n : Nat) : Rat) -
        (MN : Rat) * (((n + 1) ^ 4 : Nat) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) * ((15 ^ n : Nat) : Rat))
    rw [hMN_eq] at hcontr_r hdiff; grind
  have hdiv := rat_div_lt_div_of_pos_right hstrict h16_pos
  have hL : 2 * Tmain * ((16 ^ n : Nat) : Rat) / ((16 ^ n : Nat) : Rat) = 2 * Tmain := by grind
  have hR : (fact n : Rat) * (fact n : Rat) * ((16 ^ n : Nat) : Rat) / ((16 ^ n : Nat) : Rat) =
      (fact n : Rat) * (fact n : Rat) := by grind
  rw [hL, hR] at hdiv
  exact hdiv

/-- Modular helper: Step 5 `ε`-term bound (`2 * Teps < (fact n)^2`), completely abstract in `CfN, MN, N1, D`! -/
private theorem eff_Teps_lt (a1 : Int) (b1 b2 CfN MN N1 D n : Nat) (hb1 : 0 < b1) (hD_pos_nat : 0 < D)
    (hCf : CfN = (9 + a1.natAbs / b1) * 3 ^ 13)
    (hMN : MN = 3000 * b1 * b2 * CfN)
    (hD_eq : D = MN * 3 ^ 13 * (N1 + 1) * 144 ^ N1 * (fact (2 * N1)) ^ 2 + 1)
    (hn_hi : n < N1) :
    2 * ((b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
      (3 * (ratAbs (pApt (n + 1) - ((a1 : Rat) / (b1 : Rat)) * qApt (n + 1)) * qApt n +
            ratAbs (pApt n - ((a1 : Rat) / (b1 : Rat)) * qApt n) * qApt (n + 1)) * ((1 : Rat) / (D : Rat)))) <
      (fact n : Rat) * (fact n : Rat) := by
  let f : Nat → Rat := fun m => pApt m - ((a1 : Rat) / (b1 : Rat)) * qApt m
  have hD_pos : (0 : Rat) < (D : Rat) := rat_natCast_pos hD_pos_nat
  have hD_ne : (D : Rat) ≠ 0 := rat_natCast_ne_zero hD_pos_nat
  have hf_unif : ∀ m, m ≤ N1 →
      ratAbs (f m) ≤ (CfN : Rat) * ((N1 + 1 : Nat) : Rat) * (fact (2 * N1) : Rat) * ((3 ^ N1 : Nat) : Rat) := by
    intro m hm
    have hb := eff_f_bound a1 b1 CfN hb1 hCf m
    have hm1 : ((m + 1 : Nat) : Rat) ≤ ((N1 + 1 : Nat) : Rat) := (rat_natCast_le _ _).mpr (by omega)
    have hfm : (fact (2 * m) : Rat) ≤ (fact (2 * N1) : Rat) :=
      (rat_natCast_le _ _).mpr (Nat.le_of_dvd (fact_pos _) (fact_dvd_fact (by omega)))
    have h3m : ((3 ^ (m / 24) : Nat) : Rat) ≤ ((3 ^ N1 : Nat) : Rat) :=
      (rat_natCast_le _ _).mpr (Nat.pow_le_pow_right (by omega) (by omega))
    have h1 : ((m + 1 : Nat) : Rat) * (fact (2 * m) : Rat) ≤ ((N1 + 1 : Nat) : Rat) * (fact (2 * N1) : Rat) :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hfm (rat_natCast_nonneg _))
        (Rat.mul_le_mul_of_nonneg_right hm1 (rat_natCast_nonneg _))
    have h2 : (CfN : Rat) * (((m + 1 : Nat) : Rat) * (fact (2 * m) : Rat)) * ((3 ^ (m / 24) : Nat) : Rat) ≤
        (CfN : Rat) * (((N1 + 1 : Nat) : Rat) * (fact (2 * N1) : Rat)) * ((3 ^ N1 : Nat) : Rat) :=
      Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_left h3m
          (Rat.mul_nonneg (rat_natCast_nonneg _) (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _))))
        (Rat.mul_le_mul_of_nonneg_right
          (Rat.mul_le_mul_of_nonneg_left h1 (rat_natCast_nonneg _))
          (rat_natCast_nonneg _))
    dsimp only [f]; grind
  have hq_unif : ∀ m, m ≤ N1 →
      qApt m ≤ ((3 ^ 13 : Nat) : Rat) * (fact (2 * N1) : Rat) * ((3 ^ N1 : Nat) : Rat) := by
    intro m hm
    have hb := qApt_le m
    have hfm : (fact (2 * m) : Rat) ≤ (fact (2 * N1) : Rat) :=
      (rat_natCast_le _ _).mpr (Nat.le_of_dvd (fact_pos _) (fact_dvd_fact (by omega)))
    have h3m : ((3 ^ (m / 24) : Nat) : Rat) ≤ ((3 ^ N1 : Nat) : Rat) :=
      (rat_natCast_le _ _).mpr (Nat.pow_le_pow_right (by omega) (by omega))
    have h1 : (fact (2 * m) : Rat) * ((3 ^ (m / 24) : Nat) : Rat) ≤
        (fact (2 * N1) : Rat) * ((3 ^ N1 : Nat) : Rat) :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h3m (rat_natCast_nonneg _))
        (Rat.mul_le_mul_of_nonneg_right hfm (rat_natCast_nonneg _))
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (rat_natCast_nonneg (3 ^ 13))
    grind
  have hD_lcm : (lcmUpTo (n + 1) : Rat) ≤ ((16 ^ N1 : Nat) : Rat) := by
    have hb := lcmUpTo_bound (n + 1)
    have hnat : lcmUpTo (n + 1) ≤ 16 ^ N1 := by
      have h1 : 1 * lcmUpTo (n + 1) ≤ 4 ^ (n + 1) * lcmUpTo (n + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_pos (by omega))
      have h2 : 15 ^ (n + 1) ≤ 16 ^ (n + 1) := Nat.pow_le_pow_left (by omega) (n + 1)
      have h3 : 16 ^ (n + 1) ≤ 16 ^ N1 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact (rat_natCast_le _ _).mpr hnat
  let Fmax : Rat := (CfN : Rat) * ((N1 + 1 : Nat) : Rat) * (fact (2 * N1) : Rat) * ((3 ^ N1 : Nat) : Rat)
  let Qmax : Rat := ((3 ^ 13 : Nat) : Rat) * (fact (2 * N1) : Rat) * ((3 ^ N1 : Nat) : Rat)
  have hQmax_nn : 0 ≤ Qmax :=
    Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)) (rat_natCast_nonneg _)
  have hf1 := hf_unif (n + 1) (by omega)
  have hf0 := hf_unif n (by omega)
  have hq0 := hq_unif n (by omega)
  have hq1 := hq_unif (n + 1) (by omega)
  have hp1 : ratAbs (f (n + 1)) * qApt n ≤ Fmax * Qmax :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hq0 (ratAbs_nonneg _))
      (Rat.mul_le_mul_of_nonneg_right hf1 hQmax_nn)
  have hp2 : ratAbs (f n) * qApt (n + 1) ≤ Fmax * Qmax :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hq1 (ratAbs_nonneg _))
      (Rat.mul_le_mul_of_nonneg_right hf0 hQmax_nn)
  have hsum_fq : ratAbs (f (n + 1)) * qApt n + ratAbs (f n) * qApt (n + 1) ≤ 2 * (Fmax * Qmax) := by grind
  have hnn1 : 0 ≤ 6 * (b1 : Rat) * (b2 : Rat) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by grind) (rat_natCast_nonneg _)) (rat_natCast_nonneg _)
  have hstep1 : 6 * (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
      (ratAbs (f (n + 1)) * qApt n + ratAbs (f n) * qApt (n + 1)) ≤
      6 * (b1 : Rat) * (b2 : Rat) * ((16 ^ N1 : Nat) : Rat) * (2 * (Fmax * Qmax)) := by
    have hA := Rat.mul_le_mul_of_nonneg_left hsum_fq
      (Rat.mul_nonneg hnn1 (rat_natCast_nonneg (lcmUpTo (n + 1))))
    have hB := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hD_lcm hnn1)
      (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 2)
        (Rat.mul_nonneg (Rat.le_trans (ratAbs_nonneg (f n)) hf0) hQmax_nn))
    exact Rat.le_trans hA hB
  have h144 : ((16 ^ N1 : Nat) : Rat) * ((3 ^ N1 : Nat) : Rat) * ((3 ^ N1 : Nat) : Rat) =
      ((144 ^ N1 : Nat) : Rat) := by
    have hnat : 16 ^ N1 * 3 ^ N1 * 3 ^ N1 = 144 ^ N1 := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
    have := congrArg (fun t : Nat => (t : Rat)) hnat
    simpa only [Rat.natCast_mul] using this
  have hfacsq : (fact (2 * N1) : Rat) * (fact (2 * N1) : Rat) = (((fact (2 * N1)) ^ 2 : Nat) : Rat) := by
    rw [Nat.pow_two, Rat.natCast_mul]
  have hMN_eq : (MN : Rat) = 3000 * (b1 : Rat) * (b2 : Rat) * (CfN : Rat) := by
    rw [hMN]; simp only [Rat.natCast_mul]; rfl
  have hD_rat : (D : Rat) = (MN : Rat) * ((3 ^ 13 : Nat) : Rat) * ((N1 + 1 : Nat) : Rat) *
      ((144 ^ N1 : Nat) : Rat) * (((fact (2 * N1)) ^ 2 : Nat) : Rat) + 1 := by
    rw [hD_eq, Rat.natCast_add]; simp only [Rat.natCast_mul]; rfl
  have hnnTail : 0 ≤ (b1 : Rat) * (b2 : Rat) * (CfN : Rat) * ((3 ^ 13 : Nat) : Rat) *
      ((N1 + 1 : Nat) : Rat) * ((144 ^ N1 : Nat) : Rat) * (((fact (2 * N1)) ^ 2 : Nat) : Rat) :=
    Rat.mul_nonneg
      (Rat.mul_nonneg
        (Rat.mul_nonneg
          (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _))
            (rat_natCast_nonneg _)) (rat_natCast_nonneg _)) (rat_natCast_nonneg _)) (rat_natCast_nonneg _))
      (rat_natCast_nonneg _)
  have h12_3000 := Rat.mul_le_mul_of_nonneg_right (by grind : (12 : Rat) ≤ 3000) hnnTail
  have hrewrite : 6 * (b1 : Rat) * (b2 : Rat) * ((16 ^ N1 : Nat) : Rat) * (2 * (Fmax * Qmax)) =
      12 * ((b1 : Rat) * (b2 : Rat) * (CfN : Rat) * ((3 ^ 13 : Nat) : Rat) *
      ((N1 + 1 : Nat) : Rat) * ((144 ^ N1 : Nat) : Rat) * (((fact (2 * N1)) ^ 2 : Nat) : Rat)) := by
    dsimp only [Fmax, Qmax]; rw [← h144, ← hfacsq]; grind
  have hnum_lt : 6 * (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
      (ratAbs (f (n + 1)) * qApt n + ratAbs (f n) * qApt (n + 1)) < (D : Rat) := by
    rw [hD_rat, hMN_eq]; grind
  have hdiv := rat_div_lt_div_of_pos_right hnum_lt hD_pos
  have hself : (D : Rat) / (D : Rat) = 1 := by grind
  rw [hself] at hdiv
  have hfn2_ge1 : (1 : Rat) ≤ (fact n : Rat) * (fact n : Rat) := by
    have h1 : 1 ≤ fact n * fact n := Nat.mul_pos (fact_pos n) (fact_pos n)
    have h := (rat_natCast_le 1 (fact n * fact n)).mpr h1
    rw [Rat.natCast_mul] at h; exact h
  change 2 * ((b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
      (3 * (ratAbs (f (n + 1)) * qApt n + ratAbs (f n) * qApt (n + 1)) * ((1 : Rat) / (D : Rat)))) < _
  have h2eq : 2 * ((b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
      (3 * (ratAbs (f (n + 1)) * qApt n + ratAbs (f n) * qApt (n + 1)) * ((1 : Rat) / (D : Rat)))) =
      (6 * (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) *
        (ratAbs (f (n + 1)) * qApt n + ratAbs (f n) * qApt (n + 1))) / (D : Rat) := by grind
  rw [h2eq]; grind

/-- Modular helper: `qApt k * (1 / D) < (1 / 8) * RTerm k 0` for all `k ≤ N1`, abstract in `MN, N1, D`! -/
private theorem eff_q_eps_tiny_abstract (MN N1 D k : Nat)
    (h32 : 32 ≤ MN) (hN1_pos : 1 ≤ N1)
    (hD_eq : D = MN * 3 ^ 13 * (N1 + 1) * 144 ^ N1 * (fact (2 * N1)) ^ 2 + 1)
    (hk : k ≤ N1) :
    qApt k * ((1 : Rat) / (D : Rat)) < ((1 : Rat) / 8) * RTerm k 0 := by
  have hD_pos_nat : 0 < D := by rw [hD_eq]; exact Nat.succ_pos _
  have hD_pos : (0 : Rat) < (D : Rat) := rat_natCast_pos hD_pos_nat
  have hD_ne : (D : Rat) ≠ 0 := rat_natCast_ne_zero hD_pos_nat
  have hq : qApt k ≤ ((3 ^ 13 : Nat) : Rat) * (fact (2 * N1) : Rat) * ((3 ^ N1 : Nat) : Rat) := by
    have hb := qApt_le k
    have hfm : (fact (2 * k) : Rat) ≤ (fact (2 * N1) : Rat) :=
      (rat_natCast_le _ _).mpr (Nat.le_of_dvd (fact_pos _) (fact_dvd_fact (by omega)))
    have h3m : ((3 ^ (k / 24) : Nat) : Rat) ≤ ((3 ^ N1 : Nat) : Rat) :=
      (rat_natCast_le _ _).mpr (Nat.pow_le_pow_right (by omega) (by omega))
    have h1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h3m (rat_natCast_nonneg _))
      (Rat.mul_le_mul_of_nonneg_right hfm (rat_natCast_nonneg _))
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (rat_natCast_nonneg (3 ^ 13))
    grind
  have hinv_N1 : (1 : Rat) / RTerm k 0 ≤ (4 * (((N1 + 1) ^ 2 : Nat) : Rat)) * ((16 ^ N1 : Nat) : Rat) := by
    have hinv := inv_RTerm_zero_le k
    have h1 : (((k + 1) ^ 2 : Nat) : Rat) ≤ (((N1 + 1) ^ 2 : Nat) : Rat) :=
      (rat_natCast_le _ _).mpr (Nat.pow_le_pow_left (by omega) 2)
    have h2 : ((16 ^ k : Nat) : Rat) ≤ ((16 ^ N1 : Nat) : Rat) :=
      (rat_natCast_le _ _).mpr (Nat.pow_le_pow_right (by omega) hk)
    exact Rat.le_trans hinv
      (Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_left h2 (Rat.mul_nonneg (by grind) (rat_natCast_nonneg _)))
        (Rat.mul_le_mul_of_nonneg_right
          (Rat.mul_le_mul_of_nonneg_left h1 (by grind : (0 : Rat) ≤ 4)) (rat_natCast_nonneg _)))
  have hprod_le : 8 * qApt k * ((1 : Rat) / RTerm k 0) ≤
      ((32 * 3 ^ 13 * (N1 + 1) ^ 2 * 48 ^ N1 * fact (2 * N1) : Nat) : Rat) := by
    have hnn1 : 0 ≤ 8 * qApt k := Rat.mul_nonneg (by grind) (qApt_nonneg k)
    have hA := Rat.mul_le_mul_of_nonneg_left hinv_N1 hnn1
    have hB := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hq (by grind : (0 : Rat) ≤ 8))
      (Rat.mul_nonneg (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 4) (rat_natCast_nonneg ((N1 + 1) ^ 2)))
        (rat_natCast_nonneg (16 ^ N1)))
    have h48 : ((3 ^ N1 : Nat) : Rat) * ((16 ^ N1 : Nat) : Rat) = ((48 ^ N1 : Nat) : Rat) := by
      rw [← Rat.natCast_mul, ← Nat.mul_pow]
    have hnat_eq : ((32 * 3 ^ 13 * (N1 + 1) ^ 2 * 48 ^ N1 * fact (2 * N1) : Nat) : Rat) =
        32 * ((3 ^ 13 : Nat) : Rat) * (((N1 + 1) ^ 2 : Nat) : Rat) * ((48 ^ N1 : Nat) : Rat) *
          (fact (2 * N1) : Rat) := by
      simp only [Rat.natCast_mul]; rfl
    rw [hnat_eq, ← h48]
    grind
  have hnat_lt : 32 * 3 ^ 13 * (N1 + 1) ^ 2 * 48 ^ N1 * fact (2 * N1) < D := by
    have hN1_fac : N1 + 1 ≤ fact (2 * N1) :=
      Nat.le_trans (by omega : N1 + 1 ≤ 2 * N1) (le_fact (2 * N1))
    have h48_144 : 48 ^ N1 ≤ 144 ^ N1 := Nat.pow_le_pow_left (by omega) N1
    have hmul : 32 * 3 ^ 13 * (N1 + 1) ^ 2 * 48 ^ N1 * fact (2 * N1) ≤
        MN * 3 ^ 13 * (N1 + 1) * 144 ^ N1 * (fact (2 * N1)) ^ 2 := by
      rw [Nat.pow_two (N1 + 1), Nat.pow_two (fact (2 * N1))]
      calc 32 * 3 ^ 13 * ((N1 + 1) * (N1 + 1)) * 48 ^ N1 * fact (2 * N1)
          = (32 * 3 ^ 13 * (N1 + 1) * 48 ^ N1) * ((N1 + 1) * fact (2 * N1)) := by grind
        _ ≤ (MN * 3 ^ 13 * (N1 + 1) * 144 ^ N1) * (fact (2 * N1) * fact (2 * N1)) :=
              Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h32)) h48_144)
                (Nat.mul_le_mul_right _ hN1_fac)
    rw [hD_eq]; omega
  have hltD : 8 * qApt k * ((1 : Rat) / RTerm k 0) < (D : Rat) := by
    have h2 := (rat_natCast_lt _ _).mpr hnat_lt
    grind
  have hRT_pos : 0 < RTerm k 0 := RTerm_pos k 0
  have hRT_ne : RTerm k 0 ≠ 0 := by grind
  have hmul := Rat.mul_pos
    (by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (Rat.mul_pos (by grind : (0 : Rat) < 8) hD_pos) :
        (0 : Rat) < (1 : Rat) / (8 * (D : Rat)))
    (Rat.mul_pos hRT_pos (by grind : 0 < (D : Rat) - 8 * qApt k * ((1 : Rat) / RTerm k 0)))
  have heq : ((1 : Rat) / (8 * (D : Rat))) * (RTerm k 0 * ((D : Rat) - 8 * qApt k * ((1 : Rat) / RTerm k 0))) =
      ((1 : Rat) / 8) * RTerm k 0 - qApt k * ((1 : Rat) / (D : Rat)) := by grind
  rw [heq] at hmul; grind

/-- Modular helper: explicit `b1 * C0 < fact N1` and `6 * b2 < fact N1`, abstract in `CfN, MN, N0, N1`! -/
private theorem eff_step78_fact_bounds (a1 : Int) (b1 b2 CfN MN N0 N1 : Nat)
    (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hCf : CfN = (9 + a1.natAbs / b1) * 3 ^ 13)
    (hMN : MN = 3000 * b1 * b2 * CfN)
    (hN0_ge : 5088 ≤ N0)
    (hL_le : bitLen MN ≤ N0)
    (hN1_eq : N1 = 3 * N0) :
    (b1 : Rat) * (4 * ratAbs (pApt N0 - ((a1 : Rat) / (b1 : Rat)) * qApt N0) / RTerm N0 0) < (fact N1 : Rat) ∧
    6 * (b2 : Rat) < (fact N1 : Rat) := by
  have hCf_pos : 0 < CfN := by
    rw [hCf]; exact Nat.mul_pos (Nat.add_pos_left (by omega : 0 < 9) _) (Nat.pow_pos (by omega))
  have hfac_shift : (2 * N0 + 1) ^ N0 * fact (2 * N0) ≤ fact N1 := by
    rw [hN1_eq, show 3 * N0 = 2 * N0 + N0 by omega]
    exact pow_mul_fact_le_fact_add (2 * N0) N0
  constructor
  · have hf0 := eff_f_bound a1 b1 CfN hb1 hCf N0
    have hinv0 := inv_RTerm_zero_le N0
    have hC0_le : (b1 : Rat) * (4 * ratAbs (pApt N0 - ((a1 : Rat) / (b1 : Rat)) * qApt N0) / RTerm N0 0) ≤
        ((16 * b1 * CfN * (N0 + 1) ^ 3 * 3 ^ (N0 / 24) * 16 ^ N0 * fact (2 * N0) : Nat) : Rat) := by
      have h1 : (b1 : Rat) * (4 * ratAbs (pApt N0 - ((a1 : Rat) / (b1 : Rat)) * qApt N0) / RTerm N0 0) =
          (4 * (b1 : Rat) * ratAbs (pApt N0 - ((a1 : Rat) / (b1 : Rat)) * qApt N0)) * ((1 : Rat) / RTerm N0 0) := by
        grind
      rw [h1]
      have hnn1 : 0 ≤ 4 * (b1 : Rat) * ratAbs (pApt N0 - ((a1 : Rat) / (b1 : Rat)) * qApt N0) :=
        Rat.mul_nonneg (Rat.mul_nonneg (by grind) (rat_natCast_nonneg _)) (ratAbs_nonneg _)
      have hA := Rat.mul_le_mul_of_nonneg_left hinv0 hnn1
      have hB := Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_left hf0 (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 4) (rat_natCast_nonneg b1)))
        (Rat.mul_nonneg (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 4) (rat_natCast_nonneg ((N0 + 1) ^ 2)))
          (rat_natCast_nonneg (16 ^ N0)))
      have hcub : ((N0 + 1 : Nat) : Rat) * (((N0 + 1) ^ 2 : Nat) : Rat) = (((N0 + 1) ^ 3 : Nat) : Rat) := by
        have hnat : (N0 + 1) * (N0 + 1) ^ 2 = (N0 + 1) ^ 3 := by rw [Nat.mul_comm, ← Nat.pow_succ]
        have := congrArg (fun t : Nat => (t : Rat)) hnat
        simpa only [Rat.natCast_mul] using this
      have hnat_eq : ((16 * b1 * CfN * (N0 + 1) ^ 3 * 3 ^ (N0 / 24) * 16 ^ N0 * fact (2 * N0) : Nat) : Rat) =
          16 * (b1 : Rat) * (CfN : Rat) * (((N0 + 1) ^ 3 : Nat) : Rat) *
          ((3 ^ (N0 / 24) : Nat) : Rat) * ((16 ^ N0 : Nat) : Rat) * (fact (2 * N0) : Rat) := by
        simp only [Rat.natCast_mul]; rfl
      rw [hnat_eq, ← hcub]
      grind
    have hnat_lt : 16 * b1 * CfN * (N0 + 1) ^ 3 * 3 ^ (N0 / 24) * 16 ^ N0 * fact (2 * N0) < fact N1 := by
      have h16bCf : 16 * b1 * CfN < 2 ^ N0 := by
        have hle_M : 16 * b1 * CfN ≤ MN := by
          rw [hMN]
          have h1 : 16 * b1 ≤ 3000 * b1 := Nat.mul_le_mul_right b1 (by omega)
          have h2 : 3000 * b1 ≤ 3000 * b1 * b2 := Nat.le_mul_of_pos_right _ hb2
          exact Nat.mul_le_mul_right CfN (Nat.le_trans h1 h2)
        exact Nat.lt_of_le_of_lt hle_M
          (Nat.lt_of_lt_of_le (lt_pow_two_bitLen MN) (Nat.pow_le_pow_right (by omega) hL_le))
      have hcub_le : (N0 + 1) ^ 3 ≤ 2 ^ N0 := by
        have h1 : (N0 + 1) ^ 3 ≤ 3 * (N0 + 1) ^ 4 := by
          have hpow : (N0 + 1) ^ 3 ≤ (N0 + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos N0) (by omega)
          omega
        exact Nat.le_trans h1
          (Nat.le_trans (poly4_le_pow2_div96 N0 hN0_ge) (Nat.pow_le_pow_right (by omega) (by omega)))
      have h3_le : 3 ^ (N0 / 24) ≤ 3 ^ N0 := Nat.pow_le_pow_right (by omega) (by omega)
      have h192 : 2 ^ N0 * 2 ^ N0 * 3 ^ N0 * 16 ^ N0 = 192 ^ N0 := by
        rw [← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_pow]
      have h192_lt : 192 ^ N0 < (2 * N0 + 1) ^ N0 :=
        Nat.pow_lt_pow_left (by omega : 192 < 2 * N0 + 1) (by omega : N0 ≠ 0)
      calc 16 * b1 * CfN * (N0 + 1) ^ 3 * 3 ^ (N0 / 24) * 16 ^ N0 * fact (2 * N0)
          ≤ (2 ^ N0 * 2 ^ N0 * 3 ^ N0 * 16 ^ N0) * fact (2 * N0) :=
              Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt h16bCf) hcub_le) h3_le))
        _ = 192 ^ N0 * fact (2 * N0) := by rw [h192]
        _ < (2 * N0 + 1) ^ N0 * fact (2 * N0) := Nat.mul_lt_mul_of_pos_right h192_lt (fact_pos _)
        _ ≤ fact N1 := hfac_shift
    have h2 := (rat_natCast_lt _ _).mpr hnat_lt
    grind
  · have hnat : 6 * b2 < fact N1 := by
      have hle_M : 6 * b2 ≤ MN := by
        rw [hMN]
        have h1 : 6 ≤ 3000 * b1 := by omega
        have h2 : 6 * b2 ≤ 3000 * b1 * b2 := Nat.mul_le_mul_right b2 h1
        exact Nat.le_trans h2 (Nat.le_mul_of_pos_right _ hCf_pos)
      have h2_lt : 2 ^ N0 < (2 * N0 + 1) ^ N0 :=
        Nat.pow_lt_pow_left (by omega : 2 < 2 * N0 + 1) (by omega : N0 ≠ 0)
      calc 6 * b2
          ≤ MN := hle_M
        _ < 2 ^ bitLen MN := lt_pow_two_bitLen MN
        _ ≤ 2 ^ N0 := Nat.pow_le_pow_right (by omega) hL_le
        _ < (2 * N0 + 1) ^ N0 := h2_lt
        _ ≤ (2 * N0 + 1) ^ N0 * fact (2 * N0) := Nat.le_mul_of_pos_right _ (fact_pos _)
        _ ≤ fact N1 := hfac_shift
    have h := (rat_natCast_lt _ _).mpr hnat
    rw [Rat.natCast_mul] at h; exact h

/-- Abstract pure-`Rat` quantitative core (keeps `CfN, MN, N0, N1, D` abstract so `grind` never unfolds `effDenom`). -/
private theorem eff_rat_core_abstract
    (a1 a2 : Int) (b1 b2 CfN MN N0 N1 D : Nat)
    (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hCf : CfN = (9 + a1.natAbs / b1) * 3 ^ 13)
    (hMN : MN = 3000 * b1 * b2 * CfN)
    (hN0_eq : N0 = 96 * bitLen MN + 5088)
    (hN1_eq : N1 = 3 * N0)
    (hD_eq : D = MN * 3 ^ 13 * (N1 + 1) * 144 ^ N1 * (fact (2 * N1)) ^ 2 + 1) :
    ¬ (∃ M_init : Nat, ∀ M, M_init ≤ M →
        ratAbs (einPartial M - ((a1 : Rat) / (b1 : Rat)) -
          ((a2 : Rat) / (b2 : Rat)) * eInvPartial M) ≤ (1 : Rat) / (D : Rat)) := by
  rintro ⟨M_init, hsmall⟩
  let γq : Rat := (a1 : Rat) / (b1 : Rat)
  let δq : Rat := (a2 : Rat) / (b2 : Rat)
  let f : Nat → Rat := fun n => pApt n - γq * qApt n
  let h : Nat → Rat := fun n => δq * qApt n - rApt n
  let s : Nat → Nat → Rat := fun n M => -f n + h n * eInvPartial M
  let Δ : Nat → Rat := fun n => f (n + 1) * h n - f n * h (n + 1)
  let ε : Rat := (1 : Rat) / (D : Rat)
  have hb1_pos : (0 : Rat) < (b1 : Rat) := rat_natCast_pos hb1
  have hb2_pos : (0 : Rat) < (b2 : Rat) := rat_natCast_pos hb2
  have hb1_ne : (b1 : Rat) ≠ 0 := rat_natCast_ne_zero hb1
  have hb2_ne : (b2 : Rat) ≠ 0 := rat_natCast_ne_zero hb2
  have hD_pos_nat : 0 < D := by rw [hD_eq]; exact Nat.succ_pos _
  have hN0_ge : 5088 ≤ N0 := by omega
  have hL_le : bitLen MN ≤ N0 := by omega
  have hN0_le_N1 : N0 ≤ N1 := by omega
  have h32 : 32 ≤ MN := by
    have hCf_ge : 1 ≤ CfN := by
      rw [hCf]; exact Nat.mul_pos (Nat.add_pos_left (by omega : 0 < 9) _) (Nat.pow_pos (by omega))
    rw [hMN]
    have h1 : 3000 ≤ 3000 * b1 := Nat.le_mul_of_pos_right 3000 hb1
    have h2 : 3000 * b1 ≤ 3000 * b1 * b2 := Nat.le_mul_of_pos_right _ hb2
    have h3 : 3000 * b1 * b2 ≤ 3000 * b1 * b2 * CfN := Nat.le_mul_of_pos_right _ hCf_ge
    omega

  -- STEPS 1 & 2: Quantitative asymptotic sandwich for `s n M`!
  have hs_asymp : ∀ (n : Nat) (τ : Rat), 0 < τ →
      ∃ M0 : Nat, ∀ M, M0 ≤ M →
        ((3 : Rat) / 4) * RTerm n 0 - qApt n * ε - τ < s n M ∧
        s n M < (1 : Rat) / ((16 ^ n : Nat) : Rat) + qApt n * ε + τ := by
    intro n τ hτ
    obtain ⟨M0, hM0⟩ := SPartial_tendsto n τ hτ
    refine ⟨max 1 (max M_init M0), fun M hM => ?_⟩
    have hclose := hM0 M (by omega)
    rw [ratAbs_lt_iff] at hclose
    have hSb := SPartial_bounds n M (by omega)
    have hη := hsmall M (by omega)
    have hq_nn : 0 ≤ qApt n := qApt_nonneg n
    have hqη : ratAbs (qApt n * (einPartial M - γq - δq * eInvPartial M)) ≤ qApt n * ε := by
      rw [ratAbs_mul, ratAbs_of_nonneg hq_nn]
      exact Rat.mul_le_mul_of_nonneg_left hη hq_nn
    rw [ratAbs_le_iff] at hqη
    have hid : SPartial n M - s n M =
        (SPartial n M - (qApt n * einPartial M - rApt n * eInvPartial M - pApt n)) +
        qApt n * (einPartial M - γq - δq * eInvPartial M) := by
      dsimp only [s, f, h]; grind
    constructor <;> grind

  -- STEP 3: Quantitative Casoratian upper bound!
  have hΔ_bound : ∀ n : Nat,
      ratAbs (Δ n) ≤
        3 * (ratAbs (f (n + 1)) / ((16 ^ n : Nat) : Rat) +
             ratAbs (f n) / ((16 ^ (n + 1) : Nat) : Rat)) +
        3 * (ratAbs (f (n + 1)) * qApt n + ratAbs (f n) * qApt (n + 1)) * ε := by
    intro n
    have hthird : ((1 : Rat) / 3) * ratAbs (Δ n) ≤
        (ratAbs (f (n + 1)) / ((16 ^ n : Nat) : Rat) +
         ratAbs (f n) / ((16 ^ (n + 1) : Nat) : Rat)) +
        (ratAbs (f (n + 1)) * qApt n + ratAbs (f n) * qApt (n + 1)) * ε := by
      apply rat_le_of_forall_pos_add
      intro τ hτ
      let K : Rat := ratAbs (f (n + 1)) + ratAbs (f n) + 1
      have hK_pos : 0 < K := by
        have := ratAbs_nonneg (f (n + 1)); have := ratAbs_nonneg (f n); grind
      have hδ_pos : 0 < τ / K := by
        rw [Rat.div_def]; exact Rat.mul_pos hτ (Rat.inv_pos.mpr hK_pos)
      obtain ⟨M1, hM1⟩ := hs_asymp n (τ / K) hδ_pos
      obtain ⟨M2, hM2⟩ := hs_asymp (n + 1) (τ / K) hδ_pos
      let M := max 3 (max M1 M2)
      have he_b := eInvPartial_bounds M (by omega)
      have hs1 := hM1 M (by omega)
      have hs2 := hM2 M (by omega)
      have hid : Δ n * eInvPartial M = f (n + 1) * s n M - f n * s (n + 1) M := by
        dsimp only [Δ, s]; grind
      have hsn_abs : ratAbs (s n M) ≤ (1 : Rat) / ((16 ^ n : Nat) : Rat) + qApt n * ε + τ / K := by
        have hpos_low : 0 < ((3 : Rat) / 4) * RTerm n 0 := Rat.mul_pos (by grind) (RTerm_pos n 0)
        have h16_pos : (0 : Rat) < (1 : Rat) / ((16 ^ n : Nat) : Rat) := by
          rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (rat_natCast_pos (Nat.pow_pos (by omega)))
        rw [ratAbs_le_iff]; constructor <;> grind
      have hsn1_abs : ratAbs (s (n + 1) M) ≤
          (1 : Rat) / ((16 ^ (n + 1) : Nat) : Rat) + qApt (n + 1) * ε + τ / K := by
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
      have h3 := Rat.mul_le_mul_of_nonneg_left hsn_abs (ratAbs_nonneg (f (n + 1)))
      have h4 := Rat.mul_le_mul_of_nonneg_left hsn1_abs (ratAbs_nonneg (f n))
      have hK_tau : (ratAbs (f (n + 1)) + ratAbs (f n)) * (τ / K) ≤ τ := by
        have hltK : ratAbs (f (n + 1)) + ratAbs (f n) ≤ K := by dsimp only [K]; grind
        have hmul := Rat.mul_le_mul_of_nonneg_right hltK (by grind : 0 ≤ τ / K)
        have hcancel : K * (τ / K) = τ := by grind
        grind
      have hdiv1 : ratAbs (f (n + 1)) * ((1 : Rat) / ((16 ^ n : Nat) : Rat)) =
          ratAbs (f (n + 1)) / ((16 ^ n : Nat) : Rat) := by grind
      have hdiv2 : ratAbs (f n) * ((1 : Rat) / ((16 ^ (n + 1) : Nat) : Rat)) =
          ratAbs (f n) / ((16 ^ (n + 1) : Nat) : Rat) := by grind
      grind
    grind

  -- STEP 5: Vanishing of `Δ n` on `[N0, N1 - 1]` via modular Helpers 5A & 5B!
  have hΔ_zero : ∀ n, N0 ≤ n → n < N1 → Δ n = 0 := by
    intro n hn_lo hn_hi
    obtain ⟨Z, hZ⟩ := eff_casoratian_int a1 a2 b1 b2 hb1 hb2 n
    have hfn2_pos : (0 : Rat) < (fact n : Rat) * (fact n : Rat) :=
      Rat.mul_pos (rat_natCast_pos (fact_pos n)) (rat_natCast_pos (fact_pos n))
    have hZ_eq : (fact n : Rat) * (fact n : Rat) * ratAbs (Z : Rat) =
        (b1 : Rat) * (b2 : Rat) * (lcmUpTo (n + 1) : Rat) * ratAbs (Δ n) := by
      have h1 := congrArg ratAbs hZ
      rw [ratAbs_mul, ratAbs_mul, ratAbs_mul, ratAbs_mul, ratAbs_mul,
          ratAbs_of_nonneg (rat_natCast_nonneg b1),
          ratAbs_of_nonneg (rat_natCast_nonneg b2),
          ratAbs_of_nonneg (rat_natCast_nonneg (lcmUpTo (n + 1))),
          ratAbs_of_nonneg (rat_natCast_nonneg (fact n))] at h1
      exact h1.symm
    have hcontr : MN * (n + 1) ^ 4 * 3 ^ (n / 24) * 15 ^ n < 16 ^ n :=
      explicit_main_contraction_nat MN n (by omega)
    have h5A := eff_Tmain_lt a1 b1 b2 CfN MN n hb1 hCf hMN hcontr
    have h5B := eff_Teps_lt a1 b1 b2 CfN MN N1 D n hb1 hD_pos_nat hCf hMN hD_eq hn_hi
    have hnnB := Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg b1) (rat_natCast_nonneg b2))
      (rat_natCast_nonneg (lcmUpTo (n + 1)))
    have hsplit := Rat.mul_le_mul_of_nonneg_left (hΔ_bound n) hnnB
    have hZ_lt : ratAbs (Z : Rat) < 1 := by
      have hlt : (fact n : Rat) * (fact n : Rat) * ratAbs (Z : Rat) < (fact n : Rat) * (fact n : Rat) * 1 := by
        rw [hZ_eq]; dsimp only [f, ε] at hsplit; grind
      have hd := rat_div_lt_div_of_pos_right hlt hfn2_pos
      have hne : (fact n : Rat) * (fact n : Rat) ≠ 0 := by grind
      have hL : (fact n : Rat) * (fact n : Rat) * ratAbs (Z : Rat) / ((fact n : Rat) * (fact n : Rat)) =
          ratAbs (Z : Rat) := by grind
      have hR : (fact n : Rat) * (fact n : Rat) * 1 / ((fact n : Rat) * (fact n : Rat)) = 1 := by grind
      rw [hL, hR] at hd; exact hd
    have hZ0 : Z = 0 := int_eq_zero_of_ratAbs_lt_one hZ_lt
    rw [hZ0] at hZ
    have hD_ne_lcm : (lcmUpTo (n + 1) : Rat) ≠ 0 := rat_natCast_ne_zero (lcmUpTo_pos _)
    have hZ0_r : ((0 : Int) : Rat) = 0 := rfl
    rw [hZ0_r] at hZ
    change Δ n = 0; dsimp only [Δ, f, h, γq, δq]; grind

  -- STEP 6: Pick ONE common `M ≥ 3` with `(1/2) RTerm k 0 < s k M < 2 / 16^k` for ALL `k ≤ N1`,
  -- telescope `Δ = 0` on `[N0, N1 - 1]` to get `|f N1| ≤ C0 / 16^N1`!
  clear hsmall hΔ_bound
  have hex_each : ∀ k, k ≤ N1 →
      ∃ M0 : Nat, ∀ M, M0 ≤ M →
        ((1 : Rat) / 2) * RTerm k 0 < s k M ∧ s k M < 2 / ((16 ^ k : Nat) : Rat) := by
    intro k hk
    let τk : Rat := ((1 : Rat) / 8) * RTerm k 0
    have hτk_pos : 0 < τk := Rat.mul_pos (by grind) (RTerm_pos k 0)
    obtain ⟨M0, hM0⟩ := hs_asymp k τk hτk_pos
    refine ⟨M0, fun M hM => ?_⟩
    have hb := hM0 M hM
    have hq_small := eff_q_eps_tiny_abstract MN N1 D k h32 (by omega) hD_eq hk
    have hRT_16 := RTerm_zero_le_inv_pow16 k
    dsimp only [ε] at hb; constructor <;> grind
  obtain ⟨M_com, hM_com⟩ := exists_common_threshold
    (fun k m => ((1 : Rat) / 2) * RTerm k 0 < s k m ∧ s k m < 2 / ((16 ^ k : Nat) : Rat))
    N1 hex_each
  let M := max 3 M_com
  have hM_ge3 : 3 ≤ M := by omega
  have hM_all : ∀ k, k ≤ N1 →
      ((1 : Rat) / 2) * RTerm k 0 < s k M ∧ s k M < 2 / ((16 ^ k : Nat) : Rat) :=
    fun k hk => hM_com k hk M (by omega)
  clear hs_asymp hex_each hM_com hD_eq hD_pos_nat h32 ε
  have hprop : ∀ d : Nat, N0 + d ≤ N1 → f (N0 + d) * s N0 M = f N0 * s (N0 + d) M := by
    intro d
    induction d with
    | zero => intro _; simp only [Nat.add_zero]
    | succ d ihd =>
      intro hd
      have hih := ihd (by omega)
      have hΔ0 := hΔ_zero (N0 + d) (by omega) (by omega)
      have hstep_s : f (N0 + d + 1) * s (N0 + d) M = f (N0 + d) * s (N0 + d + 1) M := by
        have hid : Δ (N0 + d) * eInvPartial M =
            f (N0 + d + 1) * s (N0 + d) M - f (N0 + d) * s (N0 + d + 1) M := by
          dsimp only [Δ, s]; grind
        rw [hΔ0] at hid; grind
      have hsk_pos : 0 < s (N0 + d) M := by
        have h1 := (hM_all (N0 + d) (by omega)).1
        have h2 : 0 < ((1 : Rat) / 2) * RTerm (N0 + d) 0 := Rat.mul_pos (by grind) (RTerm_pos _ 0)
        grind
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
  have hrel : f N1 * s N0 M = f N0 * s N1 M := by
    have h := hprop (N1 - N0) (by omega)
    rwa [show N0 + (N1 - N0) = N1 by omega] at h
  let C0 : Rat := 4 * ratAbs (f N0) / RTerm N0 0
  have hfN1_tiny : ratAbs (f N1) ≤ C0 / ((16 ^ N1 : Nat) : Rat) := by
    have hsN0_lo := (hM_all N0 hN0_le_N1).1
    have hsN1_hi := (hM_all N1 (Nat.le_refl N1)).2
    have hsN1_lo := (hM_all N1 (Nat.le_refl N1)).1
    have hRT0_pos : 0 < RTerm N0 0 := RTerm_pos N0 0
    have hRT1_pos : 0 < RTerm N1 0 := RTerm_pos N1 0
    have hsN0_pos : 0 < s N0 M := by
      have : 0 < ((1 : Rat) / 2) * RTerm N0 0 := Rat.mul_pos (by grind) hRT0_pos; grind
    have hsN1_pos : 0 < s N1 M := by
      have : 0 < ((1 : Rat) / 2) * RTerm N1 0 := Rat.mul_pos (by grind) hRT1_pos; grind
    have habs_eq := congrArg ratAbs hrel
    rw [ratAbs_mul, ratAbs_mul,
        ratAbs_of_nonneg (x := s N0 M) (by grind),
        ratAbs_of_nonneg (x := s N1 M) (by grind)] at habs_eq
    have hlo := Rat.mul_le_mul_of_nonneg_left (by grind : ((1 : Rat) / 2) * RTerm N0 0 ≤ s N0 M) (ratAbs_nonneg (f N1))
    have hhi := Rat.mul_le_mul_of_nonneg_left (by grind : s N1 M ≤ 2 / ((16 ^ N1 : Nat) : Rat)) (ratAbs_nonneg (f N0))
    have hcomb : ratAbs (f N1) * (((1 : Rat) / 2) * RTerm N0 0) ≤
        ratAbs (f N0) * (2 / ((16 ^ N1 : Nat) : Rat)) := by rw [← habs_eq] at hhi; grind
    have hdiv := rat_div_le_div_of_pos_right hcomb (Rat.mul_pos (by grind : (0 : Rat) < (1 : Rat) / 2) hRT0_pos)
    have hne : ((1 : Rat) / 2) * RTerm N0 0 ≠ 0 := by
      have : 0 < ((1 : Rat) / 2) * RTerm N0 0 := Rat.mul_pos (by grind) hRT0_pos; grind
    have h16_ne : ((16 ^ N1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.pow_pos (by omega))
    have hRT_ne : RTerm N0 0 ≠ 0 := by grind
    dsimp only [C0]
    have hL : ratAbs (f N1) * (((1 : Rat) / 2) * RTerm N0 0) / (((1 : Rat) / 2) * RTerm N0 0) = ratAbs (f N1) := by grind
    have hR : ratAbs (f N0) * (2 / ((16 ^ N1 : Nat) : Rat)) / (((1 : Rat) / 2) * RTerm N0 0) =
        4 * ratAbs (f N0) / RTerm N0 0 / ((16 ^ N1 : Nat) : Rat) := by grind
    rw [hL, hR] at hdiv; exact hdiv

  -- STEP 7: `b1 * C0 < fact N1` → `f N1 = 0`!
  have ⟨hb1C0_lt, h6b2_lt⟩ := eff_step78_fact_bounds a1 b1 b2 CfN MN N0 N1 hb1 hb2 hCf hMN hN0_ge hL_le hN1_eq
  have hfN1_zero : f N1 = 0 := by
    clear hΔ_zero hprop hrel h6b2_lt
    obtain ⟨Zq, hZq⟩ := qApt_div_fact_int N1
    obtain ⟨Zp, hZp⟩ := pApt_scaled_div_fact_int N1
    let Zf : Int := (b1 : Int) * Zp - a1 * (lcmUpTo N1 : Int) * Zq
    have hZf : (b1 : Rat) * (lcmUpTo N1 : Rat) * f N1 = (fact N1 : Rat) * (Zf : Rat) := by
      have hb1γ : (b1 : Rat) * γq = (a1 : Rat) := by dsimp only [γq]; grind
      have hprep : (b1 : Rat) * (lcmUpTo N1 : Rat) * f N1 =
          (b1 : Rat) * ((lcmUpTo N1 : Rat) * pApt N1) - ((b1 : Rat) * γq) * (lcmUpTo N1 : Rat) * qApt N1 := by
        dsimp only [f]; grind
      rw [hprep, hb1γ, hZp, hZq]
      dsimp only [Zf]
      simp only [Rat.intCast_sub, Rat.intCast_mul]
      change (b1 : Rat) * ((fact N1 : Rat) * (Zp : Rat)) -
          (a1 : Rat) * (lcmUpTo N1 : Rat) * ((fact N1 : Rat) * (Zq : Rat)) =
        (fact N1 : Rat) * ((b1 : Rat) * (Zp : Rat) - (a1 : Rat) * (lcmUpTo N1 : Rat) * (Zq : Rat))
      grind
    have hD_le_16 : (lcmUpTo N1 : Rat) ≤ ((16 ^ N1 : Nat) : Rat) := by
      have hb := lcmUpTo_bound N1
      have hnat : lcmUpTo N1 ≤ 16 ^ N1 := by
        have h1 : 1 * lcmUpTo N1 ≤ 4 ^ N1 * lcmUpTo N1 := Nat.mul_le_mul_right _ (Nat.pow_pos (by omega))
        have h2 : 15 ^ N1 ≤ 16 ^ N1 := Nat.pow_le_pow_left (by omega) N1
        omega
      exact (rat_natCast_le _ _).mpr hnat
    have hC0_nn : 0 ≤ C0 := by
      dsimp only [C0]; rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) (ratAbs_nonneg _))
        (by have := Rat.inv_pos.mpr (RTerm_pos N0 0); grind)
    have hZf_abs : (fact N1 : Rat) * ratAbs (Zf : Rat) ≤ (b1 : Rat) * C0 := by
      have h1 := congrArg ratAbs hZf
      rw [ratAbs_mul, ratAbs_mul, ratAbs_mul,
          ratAbs_of_nonneg (rat_natCast_nonneg b1),
          ratAbs_of_nonneg (rat_natCast_nonneg (lcmUpTo N1)),
          ratAbs_of_nonneg (rat_natCast_nonneg (fact N1))] at h1
      rw [← h1]
      have hnn := Rat.mul_nonneg (rat_natCast_nonneg b1) (rat_natCast_nonneg (lcmUpTo N1))
      have hs1 := Rat.mul_le_mul_of_nonneg_left hfN1_tiny hnn
      have h16_pos : (0 : Rat) < ((16 ^ N1 : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by omega))
      have hs2 : (lcmUpTo N1 : Rat) / ((16 ^ N1 : Nat) : Rat) ≤ 1 := by
        have hd := rat_div_le_div_of_pos_right hD_le_16 h16_pos
        have hself : ((16 ^ N1 : Nat) : Rat) / ((16 ^ N1 : Nat) : Rat) = 1 := by grind
        rw [hself] at hd; exact hd
      have hs3 : (b1 : Rat) * C0 * ((lcmUpTo N1 : Rat) / ((16 ^ N1 : Nat) : Rat)) ≤ (b1 : Rat) * C0 := by
        have := Rat.mul_le_mul_of_nonneg_left hs2 (Rat.mul_nonneg (rat_natCast_nonneg b1) hC0_nn)
        grind
      have hre : (b1 : Rat) * (lcmUpTo N1 : Rat) * (C0 / ((16 ^ N1 : Nat) : Rat)) =
          (b1 : Rat) * C0 * ((lcmUpTo N1 : Rat) / ((16 ^ N1 : Nat) : Rat)) := by grind
      rw [hre] at hs1
      exact Rat.le_trans hs1 hs3
    have hZf_lt1 : ratAbs (Zf : Rat) < 1 := by
      have hfn_pos : (0 : Rat) < (fact N1 : Rat) := rat_natCast_pos (fact_pos N1)
      have hlt : (fact N1 : Rat) * ratAbs (Zf : Rat) < (fact N1 : Rat) * 1 := by
        dsimp only [C0, f, γq] at hZf_abs; grind
      have hd := rat_div_lt_div_of_pos_right hlt hfn_pos
      have hne : (fact N1 : Rat) ≠ 0 := by grind
      have hL : (fact N1 : Rat) * ratAbs (Zf : Rat) / (fact N1 : Rat) = ratAbs (Zf : Rat) := by grind
      have hR : (fact N1 : Rat) * 1 / (fact N1 : Rat) = 1 := by grind
      rw [hL, hR] at hd; exact hd
    have hZf0 : Zf = 0 := int_eq_zero_of_ratAbs_lt_one hZf_lt1
    rw [hZf0] at hZf
    have hD_ne_lcm : (lcmUpTo N1 : Rat) ≠ 0 := rat_natCast_ne_zero (lcmUpTo_pos N1)
    have h0r : ((0 : Int) : Rat) = 0 := rfl
    rw [h0r] at hZf
    grind

  -- STEP 8: Final kill shot at `n = N1` and `M ≥ 3`: `0 < Zh < 1`!!
  clear hΔ_zero hprop hrel hfN1_tiny hb1C0_lt C0
  have he_b := eInvPartial_bounds M hM_ge3
  have hsN1_b := hM_all N1 (Nat.le_refl N1)
  have hsn_eq : s N1 M = h N1 * eInvPartial M := by dsimp only [s]; rw [hfN1_zero]; grind
  have hsn_pos : 0 < h N1 * eInvPartial M := by
    have : 0 < ((1 : Rat) / 2) * RTerm N1 0 := Rat.mul_pos (by grind) (RTerm_pos N1 0)
    rw [← hsn_eq]; grind
  have hsn_hi : h N1 * eInvPartial M < 2 / ((16 ^ N1 : Nat) : Rat) := by
    rw [← hsn_eq]; exact hsN1_b.2
  have hh_pos : 0 < h N1 := by
    by_cases hle : h N1 ≤ 0
    · exfalso
      have hneg := Rat.mul_le_mul_of_nonneg_right hle (by grind : 0 ≤ eInvPartial M)
      grind
    · grind
  have hh_lt : h N1 < 6 / ((16 ^ N1 : Nat) : Rat) := by
    have h1 : ((1 : Rat) / 3) * h N1 ≤ h N1 * eInvPartial M := by
      have := Rat.mul_le_mul_of_nonneg_left he_b.1 (by grind : 0 ≤ h N1); grind
    grind
  obtain ⟨Zq, hZq⟩ := qApt_div_fact_int N1
  obtain ⟨Zr, hZr⟩ := rApt_div_fact_int N1
  let Zh : Int := a2 * Zq - (b2 : Int) * Zr
  have hZh : (b2 : Rat) * h N1 = (fact N1 : Rat) * (Zh : Rat) := by
    have hb2δ : (b2 : Rat) * δq = (a2 : Rat) := by dsimp only [δq]; grind
    have hprep : (b2 : Rat) * h N1 = ((b2 : Rat) * δq) * qApt N1 - (b2 : Rat) * rApt N1 := by
      dsimp only [h]; grind
    rw [hprep, hb2δ, hZq, hZr]
    dsimp only [Zh]
    simp only [Rat.intCast_sub, Rat.intCast_mul]
    change (a2 : Rat) * ((fact N1 : Rat) * (Zq : Rat)) - (b2 : Rat) * ((fact N1 : Rat) * (Zr : Rat)) =
      (fact N1 : Rat) * ((a2 : Rat) * (Zq : Rat) - (b2 : Rat) * (Zr : Rat))
    grind
  have hfn_pos : (0 : Rat) < (fact N1 : Rat) := rat_natCast_pos (fact_pos N1)
  have hZh_pos : (0 : Rat) < (Zh : Rat) := by
    have hprod : 0 < (fact N1 : Rat) * (Zh : Rat) := by rw [← hZh]; exact Rat.mul_pos hb2_pos hh_pos
    by_cases hle : (Zh : Rat) ≤ 0
    · exfalso
      have := Rat.mul_le_mul_of_nonneg_left hle (by grind : (0 : Rat) ≤ (fact N1 : Rat))
      grind
    · grind
  have hZh_lt1 : (Zh : Rat) < 1 := by
    have h1 : (fact N1 : Rat) * (Zh : Rat) < (b2 : Rat) * (6 / ((16 ^ N1 : Nat) : Rat)) := by
      rw [← hZh]
      have hdiff := Rat.mul_pos hb2_pos (by grind : 0 < 6 / ((16 ^ N1 : Nat) : Rat) - h N1)
      grind
    have h16_ge1 : (1 : Rat) ≤ ((16 ^ N1 : Nat) : Rat) := (rat_natCast_le 1 _).mpr (Nat.pow_pos (by omega))
    have h6le : 6 / ((16 ^ N1 : Nat) : Rat) ≤ 6 := by
      have := rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 6) (by grind : (0 : Rat) < 1) h16_ge1
      grind
    have h2 : (b2 : Rat) * (6 / ((16 ^ N1 : Nat) : Rat)) ≤ 6 * (b2 : Rat) := by
      have := Rat.mul_le_mul_of_nonneg_left h6le (rat_natCast_nonneg b2); grind
    have h4 : (fact N1 : Rat) * (Zh : Rat) < (fact N1 : Rat) * 1 := by grind
    have hd := rat_div_lt_div_of_pos_right h4 hfn_pos
    have hne : (fact N1 : Rat) ≠ 0 := by grind
    have hL : (fact N1 : Rat) * (Zh : Rat) / (fact N1 : Rat) = (Zh : Rat) := by grind
    have hR : (fact N1 : Rat) * 1 / (fact N1 : Rat) = 1 := by grind
    rw [hL, hR] at hd; exact hd
  exact not_int_between_zero_and_one_rat hZh_pos hZh_lt1

/-- **MAIN PURE-`Rat` QUANTITATIVE THEOREM**:
For ALL integers `a1, a2` and positive naturals `b1, b2`, setting `D := effDenom a1 b1 b2`,
it is IMPOSSIBLE that `|einPartial M - a1/b1 - (a2/b2) * eInvPartial M| ≤ 1 / D` for all
sufficiently large `M`! -/
theorem effective_rat_linear_form_lower_bound
    (a1 a2 : Int) (b1 b2 : Nat) (hb1 : 0 < b1) (hb2 : 0 < b2) :
    ¬ (∃ M_init : Nat, ∀ M, M_init ≤ M →
        ratAbs (einPartial M - ((a1 : Rat) / (b1 : Rat)) -
          ((a2 : Rat) / (b2 : Rat)) * eInvPartial M) ≤
          (1 : Rat) / ((effDenom a1 b1 b2 : Nat) : Rat)) :=
  eff_rat_core_abstract a1 a2 b1 b2
    (effCfNat a1 b1) (effMnat a1 b1 b2) (effN0 a1 b1 b2) (effN1 a1 b1 b2) (effDenom a1 b1 b2)
    hb1 hb2 rfl rfl rfl rfl rfl

/-! ### Section 4: Sharp Bound `eInvPartial M ≤ 1/2` & Effective Measures in Any `[OrderedNatInvRing F]` -/

/-- Exact upper bound `eInvPartial M ≤ 1 / 2` for ALL `M ≥ 2`. -/
theorem eInvPartial_le_half (M : Nat) (hM : 2 ≤ M) :
    eInvPartial M ≤ (1 : Rat) / 2 := by
  let t : Nat → Rat := fun m => (1 : Rat) / (fact m : Rat)
  have hnn : ∀ m, 0 ≤ t m := by
    intro m; dsimp only [t]
    have hp := rat_natCast_pos (fact_pos m)
    rw [Rat.div_def, Rat.one_mul]; have := Rat.inv_pos.mpr hp; grind
  have hdec : ∀ m, t (m + 1) ≤ t m := by
    intro m; dsimp only [t]
    have hle : fact m ≤ fact (m + 1) := by
      rw [fact]
      calc fact m = 1 * fact m := (Nat.one_mul _).symm
        _ ≤ (m + 1) * fact m := Nat.mul_le_mul_right _ (Nat.succ_pos m)
    exact rat_div_le_div_of_nonneg_left (by grind) (rat_natCast_pos (fact_pos m))
      ((rat_natCast_le _ _).mpr hle)
  have heq : ∀ N, eInvPartial N = sumUpto N (fun m => signPow m * t m) := by
    intro N; unfold eInvPartial; apply sumUpto_congr; intro m _; dsimp only [t]; grind
  have hM_eq : M = (M - 2) + 2 := by omega
  rw [hM_eq, heq, sumUpto_succ_shift, sumUpto_succ_shift]
  have h01 : signPow 0 * t 0 + signPow 1 * t 1 = 0 := by
    dsimp only [t]; unfold signPow fact
    change (1 : Rat) * ((1 : Rat) / (1 : Rat)) + (-1 : Rat) * ((1 : Rat) / (1 : Rat)) = 0
    grind
  have hs2 : ∀ j, signPow (j + 2) = signPow j := by
    intro j; unfold signPow
    have hm : (j + 2) % 2 = j % 2 := by omega
    rw [hm]
  have hc : sumUpto (M - 2) (fun j => signPow (j + 2) * t (j + 2)) =
      sumUpto (M - 2) (fun j => signPow j * t (j + 2)) :=
    sumUpto_congr (fun j _ => by rw [hs2 j])
  have hup := alternating_sum_le_head (fun j => t (j + 2))
    (fun j => hnn (j + 2)) (fun j => hdec (j + 2)) (M - 2)
  have ht2 : t (0 + 2) = (1 : Rat) / 2 := by
    dsimp only [t]; unfold fact
    change (1 : Rat) / ((2 * (1 * 1) : Nat) : Rat) = 1 / 2
    grind
  rw [hc]
  have hre : signPow 0 * t 0 + (signPow 1 * t 1 + sumUpto (M - 2) (fun j => signPow j * t (j + 2))) =
      (signPow 0 * t 0 + signPow 1 * t 1) + sumUpto (M - 2) (fun j => signPow j * t (j + 2)) := by grind
  rw [hre, h01, Rat.zero_add]
  rw [ht2] at hup
  exact hup

section GeneralRingMeasures

variable {F : Type u} [OrderedNatInvRing F]

private theorem ofRat_zero_m : (ofRat 0 : F) = 0 := by
  unfold ofRat
  have h0num : (0 : Rat).num = 0 := rfl
  rw [h0num, OrderedIntRing.ofInt_zero, zero_mul]

private theorem ofRat_one_m : (ofRat 1 : F) = 1 := by
  have h := ofRat_invNat (F := F) 1 (by omega)
  have h1 : ((1 : Rat) / ((1 : Nat) : Rat)) = 1 := by grind
  rw [h1] at h
  have hinv1 : (OrderedNatInvRing.invNat 1 : F) = 1 := by
    have hm := OrderedNatInvRing.mul_invNat (F := F) 1 (by omega)
    unfold ofNat at hm
    rw [show ((1 : Nat) : Int) = 1 from rfl, OrderedIntRing.ofInt_one, OrderedIntRing.one_mul] at hm
    exact hm
  rw [h, hinv1]

private theorem ofRat_nat_m (n : Nat) : (ofRat (n : Rat) : F) = ofNat n := by
  have h := ofRat_div_int_nat (F := F) (n : Int) 1 (by omega)
  have h1 : (((n : Int) : Rat) / ((1 : Nat) : Rat)) = (n : Rat) := by
    change (n : Rat) / (1 : Rat) = (n : Rat); grind
  rw [h1] at h
  have ho1 : (ofNat 1 : F) = 1 := by
    unfold ofNat
    rw [show ((1 : Nat) : Int) = 1 from rfl, OrderedIntRing.ofInt_one]
  rw [ho1, OrderedIntRing.one_mul] at h
  exact h

private theorem add_lt_add_m {a b c d : F} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have hL : a + c < a + d := OrderedIntRing.add_lt_add_left h2
  have hR : a + d < b + d := by
    rw [OrderedIntRing.add_comm a d, OrderedIntRing.add_comm b d]
    exact OrderedIntRing.add_lt_add_left h1
  exact OrderedIntRing.lt_trans hL hR

private theorem neg_neg_m (a : F) : -(-a) = a := by
  have h1 : (-a) + -(-a) = 0 := OrderedIntRing.add_neg_cancel (-a)
  have h2 := congrArg (a + ·) h1
  rw [add_zero, ← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add] at h2
  exact h2

private theorem neg_add_m (x y : F) : -(x + y) = (-x) + (-y) := by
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

private theorem neg_lt_neg_m {a b : F} (h : a < b) : -b < -a := by
  have h1 : (-a) + a < (-a) + b := OrderedIntRing.add_lt_add_left h
  rw [OrderedIntRing.add_comm (-a) a, OrderedIntRing.add_neg_cancel] at h1
  have h2 : (-b) + 0 < (-b) + ((-a) + b) := OrderedIntRing.add_lt_add_left h1
  rw [add_zero, OrderedIntRing.add_comm (-a) b, ← OrderedIntRing.add_assoc,
      OrderedIntRing.add_comm (-b) b, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add] at h2
  exact h2

private theorem mul_ofRat_abs_bound_m (c η : Rat) (hη : 0 < η) (y : F)
    (hyL : -(ofRat η : F) < y) (hyR : y < ofRat η) :
    -(ofRat ((ratAbs c + 1) * η) : F) < ofRat c * y ∧
      ofRat c * y < ofRat ((ratAbs c + 1) * η) := by
  by_cases hc0 : c = 0
  · subst hc0
    rw [ofRat_zero_m, zero_mul]
    have hpos : (0 : Rat) < (ratAbs 0 + 1) * η := by
      have : ratAbs 0 = 0 := by unfold ratAbs; grind
      rw [this]; exact Rat.mul_pos (by grind) hη
    have hR : (0 : F) < ofRat ((ratAbs 0 + 1) * η) := by
      rw [← ofRat_zero_m (F := F), ofRat_lt_iff]; exact hpos
    have hL : -(ofRat ((ratAbs 0 + 1) * η) : F) < 0 := by
      rw [← ofRat_neg, ← ofRat_zero_m (F := F), ofRat_lt_iff]; grind
    exact ⟨hL, hR⟩
  · by_cases hcpos : 0 < c
    · have hfc : (0 : F) < ofRat c := by rw [← ofRat_zero_m (F := F), ofRat_lt_iff]; exact hcpos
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
      have hfc : (0 : F) < ofRat (-c) := by rw [← ofRat_zero_m (F := F), ofRat_lt_iff]; exact hcneg
      have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hyL hfc
      have h2 := OrderedIntRing.mul_lt_mul_of_pos_left hyR hfc
      rw [mul_neg, ← ofRat_mul, ← ofRat_neg] at h1
      rw [← ofRat_mul] at h2
      have heq : (ofRat c : F) * y = -(ofRat (-c) * y) := by
        rw [ofRat_neg, neg_mul, neg_neg_m]
      have h1n : -(ofRat (-c) * y) < -(ofRat (-((-c) * η)) : F) := neg_lt_neg_m h1
      have h2n : -(ofRat ((-c) * η) : F) < -(ofRat (-c) * y) := neg_lt_neg_m h2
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

/-- In ANY `[OrderedNatInvRing F]` (even non-Archimedean!), `IsLimitF eInvPartial eInv`
unconditionally implies `0 < eInv ∧ eInv < 1`! -/
theorem eInv_bounds_F (eInv : F) (he : IsLimitF eInvPartial eInv) :
    (0 : F) < eInv ∧ eInv < 1 := by
  obtain ⟨M0, hM0⟩ := he 3
  let M := max 3 M0
  have hlim := hM0 M (by omega)
  have h14 : (OrderedNatInvRing.invNat 4 : F) = ofRat ((1 : Rat) / 4) :=
    (ofRat_invNat 4 (by omega)).symm
  rw [h14] at hlim
  have hlo_rat := (eInvPartial_bounds M (by omega)).1
  have hhi_rat := eInvPartial_le_half M (by omega)
  have hswap4 : ∀ a b c d : F, (a + b) + (c + d) = (a + d) + (c + b) := by
    intro a b c d
    calc (a + b) + (c + d)
        = a + (b + (c + d)) := OrderedIntRing.add_assoc a b (c + d)
      _ = a + ((b + c) + d) := by rw [← OrderedIntRing.add_assoc b c d]
      _ = a + (d + (b + c)) := by rw [OrderedIntRing.add_comm (b + c) d]
      _ = a + (d + (c + b)) := by rw [OrderedIntRing.add_comm b c]
      _ = (a + d) + (c + b) := (OrderedIntRing.add_assoc a d (c + b)).symm
  constructor
  · have hstep1 : (ofRat (eInvPartial M) : F) - ofRat ((1 : Rat) / 4) < eInv := by
      have h : (eInv + -(ofRat ((1 : Rat) / 4) : F)) + (ofRat (eInvPartial M) - eInv) <
          (eInv + -(ofRat ((1 : Rat) / 4) : F)) + ofRat ((1 : Rat) / 4) :=
        OrderedIntRing.add_lt_add_left hlim.2
      rw [OrderedIntRing.sub_eq_add_neg] at h ⊢
      have hL : (eInv + -(ofRat ((1 : Rat) / 4) : F)) + (ofRat (eInvPartial M) + -eInv) =
          ofRat (eInvPartial M) + -(ofRat ((1 : Rat) / 4) : F) := by
        calc (eInv + -(ofRat ((1 : Rat) / 4) : F)) + (ofRat (eInvPartial M) + -eInv)
            = (eInv + -eInv) + (ofRat (eInvPartial M) + -(ofRat ((1 : Rat) / 4) : F)) := hswap4 _ _ _ _
          _ = 0 + (ofRat (eInvPartial M) + -(ofRat ((1 : Rat) / 4) : F)) := by rw [OrderedIntRing.add_neg_cancel]
          _ = ofRat (eInvPartial M) + -(ofRat ((1 : Rat) / 4) : F) := OrderedIntRing.zero_add _
      have hR : (eInv + -(ofRat ((1 : Rat) / 4) : F)) + ofRat ((1 : Rat) / 4) = eInv := by
        rw [OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-(ofRat ((1 : Rat) / 4) : F)),
            OrderedIntRing.add_neg_cancel, add_zero]
      rw [hL, hR] at h; exact h
    have hstep0 : (0 : F) < ofRat (eInvPartial M) - ofRat ((1 : Rat) / 4) := by
      rw [← ofRat_sub, ← ofRat_zero_m (F := F), ofRat_lt_iff]; grind
    exact OrderedIntRing.lt_trans hstep0 hstep1
  · have hstep1 : eInv < ofRat (eInvPartial M) + ofRat ((1 : Rat) / 4) := by
      have h : (eInv + ofRat ((1 : Rat) / 4)) + -(ofRat ((1 : Rat) / 4) : F) <
          (eInv + ofRat ((1 : Rat) / 4)) + (ofRat (eInvPartial M) - eInv) :=
        OrderedIntRing.add_lt_add_left hlim.1
      rw [OrderedIntRing.sub_eq_add_neg] at h
      have hL : (eInv + ofRat ((1 : Rat) / 4)) + -(ofRat ((1 : Rat) / 4) : F) = eInv := by
        rw [OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, add_zero]
      have hR : (eInv + ofRat ((1 : Rat) / 4)) + (ofRat (eInvPartial M) + -eInv) =
          ofRat (eInvPartial M) + ofRat ((1 : Rat) / 4) := by
        calc (eInv + ofRat ((1 : Rat) / 4)) + (ofRat (eInvPartial M) + -eInv)
            = (eInv + -eInv) + (ofRat (eInvPartial M) + ofRat ((1 : Rat) / 4)) := hswap4 _ _ _ _
          _ = 0 + (ofRat (eInvPartial M) + ofRat ((1 : Rat) / 4)) := by rw [OrderedIntRing.add_neg_cancel]
          _ = ofRat (eInvPartial M) + ofRat ((1 : Rat) / 4) := OrderedIntRing.zero_add _
      rw [hL, hR] at h; exact h
    have hstep2 : (ofRat (eInvPartial M) : F) + ofRat ((1 : Rat) / 4) < 1 := by
      rw [← ofRat_add, ← ofRat_one_m (F := F), ofRat_lt_iff]; grind
    exact OrderedIntRing.lt_trans hstep1 hstep2

/-- Abstract `F → Rat` linear-form transfer lemma (`D : Nat` kept abstract — zero unfolding!). -/
private theorem transfer_F_to_Rat
    (eInv ein1 : F) (he : IsLimitF eInvPartial eInv) (hein : IsLimitF einPartial ein1)
    (a1 a2 : Int) (b1 b2 D : Nat) (hD_pos_nat : 0 < D)
    (hL_in : -(OrderedNatInvRing.invNat (2 * D)) <
        ein1 - ofRat ((a1 : Rat) / (b1 : Rat)) - ofRat ((a2 : Rat) / (b2 : Rat)) * eInv)
    (hR_in : ein1 - ofRat ((a1 : Rat) / (b1 : Rat)) - ofRat ((a2 : Rat) / (b2 : Rat)) * eInv <
        OrderedNatInvRing.invNat (2 * D)) :
    ∃ M_init : Nat, ∀ M, M_init ≤ M →
      ratAbs (einPartial M - ((a1 : Rat) / (b1 : Rat)) -
        ((a2 : Rat) / (b2 : Rat)) * eInvPartial M) ≤ (1 : Rat) / (D : Rat) := by
  let γq : Rat := (a1 : Rat) / (b1 : Rat)
  let δq : Rat := (a2 : Rat) / (b2 : Rat)
  have hD_pos : (0 : Rat) < (D : Rat) := rat_natCast_pos hD_pos_nat
  have h2D_eq : (OrderedNatInvRing.invNat (2 * D) : F) = ofRat ((1 : Rat) / (2 * (D : Rat))) := by
    rw [← ofRat_invNat (2 * D) (by omega)]
    have hnat : ((2 * D : Nat) : Rat) = 2 * (D : Rat) := by rw [Rat.natCast_mul]; rfl
    rw [hnat]
  rw [h2D_eq] at hL_in hR_in
  have hq4 : (0 : Rat) < (1 : Rat) / (4 * (D : Rat)) := by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (by grind)
  have hden_pos : (0 : Rat) < 4 * (D : Rat) * (ratAbs δq + 1) := by
    have := ratAbs_nonneg δq
    exact Rat.mul_pos (by grind) (by grind)
  have hq4δ : (0 : Rat) < (1 : Rat) / (4 * (D : Rat) * (ratAbs δq + 1)) := by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr hden_pos
  obtain ⟨k1, hk1⟩ := exists_nat_inv_lt hq4
  obtain ⟨k2, hk2⟩ := exists_nat_inv_lt hq4δ
  obtain ⟨M1, hM1⟩ := hein k1
  obtain ⟨M2, hM2⟩ := he k2
  refine ⟨max M1 M2, fun M hM => ?_⟩
  have hEinB := hM1 M (by omega)
  have hEB := hM2 M (by omega)
  have hdiff_F : (ofRat (einPartial M - γq - δq * eInvPartial M) : F) =
      ((ofRat (einPartial M) - ein1) + ofRat (-δq) * (ofRat (eInvPartial M) - eInv)) +
      (ein1 - ofRat γq - ofRat δq * eInv) := by
    rw [ofRat_sub, ofRat_sub, ofRat_mul, ofRat_neg, neg_mul]
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg]
    rw [OrderedIntRing.left_distrib, mul_neg, neg_add_m, neg_neg_m]
    let A : F := ofRat (einPartial M)
    let G : F := ofRat γq
    let DqB : F := ofRat δq * ofRat (eInvPartial M)
    let Dqe : F := ofRat δq * eInv
    change (A + -G) + -DqB = ((A + -ein1) + (-DqB + Dqe)) + ((ein1 + -G) + -Dqe)
    calc (A + -G) + -DqB
        = (A + (-ein1 + ein1) + -G) + (-DqB + (Dqe + -Dqe)) := by
            rw [OrderedIntRing.add_comm (-ein1) ein1, OrderedIntRing.add_neg_cancel, add_zero,
                OrderedIntRing.add_neg_cancel, add_zero]
      _ = ((A + -ein1) + (ein1 + -G)) + ((-DqB + Dqe) + -Dqe) := by
            rw [← OrderedIntRing.add_assoc A (-ein1) ein1,
                OrderedIntRing.add_assoc (A + -ein1) ein1 (-G),
                ← OrderedIntRing.add_assoc (-DqB) Dqe (-Dqe)]
      _ = ((A + -ein1) + (-DqB + Dqe)) + ((ein1 + -G) + -Dqe) := by
            rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc (ein1 + -G) (-DqB + Dqe) (-Dqe),
                OrderedIntRing.add_comm (ein1 + -G) (-DqB + Dqe),
                OrderedIntRing.add_assoc (-DqB + Dqe) (ein1 + -G) (-Dqe),
                ← OrderedIntRing.add_assoc]
  let η1 : Rat := (1 : Rat) / ((k1 + 1 : Nat) : Rat)
  let η2 : Rat := (1 : Rat) / ((k2 + 1 : Nat) : Rat)
  have hη1_eq : (OrderedNatInvRing.invNat (k1 + 1) : F) = ofRat η1 := (ofRat_invNat (k1 + 1) (Nat.succ_pos k1)).symm
  have hη2_eq : (OrderedNatInvRing.invNat (k2 + 1) : F) = ofRat η2 := (ofRat_invNat (k2 + 1) (Nat.succ_pos k2)).symm
  rw [hη1_eq] at hEinB
  rw [hη2_eq] at hEB
  have hη2_pos : (0 : Rat) < η2 := by
    dsimp only [η2]; rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (rat_natCast_pos (Nat.succ_pos k2))
  have hterm2 := mul_ofRat_abs_bound_m (F := F) (-δq) η2 hη2_pos (ofRat (eInvPartial M) - eInv) hEB.1 hEB.2
  have hsumL : ((-(ofRat η1 : F)) + -(ofRat ((ratAbs (-δq) + 1) * η2) : F)) +
      -(ofRat ((1 : Rat) / (2 * (D : Rat))) : F) <
      ofRat (einPartial M - γq - δq * eInvPartial M) := by
    rw [hdiff_F]; exact add_lt_add_m (add_lt_add_m hEinB.1 hterm2.1) hL_in
  have hsumR : (ofRat (einPartial M - γq - δq * eInvPartial M) : F) <
      (ofRat η1 + ofRat ((ratAbs (-δq) + 1) * η2)) + ofRat ((1 : Rat) / (2 * (D : Rat))) := by
    rw [hdiff_F]; exact add_lt_add_m (add_lt_add_m hEinB.2 hterm2.2) hR_in
  rw [← ofRat_neg, ← ofRat_neg, ← ofRat_neg, ← ofRat_add, ← ofRat_add, ofRat_lt_iff] at hsumL
  rw [← ofRat_add, ← ofRat_add, ofRat_lt_iff] at hsumR
  have habs_neg : ratAbs (-δq) = ratAbs δq := by unfold ratAbs; split <;> split <;> grind
  have hbound2 : (ratAbs δq + 1) * η2 < (1 : Rat) / (4 * (D : Rat)) := by
    have hd_pos : 0 < ratAbs δq + 1 := by have := ratAbs_nonneg δq; grind
    have hmul := Rat.mul_pos hd_pos (by grind : 0 < (1 : Rat) / (4 * (D : Rat) * (ratAbs δq + 1)) - η2)
    have hne : ratAbs δq + 1 ≠ 0 := by grind
    have hD_ne : (D : Rat) ≠ 0 := by grind
    have heq : (ratAbs δq + 1) * ((1 : Rat) / (4 * (D : Rat) * (ratAbs δq + 1)) - η2) =
        (1 : Rat) / (4 * (D : Rat)) - (ratAbs δq + 1) * η2 := by grind
    rw [heq] at hmul; grind
  have htot : η1 + (ratAbs δq + 1) * η2 + (1 : Rat) / (2 * (D : Rat)) < (1 : Rat) / (D : Rat) := by
    have hD_ne : (D : Rat) ≠ 0 := by grind
    have hfrac : (1 : Rat) / (4 * (D : Rat)) + (1 : Rat) / (4 * (D : Rat)) + (1 : Rat) / (2 * (D : Rat)) =
        (1 : Rat) / (D : Rat) := by grind
    grind
  rw [habs_neg] at hsumL hsumR
  rw [ratAbs_le_iff]
  constructor <;> grind

/-- **MAIN THEOREM 1 — EXPLICIT EFFECTIVE LINEAR-INDEPENDENCE MEASURE FOR `{1, e⁻¹, Ein(1)}`**:
In ANY `[OrderedNatInvRing F]` (e.g. `ℝ`), for ALL `a1, a2 : Int` and ALL `b1, b2 : Nat`
(`0 < b1`, `0 < b2`), setting `D := effDenom a1 b1 b2`:
`|ein1 - (a1/b1) - (a2/b2) * eInv| ≥ 1 / (2 * D)`! -/
theorem effective_linear_independence_measure_one_eInv_ein1
    (eInv ein1 : F)
    (he : IsLimitF eInvPartial eInv)
    (hein : IsLimitF einPartial ein1)
    (a1 a2 : Int) (b1 b2 : Nat) (hb1 : 0 < b1) (hb2 : 0 < b2) :
    ¬ (-(OrderedNatInvRing.invNat (2 * effDenom a1 b1 b2)) <
          ein1 - ofRat ((a1 : Rat) / (b1 : Rat)) - ofRat ((a2 : Rat) / (b2 : Rat)) * eInv ∧
       ein1 - ofRat ((a1 : Rat) / (b1 : Rat)) - ofRat ((a2 : Rat) / (b2 : Rat)) * eInv <
          OrderedNatInvRing.invNat (2 * effDenom a1 b1 b2)) :=
  fun ⟨hL, hR⟩ =>
    effective_rat_linear_form_lower_bound a1 a2 b1 b2 hb1 hb2
      (transfer_F_to_Rat eInv ein1 he hein a1 a2 b1 b2 (effDenom a1 b1 b2) (effDenom_pos a1 b1 b2) hL hR)

/-- Abstract simultaneous-to-linear-form reduction (`D : Nat` kept abstract — zero unfolding!). -/
private theorem combine_sim_to_lin
    (γ δ eInv ein1 : F) (he : IsLimitF eInvPartial eInv) (hid : γ + eInv * δ = ein1)
    (γq δq : Rat) (D : Nat) (hD_pos_nat : 0 < D)
    (hγL : -(OrderedNatInvRing.invNat (4 * D)) < γ - ofRat γq)
    (hγR : γ - ofRat γq < OrderedNatInvRing.invNat (4 * D))
    (hδL : -(OrderedNatInvRing.invNat (4 * D)) < δ - ofRat δq)
    (hδR : δ - ofRat δq < OrderedNatInvRing.invNat (4 * D)) :
    -(OrderedNatInvRing.invNat (2 * D)) < ein1 - ofRat γq - ofRat δq * eInv ∧
    ein1 - ofRat γq - ofRat δq * eInv < OrderedNatInvRing.invNat (2 * D) := by
  have ⟨he_pos, he_lt1⟩ := eInv_bounds_F eInv he
  have hinv4_pos : (0 : F) < OrderedNatInvRing.invNat (4 * D) := by
    rw [← ofRat_invNat (4 * D) (by omega), ← ofRat_zero_m (F := F), ofRat_lt_iff]
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (rat_natCast_pos (by omega))
  have heδL : -(OrderedNatInvRing.invNat (4 * D) : F) < eInv * (δ - ofRat δq) := by
    have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hδL he_pos
    rw [mul_neg] at h1
    have h2 : eInv * OrderedNatInvRing.invNat (4 * D) < OrderedNatInvRing.invNat (4 * D) := by
      have hm := OrderedIntRing.mul_lt_mul_of_pos_left he_lt1 hinv4_pos
      rw [OrderedIntRing.mul_comm, mul_one] at hm; exact hm
    exact OrderedIntRing.lt_trans (neg_lt_neg_m h2) h1
  have heδR : eInv * (δ - ofRat δq) < OrderedNatInvRing.invNat (4 * D) := by
    have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hδR he_pos
    have h2 : eInv * OrderedNatInvRing.invNat (4 * D) < OrderedNatInvRing.invNat (4 * D) := by
      have hm := OrderedIntRing.mul_lt_mul_of_pos_left he_lt1 hinv4_pos
      rw [OrderedIntRing.mul_comm, mul_one] at hm; exact hm
    exact OrderedIntRing.lt_trans h1 h2
  have hcomb_eq : ein1 - ofRat γq - ofRat δq * eInv = (γ - ofRat γq) + eInv * (δ - ofRat δq) := by
    rw [← hid, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.left_distrib, mul_neg, OrderedIntRing.mul_comm (ofRat δq) eInv]
    calc ((γ + eInv * δ) + -(ofRat γq : F)) + -(eInv * ofRat δq)
        = (γ + (eInv * δ + -(ofRat γq : F))) + -(eInv * ofRat δq) := by
            rw [OrderedIntRing.add_assoc γ (eInv * δ) (-(ofRat γq : F))]
      _ = (γ + (-(ofRat γq : F) + eInv * δ)) + -(eInv * ofRat δq) := by
            rw [OrderedIntRing.add_comm (eInv * δ) (-(ofRat γq : F))]
      _ = ((γ + -(ofRat γq : F)) + eInv * δ) + -(eInv * ofRat δq) := by
            rw [← OrderedIntRing.add_assoc γ (-(ofRat γq : F)) (eInv * δ)]
      _ = (γ + -(ofRat γq : F)) + (eInv * δ + -(eInv * ofRat δq)) := by
            rw [OrderedIntRing.add_assoc]
  have hsum_inv : (OrderedNatInvRing.invNat (4 * D) : F) + OrderedNatInvRing.invNat (4 * D) =
      OrderedNatInvRing.invNat (2 * D) := by
    rw [← ofRat_invNat (4 * D) (by omega), ← ofRat_invNat (2 * D) (by omega), ← ofRat_add]
    have hrat : (1 : Rat) / ((4 * D : Nat) : Rat) + (1 : Rat) / ((4 * D : Nat) : Rat) =
        (1 : Rat) / ((2 * D : Nat) : Rat) := by
      have h4 : ((4 * D : Nat) : Rat) = 4 * (D : Rat) := by rw [Rat.natCast_mul]; rfl
      have h2 : ((2 * D : Nat) : Rat) = 2 * (D : Rat) := by rw [Rat.natCast_mul]; rfl
      have hD_ne : (D : Rat) ≠ 0 := rat_natCast_ne_zero hD_pos_nat
      rw [h4, h2]; grind
    rw [hrat]
  constructor
  · rw [← hsum_inv, neg_add_m, hcomb_eq]; exact add_lt_add_m hγL heδL
  · rw [← hsum_inv, hcomb_eq]; exact add_lt_add_m hγR heδR

/-- **MAIN THEOREM 2 — EXPLICIT EFFECTIVE SIMULTANEOUS IRRATIONALITY MEASURE FOR `(γ, δ)`**:
In ANY `[OrderedNatInvRing F]` (e.g. `ℝ`), under `γ + eInv * δ = ein1`,
for ALL `a1, a2 : Int` and ALL `b1, b2 : Nat` (`0 < b1`, `0 < b2`), setting `D := effDenom a1 b1 b2`:
`max(|γ - a1/b1|, |δ - a2/b2|) ≥ 1 / (4 * D)`! -/
theorem effective_simultaneous_irrationality_measure_gamma_delta
    (γ δ eInv ein1 : F)
    (he : IsLimitF eInvPartial eInv)
    (hein : IsLimitF einPartial ein1)
    (hid : γ + eInv * δ = ein1)
    (a1 a2 : Int) (b1 b2 : Nat) (hb1 : 0 < b1) (hb2 : 0 < b2) :
    ¬ (-(OrderedNatInvRing.invNat (4 * effDenom a1 b1 b2)) < γ - ofRat ((a1 : Rat) / (b1 : Rat)) ∧
       γ - ofRat ((a1 : Rat) / (b1 : Rat)) < OrderedNatInvRing.invNat (4 * effDenom a1 b1 b2) ∧
       -(OrderedNatInvRing.invNat (4 * effDenom a1 b1 b2)) < δ - ofRat ((a2 : Rat) / (b2 : Rat)) ∧
       δ - ofRat ((a2 : Rat) / (b2 : Rat)) < OrderedNatInvRing.invNat (4 * effDenom a1 b1 b2)) :=
  fun ⟨hγL, hγR, hδL, hδR⟩ =>
    effective_linear_independence_measure_one_eInv_ein1 eInv ein1 he hein a1 a2 b1 b2 hb1 hb2
      (combine_sim_to_lin γ δ eInv ein1 he hid _ _ (effDenom a1 b1 b2) (effDenom_pos a1 b1 b2) hγL hγR hδL hδR)

/-- Abstract height-extraction lemma (`R : Nat` kept abstract — zero unfolding!). -/
private theorem rivoal_extract_div_le
    (γ : F) (K : Nat) (hγ_lo : -(ofNat K : F) < γ) (hγ_hi : γ < ofNat K)
    (a1 : Int) (b1 R : Nat) (hb1 : 0 < b1) (hR_pos : 0 < R)
    (hγL : -(OrderedNatInvRing.invNat (4 * R)) < γ - ofRat ((a1 : Rat) / (b1 : Rat)))
    (hγR : γ - ofRat ((a1 : Rat) / (b1 : Rat)) < OrderedNatInvRing.invNat (4 * R)) :
    a1.natAbs / b1 ≤ K := by
  let γq : Rat := (a1 : Rat) / (b1 : Rat)
  have hinv_lt1 : (OrderedNatInvRing.invNat (4 * R) : F) < 1 := by
    rw [← ofRat_invNat (4 * R) (by omega), ← ofRat_one_m (F := F), ofRat_lt_iff]
    have h4R : (1 : Rat) < ((4 * R : Nat) : Rat) := (rat_natCast_lt 1 (4 * R)).mpr (by omega)
    have hpos : (0 : Rat) < ((4 * R : Nat) : Rat) := by grind
    have hd := rat_div_lt_div_of_pos_right h4R hpos
    have hself : ((4 * R : Nat) : Rat) / ((4 * R : Nat) : Rat) = 1 := by grind
    rw [hself] at hd; exact hd
  have hγq_lo : -(ofNat (K + 1) : F) < ofRat γq := by
    have hsub := OrderedIntRing.lt_trans hγR hinv_lt1
    have h2 := add_lt_add_m hγ_lo (neg_lt_neg_m hsub)
    have hL : (-(ofNat K : F)) + -(1 : F) = -(ofNat (K + 1) : F) := by
      rw [← neg_add_m]
      have hK1 : (ofNat (K + 1) : F) = ofNat K + 1 := by
        unfold ofNat
        have h : ((K + 1 : Nat) : Int) = (K : Int) + 1 := by omega
        rw [h, OrderedIntRing.ofInt_add, OrderedIntRing.ofInt_one]
      rw [hK1]
    have hR : γ + -(γ - ofRat γq) = ofRat γq := by
      rw [OrderedIntRing.sub_eq_add_neg, neg_add_m, neg_neg_m,
          ← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
    rw [hL, hR] at h2; exact h2
  have hγq_hi : (ofRat γq : F) < ofNat (K + 1) := by
    have hsub := OrderedIntRing.lt_trans (neg_lt_neg_m hinv_lt1) hγL
    have hneg := neg_lt_neg_m hsub
    rw [neg_neg_m] at hneg
    have h2 := add_lt_add_m hγ_hi hneg
    have hL : γ + -(γ - ofRat γq) = ofRat γq := by
      rw [OrderedIntRing.sub_eq_add_neg, neg_add_m, neg_neg_m,
          ← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
    have hR : (ofNat K : F) + 1 = ofNat (K + 1) := by
      unfold ofNat
      have h : ((K + 1 : Nat) : Int) = (K : Int) + 1 := by omega
      rw [h, OrderedIntRing.ofInt_add, OrderedIntRing.ofInt_one]
    rw [hL, hR] at h2; exact h2
  rw [← ofRat_nat_m (K + 1), ← ofRat_neg, ofRat_lt_iff] at hγq_lo
  rw [← ofRat_nat_m (K + 1), ofRat_lt_iff] at hγq_hi
  have hb1_pos : (0 : Rat) < (b1 : Rat) := rat_natCast_pos hb1
  have hb1_ne : (b1 : Rat) ≠ 0 := rat_natCast_ne_zero hb1
  have h1 : -(((K + 1 : Nat) : Rat) * (b1 : Rat)) < (a1 : Rat) := by
    have hm := Rat.mul_pos hb1_pos (by grind : 0 < γq - -((K + 1 : Nat) : Rat))
    have heq : (b1 : Rat) * (((a1 : Rat) / (b1 : Rat)) - -((K + 1 : Nat) : Rat)) =
        (a1 : Rat) + ((K + 1 : Nat) : Rat) * (b1 : Rat) := by grind
    dsimp only [γq] at hm; rw [heq] at hm; grind
  have h2 : (a1 : Rat) < ((K + 1 : Nat) : Rat) * (b1 : Rat) := by
    have hm := Rat.mul_pos hb1_pos (by grind : 0 < ((K + 1 : Nat) : Rat) - γq)
    have heq : (b1 : Rat) * (((K + 1 : Nat) : Rat) - ((a1 : Rat) / (b1 : Rat))) =
        ((K + 1 : Nat) : Rat) * (b1 : Rat) - (a1 : Rat) := by grind
    dsimp only [γq] at hm; rw [heq] at hm; grind
  have hmul_eq : ((K + 1 : Nat) : Rat) * (b1 : Rat) = ((((K + 1) * b1 : Nat) : Int) : Rat) := by
    rw [← Rat.natCast_mul]; rfl
  rw [hmul_eq, ← Rat.intCast_neg] at h1
  rw [hmul_eq] at h2
  have hi1 : -(((K + 1) * b1 : Nat) : Int) < a1 := (rat_intCast_lt _ _).mp h1
  have hi2 : a1 < (((K + 1) * b1 : Nat) : Int) := (rat_intCast_lt _ _).mp h2
  have hna : a1.natAbs < (K + 1) * b1 := by omega
  have hdiv_lt : a1.natAbs / b1 < K + 1 := (Nat.div_lt_iff_lt_mul hb1).mpr hna
  omega

/-- Abstract `invNat` monotonicity helper (`D, R : Nat` kept abstract — zero unfolding!). -/
private theorem invNat4_mono_bound (D R : Nat) (hD : 0 < D) (hDR : D ≤ R) (x : F)
    (hxL : -(OrderedNatInvRing.invNat (4 * R) : F) < x)
    (hxR : x < OrderedNatInvRing.invNat (4 * R)) :
    -(OrderedNatInvRing.invNat (4 * D) : F) < x ∧ x < OrderedNatInvRing.invNat (4 * D) := by
  by_cases heq : D = R
  · rw [heq]; exact ⟨hxL, hxR⟩
  · have hlt_nat : 4 * D < 4 * R := by omega
    have hinv_lt : (OrderedNatInvRing.invNat (4 * R) : F) < OrderedNatInvRing.invNat (4 * D) := by
      rw [← ofRat_invNat (4 * R) (by omega), ← ofRat_invNat (4 * D) (by omega), ofRat_lt_iff]
      have hpos1 : (0 : Rat) < ((4 * D : Nat) : Rat) := rat_natCast_pos (by omega)
      have hpos2 : (0 : Rat) < ((4 * R : Nat) : Rat) := rat_natCast_pos (by omega)
      have hlt_r : ((4 * D : Nat) : Rat) < ((4 * R : Nat) : Rat) := (rat_natCast_lt _ _).mpr hlt_nat
      have hdiff := Rat.mul_pos (Rat.mul_pos (Rat.inv_pos.mpr hpos1) (Rat.inv_pos.mpr hpos2))
        (by grind : 0 < ((4 * R : Nat) : Rat) - ((4 * D : Nat) : Rat))
      have hne1 : ((4 * D : Nat) : Rat) ≠ 0 := by grind
      have hne2 : ((4 * R : Nat) : Rat) ≠ 0 := by grind
      have heq : ((4 * D : Nat) : Rat)⁻¹ * ((4 * R : Nat) : Rat)⁻¹ *
          (((4 * R : Nat) : Rat) - ((4 * D : Nat) : Rat)) =
          ((4 * D : Nat) : Rat)⁻¹ - ((4 * R : Nat) : Rat)⁻¹ := by grind
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
      rw [heq] at hdiff; grind
    exact ⟨OrderedIntRing.lt_trans (neg_lt_neg_m hinv_lt) hxL,
           OrderedIntRing.lt_trans hxR hinv_lt⟩

/-- **MAIN THEOREM 3 — PURE DENOMINATOR-ONLY RIVOAL-TYPE SIMULTANEOUS IRRATIONALITY MEASURE**:
Suppose `γ, δ, eInv, ein1 : F` satisfy `γ + eInv * δ = ein1` and `-(ofNat K) < γ < ofNat K`
(for Euler's constant `γ ≈ 0.5772`, `K = 1`; NO bound is required on `δ`, `a1`, or `a2`!).
Then for ALL `a1, a2 : Int` and ALL `b1, b2 : Nat` (`0 < b1`, `0 < b2`), setting
`R := rivoalDenom K (b1 * b2)` (which depends ONLY on `K` and `b1 * b2`!):
`max(|γ - a1/b1|, |δ - a2/b2|) ≥ 1 / (4 * R)`!

Together with `rivoalDenom_asymptotic_upper_bound`, this establishes an unconditional,
100% explicit simultaneous irrationality measure of Rivoal (2012) type `exp(-O(ln B · ln ln B))`! -/
theorem effective_simultaneous_irrationality_measure_rivoal
    (γ δ eInv ein1 : F)
    (he : IsLimitF eInvPartial eInv)
    (hein : IsLimitF einPartial ein1)
    (hid : γ + eInv * δ = ein1)
    (K : Nat) (hγ_lo : -(ofNat K : F) < γ) (hγ_hi : γ < ofNat K)
    (a1 a2 : Int) (b1 b2 : Nat) (hb1 : 0 < b1) (hb2 : 0 < b2) :
    ¬ (-(OrderedNatInvRing.invNat (4 * rivoalDenom K (b1 * b2))) < γ - ofRat ((a1 : Rat) / (b1 : Rat)) ∧
       γ - ofRat ((a1 : Rat) / (b1 : Rat)) < OrderedNatInvRing.invNat (4 * rivoalDenom K (b1 * b2)) ∧
       -(OrderedNatInvRing.invNat (4 * rivoalDenom K (b1 * b2))) < δ - ofRat ((a2 : Rat) / (b2 : Rat)) ∧
       δ - ofRat ((a2 : Rat) / (b2 : Rat)) < OrderedNatInvRing.invNat (4 * rivoalDenom K (b1 * b2))) := by
  intro ⟨hγL, hγR, hδL, hδR⟩
  have hdiv_le_K : a1.natAbs / b1 ≤ K :=
    rivoal_extract_div_le γ K hγ_lo hγ_hi a1 b1 (rivoalDenom K (b1 * b2)) hb1 (rivoalDenom_pos K (b1 * b2)) hγL hγR
  have hD_le_R : effDenom a1 b1 b2 ≤ rivoalDenom K (b1 * b2) :=
    effDenom_le_rivoalDenom a1 b1 b2 K (b1 * b2) hdiv_le_K (Nat.le_refl _)
  have ⟨hγL', hγR'⟩ := invNat4_mono_bound (effDenom a1 b1 b2) (rivoalDenom K (b1 * b2))
    (effDenom_pos a1 b1 b2) hD_le_R _ hγL hγR
  have ⟨hδL', hδR'⟩ := invNat4_mono_bound (effDenom a1 b1 b2) (rivoalDenom K (b1 * b2))
    (effDenom_pos a1 b1 b2) hD_le_R _ hδL hδR
  exact effective_simultaneous_irrationality_measure_gamma_delta γ δ eInv ein1 he hein hid
    a1 a2 b1 b2 hb1 hb2 ⟨hγL', hγR', hδL', hδR'⟩

end GeneralRingMeasures

end EulerGamma
