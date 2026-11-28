import EulerGamma.FormalVAlgebra

/-!
# EulerGamma.SeriesBounds

Completely self-contained, zero-`sorry`, zero-custom-axiom Lean 4 proofs of the exact
analytic bounds (in pure `Rat`, ZERO integrals and ZERO real analysis!) needed for our
end-to-end proof of Aptekarev's Theorem (`¬ (IsRational γ ∧ IsRational δ)`):

1. `eInvPartial_bounds`: for all `M ≥ 3`, `1 / 3 ≤ eInvPartial M ≤ 1`.
2. `SPartial_bounds`: for all `n ≥ 0, M ≥ 1`,
   `0 < (3 / 4) * RTerm n 0 ≤ SPartial n M ≤ 1 / 16^n`.
3. `qApt_le` & `ratAbs_pApt_le`: for all `n ≥ 0`,
   `0 ≤ qApt n ≤ 3^13 * (2n)! * 3^(n / 24)` and `|pApt n| ≤ 4 (2n + 1) * qApt n`.
-/

namespace EulerGamma

/-! ### Section 1: Leibniz Alternating-Sum Bounds on `Rat` -/

/-- Generic Leibniz upper bound: for any nonnegative nonincreasing sequence `t`,
`∑_{m=0}^M (-1)^m t_m ≤ t_0` for all `M ≥ 0`. -/
theorem alternating_sum_le_head (t : Nat → Rat)
    (hnn : ∀ m, 0 ≤ t m) (hdec : ∀ m, t (m + 1) ≤ t m) (M : Nat) :
    sumUpto M (fun m => signPow m * t m) ≤ t 0 := by
  -- Prove simultaneously for even and odd `M`:
  -- `M = 2k`: sum ≤ t 0, and `M = 2k + 1`: sum ≤ t 0 - t (2k + 1) ≤ t 0!
  suffices ∀ k : Nat,
      sumUpto (2 * k) (fun m => signPow m * t m) ≤ t 0 ∧
      sumUpto (2 * k + 1) (fun m => signPow m * t m) ≤ t 0 - t (2 * k + 1) by
    have h := this (M / 2)
    by_cases he : M % 2 = 0
    · have hM : M = 2 * (M / 2) := by omega
      rw [hM]; exact h.1
    · have hM : M = 2 * (M / 2) + 1 := by omega
      rw [hM]
      have hpos := hnn (2 * (M / 2) + 1)
      have h2 := h.2
      grind
  intro k
  induction k with
  | zero =>
    constructor
    · simp only [sumUpto, signPow]; grind
    · simp only [Nat.mul_zero, Nat.zero_add, sumUpto, signPow]; grind
  | succ k ih =>
    have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have h2k1 : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by omega
    have hs_even : signPow (2 * (k + 1)) = 1 := by
      unfold signPow
      have he : (2 * (k + 1)) % 2 = 0 := by omega
      simp [he]
    have hs_odd : signPow (2 * (k + 1) + 1) = -1 := by
      unfold signPow
      have ho : (2 * (k + 1) + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_right_iff]; intro h; exact absurd h ho
    have h_even : sumUpto (2 * (k + 1)) (fun m => signPow m * t m) ≤ t 0 := by
      rw [h2k, sumUpto, ← h2k, hs_even]
      have hd := hdec (2 * k + 1)
      rw [← h2k] at hd
      have h2 := ih.2
      grind
    constructor
    · exact h_even
    · rw [h2k1, sumUpto, ← h2k1, hs_odd]
      grind

/-- Generic Leibniz lower bound: for any nonnegative nonincreasing sequence `t`,
`t_0 - t_1 ≤ ∑_{m=0}^M (-1)^m t_m` for all `M ≥ 1`. -/
theorem alternating_sum_ge_two (t : Nat → Rat)
    (hnn : ∀ m, 0 ≤ t m) (hdec : ∀ m, t (m + 1) ≤ t m) (M : Nat) (hM : 1 ≤ M) :
    t 0 - t 1 ≤ sumUpto M (fun m => signPow m * t m) := by
  -- Shift by 1: sumUpto (k+1) ((-1)^m t_m) = t 0 - sumUpto k ((-1)^m t_{m+1}) ≥ t 0 - t 1!
  cases M with
  | zero => omega
  | succ M' =>
    rw [sumUpto_succ_shift]
    have hshift : sumUpto M' (fun k => signPow (k + 1) * t (k + 1)) =
        -(sumUpto M' (fun k => signPow k * t (k + 1))) := by
      rw [← sumUpto_neg]
      apply sumUpto_congr; intro k _
      rw [signPow_succ]; grind
    rw [hshift]
    have hup := alternating_sum_le_head (fun k => t (k + 1))
      (fun m => hnn (m + 1)) (fun m => hdec (m + 1)) M'
    have h0 : signPow 0 = 1 := rfl
    rw [h0]
    grind

/-- Exact bounds on `eInvPartial M` for all `M ≥ 3`: `1 / 3 ≤ eInvPartial M ≤ 1`. -/
theorem eInvPartial_bounds (M : Nat) (hM : 3 ≤ M) :
    (1 : Rat) / 3 ≤ eInvPartial M ∧ eInvPartial M ≤ 1 := by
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
  constructor
  · -- For M = 3 + k: eInvPartial (3 + k) = (1 - 1 + 1/2 - 1/6) + sum_{j=0}^{k-1} (-1)^j t(4+j)
    cases h : M - 3 with
    | zero =>
      have hM3 : M = 3 := by omega
      subst hM3
      unfold eInvPartial sumUpto signPow fact
      change (1 : Rat) / 3 ≤ (1 : Rat) / (1 : Rat) + (-1 : Rat) / (1 : Rat) + (1 : Rat) / (2 : Rat) + (-1 : Rat) / (6 : Rat)
      grind
    | succ k =>
      have hM_eq : M = k + 4 := by omega
      rw [hM_eq, heq]
      -- Split first 4 terms: sumUpto (k + 4) f = f 0 + f 1 + f 2 + f 3 + sumUpto k (f (· + 4))
      rw [sumUpto_succ_shift, sumUpto_succ_shift, sumUpto_succ_shift, sumUpto_succ_shift]
      have hhead : signPow 0 * t 0 + (signPow 1 * t 1 + (signPow 2 * t 2 + signPow 3 * t 3)) = (1 : Rat) / 3 := by
        dsimp only [t]; unfold signPow fact
        change (1 : Rat) * ((1 : Rat) / (1 : Rat)) + ((-1 : Rat) * ((1 : Rat) / (1 : Rat)) +
          ((1 : Rat) * ((1 : Rat) / (2 : Rat)) + (-1 : Rat) * ((1 : Rat) / (6 : Rat)))) = 1 / 3
        grind
      -- The remaining sum starts at m = 4 (even!) with t 4 - t 5 ≥ 0!
      have htail : (0 : Rat) ≤ sumUpto k (fun j => signPow (j + 4) * t (j + 4)) := by
        have hs4 : ∀ j, signPow (j + 4) = signPow j := by
          intro j; unfold signPow
          have hm : (j + 4) % 2 = j % 2 := by omega
          rw [hm]
        have hc : sumUpto k (fun j => signPow (j + 4) * t (j + 4)) =
            sumUpto k (fun j => signPow j * t (j + 4)) :=
          sumUpto_congr (fun j _ => by rw [hs4 j])
        rw [hc]
        cases k with
        | zero =>
          simp only [sumUpto, signPow, Nat.zero_add]
          have := hnn 4; grind
        | succ k' =>
          have hge := alternating_sum_ge_two (fun j => t (j + 4))
            (fun j => hnn (j + 4)) (fun j => hdec (j + 4)) (k' + 1) (Nat.succ_pos k')
          have hd := hdec 4
          grind
      have hreassoc : signPow 0 * t 0 + (signPow 1 * t 1 + (signPow 2 * t 2 + (signPow 3 * t 3 +
          sumUpto k (fun j => signPow (j + 4) * t (j + 4))))) =
          (signPow 0 * t 0 + (signPow 1 * t 1 + (signPow 2 * t 2 + signPow 3 * t 3))) +
          sumUpto k (fun j => signPow (j + 4) * t (j + 4)) := by grind
      rw [hreassoc, hhead]
      grind
  · rw [heq M]
    have hup := alternating_sum_le_head t hnn hdec M
    have ht0 : t 0 = 1 := by dsimp only [t]; change (1 : Rat) / (1 : Rat) = 1; grind
    grind

/-! ### Section 2: Sharp `16^{-n}` Upper Bound and Strict Positivity of `SPartial n M` -/

/-- Exact central-binomial identity: `(n + 1) * C(2n + 2, n + 1) = (4n + 2) * C(2n, n)`. -/
theorem central_choose_step (n : Nat) :
    (n + 1) * choose (2 * (n + 1)) (n + 1) = (4 * n + 2) * choose (2 * n) n := by
  have h1 := choose_mul_fact (n := 2 * (n + 1)) (k := n + 1) (by omega)
  have h2 := choose_mul_fact (n := 2 * n) (k := n) (by omega)
  have hs1 : 2 * (n + 1) - (n + 1) = n + 1 := by omega
  have hs2 : 2 * n - n = n := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  have hf2 : fact (2 * (n + 1)) = (2 * n + 2) * (2 * n + 1) * fact (2 * n) := by
    have hidx : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hidx, fact, fact]; grind
  have hfn1 : fact (n + 1) = (n + 1) * fact n := rfl
  -- Multiply both sides by `(n + 1) * fact n * fact n`:
  have hmul : ((n + 1) * choose (2 * (n + 1)) (n + 1)) * ((n + 1) * fact n * fact n) =
      ((4 * n + 2) * choose (2 * n) n) * ((n + 1) * fact n * fact n) := by
    calc ((n + 1) * choose (2 * (n + 1)) (n + 1)) * ((n + 1) * fact n * fact n)
        = choose (2 * (n + 1)) (n + 1) * ((n + 1) * fact n) * ((n + 1) * fact n) := by grind
      _ = fact (2 * (n + 1)) := by rw [← hfn1, h1]
      _ = (2 * n + 2) * (2 * n + 1) * (choose (2 * n) n * fact n * fact n) := by rw [hf2, h2]
      _ = ((4 * n + 2) * choose (2 * n) n) * ((n + 1) * fact n * fact n) := by grind
  have hpos : 0 < (n + 1) * fact n * fact n :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos n) (fact_pos n)) (fact_pos n)
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- 5-line pure-`Nat` lower bound: `4^n ≤ (2n + 1) * C(2n, n)` for ALL `n ∈ ℕ`. -/
theorem pow4_le_central_choose (n : Nat) :
    4 ^ n ≤ (2 * n + 1) * choose (2 * n) n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep := central_choose_step n
    have hpoly : 4 * (n + 1) * (2 * n + 1) ≤ (2 * (n + 1) + 1) * (4 * n + 2) := by
      -- (2n+3)(4n+2) = 8n^2 + 16n + 6 ≥ 8n^2 + 12n + 4 = 4(n+1)(2n+1)
      have hdiff : (2 * (n + 1) + 1) * (4 * n + 2) = 4 * (n + 1) * (2 * n + 1) + (4 * n + 2) := by grind
      omega
    have hmul : (n + 1) * 4 ^ (n + 1) ≤ (n + 1) * ((2 * (n + 1) + 1) * choose (2 * (n + 1)) (n + 1)) := by
      calc (n + 1) * 4 ^ (n + 1)
          = (4 * (n + 1)) * 4 ^ n := by rw [Nat.pow_succ]; grind
        _ ≤ (4 * (n + 1)) * ((2 * n + 1) * choose (2 * n) n) := Nat.mul_le_mul_left _ ih
        _ = (4 * (n + 1) * (2 * n + 1)) * choose (2 * n) n := by grind
        _ ≤ ((2 * (n + 1) + 1) * (4 * n + 2)) * choose (2 * n) n := Nat.mul_le_mul_right _ hpoly
        _ = (2 * (n + 1) + 1) * ((4 * n + 2) * choose (2 * n) n) := by grind
        _ = (2 * (n + 1) + 1) * ((n + 1) * choose (2 * (n + 1)) (n + 1)) := by rw [hstep]
        _ = (n + 1) * ((2 * (n + 1) + 1) * choose (2 * (n + 1)) (n + 1)) := by grind
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos n)

theorem RTerm_pos (n m : Nat) : 0 < RTerm n m := by
  unfold RTerm
  dsimp only
  have hnum : (0 : Rat) < (fact (n + m) : Rat) * (fact n : Rat) :=
    Rat.mul_pos (rat_natCast_pos (fact_pos _)) (rat_natCast_pos (fact_pos _))
  have hden : (0 : Rat) < (fact (2 * n + m + 1) : Rat) := rat_natCast_pos (fact_pos _)
  have hq : (0 : Rat) < ((fact (n + m) : Rat) * (fact n : Rat)) / (fact (2 * n + m + 1) : Rat) := by
    rw [Rat.div_def]; exact Rat.mul_pos hnum (Rat.inv_pos.mpr hden)
  exact Rat.mul_pos hq hq

theorem RTerm_zero_le_inv_pow16 (n : Nat) :
    RTerm n 0 ≤ (1 : Rat) / ((16 ^ n : Nat) : Rat) := by
  -- Note (2n + 1)! = (2n + 1) * C(2n, n) * (n!)^2 ≥ 4^n * (n!)^2!
  have hfac_eq : fact (2 * n + 1) = (2 * n + 1) * choose (2 * n) n * (fact n * fact n) := by
    have hch := choose_mul_fact (n := 2 * n) (k := n) (by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at hch
    rw [fact, ← hch]; grind
  have hden_ge : 4 ^ n * (fact n * fact n) ≤ fact (2 * n + 1) := by
    rw [hfac_eq]
    exact Nat.mul_le_mul_right _ (pow4_le_central_choose n)
  have hden_rat : ((4 ^ n : Nat) : Rat) * ((fact n : Rat) * (fact n : Rat)) ≤
      (fact (2 * n + 1) : Rat) := by
    have h := (rat_natCast_le _ _).mpr hden_ge
    simpa only [Rat.natCast_mul] using h
  have h4n_pos : (0 : Rat) < ((4 ^ n : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by omega))
  have hfn_pos : (0 : Rat) < (fact n : Rat) * (fact n : Rat) :=
    Rat.mul_pos (rat_natCast_pos (fact_pos n)) (rat_natCast_pos (fact_pos n))
  have hq_le : ((fact n : Rat) * (fact n : Rat)) / (fact (2 * n + 1) : Rat) ≤
      (1 : Rat) / ((4 ^ n : Nat) : Rat) := by
    have h1 := rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ (fact n : Rat) * (fact n : Rat))
      (Rat.mul_pos h4n_pos hfn_pos) hden_rat
    have hsimp : ((fact n : Rat) * (fact n : Rat)) / (((4 ^ n : Nat) : Rat) * ((fact n : Rat) * (fact n : Rat))) =
        (1 : Rat) / ((4 ^ n : Nat) : Rat) := by
      have hfn_ne : (fact n : Rat) * (fact n : Rat) ≠ 0 := by grind
      have h4_ne : ((4 ^ n : Nat) : Rat) ≠ 0 := by grind
      grind
    rw [hsimp] at h1
    exact h1
  have hq_nn : (0 : Rat) ≤ ((fact n : Rat) * (fact n : Rat)) / (fact (2 * n + 1) : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (by have := Rat.inv_pos.mpr (rat_natCast_pos (fact_pos (2 * n + 1))); grind)
  have hinv4_nn : (0 : Rat) ≤ (1 : Rat) / ((4 ^ n : Nat) : Rat) := by
    rw [Rat.div_def, Rat.one_mul]; have := Rat.inv_pos.mpr h4n_pos; grind
  have hsq : (((fact n : Rat) * (fact n : Rat)) / (fact (2 * n + 1) : Rat)) *
      (((fact n : Rat) * (fact n : Rat)) / (fact (2 * n + 1) : Rat)) ≤
      ((1 : Rat) / ((4 ^ n : Nat) : Rat)) * ((1 : Rat) / ((4 ^ n : Nat) : Rat)) :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hq_le hq_nn) (Rat.mul_le_mul_of_nonneg_right hq_le hinv4_nn)
  have h16 : ((4 ^ n : Nat) : Rat) * ((4 ^ n : Nat) : Rat) = ((16 ^ n : Nat) : Rat) := by
    rw [← Rat.natCast_mul, ← Nat.mul_pow]
  have hrhs : ((1 : Rat) / ((4 ^ n : Nat) : Rat)) * ((1 : Rat) / ((4 ^ n : Nat) : Rat)) =
      (1 : Rat) / ((16 ^ n : Nat) : Rat) := by
    rw [← h16]; grind
  unfold RTerm
  simp only [Nat.add_zero]
  rw [← hrhs]
  exact hsq

/-- Monotonicity of positive terms of `S_n`: `t_{n, m+1} ≤ t_{n, m}` for ALL `n, m`,
and at `m = 0`: `t_{n, 1} ≤ (1 / 4) * t_{n, 0}`! -/
theorem SPartial_term_ratio_eq (n m : Nat) :
    RTerm n (m + 1) =
      ((((n + m + 1 : Nat) : Rat) / ((2 * n + m + 2 : Nat) : Rat)) *
       (((n + m + 1 : Nat) : Rat) / ((2 * n + m + 2 : Nat) : Rat))) * RTerm n m := by
  have hratio_base : ((fact (n + (m + 1)) : Rat) * (fact n : Rat) / (fact (2 * n + (m + 1) + 1) : Rat)) =
      (((n + m + 1 : Nat) : Rat) / ((2 * n + m + 2 : Nat) : Rat)) *
      ((fact (n + m) : Rat) * (fact n : Rat) / (fact (2 * n + m + 1) : Rat)) := by
    have hf1 : (fact (n + (m + 1)) : Rat) = ((n + m + 1 : Nat) : Rat) * (fact (n + m) : Rat) := by
      rw [show n + (m + 1) = (n + m) + 1 by omega, fact, Rat.natCast_mul]
    have hf2 : (fact (2 * n + (m + 1) + 1) : Rat) = ((2 * n + m + 2 : Nat) : Rat) * (fact (2 * n + m + 1) : Rat) := by
      rw [show 2 * n + (m + 1) + 1 = (2 * n + m + 1) + 1 by omega, fact, Rat.natCast_mul]
    have hne1 : (fact (2 * n + m + 1) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos _)
    have hne2 : ((2 * n + m + 2 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    rw [hf1, hf2]; grind
  unfold RTerm; dsimp only; rw [hratio_base]; grind

theorem SPartial_term_dec (n m : Nat) :
    RTerm n (m + 1) / (fact (m + 1) : Rat) ≤ RTerm n m / (fact m : Rat) := by
  have hle1 : ((n + m + 1 : Nat) : Rat) / ((2 * n + m + 2 : Nat) : Rat) ≤ 1 := by
    have hpos : (0 : Rat) < ((2 * n + m + 2 : Nat) : Rat) := rat_natCast_pos (by omega)
    have hnum : ((n + m + 1 : Nat) : Rat) ≤ ((2 * n + m + 2 : Nat) : Rat) :=
      (rat_natCast_le _ _).mpr (by omega)
    have hdiv := rat_div_le_div_of_pos_right hnum hpos
    have hself : ((2 * n + m + 2 : Nat) : Rat) / ((2 * n + m + 2 : Nat) : Rat) = 1 := by grind
    rw [hself] at hdiv; exact hdiv
  have hnn : (0 : Rat) ≤ ((n + m + 1 : Nat) : Rat) / ((2 * n + m + 2 : Nat) : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (rat_natCast_nonneg _)
      (by have := Rat.inv_pos.mpr (rat_natCast_pos (by omega : 0 < 2 * n + m + 2)); grind)
  have hsq : (((n + m + 1 : Nat) : Rat) / ((2 * n + m + 2 : Nat) : Rat)) *
      (((n + m + 1 : Nat) : Rat) / ((2 * n + m + 2 : Nat) : Rat)) ≤ 1 := by
    have h := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hle1 hnn)
      (Rat.mul_le_mul_of_nonneg_right hle1 (by grind : (0 : Rat) ≤ 1))
    grind
  have hRT_le : RTerm n (m + 1) ≤ RTerm n m := by
    rw [SPartial_term_ratio_eq n m]
    have hnn_RT : 0 ≤ RTerm n m := Rat.le_of_lt (RTerm_pos n m)
    have h := Rat.mul_le_mul_of_nonneg_right hsq hnn_RT
    grind
  have hfm_le : (fact m : Rat) ≤ (fact (m + 1) : Rat) := by
    apply (rat_natCast_le _ _).mpr
    rw [fact]; calc fact m = 1 * fact m := (Nat.one_mul _).symm
      _ ≤ (m + 1) * fact m := Nat.mul_le_mul_right _ (Nat.succ_pos m)
  exact Rat.le_trans
    (rat_div_le_div_of_nonneg_left (by have := RTerm_pos n (m + 1); grind)
      (rat_natCast_pos (fact_pos m)) hfm_le)
    (rat_div_le_div_of_pos_right hRT_le (rat_natCast_pos (fact_pos m)))

theorem SPartial_term_one_le_quarter (n : Nat) :
    RTerm n 1 / (fact 1 : Rat) ≤ ((1 : Rat) / 4) * (RTerm n 0 / (fact 0 : Rat)) := by
  have hratio := SPartial_term_ratio_eq n 0
  have hhalf : ((n + 0 + 1 : Nat) : Rat) / ((2 * n + 0 + 2 : Nat) : Rat) = (1 : Rat) / 2 := by
    have h2 : ((2 * n + 0 + 2 : Nat) : Rat) = 2 * ((n + 0 + 1 : Nat) : Rat) := by
      have : 2 * n + 0 + 2 = 2 * (n + 0 + 1) := by omega
      rw [this, Rat.natCast_mul]; rfl
    have hne : ((n + 0 + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    rw [h2]; grind
  rw [hhalf] at hratio
  have h1 : (fact 1 : Rat) = 1 := rfl
  have h0 : (fact 0 : Rat) = 1 := rfl
  rw [hratio, h1, h0]; grind

/-- **Sharp Two-Sided Bounds on `SPartial n M`** (for ALL `n ≥ 0, M ≥ 1`):
`(3 / 4) * RTerm n 0 ≤ SPartial n M ≤ 1 / 16^n`. -/
theorem SPartial_bounds (n M : Nat) (hM : 1 ≤ M) :
    ((3 : Rat) / 4) * RTerm n 0 ≤ SPartial n M ∧ SPartial n M ≤ (1 : Rat) / ((16 ^ n : Nat) : Rat) := by
  let t : Nat → Rat := fun m => RTerm n m / (fact m : Rat)
  have hnn : ∀ m, 0 ≤ t m := by
    intro m; dsimp only [t]
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by have := RTerm_pos n m; grind)
      (by have := Rat.inv_pos.mpr (rat_natCast_pos (fact_pos m)); grind)
  have hdec : ∀ m, t (m + 1) ≤ t m := fun m => SPartial_term_dec n m
  have heq : SPartial n M = sumUpto M (fun m => signPow m * t m) := by
    unfold SPartial; apply sumUpto_congr; intro m _; dsimp only [t]; grind
  have ht0 : t 0 = RTerm n 0 := by
    dsimp only [t]; change RTerm n 0 / (1 : Rat) = RTerm n 0; grind
  constructor
  · rw [heq]
    have hge := alternating_sum_ge_two t hnn hdec M hM
    have h1 : t 1 ≤ ((1 : Rat) / 4) * t 0 := SPartial_term_one_le_quarter n
    rw [ht0] at hge h1
    grind
  · rw [heq]
    have hle := alternating_sum_le_head t hnn hdec M
    rw [ht0] at hle
    exact Rat.le_trans hle (RTerm_zero_le_inv_pow16 n)

/-! ### Section 3: Elementary Growth Bounds on `qApt n` and `ratAbs (pApt n)` -/

/-- Pure-`Rat` binomial theorem: `(a + b)^m = ∑_{k=0}^m C(m, k) a^k b^{m-k}`. -/
def powRat (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => powRat x n * x

theorem powRat_natCast (a n : Nat) : powRat (a : Rat) n = ((a ^ n : Nat) : Rat) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [powRat, ih, Nat.pow_succ, Rat.natCast_mul]

theorem powRat_add (x : Rat) (a b : Nat) : powRat x (a + b) = powRat x a * powRat x b := by
  induction b with
  | zero => simp [powRat]
  | succ b ih => rw [Nat.add_succ, powRat, ih, powRat]; grind

theorem powRat_nonneg {x : Rat} (hx : 0 ≤ x) (n : Nat) : 0 ≤ powRat x n := by
  induction n with
  | zero => change (0 : Rat) ≤ 1; decide
  | succ n ih => exact Rat.mul_nonneg ih hx

/-- Binomial expansion `(x + 1)^m = ∑_{k=0}^m C(m, k) x^k`. -/
theorem add_one_powRat (x : Rat) (m : Nat) :
    powRat (x + 1) m = sumUpto m (fun k => (choose m k : Rat) * powRat x k) := by
  induction m with
  | zero =>
    simp only [powRat, sumUpto, choose]
    change (1 : Rat) = (1 : Rat) * (1 : Rat)
    grind
  | succ m ih =>
    rw [powRat, ih]
    have hdist : sumUpto m (fun k => (choose m k : Rat) * powRat x k) * (x + 1) =
        sumUpto m (fun k => (choose m k : Rat) * powRat x (k + 1)) +
        sumUpto m (fun k => (choose m k : Rat) * powRat x k) := by
      have h1 : sumUpto m (fun k => (choose m k : Rat) * powRat x k) * (x + 1) =
          sumUpto m (fun k => (choose m k : Rat) * powRat x k) * x +
          sumUpto m (fun k => (choose m k : Rat) * powRat x k) := by grind
      rw [h1, ← sumUpto_mul_right]
      congr 1
      apply sumUpto_congr; intro k _; simp only [powRat]; grind
    rw [hdist]
    -- Split RHS at k = 0 and use choose (m + 1) (k + 1) = choose m k + choose m (k + 1)!
    rw [sumUpto_succ_shift]
    have h0 : (choose (m + 1) 0 : Rat) * powRat x 0 = (choose m 0 : Rat) * powRat x 0 := by
      simp [choose]
    have hpart2 : sumUpto m (fun k => (choose m k : Rat) * powRat x k) =
        (choose m 0 : Rat) * powRat x 0 + sumUpto m (fun k => (choose m (k + 1) : Rat) * powRat x (k + 1)) := by
      have hlast : (choose m (m + 1) : Rat) * powRat x (m + 1) = 0 := by
        rw [choose_eq_zero_of_lt (by omega : m < m + 1)]
        change (0 : Rat) * powRat x (m + 1) = 0; grind
      have hfull : sumUpto (m + 1) (fun k => (choose m k : Rat) * powRat x k) =
          sumUpto m (fun k => (choose m k : Rat) * powRat x k) := by
        simp only [sumUpto, hlast]; grind
      rw [← hfull, sumUpto_succ_shift]
    rw [h0, hpart2]
    have hcomb : sumUpto m (fun k => (choose (m + 1) (k + 1) : Rat) * powRat x (k + 1)) =
        sumUpto m (fun k => (choose m k : Rat) * powRat x (k + 1)) +
        sumUpto m (fun k => (choose m (k + 1) : Rat) * powRat x (k + 1)) := by
      rw [← sumUpto_add]
      apply sumUpto_congr; intro k _
      have hch : (choose (m + 1) (k + 1) : Rat) = (choose m k : Rat) + (choose m (k + 1) : Rat) := by
        simp only [choose, Rat.natCast_add]
      rw [hch]; grind
    rw [hcomb]; grind

/-- Base bound: `∑_{m=0}^N 1 / m! ≤ 3` for ALL `N ∈ ℕ`. -/
theorem sum_inv_fact_le_three (N : Nat) :
    sumUpto N (fun m => (1 : Rat) / (fact m : Rat)) ≤ 3 := by
  -- Prove `sumUpto (k + 1) (1/m!) ≤ 3 - 1 / 2^k` for all `k` (via `2^k ≤ (k+1)!`)!
  have h2pow_le_fact : ∀ k : Nat, 2 ^ k ≤ fact (k + 1) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ, fact, Nat.mul_comm (2 ^ k) 2]
      exact Nat.mul_le_mul (by omega : 2 ≤ k + 2) ih
  have hstrong : ∀ k : Nat,
      sumUpto (k + 1) (fun m => (1 : Rat) / (fact m : Rat)) ≤ 3 - (1 : Rat) / ((2 ^ k : Nat) : Rat) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.zero_add, sumUpto, fact, Nat.pow_zero]
      change (1 : Rat) / (1 : Rat) + (1 : Rat) / (1 : Rat) ≤ 3 - (1 : Rat) / (1 : Rat)
      grind
    | succ k ih =>
      simp only [sumUpto]
      have hle : (1 : Rat) / (fact (k + 2) : Rat) ≤ (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) :=
        rat_div_le_div_of_nonneg_left (by grind)
          (rat_natCast_pos (Nat.pow_pos (by omega)))
          ((rat_natCast_le _ _).mpr (h2pow_le_fact (k + 1)))
      have h2eq : ((2 ^ (k + 1) : Nat) : Rat) = 2 * ((2 ^ k : Nat) : Rat) := by
        rw [Nat.pow_succ, Rat.natCast_mul]; grind
      have h2pos : ((2 ^ k : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.pow_pos (by omega))
      have hhalf : (1 : Rat) / ((2 ^ k : Nat) : Rat) - (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) =
          (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) := by
        rw [h2eq]; grind
      have hadd_le : sumUpto (k + 1) (fun m => (1 : Rat) / (fact m : Rat)) + (1 : Rat) / (fact (k + 2) : Rat) ≤
          (3 - (1 : Rat) / ((2 ^ k : Nat) : Rat)) + (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) := by grind
      have hrhs_eq : (3 - (1 : Rat) / ((2 ^ k : Nat) : Rat)) + (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) =
          3 - (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) := by
        rw [← hhalf]; grind
      exact Rat.le_trans hadd_le (by rw [hrhs_eq]; exact Rat.le_refl)
  cases N with
  | zero =>
    simp only [sumUpto, fact]
    change (1 : Rat) / (1 : Rat) ≤ 3; grind
  | succ k =>
    have h1 := hstrong k
    have hpos : (0 : Rat) < (1 : Rat) / ((2 ^ k : Nat) : Rat) := by
      rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (rat_natCast_pos (Nat.pow_pos (by omega)))
    grind

/-- **Pure-`Rat` Exponential Partial-Sum Bound**:
`∑_{m=0}^N r^m / m! ≤ 3^r` for ALL `r, N ∈ ℕ`! -/
theorem exp_partial_le_pow_three (r N : Nat) :
    sumUpto N (fun m => ((r ^ m : Nat) : Rat) / (fact m : Rat)) ≤ ((3 ^ r : Nat) : Rat) := by
  induction r with
  | zero =>
    cases N with
    | zero =>
      simp only [Nat.pow_zero, sumUpto, fact]
      change (1 : Rat) / (1 : Rat) ≤ (1 : Rat); grind
    | succ N' =>
      rw [sumUpto_succ_shift]
      have htail : sumUpto N' (fun k => ((0 ^ (k + 1) : Nat) : Rat) / (fact (k + 1) : Rat)) = 0 := by
        have hc : ∀ k, k ≤ N' → ((0 ^ (k + 1) : Nat) : Rat) / (fact (k + 1) : Rat) = 0 := by
          intro k _; rw [Nat.zero_pow (Nat.succ_pos k)]
          change (0 : Rat) / (fact (k + 1) : Rat) = 0; grind
        rw [sumUpto_congr hc, sumUpto_zero_fn]
      rw [htail]
      simp only [Nat.pow_zero, fact]
      change (1 : Rat) / (1 : Rat) + 0 ≤ (1 : Rat); grind
  | succ r ih =>
    -- Bound ∑_{m=0}^N ∑_{k=0}^m f(k) g(m - k) ≤ (∑_{k=0}^N f(k)) * (∑_{j=0}^N g(j))!
    let f : Nat → Rat := fun k => ((r ^ k : Nat) : Rat) / (fact k : Rat)
    let g : Nat → Rat := fun j => (1 : Rat) / (fact j : Rat)
    have hf_nn : ∀ k, 0 ≤ f k := by
      intro k; dsimp only [f]; rw [Rat.div_def]
      exact Rat.mul_nonneg (rat_natCast_nonneg _)
        (by have := Rat.inv_pos.mpr (rat_natCast_pos (fact_pos k)); grind)
    have hg_nn : ∀ j, 0 ≤ g j := by
      intro j; dsimp only [g]; rw [Rat.div_def, Rat.one_mul]
      have := Rat.inv_pos.mpr (rat_natCast_pos (fact_pos j)); grind
    have hdiag : sumUpto N (fun m => sumUpto m (fun k => f k * g (m - k))) ≤
        sumUpto N f * sumUpto N g := by
      have hext : sumUpto N (fun m => sumUpto m (fun k => f k * g (m - k))) =
          sumUpto N (fun m => sumUpto N (fun k => if k ≤ m then f k * g (m - k) else 0)) := by
        apply sumUpto_congr; intro m hm
        suffices ∀ M, m ≤ M → sumUpto M (fun k => if k ≤ m then f k * g (m - k) else 0) =
            sumUpto m (fun k => f k * g (m - k)) from (this N hm).symm
        intro M
        induction M with
        | zero =>
          intro h0; have : m = 0 := by omega
          subst this; simp [sumUpto]
        | succ M ihM =>
          intro hmM
          by_cases heq : m = M + 1
          · subst heq
            apply sumUpto_congr; intro k hk; simp [hk]
          · simp only [sumUpto]
            have hnot : ¬ (M + 1 ≤ m) := by omega
            simp only [hnot, ite_false, ihM (by omega)]; grind
      rw [hext, sumUpto_swap]
      have hprod : sumUpto N f * sumUpto N g = sumUpto N (fun k => f k * sumUpto N g) := by
        rw [← sumUpto_mul_right]
      rw [hprod]
      apply sumUpto_le; intro k hk
      have hfac : sumUpto N (fun m => if k ≤ m then f k * g (m - k) else 0) =
          f k * sumUpto N (fun m => if k ≤ m then g (m - k) else 0) := by
        rw [← sumUpto_mul_left]
        apply sumUpto_congr; intro m _
        by_cases hkm : k ≤ m <;> simp [hkm]
      rw [hfac]
      apply Rat.mul_le_mul_of_nonneg_left _ (hf_nn k)
      have htrunc : ∀ M, k ≤ M →
          sumUpto M (fun m => if k ≤ m then g (m - k) else 0) = sumUpto (M - k) g := by
        intro M
        induction M with
        | zero =>
          intro h0; have : k = 0 := by omega
          subst this; simp [sumUpto]
        | succ M ihM =>
          intro hkM
          by_cases heq : k = M + 1
          · subst heq
            simp only [sumUpto, Nat.sub_self]
            have hite : (if M + 1 ≤ M + 1 then g 0 else 0) = g 0 := by simp
            rw [hite]
            have hz : sumUpto M (fun m => if M + 1 ≤ m then g (m - (M + 1)) else 0) = 0 := by
              have hc : ∀ m, m ≤ M → (if M + 1 ≤ m then g (m - (M + 1)) else 0) = 0 := by
                intro m hm
                have hnot : ¬ (M + 1 ≤ m) := by omega
                simp [hnot]
              rw [sumUpto_congr hc, sumUpto_zero_fn]
            rw [hz]; grind
          · have hsub : M + 1 - k = (M - k) + 1 := by omega
            simp only [sumUpto, hkM, ite_true, ihM (by omega), hsub]
      rw [htrunc N hk]
      have hmono : ∀ a b, a ≤ b → sumUpto a g ≤ sumUpto b g := by
        intro a b hab
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0; exact Rat.le_refl
        | succ b ihb =>
          by_cases heq : a = b + 1
          · subst heq; exact Rat.le_refl
          · have h1 := ihb (by omega)
            have h2 := hg_nn (b + 1)
            simp only [sumUpto]; grind
      exact hmono (N - k) N (Nat.sub_le N k)
    have hstep : sumUpto N (fun m => (((r + 1) ^ m : Nat) : Rat) / (fact m : Rat)) =
        sumUpto N (fun m => sumUpto m (fun k => f k * g (m - k))) := by
      apply sumUpto_congr; intro m _
      have hpow := add_one_powRat (r : Rat) m
      rw [show (r : Rat) + 1 = ((r + 1 : Nat) : Rat) by rw [Rat.natCast_add]; rfl,
          powRat_natCast] at hpow
      rw [hpow]
      have hdiv_sum : sumUpto m (fun k => (choose m k : Rat) * powRat (r : Rat) k) / (fact m : Rat) =
          sumUpto m (fun k => (choose m k : Rat) * ((r ^ k : Nat) : Rat) / (fact m : Rat)) := by
        have h1 := sumUpto_mul_right m ((fact m : Rat)⁻¹) (fun k => (choose m k : Rat) * powRat (r : Rat) k)
        rw [Rat.div_def, ← h1]
        apply sumUpto_congr; intro k _; rw [powRat_natCast, Rat.div_def]
      rw [hdiv_sum]
      apply sumUpto_congr; intro k hk
      have hch := choose_mul_fact hk
      have hch_r : (choose m k : Rat) * (fact k : Rat) * (fact (m - k) : Rat) = (fact m : Rat) := by
        have := congrArg (fun t : Nat => (t : Rat)) hch
        simpa only [Rat.natCast_mul] using this
      have hfm : (fact m : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos m)
      have hfk : (fact k : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos k)
      have hfmk : (fact (m - k) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos (m - k))
      dsimp only [f, g]; rw [← hch_r]; grind
    rw [hstep]
    have h3r : sumUpto N f ≤ ((3 ^ r : Nat) : Rat) := ih
    have h3_1 : sumUpto N g ≤ 3 := sum_inv_fact_le_three N
    have hsf_nn : 0 ≤ sumUpto N f := by
      rw [← sumUpto_zero_fn N]; exact sumUpto_le (fun k _ => hf_nn k)
    have hprod_le : sumUpto N f * sumUpto N g ≤ ((3 ^ r : Nat) : Rat) * 3 :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h3_1 hsf_nn)
        (Rat.mul_le_mul_of_nonneg_right h3r (by grind : (0 : Rat) ≤ 3))
    have h3pow : ((3 ^ (r + 1) : Nat) : Rat) = ((3 ^ r : Nat) : Rat) * 3 := by
      rw [Nat.pow_succ, Rat.natCast_mul]; rfl
    rw [h3pow]
    exact Rat.le_trans hdiag hprod_le

/-- Pure-`Nat` binomial inequality: `choose (2 * j) j ≤ 4 ^ j` (from `choose_pow_le_add_pow 1 1 j j`!). -/
theorem central_choose_le_pow4 (j : Nat) : choose (2 * j) j ≤ 4 ^ j := by
  have h := choose_pow_le_add_pow 1 1 j j
  simp only [Nat.one_pow, Nat.mul_one] at h
  have h1 : j + j = 2 * j := by omega
  have h2 : (1 + 1) ^ (2 * j) = 4 ^ j := by
    have : 1 + 1 = 2 := by omega
    rw [this, Nat.pow_mul]
  rw [h1, h2] at h
  exact h

/-- Key term bound for `qApt n`:
`C(n, j)^2 * (2n - j)! * (2j)! ≤ (2n)! * (2n)^j` for ALL `j ≤ n`! -/
theorem qApt_term_nat_bound (n j : Nat) (hj : j ≤ n) :
    choose n j * choose n j * fact (2 * n - j) * fact (2 * j) ≤ fact (2 * n) * (2 * n) ^ j := by
  -- Step 1: C(n, j) * j! ≤ n^j (product of j factors ≤ n)
  have hfall : ∀ k, k ≤ n → choose n k * fact k ≤ n ^ k := by
    intro k hk
    induction k with
    | zero => simp [choose, fact]
    | succ k ihk =>
      have h1 := choose_mul_fact (n := n) (k := k + 1) hk
      have h2 := choose_mul_fact (n := n) (k := k) (by omega)
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hstep : choose n (k + 1) * fact (k + 1) = (n - k) * (choose n k * fact k) := by
        have hmul : (choose n (k + 1) * fact (k + 1)) * fact (n - (k + 1)) =
            ((n - k) * (choose n k * fact k)) * fact (n - (k + 1)) := by
          rw [h1]
          calc fact n = choose n k * fact k * fact (n - k) := h2.symm
            _ = choose n k * fact k * ((n - k) * fact (n - (k + 1))) := by rw [hsub, fact, ← hsub]
            _ = ((n - k) * (choose n k * fact k)) * fact (n - (k + 1)) := by grind
        exact Nat.eq_of_mul_eq_mul_right (fact_pos (n - (k + 1))) hmul
      rw [hstep, Nat.pow_succ, Nat.mul_comm (n ^ k) n]
      exact Nat.mul_le_mul (by omega : n - k ≤ n) (ihk (by omega))
  -- Step 2: 2^j * (choose n j * fact j) * fact (2n - j) ≤ fact (2n)!
  -- Proof by induction on j ≤ n: each step multiplies LHS by 2*(n - k) ≤ 2n - k!
  have hhalf : ∀ k, k ≤ n → 2 ^ k * (choose n k * fact k) * fact (2 * n - k) ≤ fact (2 * n) := by
    intro k hk
    induction k with
    | zero => simp [choose, fact]
    | succ k ihk =>
      have h1 := choose_mul_fact (n := n) (k := k + 1) hk
      have h2 := choose_mul_fact (n := n) (k := k) (by omega)
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hstep : choose n (k + 1) * fact (k + 1) = (n - k) * (choose n k * fact k) := by
        have hmul : (choose n (k + 1) * fact (k + 1)) * fact (n - (k + 1)) =
            ((n - k) * (choose n k * fact k)) * fact (n - (k + 1)) := by
          rw [h1]
          calc fact n = choose n k * fact k * fact (n - k) := h2.symm
            _ = choose n k * fact k * ((n - k) * fact (n - (k + 1))) := by rw [hsub, fact, ← hsub]
            _ = ((n - k) * (choose n k * fact k)) * fact (n - (k + 1)) := by grind
        exact Nat.eq_of_mul_eq_mul_right (fact_pos (n - (k + 1))) hmul
      have h2n_sub : 2 * n - k = (2 * n - (k + 1)) + 1 := by omega
      have h2n_fac : fact (2 * n - k) = (2 * n - k) * fact (2 * n - (k + 1)) := by
        rw [h2n_sub, fact, ← h2n_sub]
      have hineq : 2 * (n - k) ≤ 2 * n - k := by omega
      calc 2 ^ (k + 1) * (choose n (k + 1) * fact (k + 1)) * fact (2 * n - (k + 1))
          = (2 * (n - k)) * (2 ^ k * (choose n k * fact k) * fact (2 * n - (k + 1))) := by
              rw [Nat.pow_succ, hstep]; grind
        _ ≤ (2 * n - k) * (2 ^ k * (choose n k * fact k) * fact (2 * n - (k + 1))) :=
              Nat.mul_le_mul_right _ hineq
        _ = 2 ^ k * (choose n k * fact k) * ((2 * n - k) * fact (2 * n - (k + 1))) := by grind
        _ = 2 ^ k * (choose n k * fact k) * fact (2 * n - k) := by rw [h2n_fac]
        _ ≤ fact (2 * n) := ihk (by omega)
  -- Step 3: fact (2 * j) = choose (2 * j) j * fact j * fact j ≤ 4^j * fact j * fact j!
  have h2j : fact (2 * j) ≤ 4 ^ j * (fact j * fact j) := by
    have hch := choose_mul_fact (n := 2 * j) (k := j) (by omega)
    have hs : 2 * j - j = j := by omega
    rw [hs] at hch
    rw [← hch]
    calc choose (2 * j) j * fact j * fact j
        = choose (2 * j) j * (fact j * fact j) := by grind
      _ ≤ 4 ^ j * (fact j * fact j) := Nat.mul_le_mul_right _ (central_choose_le_pow4 j)
  -- Combine Steps 1, 2, 3!
  have h4eq : 4 ^ j = 2 ^ j * 2 ^ j := by rw [← Nat.mul_pow]
  have h2n_pow : 2 ^ j * n ^ j = (2 * n) ^ j := by rw [← Nat.mul_pow]
  calc choose n j * choose n j * fact (2 * n - j) * fact (2 * j)
      ≤ choose n j * choose n j * fact (2 * n - j) * (4 ^ j * (fact j * fact j)) :=
          Nat.mul_le_mul_left _ h2j
    _ = (2 ^ j * (choose n j * fact j) * fact (2 * n - j)) * (2 ^ j * (choose n j * fact j)) := by
          rw [h4eq]; grind
    _ ≤ fact (2 * n) * (2 ^ j * n ^ j) :=
          Nat.mul_le_mul (hhalf j hj) (Nat.mul_le_mul_left _ (hfall j hj))
    _ = fact (2 * n) * (2 * n) ^ j := by rw [h2n_pow]

theorem qApt_nonneg (n : Nat) : 0 ≤ qApt n := by
  unfold qApt
  rw [← sumUpto_zero_fn n]
  apply sumUpto_le; intro k _
  have hbe : bEin (n + 1 + k) = (fact (n + k) : Int) := by
    rw [show n + 1 + k = (n + k) + 1 by omega]; exact bEin_eq_fact (n + k)
  rw [hbe]; unfold aCoeff
  change (0 : Rat) ≤ (choose n k : Rat) * (choose n k : Rat) * (fact (n + k) : Rat)
  exact Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _))
    (rat_natCast_nonneg _)

/-- **Elementary Growth Bound on `qApt n`** (for ALL `n ∈ ℕ`):
`qApt n ≤ 3^13 * (2n)! * 3^(n / 24)`! -/
theorem qApt_le (n : Nat) :
    qApt n ≤ ((3 ^ 13 : Nat) : Rat) * (fact (2 * n) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) := by
  let r := n / 24 + 13
  -- Crucial pure-Nat inequality: `2 * n ≤ r * r`!
  -- Check: `n ≤ 24 * (n / 24) + 23`, and `(a + 13)^2 = a^2 + 26a + 169 ≥ 48a + 46` because `(a - 11)^2 + 2 ≥ 0`!!
  have h2n_le_r2 : 2 * n ≤ r * r := by
    let a := n / 24
    have h2n_le : 2 * n ≤ 48 * a + 46 := by omega
    have hsq : 48 * a + 46 ≤ (a + 13) * (a + 13) := by
      have h1 : (a + 13) * (a + 13) = 48 * a + 46 + (if 11 ≤ a then (a - 11) * (a - 11) else (11 - a) * (11 - a)) + 2 := by
        by_cases h : 11 ≤ a
        · simp only [h, ite_true]
          have ha : a = 11 + (a - 11) := by omega
          conv => lhs; rw [ha]
          grind
        · simp only [h, ite_false]
          have ha : 11 = a + (11 - a) := by omega
          grind
      omega
    exact Nat.le_trans h2n_le hsq
  -- Reverse index in qApt n: let j = n - k!
  have hrev : qApt n = sumUpto n (fun j => aCoeff n j * (fact (2 * n - j) : Rat)) := by
    unfold qApt
    rw [← sumUpto_rev n]
    apply sumUpto_congr; intro j hj
    have hbe : bEin (n + 1 + (n - j)) = (fact (2 * n - j) : Int) := by
      rw [show n + 1 + (n - j) = (2 * n - j) + 1 by omega]
      exact bEin_eq_fact (2 * n - j)
    rw [hbe]; unfold aCoeff
    rw [choose_symm hj]
    rfl
  rw [hrev]
  -- Bound each term by `(2n)! * r^(2j) / (2j)!`!
  have hterm_le : ∀ j, j ≤ n →
      aCoeff n j * (fact (2 * n - j) : Rat) ≤
      (fact (2 * n) : Rat) * (((r ^ (2 * j) : Nat) : Rat) / (fact (2 * j) : Rat)) := by
    intro j hj
    have h1 := qApt_term_nat_bound n j hj
    have hpow : (2 * n) ^ j ≤ r ^ (2 * j) := by
      calc (2 * n) ^ j ≤ (r * r) ^ j := Nat.pow_le_pow_left h2n_le_r2 j
        _ = (r ^ 2) ^ j := by rw [Nat.pow_two]
        _ = r ^ (2 * j) := (Nat.pow_mul r 2 j).symm
    have hnat : choose n j * choose n j * fact (2 * n - j) * fact (2 * j) ≤
        fact (2 * n) * r ^ (2 * j) :=
      Nat.le_trans h1 (Nat.mul_le_mul_left _ hpow)
    have hrat : (choose n j : Rat) * (choose n j : Rat) * (fact (2 * n - j) : Rat) * (fact (2 * j) : Rat) ≤
        (fact (2 * n) : Rat) * ((r ^ (2 * j) : Nat) : Rat) := by
      have h := (rat_natCast_le _ _).mpr hnat
      simpa only [Rat.natCast_mul] using h
    have hdiv := rat_div_le_div_of_pos_right hrat (rat_natCast_pos (fact_pos (2 * j)))
    have hf2j_ne : (fact (2 * j) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos (2 * j))
    unfold aCoeff
    have hlhs : (choose n j : Rat) * (choose n j : Rat) * (fact (2 * n - j) : Rat) * (fact (2 * j) : Rat) /
        (fact (2 * j) : Rat) = (choose n j : Rat) * (choose n j : Rat) * (fact (2 * n - j) : Rat) := by grind
    have hrhs : (fact (2 * n) : Rat) * ((r ^ (2 * j) : Nat) : Rat) / (fact (2 * j) : Rat) =
        (fact (2 * n) : Rat) * (((r ^ (2 * j) : Nat) : Rat) / (fact (2 * j) : Rat)) := by grind
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  have hsum_le : sumUpto n (fun j => aCoeff n j * (fact (2 * n - j) : Rat)) ≤
      (fact (2 * n) : Rat) * sumUpto n (fun j => ((r ^ (2 * j) : Nat) : Rat) / (fact (2 * j) : Rat)) := by
    rw [← sumUpto_mul_left]
    exact sumUpto_le hterm_le
  -- Bound the even-index sum by the full sum up to `2 * n`!
  have heven_le_all : ∀ m : Nat,
      sumUpto m (fun j => ((r ^ (2 * j) : Nat) : Rat) / (fact (2 * j) : Rat)) ≤
      sumUpto (2 * m) (fun k => ((r ^ k : Nat) : Rat) / (fact k : Rat)) := by
    intro m
    induction m with
    | zero => exact Rat.le_refl
    | succ k ihk =>
      have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hidx, sumUpto, sumUpto, sumUpto]
      have hnn_odd : (0 : Rat) ≤ ((r ^ (2 * k + 1) : Nat) : Rat) / (fact (2 * k + 1) : Rat) := by
        rw [Rat.div_def]
        have hinv_pos : (0 : Rat) < (fact (2 * k + 1) : Rat)⁻¹ :=
          Rat.inv_pos.mpr (rat_natCast_pos (fact_pos _))
        exact Rat.mul_nonneg (rat_natCast_nonneg _) (by grind)
      rw [← hidx]
      grind
  have heven_le := heven_le_all n
  have hexp := exp_partial_le_pow_three r (2 * n)
  have h3r : ((3 ^ r : Nat) : Rat) = ((3 ^ 13 : Nat) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) := by
    dsimp only [r]
    rw [Nat.pow_add, Rat.natCast_mul, Rat.mul_comm]
  have hcomb : sumUpto n (fun j => ((r ^ (2 * j) : Nat) : Rat) / (fact (2 * j) : Rat)) ≤
      ((3 ^ 13 : Nat) : Rat) * ((3 ^ (n / 24) : Nat) : Rat) := by
    rw [← h3r]; exact Rat.le_trans heven_le hexp
  have hfinal := Rat.le_trans hsum_le
    (Rat.mul_le_mul_of_nonneg_left hcomb (rat_natCast_nonneg (fact (2 * n))))
  grind

theorem harmonicRat_nonneg (k : Nat) : 0 ≤ harmonicRat k := by
  induction k with
  | zero => exact Rat.le_refl
  | succ k ih =>
    simp only [harmonicRat]
    have hp : (0 : Rat) < (1 : Rat) / ((k + 1 : Nat) : Rat) := by
      rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (rat_natCast_pos (Nat.succ_pos k))
    grind

theorem harmonicRat_le (k : Nat) : harmonicRat k ≤ (k : Rat) := by
  induction k with
  | zero => exact Rat.le_refl
  | succ k ih =>
    simp only [harmonicRat]
    have h1 : (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ 1 := by
      have h := rat_div_le_div_of_nonneg_left (by grind : (0 : Rat) ≤ 1)
        (by grind : (0 : Rat) < 1) ((rat_natCast_le 1 (k + 1)).mpr (by omega))
      grind
    have hadd : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [hadd]; grind

/-- **Elementary Growth Bound on `|pApt n|`** (for ALL `n ∈ ℕ`):
`ratAbs (pApt n) ≤ 4 * (2 * n + 1) * qApt n`! -/
theorem ratAbs_pApt_le (n : Nat) :
    ratAbs (pApt n) ≤ (4 * ((2 * n + 1 : Nat) : Rat)) * qApt n := by
  rw [pApt_eq_sum n]
  have htri := ratAbs_sumUpto_le n (fun k =>
    aCoeff n k * (fact (n + k) : Rat) *
      (harmonicRat (n + k) + 2 * harmonicRat (n - k) - 2 * harmonicRat k))
  have hterm : ∀ k, k ≤ n →
      ratAbs (aCoeff n k * (fact (n + k) : Rat) *
        (harmonicRat (n + k) + 2 * harmonicRat (n - k) - 2 * harmonicRat k)) ≤
      (4 * ((2 * n + 1 : Nat) : Rat)) * (aCoeff n k * (bEin (n + 1 + k) : Rat)) := by
    intro k hk
    have hbe : bEin (n + 1 + k) = (fact (n + k) : Int) := by
      rw [show n + 1 + k = (n + k) + 1 by omega]; exact bEin_eq_fact (n + k)
    rw [hbe]
    have hw_nn : 0 ≤ aCoeff n k * (fact (n + k) : Rat) := by
      unfold aCoeff
      exact Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _))
        (rat_natCast_nonneg _)
    rw [ratAbs_mul, ratAbs_of_nonneg hw_nn]
    -- Show `|H_{n+k} + 2 H_{n-k} - 2 H_k| ≤ 4 * (2 * n + 1)`!
    have hH1_nn := harmonicRat_nonneg (n + k)
    have hH2_nn := harmonicRat_nonneg (n - k)
    have hH3_nn := harmonicRat_nonneg k
    have hH1_le : harmonicRat (n + k) ≤ ((2 * n + 1 : Nat) : Rat) :=
      Rat.le_trans (harmonicRat_le (n + k)) ((rat_natCast_le _ _).mpr (by omega))
    have hH2_le : harmonicRat (n - k) ≤ ((2 * n + 1 : Nat) : Rat) :=
      Rat.le_trans (harmonicRat_le (n - k)) ((rat_natCast_le _ _).mpr (by omega))
    have hH3_le : harmonicRat k ≤ ((2 * n + 1 : Nat) : Rat) :=
      Rat.le_trans (harmonicRat_le k) ((rat_natCast_le _ _).mpr (by omega))
    have hH_abs : ratAbs (harmonicRat (n + k) + 2 * harmonicRat (n - k) - 2 * harmonicRat k) ≤
        4 * ((2 * n + 1 : Nat) : Rat) := by
      rw [ratAbs_le_iff]; constructor <;> grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hH_abs hw_nn
    change aCoeff n k * (fact (n + k) : Rat) *
        ratAbs (harmonicRat (n + k) + 2 * harmonicRat (n - k) - 2 * harmonicRat k) ≤
      (4 * ((2 * n + 1 : Nat) : Rat)) * (aCoeff n k * (fact (n + k) : Rat))
    grind
  have hsum := sumUpto_le hterm
  rw [sumUpto_mul_left] at hsum
  exact Rat.le_trans htri hsum

end EulerGamma
