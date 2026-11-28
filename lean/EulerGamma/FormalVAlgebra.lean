import EulerGamma.PartialFractions

/-!
# EulerGamma.FormalVAlgebra

Completely self-contained, zero-`sorry`, zero-custom-axiom Lean 4 proofs of the exact
factorial divisibility of Aptekarev's sequences `(q_n, p_n, r_n)` for ALL `n ∈ ℕ`:

1. `qApt_div_fact_int`: `∃ Z : Int, qApt n = (fact n : Rat) * (Z : Rat)`
2. `pApt_scaled_div_fact_int`: `∃ Z : Int, (lcmUpTo n : Rat) * pApt n = (fact n : Rat) * (Z : Rat)`
3. `rApt_div_fact_int`: `∃ Z : Int, rApt n = (fact n : Rat) * (Z : Rat)`

The proof of `rApt_div_fact_int` uses our **zero-integral formal differential algebra** on
`V = ℚ[x, x⁻¹] ⊕ ℚ[x]·Λ` (with formal derivative `D(Λ) = x⁻¹` and linear functional `ρ`
satisfying `ρ(v) - ρ(D v) = eval1(v)`), bypassing Fubini, contour integrals, Rodrigues
polynomials, and Tulyakov's dense-system recurrence completely!
-/

namespace EulerGamma

/-! ### Section 1: Exact `n!`-Divisibility of `qApt n` and `d_n * pApt n` -/

/-- Convenience helper: a finite sum of `Rat`s, each an integer multiple of `c`, is an integer multiple of `c`. -/
theorem sumUpto_int_mul (n : Nat) (c : Rat) (f : Nat → Rat)
    (h : ∀ k, k ≤ n → ∃ Z : Int, f k = c * (Z : Rat)) :
    ∃ Z : Int, sumUpto n f = c * (Z : Rat) := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    obtain ⟨Z1, hZ1⟩ := ih (fun k hk => h k (by omega))
    obtain ⟨Z2, hZ2⟩ := h (n + 1) (Nat.le_refl _)
    refine ⟨Z1 + Z2, ?_⟩
    simp only [sumUpto, hZ1, hZ2, Rat.intCast_add]
    grind

/-- `fact n ∣ fact (n + k)` witness. -/
theorem fact_add_eq_fact_mul (n k : Nat) :
    ∃ m : Nat, fact (n + k) = fact n * m :=
  fact_dvd_fact (Nat.le_add_right n k)

/-- **Divisibility Theorem 1**: `n! ∣ q_n` for ALL `n ∈ ℕ`. -/
theorem qApt_div_fact_int (n : Nat) :
    ∃ Z : Int, qApt n = (fact n : Rat) * (Z : Rat) := by
  unfold qApt
  apply sumUpto_int_mul
  intro k _
  obtain ⟨m, hm⟩ := fact_add_eq_fact_mul n k
  have hbe : bEin (n + 1 + k) = (fact (n + k) : Int) := by
    rw [show n + 1 + k = (n + k) + 1 by omega]
    exact bEin_eq_fact (n + k)
  refine ⟨((choose n k * choose n k * m : Nat) : Int), ?_⟩
  unfold aCoeff
  rw [hbe]
  have hcast : ((fact (n + k) : Int) : Rat) = (fact n : Rat) * (m : Rat) := by
    change (fact (n + k) : Rat) = (fact n : Rat) * (m : Rat)
    rw [hm, Rat.natCast_mul]
  rw [hcast]
  change (choose n k : Rat) * (choose n k : Rat) * ((fact n : Rat) * (m : Rat)) =
    (fact n : Rat) * ((choose n k * choose n k * m : Nat) : Rat)
  simp only [Rat.natCast_mul]
  grind

/-- If `d` is divisible by `1, ..., m`, then `d * harmonicRat m` is a natural number. -/
theorem mul_harmonicRat_int {d m : Nat} (hd : ∀ j, 1 ≤ j → j ≤ m → j ∣ d) :
    ∃ N : Nat, (d : Rat) * harmonicRat m = (N : Rat) := by
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    change (d : Rat) * (0 : Rat) = (0 : Rat)
    grind
  | succ m ih =>
    obtain ⟨N1, hN1⟩ := ih (fun j h1 h2 => hd j h1 (by omega))
    obtain ⟨q, hq⟩ := hd (m + 1) (by omega) (Nat.le_refl _)
    refine ⟨N1 + q, ?_⟩
    have hq_rat : (d : Rat) * ((1 : Rat) / ((m + 1 : Nat) : Rat)) = (q : Rat) := by
      have hd_rat : (d : Rat) = ((m + 1 : Nat) : Rat) * (q : Rat) := by
        rw [hq, Rat.natCast_mul]
      have hm1 : ((m + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos m)
      rw [hd_rat]; grind
    have hdist : (d : Rat) * (harmonicRat m + 1 / ((m + 1 : Nat) : Rat)) =
        (d : Rat) * harmonicRat m + (d : Rat) * (1 / ((m + 1 : Nat) : Rat)) := by grind
    rw [harmonicRat, hdist, hN1, hq_rat, Rat.natCast_add]

/-- Key harmonic divisibility: `(lcmUpTo n) * (n + k)! * H_{n + k}` is an integer multiple of `n!`. -/
theorem lcm_mul_fact_add_harmonic_div_fact (n k : Nat) :
    ∃ N : Nat, (lcmUpTo n : Rat) * (fact (n + k) : Rat) * harmonicRat (n + k) =
      (fact n : Rat) * (N : Rat) := by
  induction k with
  | zero =>
    obtain ⟨N, hN⟩ := mul_harmonicRat_int (d := lcmUpTo n) (m := n)
      (fun j h1 h2 => dvd_lcmUpTo n j h1 h2)
    refine ⟨N, ?_⟩
    simp only [Nat.add_zero]
    calc (lcmUpTo n : Rat) * (fact n : Rat) * harmonicRat n
        = (fact n : Rat) * ((lcmUpTo n : Rat) * harmonicRat n) := by grind
      _ = (fact n : Rat) * (N : Rat) := by rw [hN]
  | succ k ih =>
    obtain ⟨N1, hN1⟩ := ih
    have hidx : n + (k + 1) = (n + k) + 1 := by omega
    rw [hidx]
    have hfac : (fact ((n + k) + 1) : Rat) = (((n + k) + 1 : Nat) : Rat) * (fact (n + k) : Rat) := by
      simp only [fact, Rat.natCast_mul]
    obtain ⟨m, hm⟩ := fact_add_eq_fact_mul n k
    refine ⟨(n + k + 1) * N1 + lcmUpTo n * m, ?_⟩
    rw [harmonicRat, hfac]
    have hne : (((n + k) + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos _)
    have hsplit : (lcmUpTo n : Rat) * ((((n + k) + 1 : Nat) : Rat) * (fact (n + k) : Rat)) *
        (harmonicRat (n + k) + 1 / (((n + k) + 1 : Nat) : Rat)) =
        (((n + k) + 1 : Nat) : Rat) * ((lcmUpTo n : Rat) * (fact (n + k) : Rat) * harmonicRat (n + k)) +
        (lcmUpTo n : Rat) * (fact (n + k) : Rat) := by grind
    rw [hsplit, hN1]
    have hm_rat : (fact (n + k) : Rat) = (fact n : Rat) * (m : Rat) := by
      rw [hm, Rat.natCast_mul]
    rw [hm_rat]
    simp only [Rat.natCast_add, Rat.natCast_mul]
    grind

/-- Exact simplified formula for `pApt n` using `bConst` and `bCoeff_eq_harmonic`. -/
theorem pApt_eq_sum (n : Nat) :
    pApt n = sumUpto n (fun k =>
      aCoeff n k * (fact (n + k) : Rat) *
        (harmonicRat (n + k) + 2 * harmonicRat (n - k) - 2 * harmonicRat k)) := by
  unfold pApt
  rw [← sumUpto_neg]
  apply sumUpto_congr
  intro k hk
  have hbc : (bConst (n + 1 + k) : Rat) = -((fact (n + k) : Rat) * harmonicRat (n + k)) := by
    rw [show n + 1 + k = (n + k) + 1 by omega]
    exact bConst_eq_neg_fact_harmonic (n + k)
  have hac : (aConst (n + 1 + k) : Rat) = (fact (n + k) : Rat) := by
    rw [show n + 1 + k = (n + k) + 1 by omega, aConst_eq_fact (n + k)]
    rfl
  rw [hbc, hac, bCoeff_eq_harmonic n k hk]
  grind

/-- **Divisibility Theorem 2**: `n! ∣ d_n * p_n` for ALL `n ∈ ℕ`. -/
theorem pApt_scaled_div_fact_int (n : Nat) :
    ∃ Z : Int, (lcmUpTo n : Rat) * pApt n = (fact n : Rat) * (Z : Rat) := by
  rw [pApt_eq_sum n, ← sumUpto_mul_left]
  apply sumUpto_int_mul
  intro k hk
  obtain ⟨N1, hN1⟩ := lcm_mul_fact_add_harmonic_div_fact n k
  obtain ⟨N2, hN2⟩ := mul_harmonicRat_int (d := lcmUpTo n) (m := n - k)
    (fun j h1 h2 => dvd_lcmUpTo n j h1 (by omega))
  obtain ⟨N3, hN3⟩ := mul_harmonicRat_int (d := lcmUpTo n) (m := k)
    (fun j h1 h2 => dvd_lcmUpTo n j h1 (by omega))
  obtain ⟨m, hm⟩ := fact_add_eq_fact_mul n k
  let c : Int := ((choose n k * choose n k : Nat) : Int)
  refine ⟨c * ((N1 : Int) + 2 * (m : Int) * (N2 : Int) - 2 * (m : Int) * (N3 : Int)), ?_⟩
  have ha : aCoeff n k = (c : Rat) := by
    unfold aCoeff
    change (choose n k : Rat) * (choose n k : Rat) = ((choose n k * choose n k : Nat) : Rat)
    rw [Rat.natCast_mul]
  have hm_rat : (fact (n + k) : Rat) = (fact n : Rat) * (m : Rat) := by
    rw [hm, Rat.natCast_mul]
  rw [ha]
  have hexp : (lcmUpTo n : Rat) * ((c : Rat) * (fact (n + k) : Rat) *
      (harmonicRat (n + k) + 2 * harmonicRat (n - k) - 2 * harmonicRat k)) =
      (c : Rat) * ((lcmUpTo n : Rat) * (fact (n + k) : Rat) * harmonicRat (n + k)) +
      2 * (c : Rat) * (fact (n + k) : Rat) * ((lcmUpTo n : Rat) * harmonicRat (n - k)) -
      2 * (c : Rat) * (fact (n + k) : Rat) * ((lcmUpTo n : Rat) * harmonicRat k) := by grind
  rw [hexp, hN1, hN2, hN3, hm_rat]
  simp only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_sub]
  change (c : Rat) * ((fact n : Rat) * (N1 : Rat)) +
      2 * (c : Rat) * ((fact n : Rat) * (m : Rat)) * (N2 : Rat) -
      2 * (c : Rat) * ((fact n : Rat) * (m : Rat)) * (N3 : Rat) =
    (fact n : Rat) * ((c : Rat) * ((N1 : Rat) + 2 * (m : Rat) * (N2 : Rat) - 2 * (m : Rat) * (N3 : Rat)))
  grind

/-! ### Section 2: Formal Differential Algebra on `V = ℚ[x, x⁻¹] ⊕ ℚ[x]·Λ` -/

/-- Basis elements of `V = ℚ[x, x⁻¹] ⊕ ℚ[x]·Λ`. -/
inductive Basis where
  | pow (e : Int)
  | logPow (k : Nat)
  deriving DecidableEq

/-- Negative-power `ρ`-values: `rhoNeg 1 = 0`, `rhoNeg (r + 1) = (1 - rhoNeg r) / r` for `r ≥ 1`. -/
def rhoNeg : Nat → Rat
  | 0 => 0
  | 1 => 0
  | r + 1 => (1 - rhoNeg r) / (r : Rat)

theorem rhoNeg_succ (r : Nat) (hr : 1 ≤ r) :
    rhoNeg (r + 1) = (1 - rhoNeg r) / (r : Rat) := by
  cases r with | zero => omega | succ r' => rfl

/-- Exact integrality: `(r - 1)! * rhoNeg r ∈ ℤ` for all `r ≥ 1`. -/
theorem fact_mul_rhoNeg_int (r : Nat) (hr : 1 ≤ r) :
    ∃ Z : Int, (fact (r - 1) : Rat) * rhoNeg r = (Z : Rat) := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      refine ⟨0, ?_⟩
      change (1 : Rat) * (0 : Rat) = (0 : Rat)
      grind
    | succ r' =>
      obtain ⟨Z1, hZ1⟩ := ih (by omega)
      refine ⟨(fact r' : Int) - Z1, ?_⟩
      rw [rhoNeg_succ (r' + 1) (by omega)]
      have hsub1 : r' + 1 + 1 - 1 = r' + 1 := by omega
      have hsub2 : r' + 1 - 1 = r' := by omega
      rw [hsub1]
      rw [hsub2] at hZ1
      have hfac : (fact (r' + 1) : Rat) = ((r' + 1 : Nat) : Rat) * (fact r' : Rat) := by
        simp only [fact, Rat.natCast_mul]
      have hne : ((r' + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos r')
      rw [hfac]
      have hstep : ((r' + 1 : Nat) : Rat) * (fact r' : Rat) * ((1 - rhoNeg (r' + 1)) / ((r' + 1 : Nat) : Rat)) =
          (fact r' : Rat) - (fact r' : Rat) * rhoNeg (r' + 1) := by grind
      rw [hstep, hZ1, Rat.intCast_sub]
      rfl

/-- Evaluation of a basis element under `ρ`. -/
def rhoBasis : Basis → Rat
  | Basis.pow e =>
    if 0 ≤ e then -((aEinv (e.toNat + 1) : Rat))
    else rhoNeg ((-e).toNat)
  | Basis.logPow k => (bEinv (k + 1) : Rat)

/-- Evaluation of a basis element at `x = 1, Λ = 0`. -/
def eval1Basis : Basis → Rat
  | Basis.pow _ => 1
  | Basis.logPow _ => 0

/-- Multiply a basis element by `x^m`. -/
def mulMonoBasis (m : Nat) : Basis → Basis
  | Basis.pow e => Basis.pow (e + (m : Int))
  | Basis.logPow k => Basis.logPow (k + m)

/-- Value of `ρ(x^m · D(b))` directly on a single basis element `b` (no list manipulation!). -/
def rhoMulDiffBasis (m : Nat) : Basis → Rat
  | Basis.pow e => (e : Rat) * rhoBasis (Basis.pow (e - 1 + (m : Int)))
  | Basis.logPow 0 => rhoBasis (Basis.pow (-1 + (m : Int)))
  | Basis.logPow (k + 1) =>
      ((k + 1 : Nat) : Rat) * rhoBasis (Basis.logPow (k + m)) +
      rhoBasis (Basis.pow ((k : Int) + (m : Int)))

/-- **Fundamental Law of `ρ` on a single monomial `x^m · b`**:
`ρ(x^m · b) - m · ρ(x^{m-1} · b) - ρ(x^m · D(b)) = eval1Basis b`. -/
theorem rho_basis_ibp_law (m : Nat) (b : Basis) :
    rhoBasis (mulMonoBasis m b) -
      (if m = 0 then 0 else (m : Rat) * rhoBasis (mulMonoBasis (m - 1) b)) -
      rhoMulDiffBasis m b = eval1Basis b := by
  -- First prove the m = 0 base law: rhoBasis b - rhoMulDiffBasis 0 b = eval1Basis b
  have hbase : ∀ b' : Basis, rhoBasis b' - rhoMulDiffBasis 0 b' = eval1Basis b' := by
    intro b'
    cases b' with
    | pow e =>
      simp only [rhoMulDiffBasis, Int.ofNat_zero, Int.add_zero, eval1Basis]
      by_cases h0 : e = 0
      · subst h0
        simp only [rhoBasis]
        change -((-1 : Int) : Rat) - (0 : Rat) * rhoBasis (Basis.pow (-1)) = 1
        grind
      · by_cases hpos : 0 < e
        · have he_ge : 0 ≤ e := by omega
          have he1_ge : 0 ≤ e - 1 := by omega
          have hto : e.toNat = (e - 1).toNat + 1 := by omega
          have he_cast : (e : Rat) = (((e - 1).toNat + 1 : Nat) : Rat) :=
            congrArg (fun z : Int => (z : Rat)) (by omega : e = (((e - 1).toNat + 1 : Nat) : Int))
          simp only [rhoBasis, he_ge, he1_ge, ite_true, hto]
          have hae := aEinv_succ ((e - 1).toNat + 1) (by omega)
          have hae_r : (aEinv ((e - 1).toNat + 1 + 1) : Rat) =
              (((e - 1).toNat + 1 : Nat) : Rat) * (aEinv ((e - 1).toNat + 1) : Rat) - 1 := by
            rw [hae, Rat.intCast_sub, Rat.intCast_mul]; rfl
          rw [hae_r, he_cast]
          grind
        · have hneg : ¬ (0 ≤ e) := by omega
          have hneg1 : ¬ (0 ≤ e - 1) := by omega
          have hr_ge : 1 ≤ (-e).toNat := by omega
          have hto1 : (-(e - 1)).toNat = (-e).toNat + 1 := by omega
          have he_cast : (e : Rat) = -(((-e).toNat : Nat) : Rat) := by
            have hz : e = -(((-e).toNat : Nat) : Int) := by omega
            have h := congrArg (fun z : Int => (z : Rat)) hz
            rw [Rat.intCast_neg] at h
            exact h
          simp only [rhoBasis, hneg, hneg1, ite_false, hto1]
          rw [rhoNeg_succ (-e).toNat hr_ge, he_cast]
          have hr_ne : (((-e).toNat : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
          grind
    | logPow k =>
      cases k with
      | zero =>
        simp only [rhoMulDiffBasis, Int.ofNat_zero, Int.add_zero, rhoBasis, eval1Basis]
        have hneg : ¬ ((0 : Int) ≤ -1) := by omega
        simp only [hneg, ite_false]
        change ((0 : Int) : Rat) - rhoNeg 1 = 0
        simp only [rhoNeg]; grind
      | succ k =>
        simp only [rhoMulDiffBasis, Nat.add_zero, Int.ofNat_zero, Int.add_zero, rhoBasis, eval1Basis]
        have hk_ge : (0 : Int) ≤ (k : Int) := by omega
        have hto : (k : Int).toNat = k := by omega
        simp only [hk_ge, ite_true, hto]
        have hbe := bEinv_succ (k + 1) (by omega)
        have hbe_r : (bEinv (k + 2) : Rat) = ((k + 1 : Nat) : Rat) * (bEinv (k + 1) : Rat) - (aEinv (k + 1) : Rat) := by
          rw [hbe, Rat.intCast_sub, Rat.intCast_mul]; rfl
        rw [hbe_r]
        grind
  -- Apply hbase to `b' = mulMonoBasis m b`, and simplify `rhoMulDiffBasis 0 (mulMonoBasis m b)`!
  have h := hbase (mulMonoBasis m b)
  have hev : eval1Basis (mulMonoBasis m b) = eval1Basis b := by cases b <;> rfl
  rw [hev] at h
  have hleib : rhoMulDiffBasis 0 (mulMonoBasis m b) =
      (if m = 0 then 0 else (m : Rat) * rhoBasis (mulMonoBasis (m - 1) b)) + rhoMulDiffBasis m b := by
    cases b with
    | pow e =>
      simp only [mulMonoBasis, rhoMulDiffBasis, Int.ofNat_zero, Int.add_zero]
      by_cases hm : m = 0
      · subst hm; simp only [ite_true, Int.ofNat_zero, Int.add_zero]; grind
      · simp only [hm, ite_false]
        have h1 : e + (m : Int) - 1 = e - 1 + (m : Int) := by omega
        have h2 : e + ((m - 1 : Nat) : Int) = e - 1 + (m : Int) := by omega
        have hc : ((e + (m : Int) : Int) : Rat) = (e : Rat) + (m : Rat) := by
          rw [Rat.intCast_add]; rfl
        rw [h1, h2, hc]; grind
    | logPow k =>
      cases k with
      | zero =>
        cases m with
        | zero =>
          simp only [mulMonoBasis, Nat.add_zero, rhoMulDiffBasis, Int.ofNat_zero, Int.add_zero, ite_true]; grind
        | succ m' =>
          simp only [mulMonoBasis, Nat.zero_add, rhoMulDiffBasis, Nat.add_zero, Int.ofNat_zero, Int.add_zero,
            Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
          have h1 : (-1 : Int) + ((m' + 1 : Nat) : Int) = (m' : Int) := by omega
          rw [h1]
      | succ k' =>
        cases m with
        | zero =>
          simp only [mulMonoBasis, Nat.add_zero, rhoMulDiffBasis, Int.ofNat_zero, Int.add_zero, ite_true]; grind
        | succ m' =>
          have hadd : k' + 1 + (m' + 1) = (k' + m' + 1) + 1 := by omega
          simp only [mulMonoBasis, hadd, rhoMulDiffBasis, Nat.add_zero, Int.ofNat_zero, Int.add_zero,
            Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
          have h1 : k' + (m' + 1) = k' + m' + 1 := by omega
          have h2 : k' + 1 + m' = k' + m' + 1 := by omega
          have h3 : (k' : Int) + ((m' + 1 : Nat) : Int) = ((k' + m' + 1 : Nat) : Int) := by omega
          have hc : ((k' + m' + 1 + 1 : Nat) : Rat) = ((m' + 1 : Nat) : Rat) + ((k' + 1 : Nat) : Rat) := by
            rw [← Rat.natCast_add]; congr 1; omega
          rw [h1, h2, h3, hc]; grind
  rw [hleib] at h
  grind

/-! ### Section 3: Explicit Iterated Polynomial Weights `W(n, r, i)` and Exact Formal IBP Chain -/

/-- Exact weight `W(n, r, i)` = coefficient of `x^i` (`0 ≤ i ≤ n`) in `(1 - D)^{-r}(x^n)`:
- `r = 0`: `1` if `i = n` else `0`
- `r ≥ 1`: `C(r - 1 + (n - i), n - i) * (n! / i!)`. -/
def polyWeight (n r i : Nat) : Rat :=
  if r = 0 then
    if i = n then 1 else 0
  else
    (choose (r - 1 + (n - i)) (n - i) : Rat) * ((fact n / fact i : Nat) : Rat)

/-- Exact Pascal recurrence for `polyWeight`:
`W(n, r + 1, i) - (i + 1) * W(n, r + 1, i + 1) = W(n, r, i)` for `0 ≤ i ≤ n`
(with the boundary term `W(n, r + 1, n + 1) = 0` at `i = n`). -/
theorem polyWeight_sub_deriv (n r i : Nat) (hi : i ≤ n) :
    polyWeight n (r + 1) i -
      (if i = n then 0 else ((i + 1 : Nat) : Rat) * polyWeight n (r + 1) (i + 1)) =
      polyWeight n r i := by
  by_cases hin : i = n
  · subst hin
    simp only [polyWeight, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, ite_true,
      Nat.sub_self, choose, Nat.div_self (fact_pos i)]
    by_cases hr : r = 0
    · subst hr; simp only [ite_true]; grind
    · simp only [hr, ite_false]; grind
  · have hi_lt : i < n := by omega
    have hdiv_step : (i + 1) * (fact n / fact (i + 1)) = fact n / fact i := by
      have hdvd1 : fact (i + 1) ∣ fact n := fact_dvd_fact (by omega)
      have hdvd0 : fact i ∣ fact n := fact_dvd_fact (by omega)
      have hmul : ((i + 1) * (fact n / fact (i + 1))) * fact i = (fact n / fact i) * fact i := by
        rw [Nat.div_mul_cancel hdvd0]
        calc ((i + 1) * (fact n / fact (i + 1))) * fact i
            = (fact n / fact (i + 1)) * ((i + 1) * fact i) := by grind
          _ = (fact n / fact (i + 1)) * fact (i + 1) := rfl
          _ = fact n := Nat.div_mul_cancel hdvd1
      exact Nat.eq_of_mul_eq_mul_right (fact_pos i) hmul
    have hdiv_rat : ((i + 1 : Nat) : Rat) * ((fact n / fact (i + 1) : Nat) : Rat) =
        ((fact n / fact i : Nat) : Rat) := by
      rw [← Rat.natCast_mul, hdiv_step]
    simp only [polyWeight, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, hin,
      Nat.add_sub_cancel]
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    by_cases hr : r = 0
    · subst hr
      simp only [ite_true, Nat.zero_add, choose_self]
      change (1 : Rat) * ((fact n / fact i : Nat) : Rat) -
          ((i + 1 : Nat) : Rat) * ((1 : Rat) * ((fact n / fact (i + 1) : Nat) : Rat)) = 0
      grind
    · simp only [hr, ite_false]
      have hpas : choose (r + (n - i)) (n - i) =
          choose (r - 1 + (n - i)) (n - i) + choose (r + (n - (i + 1))) (n - (i + 1)) := by
        have h1 : r + (n - i) = (r - 1 + (n - i)) + 1 := by omega
        have h2 : r - 1 + (n - i) = r + (n - (i + 1)) := by omega
        rw [h1, hsub, choose, ← h2]
        rw [← hsub, Nat.add_comm]
      have hpas_r : (choose (r + (n - i)) (n - i) : Rat) =
          (choose (r - 1 + (n - i)) (n - i) : Rat) + (choose (r + (n - (i + 1))) (n - (i + 1)) : Rat) := by
        rw [hpas, Rat.natCast_add]
      rw [hpas_r]
      have hmul2 : ((i + 1 : Nat) : Rat) *
          ((choose (r + (n - (i + 1))) (n - (i + 1)) : Rat) * ((fact n / fact (i + 1) : Nat) : Rat)) =
          (choose (r + (n - (i + 1))) (n - (i + 1)) : Rat) * ((fact n / fact i : Nat) : Rat) := by
        calc _ = (choose (r + (n - (i + 1))) (n - (i + 1)) : Rat) *
                 (((i + 1 : Nat) : Rat) * ((fact n / fact (i + 1) : Nat) : Rat)) := by grind
          _ = _ := by rw [hdiv_rat]
      rw [hmul2]; grind

/-- **Exact One-Step Formal IBP Identity for ANY `polyWeight n r` and ANY linear functional**
acting on a basis element `b`:
`∑_{i=0}^n W(n, r, i) * ρ(x^i · b) = ∑_{i=0}^n W(n, r + 1, i) * (ρ(x^i · D(b)) + eval1(b))`. -/
theorem sum_polyWeight_ibp_basis (n r : Nat) (b : Basis) :
    sumUpto n (fun i => polyWeight n r i * rhoBasis (mulMonoBasis i b)) =
    sumUpto n (fun i => polyWeight n (r + 1) i * (rhoMulDiffBasis i b + eval1Basis b)) := by
  -- Step 1: Use polyWeight_sub_deriv on LHS
  have h1 : sumUpto n (fun i => polyWeight n r i * rhoBasis (mulMonoBasis i b)) =
      sumUpto n (fun i => polyWeight n (r + 1) i * rhoBasis (mulMonoBasis i b)) -
      sumUpto n (fun i => (if i = n then 0 else ((i + 1 : Nat) : Rat) * polyWeight n (r + 1) (i + 1)) *
        rhoBasis (mulMonoBasis i b)) := by
    rw [← sumUpto_sub]
    apply sumUpto_congr
    intro i hi
    rw [← polyWeight_sub_deriv n r i hi]
    grind
  -- Step 2: Reindex the second sum from `i` to `j = i + 1` (0 ≤ j ≤ n, zero at j = 0)!
  have hshift : sumUpto n (fun i => (if i = n then 0 else ((i + 1 : Nat) : Rat) * polyWeight n (r + 1) (i + 1)) *
      rhoBasis (mulMonoBasis i b)) =
      sumUpto n (fun j => polyWeight n (r + 1) j *
        (if j = 0 then 0 else (j : Rat) * rhoBasis (mulMonoBasis (j - 1) b))) := by
    cases n with
    | zero => simp [sumUpto]
    | succ m =>
      -- LHS: sumUpto (m+1) drops i = m+1; RHS: sumUpto (m+1) drops j = 0!
      have hL : sumUpto (m + 1) (fun i => (if i = m + 1 then 0 else ((i + 1 : Nat) : Rat) * polyWeight (m + 1) (r + 1) (i + 1)) *
          rhoBasis (mulMonoBasis i b)) =
          sumUpto m (fun i => ((i + 1 : Nat) : Rat) * polyWeight (m + 1) (r + 1) (i + 1) *
            rhoBasis (mulMonoBasis i b)) := by
        simp only [sumUpto, ite_true]
        have hzero : (0 : Rat) * rhoBasis (mulMonoBasis (m + 1) b) = 0 := by grind
        rw [hzero]
        have hc : sumUpto m (fun i => (if i = m + 1 then 0 else ((i + 1 : Nat) : Rat) * polyWeight (m + 1) (r + 1) (i + 1)) *
            rhoBasis (mulMonoBasis i b)) =
            sumUpto m (fun i => ((i + 1 : Nat) : Rat) * polyWeight (m + 1) (r + 1) (i + 1) *
              rhoBasis (mulMonoBasis i b)) := by
          apply sumUpto_congr; intro i hi
          have hne : i ≠ m + 1 := by omega
          simp only [hne, ite_false]
        rw [hc]; grind
      have hR : sumUpto (m + 1) (fun j => polyWeight (m + 1) (r + 1) j *
          (if j = 0 then 0 else (j : Rat) * rhoBasis (mulMonoBasis (j - 1) b))) =
          sumUpto m (fun i => polyWeight (m + 1) (r + 1) (i + 1) *
            (((i + 1 : Nat) : Rat) * rhoBasis (mulMonoBasis i b))) := by
        rw [sumUpto_succ_shift]
        simp only [ite_true, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
        grind
      rw [hL, hR]
      apply sumUpto_congr; intro i _; grind
  rw [h1, hshift, ← sumUpto_sub]
  apply sumUpto_congr
  intro i _
  have hlaw := rho_basis_ibp_law i b
  grind

/-! ### Section 4: Formal Primitives `G_{n, k}` and the 10-Line Proof of `n! ∣ r_n` -/

/-- Exact value of `ρ(x^i · G_{n, k})` for `0 ≤ k ≤ n`.
Recall `G_{n, k}` is the formal integral of `(x - s)^{n-k} (s - 1)^n / s^{n+1}` from `1` to `x`:
`G_{n, k} = ∑_{a=0}^{n-k} ∑_{b=0}^n (-1)^{a+b+k} C(n-k,a) C(n,b) * T(a, b, k)`
where `T(a, b, k) = x^a Λ` if `b = a + k`, and `(x^{b-k} - x^a) / (b - a - k)` otherwise. -/
def rhoMulTermG (i a b k : Nat) : Rat :=
  if b = a + k then
    rhoBasis (mulMonoBasis i (Basis.logPow a))
  else
    (rhoBasis (mulMonoBasis i (Basis.pow ((b : Int) - (k : Int)))) -
     rhoBasis (mulMonoBasis i (Basis.pow (a : Int)))) /
    (((b : Int) - (a : Int) - (k : Int) : Int) : Rat)

def rhoMulG (n k i : Nat) : Rat :=
  sumUpto (n - k) (fun a =>
    sumUpto n (fun b =>
      signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) * rhoMulTermG i a b k))

/-- Exact value of `ρ(x^i · D(G_{n, k}))` (note `eval1(T(a, b, k)) = 0` identically!). -/
def rhoMulDiffTermG (i a b k : Nat) : Rat :=
  if b = a + k then
    rhoMulDiffBasis i (Basis.logPow a)
  else
    (rhoMulDiffBasis i (Basis.pow ((b : Int) - (k : Int))) -
     rhoMulDiffBasis i (Basis.pow (a : Int))) /
    (((b : Int) - (a : Int) - (k : Int) : Int) : Rat)

def rhoMulDiffG (n k i : Nat) : Rat :=
  sumUpto (n - k) (fun a =>
    sumUpto n (fun b =>
      signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) * rhoMulDiffTermG i a b k))

/-- One-step IBP on `G_{n, k}` (using `eval1(T(a, b, k)) = 0`!). -/
theorem sum_polyWeight_G_ibp (n r k : Nat) :
    sumUpto n (fun i => polyWeight n r i * rhoMulG n k i) =
    sumUpto n (fun i => polyWeight n (r + 1) i * rhoMulDiffG n k i) := by
  unfold rhoMulG rhoMulDiffG
  -- Swap the outer i-sum inside the (a, b) double sum!
  have hL : sumUpto n (fun i => polyWeight n r i * sumUpto (n - k) (fun a => sumUpto n (fun b =>
      signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) * rhoMulTermG i a b k))) =
      sumUpto (n - k) (fun a => sumUpto n (fun b =>
        signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) *
        sumUpto n (fun i => polyWeight n r i * rhoMulTermG i a b k))) := by
    have h1 : sumUpto n (fun i => polyWeight n r i * sumUpto (n - k) (fun a => sumUpto n (fun b =>
        signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) * rhoMulTermG i a b k))) =
        sumUpto n (fun i => sumUpto (n - k) (fun a => sumUpto n (fun b =>
          signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) *
            (polyWeight n r i * rhoMulTermG i a b k)))) := by
      apply sumUpto_congr; intro i _
      rw [← sumUpto_mul_left]
      apply sumUpto_congr; intro a _
      rw [← sumUpto_mul_left]
      apply sumUpto_congr; intro b _; grind
    rw [h1, sumUpto_swap]
    apply sumUpto_congr; intro a _
    rw [sumUpto_swap]
    apply sumUpto_congr; intro b _
    rw [sumUpto_mul_left]
  have hR : sumUpto n (fun i => polyWeight n (r + 1) i * sumUpto (n - k) (fun a => sumUpto n (fun b =>
      signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) * rhoMulDiffTermG i a b k))) =
      sumUpto (n - k) (fun a => sumUpto n (fun b =>
        signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) *
        sumUpto n (fun i => polyWeight n (r + 1) i * rhoMulDiffTermG i a b k))) := by
    have h1 : sumUpto n (fun i => polyWeight n (r + 1) i * sumUpto (n - k) (fun a => sumUpto n (fun b =>
        signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) * rhoMulDiffTermG i a b k))) =
        sumUpto n (fun i => sumUpto (n - k) (fun a => sumUpto n (fun b =>
          signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) *
            (polyWeight n (r + 1) i * rhoMulDiffTermG i a b k)))) := by
      apply sumUpto_congr; intro i _
      rw [← sumUpto_mul_left]
      apply sumUpto_congr; intro a _
      rw [← sumUpto_mul_left]
      apply sumUpto_congr; intro b _; grind
    rw [h1, sumUpto_swap]
    apply sumUpto_congr; intro a _
    rw [sumUpto_swap]
    apply sumUpto_congr; intro b _
    rw [sumUpto_mul_left]
  rw [hL, hR]
  apply sumUpto_congr; intro a _
  apply sumUpto_congr; intro b _
  apply congrArg (signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) * ·)
  by_cases hbak : b = a + k
  · simp only [rhoMulTermG, rhoMulDiffTermG, hbak, ite_true]
    have h := sum_polyWeight_ibp_basis n r (Basis.logPow a)
    simp only [eval1Basis] at h
    rw [h]
    apply sumUpto_congr; intro i _; grind
  · simp only [rhoMulTermG, rhoMulDiffTermG, hbak, ite_false]
    let d : Rat := (((b : Int) - (a : Int) - (k : Int) : Int) : Rat)
    have h1 := sum_polyWeight_ibp_basis n r (Basis.pow ((b : Int) - (k : Int)))
    have h2 := sum_polyWeight_ibp_basis n r (Basis.pow (a : Int))
    simp only [eval1Basis] at h1 h2
    -- Factor out 1/d from both sides and subtract h1 - h2 (the +1 and +1 cancel!)
    have hLHS : sumUpto n (fun i => polyWeight n r i *
        ((rhoBasis (mulMonoBasis i (Basis.pow ((b : Int) - (k : Int)))) -
          rhoBasis (mulMonoBasis i (Basis.pow (a : Int)))) / d)) =
        (sumUpto n (fun i => polyWeight n r i * rhoBasis (mulMonoBasis i (Basis.pow ((b : Int) - (k : Int))))) -
         sumUpto n (fun i => polyWeight n r i * rhoBasis (mulMonoBasis i (Basis.pow (a : Int))))) / d := by
      rw [← sumUpto_sub]
      have hf := sumUpto_mul_right n d⁻¹ (fun i =>
        polyWeight n r i * rhoBasis (mulMonoBasis i (Basis.pow ((b : Int) - (k : Int)))) -
        polyWeight n r i * rhoBasis (mulMonoBasis i (Basis.pow (a : Int))))
      rw [Rat.div_def, ← hf]
      apply sumUpto_congr; intro i _; grind
    have hRHS : sumUpto n (fun i => polyWeight n (r + 1) i *
        ((rhoMulDiffBasis i (Basis.pow ((b : Int) - (k : Int))) -
          rhoMulDiffBasis i (Basis.pow (a : Int))) / d)) =
        (sumUpto n (fun i => polyWeight n (r + 1) i * (rhoMulDiffBasis i (Basis.pow ((b : Int) - (k : Int))) + 1)) -
         sumUpto n (fun i => polyWeight n (r + 1) i * (rhoMulDiffBasis i (Basis.pow (a : Int)) + 1))) / d := by
      rw [← sumUpto_sub]
      have hf := sumUpto_mul_right n d⁻¹ (fun i =>
        polyWeight n (r + 1) i * (rhoMulDiffBasis i (Basis.pow ((b : Int) - (k : Int))) + 1) -
        polyWeight n (r + 1) i * (rhoMulDiffBasis i (Basis.pow (a : Int)) + 1))
      rw [Rat.div_def, ← hf]
      apply sumUpto_congr; intro i _; grind
    rw [hLHS, hRHS, h1, h2]

/-- **Key Termwise Derivative Splitting Identity** (our 1-line miracle!):
`rhoMulDiffTermG i a b k = rhoBasis (pow (b - k - 1 + i)) + (if a = 0 then 0 else a * rhoMulTermG i (a - 1) b (k + 1))`. -/
theorem rhoMulDiffTermG_split (i a b k : Nat) :
    rhoMulDiffTermG i a b k =
      rhoBasis (Basis.pow ((b : Int) - (k : Int) - 1 + (i : Int))) +
      (if a = 0 then 0 else (a : Rat) * rhoMulTermG i (a - 1) b (k + 1)) := by
  by_cases hbak : b = a + k
  · simp only [rhoMulDiffTermG, hbak, ite_true]
    cases a with
    | zero =>
      simp only [rhoMulDiffBasis, ite_true]
      have he : (((0 + k : Nat) : Int) - (k : Int) - 1 + (i : Int)) = -1 + (i : Int) := by omega
      rw [he]; grind
    | succ a' =>
      simp only [rhoMulDiffBasis, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, rhoMulTermG]
      have hidx : a' + 1 + k = a' + (k + 1) := by omega
      have he : (((a' + (k + 1) : Nat) : Int) - (k : Int) - 1 + (i : Int)) = (a' : Int) + (i : Int) := by omega
      simp only [hidx, ite_true, mulMonoBasis]
      rw [he]; grind
  · simp only [rhoMulDiffTermG, hbak, ite_false, rhoMulDiffBasis]
    cases a with
    | zero =>
      simp only [ite_true]
      have hne : (((b : Int) - (0 : Int) - (k : Int) : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (by omega)
      have hc : (((b : Int) - (k : Int) : Int) : Rat) = (((b : Int) - (0 : Int) - (k : Int) : Int) : Rat) :=
        congrArg (fun z : Int => (z : Rat)) (by omega)
      rw [hc]
      change ((((b : Int) - (0 : Int) - (k : Int) : Int) : Rat) *
          rhoBasis (Basis.pow ((b : Int) - (k : Int) - 1 + (i : Int))) -
          (0 : Rat) * rhoBasis (Basis.pow ((0 : Int) - 1 + (i : Int)))) /
          (((b : Int) - (0 : Int) - (k : Int) : Int) : Rat) =
        rhoBasis (Basis.pow ((b : Int) - (k : Int) - 1 + (i : Int))) + 0
      grind
    | succ a' =>
      have hne_idx : b ≠ a' + (k + 1) := by omega
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
        rhoMulTermG, hne_idx, mulMonoBasis]
      have hne : (((b : Int) - ((a' + 1 : Nat) : Int) - (k : Int) : Int) : Rat) ≠ 0 :=
        rat_intCast_ne_zero (by omega)
      have hd_eq : ((b : Int) - (a' : Int) - ((k + 1 : Nat) : Int)) =
          ((b : Int) - ((a' + 1 : Nat) : Int) - (k : Int)) := by omega
      have he1 : (b : Int) - ((k + 1 : Nat) : Int) + (i : Int) = (b : Int) - (k : Int) - 1 + (i : Int) := by omega
      have he2 : ((a' + 1 : Nat) : Int) - 1 + (i : Int) = (a' : Int) + (i : Int) := by omega
      have hsplit_num : (((b : Int) - (k : Int) : Int) : Rat) =
          (((b : Int) - ((a' + 1 : Nat) : Int) - (k : Int) : Int) : Rat) + ((a' + 1 : Nat) : Rat) := by
        have : (b : Int) - (k : Int) = ((b : Int) - ((a' + 1 : Nat) : Int) - (k : Int)) + ((a' + 1 : Nat) : Int) := by omega
        rw [this, Rat.intCast_add]; rfl
      rw [hd_eq, he1, he2, hsplit_num]
      grind

/-- **Derivative Identity for `G_{n, k}` (`k < n`)**: `ρ(x^i · D(G_{n, k})) = -(n - k) * ρ(x^i · G_{n, k+1})`?
Wait: check sign of `signPow (a + b + k)` when shifting `a = a' + 1` and `k → k + 1`:
`(a' + 1) + b + k = a' + b + (k + 1)` — **EXACT SAME SIGN (+1)!!** -/
theorem rhoMulDiffG_lt (n k i : Nat) (hk : k < n) :
    rhoMulDiffG n k i = ((n - k : Nat) : Rat) * rhoMulG n (k + 1) i := by
  unfold rhoMulDiffG
  have hsplit : sumUpto (n - k) (fun a => sumUpto n (fun b =>
      signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) * rhoMulDiffTermG i a b k)) =
      sumUpto (n - k) (fun a => sumUpto n (fun b =>
        signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) *
          rhoBasis (Basis.pow ((b : Int) - (k : Int) - 1 + (i : Int))))) +
      sumUpto (n - k) (fun a => sumUpto n (fun b =>
        signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) *
          (if a = 0 then 0 else (a : Rat) * rhoMulTermG i (a - 1) b (k + 1)))) := by
    rw [← sumUpto_add]
    apply sumUpto_congr; intro a _
    rw [← sumUpto_add]
    apply sumUpto_congr; intro b _
    rw [rhoMulDiffTermG_split i a b k]; grind
  rw [hsplit]
  -- First sum = 0 by alternating_choose_sum (n - k) (since n - k ≥ 1)!
  have hzero : sumUpto (n - k) (fun a => sumUpto n (fun b =>
      signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) *
        rhoBasis (Basis.pow ((b : Int) - (k : Int) - 1 + (i : Int))))) = 0 := by
    rw [sumUpto_swap]
    have hinner : ∀ b, b ≤ n → sumUpto (n - k) (fun a =>
        signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) *
          rhoBasis (Basis.pow ((b : Int) - (k : Int) - 1 + (i : Int)))) = 0 := by
      intro b _
      have hfac : sumUpto (n - k) (fun a =>
          signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) *
            rhoBasis (Basis.pow ((b : Int) - (k : Int) - 1 + (i : Int)))) =
          (signPow (b + k) * (choose n b : Rat) * rhoBasis (Basis.pow ((b : Int) - (k : Int) - 1 + (i : Int)))) *
          sumUpto (n - k) (fun a => signPow a * (choose (n - k) a : Rat)) := by
        rw [← sumUpto_mul_left]
        apply sumUpto_congr; intro a _
        have hs : signPow (a + b + k) = signPow a * signPow (b + k) := by
          rw [Nat.add_assoc, signPow_add]
        rw [hs]; grind
      rw [hfac, alternating_choose_sum (n - k) (by omega)]; grind
    rw [sumUpto_congr hinner, sumUpto_zero_fn]
  rw [hzero]
  -- Second sum: drop a = 0, shift a = a' + 1, use (a' + 1) * C(n - k, a' + 1) = (n - k) * C(n - k - 1, a')!
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hsec : sumUpto (n - k) (fun a => sumUpto n (fun b =>
      signPow (a + b + k) * (choose (n - k) a : Rat) * (choose n b : Rat) *
        (if a = 0 then 0 else (a : Rat) * rhoMulTermG i (a - 1) b (k + 1)))) =
      ((n - k : Nat) : Rat) * rhoMulG n (k + 1) i := by
    rw [hsub, sumUpto_succ_shift]
    have h0term : sumUpto n (fun b =>
        signPow (0 + b + k) * (choose (n - (k + 1) + 1) 0 : Rat) * (choose n b : Rat) *
          (if (0 : Nat) = 0 then (0 : Rat) else ((0 : Nat) : Rat) * rhoMulTermG i (0 - 1) b (k + 1))) = 0 := by
      have hc : ∀ b, b ≤ n → signPow (0 + b + k) * (choose (n - (k + 1) + 1) 0 : Rat) * (choose n b : Rat) *
          (if (0 : Nat) = 0 then (0 : Rat) else ((0 : Nat) : Rat) * rhoMulTermG i (0 - 1) b (k + 1)) = 0 := by
        intro b _; simp only [ite_true]; grind
      rw [sumUpto_congr hc, sumUpto_zero_fn]
    rw [h0term]
    unfold rhoMulG
    rw [← sumUpto_mul_left]
    have hadd0 : (0 : Rat) + sumUpto (n - (k + 1)) (fun a' => sumUpto n (fun b =>
        signPow (a' + 1 + b + k) * (choose (n - (k + 1) + 1) (a' + 1) : Rat) * (choose n b : Rat) *
          (if a' + 1 = 0 then 0 else ((a' + 1 : Nat) : Rat) * rhoMulTermG i (a' + 1 - 1) b (k + 1)))) =
        sumUpto (n - (k + 1)) (fun a' => sumUpto n (fun b =>
          signPow (a' + 1 + b + k) * (choose (n - (k + 1) + 1) (a' + 1) : Rat) * (choose n b : Rat) *
            (((a' + 1 : Nat) : Rat) * rhoMulTermG i a' b (k + 1)))) := by
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      grind
    rw [hadd0]
    apply sumUpto_congr; intro a' ha'
    rw [← sumUpto_mul_left]
    apply sumUpto_congr; intro b _
    -- Identity: (a' + 1) * C(m + 1, a' + 1) = (m + 1) * C(m, a') for m = n - (k + 1)!
    have habsorb : ((a' + 1 : Nat) : Rat) * (choose (n - (k + 1) + 1) (a' + 1) : Rat) =
        ((n - (k + 1) + 1 : Nat) : Rat) * (choose (n - (k + 1)) a' : Rat) := by
      have hnat : (a' + 1) * choose (n - (k + 1) + 1) (a' + 1) =
          (n - (k + 1) + 1) * choose (n - (k + 1)) a' := by
        let m := n - (k + 1)
        have h1 := choose_mul_fact (n := m + 1) (k := a' + 1) (by omega)
        have h2 := choose_mul_fact (n := m) (k := a') ha'
        have hsm : m + 1 - (a' + 1) = m - a' := by omega
        rw [hsm] at h1
        have hmul : ((a' + 1) * choose (m + 1) (a' + 1)) * (fact a' * fact (m - a')) =
            ((m + 1) * choose m a') * (fact a' * fact (m - a')) := by
          calc ((a' + 1) * choose (m + 1) (a' + 1)) * (fact a' * fact (m - a'))
              = choose (m + 1) (a' + 1) * ((a' + 1) * fact a') * fact (m - a') := by grind
            _ = fact (m + 1) := h1
            _ = (m + 1) * (choose m a' * fact a' * fact (m - a')) := by rw [fact, h2]
            _ = ((m + 1) * choose m a') * (fact a' * fact (m - a')) := by grind
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos a') (fact_pos (m - a'))) hmul
      have := congrArg (fun t : Nat => (t : Rat)) hnat
      simpa only [Rat.natCast_mul] using this
    have hs : a' + 1 + b + k = a' + b + (k + 1) := by omega
    rw [hs]
    grind
  rw [hsec]; grind

/-- **Terminal Derivative Identity for `G_{n, n}`**:
`ρ(x^i · D(G_{n, n})) = ∑_{b=0}^n (-1)^{b+n} C(n, b) ρ(x^{b - n - 1 + i})`. -/
theorem rhoMulDiffG_self (n i : Nat) :
    rhoMulDiffG n n i =
      sumUpto n (fun b =>
        signPow (b + n) * (choose n b : Rat) * rhoBasis (Basis.pow ((b : Int) - (n : Int) - 1 + (i : Int)))) := by
  unfold rhoMulDiffG
  simp only [Nat.sub_self, sumUpto, choose, Nat.zero_add]
  apply sumUpto_congr
  intro b _
  rw [rhoMulDiffTermG_split i 0 b n]
  simp only [ite_true]
  change signPow (b + n) * (1 : Rat) * (choose n b : Rat) *
      (rhoBasis (Basis.pow ((b : Int) - (n : Int) - 1 + (i : Int))) + 0) = _
  grind

/-- **Full `(n + 1)`-Step Induction**:
`∑_{i=0}^n W(n, 0, i) * ρ(x^i · G_{n, 0}) = n! * ∑_{i=0}^n W(n, n + 1, i) * ρ(x^i · D(G_{n, n}))`. -/
theorem formal_ibp_chain (n : Nat) :
    rhoMulG n 0 n = (fact n : Rat) *
      sumUpto n (fun i => polyWeight n (n + 1) i * rhoMulDiffG n n i) := by
  -- Prove by induction on `k ≤ n`:
  -- `∑_i W(n, 0, i) * ρ(x^i · G_{n, 0}) = (n! / (n-k)!) * ∑_i W(n, k, i) * ρ(x^i · G_{n, k})`!
  have hind : ∀ k, k ≤ n →
      sumUpto n (fun i => polyWeight n 0 i * rhoMulG n 0 i) =
      ((fact n / fact (n - k) : Nat) : Rat) *
        sumUpto n (fun i => polyWeight n k i * rhoMulG n k i) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.div_self (fact_pos n)]
      change _ = (1 : Rat) * _
      grind
    | succ k ih =>
      intro hk
      rw [ih (by omega), sum_polyWeight_G_ibp n k k]
      have hstep : sumUpto n (fun i => polyWeight n (k + 1) i * rhoMulDiffG n k i) =
          ((n - k : Nat) : Rat) * sumUpto n (fun i => polyWeight n (k + 1) i * rhoMulG n (k + 1) i) := by
        rw [← sumUpto_mul_left]
        apply sumUpto_congr; intro i _
        rw [rhoMulDiffG_lt n k i (by omega)]; grind
      rw [hstep]
      have hfac_nat : (fact n / fact (n - k)) * (n - k) = fact n / fact (n - (k + 1)) := by
        have hd1 : fact (n - k) ∣ fact n := fact_dvd_fact (by omega)
        have hd2 : fact (n - (k + 1)) ∣ fact n := fact_dvd_fact (by omega)
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hmul : ((fact n / fact (n - k)) * (n - k)) * fact (n - (k + 1)) =
            (fact n / fact (n - (k + 1))) * fact (n - (k + 1)) := by
          rw [Nat.div_mul_cancel hd2]
          calc ((fact n / fact (n - k)) * (n - k)) * fact (n - (k + 1))
              = (fact n / fact (n - k)) * ((n - k) * fact (n - (k + 1))) := by grind
            _ = (fact n / fact (n - k)) * fact (n - k) := by rw [hsub]; rfl
            _ = fact n := Nat.div_mul_cancel hd1
        exact Nat.eq_of_mul_eq_mul_right (fact_pos (n - (k + 1))) hmul
      have hfac_rat : ((fact n / fact (n - k) : Nat) : Rat) * ((n - k : Nat) : Rat) =
          ((fact n / fact (n - (k + 1)) : Nat) : Rat) := by
        rw [← Rat.natCast_mul, hfac_nat]
      grind
  -- Evaluate LHS at r = 0: only i = n survives!
  have hLHS : sumUpto n (fun i => polyWeight n 0 i * rhoMulG n 0 i) = rhoMulG n 0 n := by
    rw [sumUpto_single (Nat.le_refl n) (fun i => polyWeight n 0 i * rhoMulG n 0 i)]
    · simp only [polyWeight, ite_true]; grind
    · intro i _ hne
      simp only [polyWeight, ite_true, hne, ite_false]; grind
  have hAtN := hind n (Nat.le_refl n)
  rw [hLHS] at hAtN
  simp only [Nat.sub_self, fact, Nat.div_one] at hAtN
  rw [hAtN, sum_polyWeight_G_ibp n n n]

/-- **Bridge Identity**: `rhoMulG n 0 n = -rApt n`! -/
theorem rhoMulG_zero_eq_neg_rApt (n : Nat) : rhoMulG n 0 n = -(rApt n) := by
  unfold rhoMulG rApt
  -- Split into diagonal (b = a) and off-diagonal (b ≠ a):
  have hsplit : sumUpto (n - 0) (fun a => sumUpto n (fun b =>
      signPow (a + b + 0) * (choose (n - 0) a : Rat) * (choose n b : Rat) * rhoMulTermG n a b 0)) =
      sumUpto n (fun a => aCoeff n a * (bEinv (n + 1 + a) : Rat)) +
      sumUpto n (fun a => sumUpto n (fun b =>
        if b = a then 0
        else signPow (a + b) * (choose n a : Rat) * (choose n b : Rat) *
          ((rhoBasis (Basis.pow (((b + n : Nat) : Int))) - rhoBasis (Basis.pow (((a + n : Nat) : Int)))) /
            (((b : Int) - (a : Int) : Int) : Rat)))) := by
    simp only [Nat.sub_zero, Nat.add_zero]
    rw [← sumUpto_add]
    apply sumUpto_congr; intro a ha
    have hdiag : sumUpto n (fun b => if b = a then
        signPow (a + b) * (choose n a : Rat) * (choose n b : Rat) * rhoMulTermG n a b 0 else 0) =
        aCoeff n a * (bEinv (n + 1 + a) : Rat) := by
      rw [sumUpto_single ha _ (fun b _ hne => by simp [hne])]
      simp only [ite_true, rhoMulTermG, Nat.add_zero, mulMonoBasis, rhoBasis, aCoeff]
      have hs : signPow (a + a) = 1 := by rw [signPow_add, signPow_mul_self]
      have hidx : a + n + 1 = n + 1 + a := by omega
      rw [hs, hidx]; grind
    rw [← hdiag, ← sumUpto_add]
    apply sumUpto_congr; intro b _
    by_cases hba : b = a
    · simp only [hba, ite_true]; grind
    · simp only [hba, ite_false, rhoMulTermG, Nat.add_zero, mulMonoBasis]
      have h1 : (b : Int) - ((0 : Nat) : Int) + (n : Int) = ((b + n : Nat) : Int) := by omega
      have h2 : (a : Int) + (n : Int) = ((a + n : Nat) : Int) := by omega
      have h3 : (b : Int) - (a : Int) - ((0 : Nat) : Int) = (b : Int) - (a : Int) := by omega
      rw [h1, h2, h3]; grind
  rw [hsplit, sumUpto_add]
  have hneg : -(-(sumUpto n (fun k => aCoeff n k * (bEinv (n + 1 + k) : Rat)) +
      sumUpto n (fun k => bCoeff n k * (aEinv (n + 1 + k) : Rat)))) =
      sumUpto n (fun k => aCoeff n k * (bEinv (n + 1 + k) : Rat)) +
      sumUpto n (fun k => bCoeff n k * (aEinv (n + 1 + k) : Rat)) := by grind
  rw [hneg]
  apply congrArg (sumUpto n (fun k => aCoeff n k * (bEinv (n + 1 + k) : Rat)) + ·)
  -- Off-diagonal sum = ∑_k bCoeff n k * aEinv (n + 1 + k)!
  let S : Nat → Nat → Rat := fun a b =>
    if b = a then 0
    else signPow (a + b) * (choose n a : Rat) * (choose n b : Rat) / (((b : Int) - (a : Int) : Int) : Rat)
  have hS_anti : ∀ a b, S b a = -(S a b) := by
    intro a b
    by_cases hba : b = a
    · subst hba; simp [S]
    · have hab : a ≠ b := fun h => hba h.symm
      simp only [S, hba, hab, ite_false]
      rw [Nat.add_comm b a]
      have hnegd : (((a : Int) - (b : Int) : Int) : Rat) = -(((b : Int) - (a : Int) : Int) : Rat) := by
        rw [Rat.intCast_sub, Rat.intCast_sub]; grind
      have hne : (((b : Int) - (a : Int) : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (by omega)
      rw [hnegd]; grind
  have hsplit2 : sumUpto n (fun a => sumUpto n (fun b =>
      if b = a then 0
      else signPow (a + b) * (choose n a : Rat) * (choose n b : Rat) *
        ((rhoBasis (Basis.pow (((b + n : Nat) : Int))) - rhoBasis (Basis.pow (((a + n : Nat) : Int)))) /
          (((b : Int) - (a : Int) : Int) : Rat)))) =
      sumUpto n (fun a => sumUpto n (fun b => S a b * rhoBasis (Basis.pow (((b + n : Nat) : Int))))) -
      sumUpto n (fun a => sumUpto n (fun b => S a b * rhoBasis (Basis.pow (((a + n : Nat) : Int))))) := by
    rw [← sumUpto_sub]
    apply sumUpto_congr; intro a _
    rw [← sumUpto_sub]
    apply sumUpto_congr; intro b _
    by_cases hba : b = a
    · simp only [hba, ite_true, S]; grind
    · simp only [hba, ite_false, S]; grind
  rw [hsplit2]
  -- Swap the first double sum and use S b a = -S a b!
  have hswap : sumUpto n (fun a => sumUpto n (fun b => S a b * rhoBasis (Basis.pow (((b + n : Nat) : Int))))) =
      -(sumUpto n (fun a => sumUpto n (fun b => S a b * rhoBasis (Basis.pow (((a + n : Nat) : Int)))))) := by
    rw [sumUpto_swap, ← sumUpto_neg]
    apply sumUpto_congr; intro a _
    rw [← sumUpto_neg]
    apply sumUpto_congr; intro b _
    rw [hS_anti a b]; grind
  rw [hswap]
  have hcomb : -(sumUpto n (fun a => sumUpto n (fun b => S a b * rhoBasis (Basis.pow (((a + n : Nat) : Int)))))) -
      sumUpto n (fun a => sumUpto n (fun b => S a b * rhoBasis (Basis.pow (((a + n : Nat) : Int))))) =
      sumUpto n (fun a => -2 * sumUpto n (fun b => S a b * rhoBasis (Basis.pow (((a + n : Nat) : Int))))) := by
    rw [sumUpto_mul_left]; grind
  rw [hcomb]
  apply sumUpto_congr; intro k _
  rw [sumUpto_mul_right]
  have hrho : rhoBasis (Basis.pow (((k + n : Nat) : Int))) = -((aEinv (n + 1 + k) : Rat)) := by
    simp only [rhoBasis]
    have hge : (0 : Int) ≤ ((k + n : Nat) : Int) := by omega
    have hto : (((k + n : Nat) : Int)).toNat = k + n := by omega
    have hidx : k + n + 1 = n + 1 + k := by omega
    simp only [hge, ite_true, hto, hidx]
  rw [hrho]
  unfold bCoeff
  have hSsum : sumUpto n (fun b => S k b) =
      sumUpto n (fun j => if j = k then 0 else
        signPow (j + k) * (choose n j : Rat) * (choose n k : Rat) / (((j : Int) - (k : Int) : Int) : Rat)) := by
    apply sumUpto_congr; intro j _
    by_cases hjk : j = k
    · simp [hjk, S]
    · simp only [hjk, ite_false, S]
      rw [Nat.add_comm k j]; grind
  rw [hSsum]; grind

/-- **Divisibility Theorem 3 (OUR FORMAL-ALGEBRA BREAKTHROUGH)**: `n! ∣ r_n` for ALL `n ∈ ℕ`! -/
theorem rApt_div_fact_int (n : Nat) :
    ∃ Z : Int, rApt n = (fact n : Rat) * (Z : Rat) := by
  -- From rhoMulG_zero_eq_neg_rApt and formal_ibp_chain:
  -- -rApt n = fact n * ∑_{i=0}^n W(n, n + 1, i) * ∑_{b=0}^n (-1)^{b+n} C(n, b) * ρ(x^{b - n - 1 + i})!
  -- Show EVERY inner term `W(n, n + 1, i) * (-1)^{b+n} C(n, b) * ρ(x^{b - n - 1 + i})` is an INTEGER!!
  suffices ∃ Z : Int, sumUpto n (fun i => polyWeight n (n + 1) i * rhoMulDiffG n n i) = (Z : Rat) by
    obtain ⟨Z, hZ⟩ := this
    refine ⟨-Z, ?_⟩
    have h1 := rhoMulG_zero_eq_neg_rApt n
    have h2 := formal_ibp_chain n
    rw [hZ] at h2
    rw [Rat.intCast_neg]
    grind
  -- Prove the double sum equals `(Z : Rat)` for some `Z : Int`!
  have hterm_int : ∀ i, i ≤ n →
      ∃ Zi : Int, polyWeight n (n + 1) i * rhoMulDiffG n n i = (Zi : Rat) := by
    intro i hi
    rw [rhoMulDiffG_self n i, ← sumUpto_mul_left]
    -- Show each b-term is an integer: `1 * (Z : Rat)`!
    suffices ∃ Zi : Int, sumUpto n (fun b =>
        polyWeight n (n + 1) i * (signPow (b + n) * (choose n b : Rat) *
          rhoBasis (Basis.pow ((b : Int) - (n : Int) - 1 + (i : Int))))) = 1 * (Zi : Rat) by
      obtain ⟨Zi, hZi⟩ := this; exact ⟨Zi, by grind⟩
    apply sumUpto_int_mul
    intro b _
    -- Key factorial divisibility: `W(n, n + 1, i) = C(n + (n - i), n - i) * (n! / i!)`
    -- Let j = n - i (so `i = n - j`, `0 ≤ j ≤ n`).
    -- Note `n! / i! = C(n, i) * j!`, so `W(n, n + 1, i)` is an INTEGER MULTIPLE OF `j!`!
    let j := n - i
    have hW_fac : ∃ M : Nat, polyWeight n (n + 1) i = (M : Rat) * (fact j : Rat) := by
      have hdvd : fact i * fact j ∣ fact n := by
        refine ⟨choose n i, ?_⟩
        rw [← choose_mul_fact hi]; grind
      have hdiv_eq : fact n / fact i = choose n i * fact j := by
        have hmul : (fact n / fact i) * fact i = (choose n i * fact j) * fact i := by
          rw [Nat.div_mul_cancel (fact_dvd_fact hi)]
          calc fact n = choose n i * fact i * fact j := (choose_mul_fact hi).symm
            _ = (choose n i * fact j) * fact i := by grind
        exact Nat.eq_of_mul_eq_mul_right (fact_pos i) hmul
      refine ⟨choose (n + j) j * choose n i, ?_⟩
      simp only [polyWeight, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel]
      change (choose (n + j) j : Rat) * ((fact n / fact i : Nat) : Rat) = _
      rw [hdiv_eq, Rat.natCast_mul, Rat.natCast_mul]
      grind
    obtain ⟨M, hM⟩ := hW_fac
    let sInt : Int := if (b + n) % 2 = 0 then 1 else -1
    have hs_eq : signPow (b + n) = (sInt : Rat) := by
      unfold signPow; dsimp only [sInt]; split <;> rfl
    let e : Int := (b : Int) - (n : Int) - 1 + (i : Int)
    by_cases he : 0 ≤ e
    · -- Nonnegative exponent: rhoBasis (pow e) = -aEinv (e.toNat + 1) ∈ ℤ!
      have hrho_int : rhoBasis (Basis.pow e) = ((-aEinv (e.toNat + 1) : Int) : Rat) := by
        simp only [rhoBasis, he, ite_true, Rat.intCast_neg]
      refine ⟨(M : Int) * (fact j : Int) * sInt * (choose n b : Int) * (-aEinv (e.toNat + 1)), ?_⟩
      change polyWeight n (n + 1) i * (signPow (b + n) * (choose n b : Rat) * rhoBasis (Basis.pow e)) = _
      rw [hM, hs_eq, hrho_int]
      simp only [Rat.intCast_mul]
      change (M : Rat) * (fact j : Rat) * ((sInt : Rat) * (choose n b : Rat) * ((-aEinv (e.toNat + 1) : Int) : Rat)) =
        1 * ((M : Rat) * (fact j : Rat) * (sInt : Rat) * (choose n b : Rat) * ((-aEinv (e.toNat + 1) : Int) : Rat))
      grind
    · -- Negative exponent: let r = (-e).toNat = n - i + 1 - b = j + 1 - b, so 1 ≤ r ≤ j + 1, hence r - 1 ≤ j!
      let r := (-e).toNat
      have hr1 : 1 ≤ r := by omega
      have hr_le : r - 1 ≤ j := by omega
      obtain ⟨Zrho, hZrho⟩ := fact_mul_rhoNeg_int r hr1
      obtain ⟨q, hq⟩ := fact_dvd_fact hr_le
      have hrho_eq : rhoBasis (Basis.pow e) = rhoNeg r := by
        simp only [rhoBasis, he, ite_false]; rfl
      refine ⟨(M : Int) * (q : Int) * sInt * (choose n b : Int) * Zrho, ?_⟩
      change polyWeight n (n + 1) i * (signPow (b + n) * (choose n b : Rat) * rhoBasis (Basis.pow e)) = _
      rw [hM, hs_eq, hrho_eq]
      have hfj : (fact j : Rat) = (fact (r - 1) : Rat) * (q : Rat) := by
        rw [hq, Rat.natCast_mul]
      rw [hfj]
      have hmul_rho : (M : Rat) * ((fact (r - 1) : Rat) * (q : Rat)) *
          ((sInt : Rat) * (choose n b : Rat) * rhoNeg r) =
          (M : Rat) * (q : Rat) * (sInt : Rat) * (choose n b : Rat) * ((fact (r - 1) : Rat) * rhoNeg r) := by grind
      rw [hmul_rho, hZrho]
      simp only [Rat.intCast_mul]
      change (M : Rat) * (q : Rat) * (sInt : Rat) * (choose n b : Rat) * (Zrho : Rat) =
        1 * ((M : Rat) * (q : Rat) * (sInt : Rat) * (choose n b : Rat) * (Zrho : Rat))
      grind
  suffices ∃ Z : Int, sumUpto n (fun i => polyWeight n (n + 1) i * rhoMulDiffG n n i) = 1 * (Z : Rat) by
    obtain ⟨Z, hZ⟩ := this; exact ⟨Z, by grind⟩
  apply sumUpto_int_mul
  intro i hi
  obtain ⟨Zi, hZi⟩ := hterm_int i hi
  exact ⟨Zi, by grind⟩

end EulerGamma
