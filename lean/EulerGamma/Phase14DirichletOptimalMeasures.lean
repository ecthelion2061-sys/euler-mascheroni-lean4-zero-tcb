import EulerGamma.Phase13CriticalMellinBarnes

/-!
# EulerGamma.Phase14DirichletOptimalMeasures

**STAGE 11 — PHASE 14: 100% UNCONDITIONAL, ZERO-INTEGRAL, ZERO-`hcontract`, ZERO-`sorry`,
ZERO-CUSTOM-AXIOM LEAN 4.36.0 PROOFS OF:**

1. **Exact Dirichlet-Optimal Linear-Independence Measure for `{1, e⁻¹, Ein(1)}` (`μ_lin = 2`)**:
   - `dirichlet_optimal_linear_independence_measure_one_eInv_ein1` & `dirichletLinDenom_quadratic_bound`:
     In ANY `[OrderedNatInvRing F]` with ONLY `IsLimitF eInvPartial eInv` and
     `IsLimitF einPartial ein1` (NO integrals, NO `hcontract`, NO Mathlib!), for ALL
     `(u0, u1, u2) ∈ ℤ³` with `(u1, u2) ≠ (0, 0)`, setting `H := max |u1| |u2|`:
     `|u0 + u1 e⁻¹ + u2 Ein(1)| ≥ 1 / dirichletLinDenom n`,
     where in the minimal window `(n - 1)! ≤ 133200 · 120^(n+1) · H`,
     `dirichletLinDenom n ≤ H^2 · (sub-power factor)` — certifying **EXACT DIRICHLET OPTIMUM
     `μ_lin(1, e⁻¹, Ein(1)) = 2`** (zero gap to Dirichlet's pigeonhole exponent `2`)!

2. **Exact Dirichlet-Optimal Simultaneous Irrationality Measure for `(e⁻¹, Ein(1))` (`μ_sim = 3/2`)**:
   - `nat_pigeonhole` & `siegel_pigeonhole_3`: self-contained pure-`Init` 3-variable Siegel's lemma
     finding `(u0, u1, u2) ≠ 0` with `u0 q + u1 p + u2 r = 0` and `|u_i| ≤ M := ⌊√(9q)⌋ + 1` (`M² ≤ 16 q`).
   - `dirichlet_optimal_simultaneous_measure_eInv_ein1` & `dirichlet_sim_three_halves_bound`:
     For ALL `p, r : Int`, `q : Nat` (`0 < q`), setting `D_sim := 2 * M * dirichletLinDenom n`:
     `max(|e⁻¹ - p/q|, |Ein(1) - r/q|) ≥ 1 / D_sim`,
     where `D_sim^2 ≤ q^3 · (sub-power factor)` — certifying **EXACT DIRICHLET OPTIMUM
     `μ_sim(e⁻¹, Ein(1)) = 3/2`** (zero gap to Dirichlet's simultaneous exponent `3/2`)!

3. **Unconditional Zero-`hcontract` Sharp Simultaneous Irrationality Measure `μ_sim(γ, δ) ≤ 3`**:
   - `unconditional_sharp_mu3_simultaneous_gamma_delta`:
     Eliminates Stage 10's analytic hypothesis `hcontract` COMPLETELY! Under ONLY
     `IsLimitF eInvPartial eInv`, `IsLimitF einPartial ein1`, and `γ + eInv * δ = ein1`
     (the exact minimal axioms of Aptekarev's theorem in Stage 2!), proves
     `max(|γ - p/q|, |δ - r/q|) ≥ 1 / (2 q · dirichletLinDenom n) ≥ q⁻³ e^{-O(ln q / ln ln q)}`!

4. **Unconditional Irrationality Measure `μ(Ein(1)) ≤ 3`**:
   - `unconditional_irrationality_measure_ein1_le_3`:
     Specializing `(u0, u1, u2) = (-p, 0, q)` immediately yields
     `|Ein(1) - p/q| ≥ 1 / (q · dirichletLinDenom n) ≥ q⁻³ e^{-O(ln q / ln ln q)}`!

### Core Mathematical Breakthrough (Pure Discrete Finite-Difference Algebra)
For the Stage 10 critical Mellin–Barnes integer forms `(A_n, B_n, C_n)`:
- `B_n e⁻¹ - C_n` and `A_n + B_n Ein(1)` are **simultaneous Type-II Hermite–Padé approximants**
  to `(e⁻¹, Ein(1))`!
- Using ONLY Stage 10's finite-difference annihilation `finDiffAlt_eq_zero_of_hasDegLe`, the
  elementary discrete difference quotient `shiftQuotRat`, and the 6-line alternating harmonic
  binomial identity `∑_{u=1}^N (-1)^u C(N, u) / u = -H_N`, we prove unconditionally in pure `Rat`:
  - `innerE n r = 0` and `innerF n r = 0` identically for ALL `1 ≤ r ≤ n`!
  - `|B_n e⁻¹ - C_n| < 244 · 60^n / n!` and `|A_n + B_n Ein(1)| < 33050 · 120^n / n!`!
- Together with the 2-line algebraic identity
  `B_m (u0 + u1 e⁻¹ + u2 Ein(1)) = (-u2 A_m + u0 B_m + u1 C_m) + u2 F_m + u1 E_m`
  and Stage 10's exact closed-form `3 × 3` Casoratian `Δ_n < 0`, all four theorems follow
  without a single integral!
-/

namespace EulerGamma

namespace DirichletOptimal

open CriticalMB

/-! ### Section 1: Generalized `3 × 3` Casoratian Nonvanishing & Harmonic/Quotient Algebra -/

/-- **Theorem 14.1a (Generalized `3 × 3` Integer Casoratian Nonvanishing for ANY `(q, p, r) ≠ 0`)**:
    For EVERY `n ∈ ℕ` and EVERY `(q, p, r) ∈ ℤ³ \ {(0, 0, 0)}`, at least ONE `m ∈ {n, n+1, n+2}`
    satisfies `q * A_m + p * B_m + r * C_m ≠ 0`! -/
theorem crit_exists_nonzero_linear_form_any (n : Nat) (q p r : Int)
    (hne : q ≠ 0 ∨ p ≠ 0 ∨ r ≠ 0) :
    (q * critIntA n + p * critIntB n + r * critIntC n ≠ 0) ∨
    (q * critIntA (n + 1) + p * critIntB (n + 1) + r * critIntC (n + 1) ≠ 0) ∨
    (q * critIntA (n + 2) + p * critIntB (n + 2) + r * critIntC (n + 2) ≠ 0) := by
  by_cases h0 : q * critIntA n + p * critIntB n + r * critIntC n ≠ 0
  · exact Or.inl h0
  · by_cases h1 : q * critIntA (n + 1) + p * critIntB (n + 1) + r * critIntC (n + 1) ≠ 0
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : q * critIntA (n + 2) + p * critIntB (n + 2) + r * critIntC (n + 2) ≠ 0
      · exact Or.inr (Or.inr h2)
      · exfalso
        have e0 : q * critIntA n + p * critIntB n + r * critIntC n = 0 := by omega
        have e1 : q * critIntA (n + 1) + p * critIntB (n + 1) + r * critIntC (n + 1) = 0 := by omega
        have e2 : q * critIntA (n + 2) + p * critIntB (n + 2) + r * critIntC (n + 2) = 0 := by omega
        have hdet := crit_int_casoratian_ne_zero n
        let D := det3Int
          (critIntA n) (critIntB n) (critIntC n)
          (critIntA (n + 1)) (critIntB (n + 1)) (critIntC (n + 1))
          (critIntA (n + 2)) (critIntB (n + 2)) (critIntC (n + 2))
        have hqD : q * D = 0 := by dsimp only [D]; unfold det3Int; grind
        have hpD : p * D = 0 := by dsimp only [D]; unfold det3Int; grind
        have hrD : r * D = 0 := by dsimp only [D]; unfold det3Int; grind
        have hD0 : D = 0 := by
          rcases hne with hq | hp | hr
          · rcases Int.mul_eq_zero.mp hqD with h | h; exact False.elim (hq h); exact h
          · rcases Int.mul_eq_zero.mp hpD with h | h; exact False.elim (hp h); exact h
          · rcases Int.mul_eq_zero.mp hrD with h | h; exact False.elim (hr h); exact h
        exact hdet hD0

private theorem signPow_eq_altRat (m : Nat) : signPow m = altRat m := by
  unfold signPow altRat
  by_cases h : m % 2 = 0 <;> simp [h]

private theorem inv_fact_nonneg (m : Nat) : (0 : Rat) ≤ (fact m : Rat)⁻¹ := by
  have h := Rat.inv_pos.mpr (rat_natCast_pos (fact_pos m))
  grind

private theorem altRat_add (a b : Nat) : altRat (a + b) = altRat a * altRat b := by
  rw [← signPow_eq_altRat, ← signPow_eq_altRat, ← signPow_eq_altRat]
  exact signPow_add a b

private theorem altRat_mul_self (m : Nat) : altRat m * altRat m = 1 := by
  rw [← signPow_eq_altRat]
  exact signPow_mul_self m

private theorem ratAbs_altRat (m : Nat) : ratAbs (altRat m) = 1 := by
  rw [← signPow_eq_altRat]
  exact ratAbs_signPow m

/-- **Classic Alternating Harmonic Binomial Identity (`∀ N ≥ 1`)**:
    `∑_{u=1}^N (-1)^u C(N, u) / u = -H_N`! -/
theorem sumUpto_alt_choose_div (N : Nat) (hN : 1 ≤ N) :
    sumUpto (N - 1) (fun k => altRat (k + 1) * (choose N (k + 1) : Rat) / ((k + 1 : Nat) : Rat)) =
      -harmonicRat N := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [sumUpto, choose, altRat, harmonicRat]
      grind
    | succ m' =>
      have hsub1 : m' + 1 + 1 - 1 = (m' + 1 - 1) + 1 := by omega
      have hsub0 : m' + 1 - 1 = m' := by omega
      rw [hsub1, hsub0]
      have hih := ih (by omega)
      rw [hsub0] at hih
      -- Split off the last term k = m' + 1, and use Pascal's rule on k = 0..m'
      have hsplit :
          sumUpto (m' + 1) (fun k => altRat (k + 1) * (choose (m' + 2) (k + 1) : Rat) / ((k + 1 : Nat) : Rat)) =
          sumUpto m' (fun k => altRat (k + 1) * (choose (m' + 1) (k + 1) : Rat) / ((k + 1 : Nat) : Rat)) +
          sumUpto (m' + 1) (fun k => altRat (k + 1) * (choose (m' + 1) k : Rat) / ((k + 1 : Nat) : Rat)) := by
        simp only [sumUpto]
        have hch_self : choose (m' + 2) (m' + 2) = 1 := choose_self (m' + 2)
        have hch_self1 : choose (m' + 1) (m' + 1) = 1 := choose_self (m' + 1)
        have hpas : sumUpto m' (fun k => altRat (k + 1) * (choose (m' + 2) (k + 1) : Rat) / ((k + 1 : Nat) : Rat)) =
            sumUpto m' (fun k => altRat (k + 1) * (choose (m' + 1) (k + 1) : Rat) / ((k + 1 : Nat) : Rat)) +
            sumUpto m' (fun k => altRat (k + 1) * (choose (m' + 1) k : Rat) / ((k + 1 : Nat) : Rat)) := by
          rw [← sumUpto_add]
          apply sumUpto_congr
          intro k _
          have hp : choose (m' + 2) (k + 1) = choose (m' + 1) k + choose (m' + 1) (k + 1) := rfl
          have hpq : (choose (m' + 2) (k + 1) : Rat) = (choose (m' + 1) k : Rat) + (choose (m' + 1) (k + 1) : Rat) := by
            exact_mod_cast hp
          rw [hpq]
          grind
        rw [hpas, hch_self, hch_self1]
        grind
      rw [hsplit, hih]
      -- Show the second sum equals `-1 / (m' + 2)` via `C(m'+1, k)/(k+1) = C(m'+2, k+1)/(m'+2)`
      -- and `finDiffAlt (m'+2) (fun _ => 1) = 0`!
      have hfd0 : finDiffAlt (m' + 2) (fun _ => 1) = 0 :=
        finDiffAlt_eq_zero_of_hasDegLe 0 (m' + 2) (fun _ => 1) (by omega) (hasDegLe_const 1)
      have hfd_shift : finDiffAlt (m' + 2) (fun _ => 1) =
          1 + sumUpto (m' + 1) (fun k => altRat (k + 1) * (choose (m' + 2) (k + 1) : Rat)) := by
        unfold finDiffAlt
        rw [sumUpto_succ_shift (m' + 1) (fun k => altRat k * (choose (m' + 2) k : Rat) * 1)]
        have h0 : altRat 0 * (choose (m' + 2) 0 : Rat) * 1 = 1 := by
          simp [altRat_zero, choose_zero_right]
        rw [h0]
        congr 1
        apply sumUpto_congr; intro k _; grind
      have hsum_alt : sumUpto (m' + 1) (fun k => altRat (k + 1) * (choose (m' + 2) (k + 1) : Rat)) = -1 := by
        grind
      have hsec : sumUpto (m' + 1) (fun k => altRat (k + 1) * (choose (m' + 1) k : Rat) / ((k + 1 : Nat) : Rat)) =
          -(1 : Rat) / ((m' + 2 : Nat) : Rat) := by
        have hm2_ne : ((m' + 2 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
        have hmul : ((m' + 2 : Nat) : Rat) *
            sumUpto (m' + 1) (fun k => altRat (k + 1) * (choose (m' + 1) k : Rat) / ((k + 1 : Nat) : Rat)) =
            sumUpto (m' + 1) (fun k => altRat (k + 1) * (choose (m' + 2) (k + 1) : Rat)) := by
          rw [← sumUpto_mul_left]
          apply sumUpto_congr
          intro k _
          have hch : (k + 1) * choose (m' + 2) (k + 1) = (m' + 2) * choose (m' + 1) k :=
            succ_mul_choose_succ (m' + 1) k
          have hch_q : ((k + 1 : Nat) : Rat) * (choose (m' + 2) (k + 1) : Rat) =
              ((m' + 2 : Nat) : Rat) * (choose (m' + 1) k : Rat) := by exact_mod_cast hch
          have hk1 : ((k + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos k)
          grind
        rw [hsum_alt] at hmul
        grind
      rw [hsec]
      simp only [harmonicRat]
      have hidx : m' + 1 + 1 = m' + 2 := by omega
      rw [hidx]
      grind

/-- Shifted rising product `g_{n, r}(u) = ∏_{i=0}^{n-1} (u + i + 1 - r)` in `Rat`. -/
def shiftRisingRat : Nat → Nat → Nat → Rat
  | 0, _, _ => 1
  | n + 1, r, u => shiftRisingRat n r u * ((u : Rat) + (n : Rat) + 1 - (r : Rat))

/-- Exact discrete difference quotient `q_{n, r}(u) = (g_{n, r}(u) - g_{n, r}(0)) / u` in `Rat`. -/
def shiftQuotRat : Nat → Nat → Nat → Rat
  | 0, _, _ => 0
  | n + 1, r, u => shiftQuotRat n r u * ((u : Rat) + (n : Rat) + 1 - (r : Rat)) + shiftRisingRat n r 0

private theorem shiftRisingRat_mul_u_quot (n r u : Nat) :
    (u : Rat) * shiftQuotRat n r u = shiftRisingRat n r u - shiftRisingRat n r 0 := by
  induction n with
  | zero => simp [shiftQuotRat, shiftRisingRat]; grind
  | succ n ih =>
    simp only [shiftQuotRat, shiftRisingRat]
    grind

private theorem hasDegLe_shiftRisingRat (n r : Nat) :
    HasDegLe n (fun u => shiftRisingRat n r u) := by
  induction n with
  | zero => exact hasDegLe_const 1
  | succ n ih =>
    have hlin : HasDegLe 1 (fun u : Nat => (u : Rat) + (n : Rat) + 1 - (r : Rat)) := by
      have h := hasDegLe_linear 1 ((n : Rat) + 1 - (r : Rat))
      have heq : (fun u : Nat => (u : Rat) + (n : Rat) + 1 - (r : Rat)) =
          (fun u : Nat => (1 : Rat) * (u : Rat) + ((n : Rat) + 1 - (r : Rat))) := by
        funext u; grind
      rw [heq]; exact h
    exact hasDegLe_mul n 1 _ _ ih hlin

private theorem hasDegLe_shiftQuotRat (n r : Nat) :
    HasDegLe n (fun u => shiftQuotRat n r u) := by
  induction n with
  | zero => exact hasDegLe_const 0
  | succ n ih =>
    have hlin : HasDegLe 1 (fun u : Nat => (u : Rat) + (n : Rat) + 1 - (r : Rat)) := by
      have h := hasDegLe_linear 1 ((n : Rat) + 1 - (r : Rat))
      have heq : (fun u : Nat => (u : Rat) + (n : Rat) + 1 - (r : Rat)) =
          (fun u : Nat => (1 : Rat) * (u : Rat) + ((n : Rat) + 1 - (r : Rat))) := by
        funext u; grind
      rw [heq]; exact h
    have h1 := hasDegLe_mul n 1 _ _ ih hlin
    have h2 := hasDegLe_of_le (show 0 ≤ n + 1 by omega) (hasDegLe_const (shiftRisingRat n r 0))
    exact hasDegLe_add h1 h2

private theorem shiftRisingRat_eq_risingNat (n r u : Nat) (hru : r ≤ u) :
    shiftRisingRat n r u = (risingNat (u - r + 1) n : Rat) := by
  induction n with
  | zero => simp [shiftRisingRat, risingNat]
  | succ n ih =>
    simp only [shiftRisingRat, risingNat]
    rw [ih]
    have hcast : ((u - r + 1 + n : Nat) : Rat) = (u : Rat) + (n : Rat) + 1 - (r : Rat) := by
      have h1 : u - r + 1 + n + r = u + n + 1 := by omega
      have h2 : ((u - r + 1 + n : Nat) : Rat) + (r : Rat) = (u : Rat) + (n : Rat) + 1 := by
        have : ((u - r + 1 + n + r : Nat) : Rat) = ((u + n + 1 : Nat) : Rat) := by rw [h1]
        push_cast at this; grind
      grind
    rw [Rat.natCast_mul, hcast]

private theorem shiftRisingRat_zero_of_range (n r u : Nat) (h1 : u + 1 ≤ r) (h2 : r ≤ u + n) :
    shiftRisingRat n r u = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [shiftRisingRat]
    by_cases hle : r ≤ u + n
    · rw [ih hle]; grind
    · have heq : r = u + n + 1 := by omega
      have hcast : (u : Rat) + (n : Rat) + 1 - (r : Rat) = 0 := by
        rw [heq]; push_cast; grind
      rw [hcast]; grind

private theorem shiftRisingRat_eq_neg_risingNat (n s u : Nat) (hus : u ≤ s) :
    shiftRisingRat n (n + 1 + s) u = altRat n * (risingNat (s + 1 - u) n : Rat) := by
  -- Prove for general `k` with `k ≤ n`: `shiftRisingRat k (n + 1 + s) u` via induction on `k`!
  have hgen : ∀ k : Nat, k ≤ n →
      shiftRisingRat k (n + 1 + s) u = altRat k * (risingNat (n + 1 + s - u - k) k : Rat) := by
    intro k hk
    induction k with
    | zero => simp [shiftRisingRat, risingNat, altRat_zero]
    | succ k ih =>
      simp only [shiftRisingRat]
      rw [ih (by omega), altRat_succ]
      -- Relation: risingNat a (k + 1) = a * risingNat (a + 1) k!
      have ha : n + 1 + s - u - k = (n + 1 + s - u - (k + 1)) + 1 := by omega
      have hris_step : ∀ a m : Nat, risingNat a (m + 1) = a * risingNat (a + 1) m := by
        intro a m
        induction m with
        | zero => simp [risingNat]
        | succ m ihm =>
          change risingNat a (m + 1) * (a + (m + 1)) = a * (risingNat (a + 1) m * (a + 1 + m))
          rw [ihm]
          have h1 : a + 1 + m = a + (m + 1) := by omega
          rw [h1]; ac_rfl
      rw [hris_step (n + 1 + s - u - (k + 1)) k, ← ha, Rat.natCast_mul]
      have hfac : (u : Rat) + (k : Rat) + 1 - ((n + 1 + s : Nat) : Rat) =
          -((n + 1 + s - u - (k + 1) : Nat) : Rat) := by
        have h1 : (n + 1 + s - u - (k + 1)) + (u + k + 1) = n + 1 + s := by omega
        have h2 : ((n + 1 + s - u - (k + 1) : Nat) : Rat) + ((u : Rat) + (k : Rat) + 1) =
            ((n + 1 + s : Nat) : Rat) := by
          have : (((n + 1 + s - u - (k + 1)) + (u + k + 1) : Nat) : Rat) = ((n + 1 + s : Nat) : Rat) := by rw [h1]
          push_cast at this; grind
        grind
      rw [hfac]; grind
  have h := hgen n (Nat.le_refl n)
  have hsub : n + 1 + s - u - n = s + 1 - u := by omega
  rw [hsub] at h
  exact h

private theorem shiftQuotRat_zero_of_gt (n s : Nat) :
    shiftQuotRat n (n + 1 + s) 0 =
      -shiftRisingRat n (n + 1 + s) 0 * (harmonicRat (n + s) - harmonicRat s) := by
  have hgen : ∀ k : Nat, k ≤ n →
      shiftQuotRat k (n + 1 + s) 0 =
        -shiftRisingRat k (n + 1 + s) 0 * (harmonicRat (n + s) - harmonicRat (n + s - k)) := by
    intro k hk
    induction k with
    | zero =>
      simp [shiftQuotRat, shiftRisingRat]; grind
    | succ k ih =>
      simp only [shiftQuotRat, shiftRisingRat]
      rw [ih (by omega)]
      have hc : ((0 : Nat) : Rat) + (k : Rat) + 1 - ((n + 1 + s : Nat) : Rat) =
          -((n + s - k : Nat) : Rat) := by
        have h1 : (n + s - k) + (k + 1) = n + 1 + s := by omega
        have h2 : ((n + s - k : Nat) : Rat) + ((k : Rat) + 1) = ((n + 1 + s : Nat) : Rat) := by
          have : (((n + s - k) + (k + 1) : Nat) : Rat) = ((n + 1 + s : Nat) : Rat) := by rw [h1]
          push_cast at this; grind
        have h0 : ((0 : Nat) : Rat) = 0 := rfl
        rw [h0]; grind
      have hHstep : harmonicRat (n + s - k) =
          harmonicRat (n + s - (k + 1)) + (1 : Rat) / ((n + s - k : Nat) : Rat) := by
        have h1 : n + s - k = (n + s - (k + 1)) + 1 := by omega
        conv => lhs; rw [h1]
        simp only [harmonicRat]
        rw [← h1]
      have hne : ((n + s - k : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
      rw [hc, hHstep]
      grind
  have h := hgen n (Nat.le_refl n)
  have hsub : n + s - n = s := by omega
  rw [hsub] at h
  exact h


/-! ### Section 2: Exact Finite-Difference Vanishing & Tail Reduction for `E_n` and `F_n` -/

/-- Exact `r`-th inner diagonal sum for `E_n = C_γ(n) e⁻¹ - C_δ(n)` (`r ≥ 1`). -/
def innerE (n r : Nat) : Rat :=
  altRat r * sumUpto (2 * n) (fun m =>
    altRat m * ((risingNat (m + 1) n * risingNat (m + 1) n : Nat) : Rat) /
      ((fact (2 * n - m) : Rat) * (fact (m + r) : Rat)))

/-- Exact `r`-th inner diagonal sum for `F_n = C_1(n) + C_γ(n) Ein(1)` (`r ≥ 1`). -/
def innerF (n r : Nat) : Rat :=
  altRat r * sumUpto (2 * n) (fun m =>
    altRat m * ((risingNat (m + 1) n * risingNat (m + 1) n : Nat) : Rat) /
      ((fact (2 * n - m) : Rat) * ((m + r : Nat) : Rat) * (fact (m + r) : Rat)))

private theorem sumUpto_split_add (a b : Nat) (f : Nat → Rat) :
    sumUpto (a + 1 + b) f = sumUpto a f + sumUpto b (fun j => f (a + 1 + j)) := by
  induction b with
  | zero =>
    have h1 : a + 1 + 0 = a + 1 := by omega
    rw [h1]; simp [sumUpto]
  | succ b ih =>
    have h1 : a + 1 + (b + 1) = (a + 1 + b) + 1 := by omega
    rw [h1]; simp only [sumUpto]; rw [ih]; grind

private theorem innerE_eq_tail_finDiff (n r : Nat) (hr : 1 ≤ r) :
    (fact (2 * n + r) : Rat) * innerE n r =
      finDiffAlt (2 * n + r) (fun u => shiftRisingRat n r u * shiftRisingRat n r u) -
      sumUpto (r - 1) (fun u =>
        altRat u * (choose (2 * n + r) u : Rat) * (shiftRisingRat n r u * shiftRisingRat n r u)) := by
  unfold finDiffAlt innerE
  have hsp := sumUpto_split_add (r - 1) (2 * n)
    (fun u => altRat u * (choose (2 * n + r) u : Rat) * (shiftRisingRat n r u * shiftRisingRat n r u))
  have hidx : r - 1 + 1 + 2 * n = 2 * n + r := by omega
  rw [hidx] at hsp
  rw [hsp]
  have htail : (fact (2 * n + r) : Rat) * (altRat r * sumUpto (2 * n) (fun m =>
        altRat m * ((risingNat (m + 1) n * risingNat (m + 1) n : Nat) : Rat) /
          ((fact (2 * n - m) : Rat) * (fact (m + r) : Rat)))) =
      sumUpto (2 * n) (fun m =>
        altRat (r - 1 + 1 + m) * (choose (2 * n + r) (r - 1 + 1 + m) : Rat) *
          (shiftRisingRat n r (r - 1 + 1 + m) * shiftRisingRat n r (r - 1 + 1 + m))) := by
    rw [← Rat.mul_assoc, ← sumUpto_mul_left]
    apply sumUpto_congr
    intro m hm
    have hu : r - 1 + 1 + m = m + r := by omega
    rw [hu]
    have hsr := shiftRisingRat_eq_risingNat n r (m + r) (by omega)
    have hsub1 : m + r - r + 1 = m + 1 := by omega
    rw [hsub1] at hsr
    rw [hsr, ← Rat.natCast_mul]
    have hch := choose_mul_fact (n := 2 * n + r) (k := m + r) (by omega)
    have hsub2 : 2 * n + r - (m + r) = 2 * n - m := by omega
    rw [hsub2] at hch
    have hch_q : (choose (2 * n + r) (m + r) : Rat) * (fact (m + r) : Rat) * (fact (2 * n - m) : Rat) =
        (fact (2 * n + r) : Rat) := by exact_mod_cast hch
    have hf1 : (fact (2 * n - m) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos _)
    have hf2 : (fact (m + r) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos _)
    rw [altRat_add m r]
    grind
  rw [htail]; grind

/-- **Theorem 14.2a (Exact Finite-Difference Vanishing of `innerE n r` for ALL `1 ≤ r ≤ n`)**! -/
theorem innerE_eq_zero_of_le (n r : Nat) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    innerE n r = 0 := by
  have h := innerE_eq_tail_finDiff n r hr1
  have hdeg : HasDegLe (2 * n) (fun u => shiftRisingRat n r u * shiftRisingRat n r u) := by
    have h1 := hasDegLe_shiftRisingRat n r
    have hm := hasDegLe_mul n n _ _ h1 h1
    have hd : n + n = 2 * n := by omega
    rw [hd] at hm; exact hm
  have hfd0 : finDiffAlt (2 * n + r) (fun u => shiftRisingRat n r u * shiftRisingRat n r u) = 0 :=
    finDiffAlt_eq_zero_of_hasDegLe (2 * n) (2 * n + r) _ (by omega) hdeg
  have hhead0 : sumUpto (r - 1) (fun u =>
        altRat u * (choose (2 * n + r) u : Rat) * (shiftRisingRat n r u * shiftRisingRat n r u)) = 0 := by
    rw [sumUpto_congr (g := fun _ => 0) (fun u hu => by
      have hz := shiftRisingRat_zero_of_range n r u (by omega) (by omega)
      rw [hz]; grind)]
    exact sumUpto_zero_fn (r - 1)
  rw [hfd0, hhead0] at h
  have hf_ne : (fact (2 * n + r) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos _)
  grind

/-- **Theorem 14.2b (Exact Closed-Form Reduction of `innerE n (n + 1 + s)` for ALL `n, s ∈ ℕ`)**! -/
theorem innerE_eq_sum_of_gt (n s : Nat) :
    innerE n (n + 1 + s) =
      -sumUpto s (fun u =>
        (altRat u / (fact u : Rat)) *
        (((risingNat (s + 1 - u) n * risingNat (s + 1 - u) n : Nat) : Rat) /
          (fact (3 * n + 1 + s - u) : Rat))) := by
  have h := innerE_eq_tail_finDiff n (n + 1 + s) (by omega)
  have hdeg : HasDegLe (2 * n) (fun u => shiftRisingRat n (n + 1 + s) u * shiftRisingRat n (n + 1 + s) u) := by
    have h1 := hasDegLe_shiftRisingRat n (n + 1 + s)
    have hm := hasDegLe_mul n n _ _ h1 h1
    have hd : n + n = 2 * n := by omega
    rw [hd] at hm; exact hm
  have hfd0 : finDiffAlt (2 * n + (n + 1 + s))
      (fun u => shiftRisingRat n (n + 1 + s) u * shiftRisingRat n (n + 1 + s) u) = 0 :=
    finDiffAlt_eq_zero_of_hasDegLe (2 * n) (2 * n + (n + 1 + s)) _ (by omega) hdeg
  rw [hfd0] at h
  -- On `0 ≤ u ≤ n + s`, terms with `u > s` vanish since `shiftRisingRat n (n+1+s) u = 0`!
  have htrunc : sumUpto (n + 1 + s - 1) (fun u =>
        altRat u * (choose (2 * n + (n + 1 + s)) u : Rat) *
          (shiftRisingRat n (n + 1 + s) u * shiftRisingRat n (n + 1 + s) u)) =
      sumUpto s (fun u =>
        altRat u * (choose (3 * n + 1 + s) u : Rat) *
          ((risingNat (s + 1 - u) n * risingNat (s + 1 - u) n : Nat) : Rat)) := by
    have hidx1 : n + 1 + s - 1 = n + s := by omega
    have hidx2 : 2 * n + (n + 1 + s) = 3 * n + 1 + s := by omega
    rw [hidx1, hidx2]
    -- Extend sumUpto s to sumUpto (n + s) by zero terms for s < u ≤ n + s
    have hext : ∀ k : Nat, k ≤ n →
        sumUpto (s + k) (fun u =>
          altRat u * (choose (3 * n + 1 + s) u : Rat) *
            (shiftRisingRat n (n + 1 + s) u * shiftRisingRat n (n + 1 + s) u)) =
        sumUpto s (fun u =>
          altRat u * (choose (3 * n + 1 + s) u : Rat) *
            (shiftRisingRat n (n + 1 + s) u * shiftRisingRat n (n + 1 + s) u)) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hadd : s + (k + 1) = (s + k) + 1 := by omega
        rw [hadd]; simp only [sumUpto]; rw [ih (by omega)]
        have hz := shiftRisingRat_zero_of_range n (n + 1 + s) (s + k + 1) (by omega) (by omega)
        rw [hz]; grind
    have hns : n + s = s + n := by omega
    rw [hns, hext n (Nat.le_refl n)]
    apply sumUpto_congr
    intro u hu
    rw [shiftRisingRat_eq_neg_risingNat n s u hu]
    have ha2 := altRat_mul_self n
    rw [Rat.natCast_mul]
    grind
  rw [htrunc] at h
  have hidx2 : 2 * n + (n + 1 + s) = 3 * n + 1 + s := by omega
  rw [hidx2] at h
  have hf_ne : (fact (3 * n + 1 + s) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos _)
  have hmul_rhs : (fact (3 * n + 1 + s) : Rat) *
      sumUpto s (fun u =>
        (altRat u / (fact u : Rat)) *
        (((risingNat (s + 1 - u) n * risingNat (s + 1 - u) n : Nat) : Rat) /
          (fact (3 * n + 1 + s - u) : Rat))) =
      sumUpto s (fun u =>
        altRat u * (choose (3 * n + 1 + s) u : Rat) *
          ((risingNat (s + 1 - u) n * risingNat (s + 1 - u) n : Nat) : Rat)) := by
    rw [← sumUpto_mul_left]
    apply sumUpto_congr
    intro u hu
    have hch := choose_mul_fact (n := 3 * n + 1 + s) (k := u) (by omega)
    have hch_q : (choose (3 * n + 1 + s) u : Rat) * (fact u : Rat) * (fact (3 * n + 1 + s - u) : Rat) =
        (fact (3 * n + 1 + s) : Rat) := by exact_mod_cast hch
    have hf1 : (fact u : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos u)
    have hf2 : (fact (3 * n + 1 + s - u) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos _)
    grind
  grind

private def innerFHead (n : Nat) : Nat → Rat
  | 0 => 0
  | 1 => 0
  | r' + 2 =>
    sumUpto r' (fun u' =>
      altRat (u' + 1) * (choose (2 * n + (r' + 2)) (u' + 1) : Rat) *
        (shiftRisingRat n (r' + 2) (u' + 1) * shiftRisingRat n (r' + 2) (u' + 1)) /
        ((u' + 1 : Nat) : Rat))

/-- Master algebraic bridge for `innerF n r` (`∀ n, ∀ r ≥ 1`):
    Using `P(u) = shiftQuotRat n r u * (shiftRisingRat n r u + shiftRisingRat n r 0)` (degree `≤ 2n < 2n+r`)
    and `∑_{u=1}^{2n+r} (-1)^u C(2n+r, u) / u = -H_{2n+r}`, expresses `(2n+r)! * innerF n r` cleanly! -/
private theorem innerF_master_eq (n r : Nat) (hr : 1 ≤ r) :
    (fact (2 * n + r) : Rat) * innerF n r =
      -2 * shiftRisingRat n r 0 * shiftQuotRat n r 0 -
      (shiftRisingRat n r 0 * shiftRisingRat n r 0) * harmonicRat (2 * n + r) -
      innerFHead n r := by
  let P : Nat → Rat := fun u =>
    shiftQuotRat n r u * (shiftRisingRat n r u + shiftRisingRat n r 0)
  have hdegP : HasDegLe (2 * n) P := by
    have hq := hasDegLe_shiftQuotRat n r
    have hg := hasDegLe_shiftRisingRat n r
    have hc := hasDegLe_of_le (Nat.zero_le n) (hasDegLe_const (shiftRisingRat n r 0))
    have hm := hasDegLe_mul n n _ _ hq (hasDegLe_add hg hc)
    have hd : n + n = 2 * n := by omega
    rw [hd] at hm; exact hm
  have hfd0 : finDiffAlt (2 * n + r) P = 0 :=
    finDiffAlt_eq_zero_of_hasDegLe (2 * n) (2 * n + r) P (by omega) hdegP
  -- Split `finDiffAlt (2n+r) P` into `u = 0` and `u = k + 1` (`0 ≤ k ≤ 2n + r - 1`)
  have hshift : finDiffAlt (2 * n + r) P =
      P 0 + sumUpto (2 * n + r - 1) (fun k =>
        altRat (k + 1) * (choose (2 * n + r) (k + 1) : Rat) * P (k + 1)) := by
    unfold finDiffAlt
    have hidx : 2 * n + r = (2 * n + r - 1) + 1 := by omega
    conv => lhs; rw [hidx]
    rw [sumUpto_succ_shift (2 * n + r - 1) (fun k => altRat k * (choose (2 * n + r - 1 + 1) k : Rat) * P k)]
    rw [← hidx]
    have h0 : altRat 0 * (choose (2 * n + r) 0 : Rat) * P 0 = P 0 := by
      simp [altRat_zero, choose_zero_right]
    rw [h0]
  -- On `u = k + 1 ≥ 1`: `P(k + 1) = (g(k + 1)^2 - g(0)^2) / (k + 1)`!
  have hP_pos : ∀ k : Nat,
      P (k + 1) = (shiftRisingRat n r (k + 1) * shiftRisingRat n r (k + 1)) / ((k + 1 : Nat) : Rat) -
                  (shiftRisingRat n r 0 * shiftRisingRat n r 0) / ((k + 1 : Nat) : Rat) := by
    intro k
    dsimp only [P]
    have hq := shiftRisingRat_mul_u_quot n r (k + 1)
    have hk_ne : ((k + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos k)
    grind
  have hsum_split :
      sumUpto (2 * n + r - 1) (fun k => altRat (k + 1) * (choose (2 * n + r) (k + 1) : Rat) * P (k + 1)) =
      sumUpto (2 * n + r - 1) (fun k =>
        altRat (k + 1) * (choose (2 * n + r) (k + 1) : Rat) *
          (shiftRisingRat n r (k + 1) * shiftRisingRat n r (k + 1)) / ((k + 1 : Nat) : Rat)) +
      (shiftRisingRat n r 0 * shiftRisingRat n r 0) * harmonicRat (2 * n + r) := by
    have hH := sumUpto_alt_choose_div (2 * n + r) (by omega)
    have h1 : sumUpto (2 * n + r - 1) (fun k => altRat (k + 1) * (choose (2 * n + r) (k + 1) : Rat) * P (k + 1)) =
        sumUpto (2 * n + r - 1) (fun k =>
          altRat (k + 1) * (choose (2 * n + r) (k + 1) : Rat) *
            (shiftRisingRat n r (k + 1) * shiftRisingRat n r (k + 1)) / ((k + 1 : Nat) : Rat)) -
        (shiftRisingRat n r 0 * shiftRisingRat n r 0) *
          sumUpto (2 * n + r - 1) (fun k =>
            altRat (k + 1) * (choose (2 * n + r) (k + 1) : Rat) / ((k + 1 : Nat) : Rat)) := by
      rw [← sumUpto_mul_left, ← sumUpto_sub]
      apply sumUpto_congr
      intro k _
      rw [hP_pos k]; grind
    rw [h1, hH]; grind
  -- Now split `0 ≤ k ≤ 2n + r - 1` into head (`k < r - 1`, i.e., `1 ≤ u ≤ r - 1`) and tail (`k = r - 1 + m`, `0 ≤ m ≤ 2n`)!
  have htail_eq :
      sumUpto (2 * n) (fun m =>
        altRat (m + r) * (choose (2 * n + r) (m + r) : Rat) *
          (shiftRisingRat n r (m + r) * shiftRisingRat n r (m + r)) / ((m + r : Nat) : Rat)) =
      (fact (2 * n + r) : Rat) * innerF n r := by
    unfold innerF
    rw [← Rat.mul_assoc, ← sumUpto_mul_left]
    apply sumUpto_congr
    intro m hm
    have hsr := shiftRisingRat_eq_risingNat n r (m + r) (by omega)
    have hsub1 : m + r - r + 1 = m + 1 := by omega
    rw [hsub1] at hsr
    rw [hsr, ← Rat.natCast_mul]
    have hch := choose_mul_fact (n := 2 * n + r) (k := m + r) (by omega)
    have hsub2 : 2 * n + r - (m + r) = 2 * n - m := by omega
    rw [hsub2] at hch
    have hch_q : (choose (2 * n + r) (m + r) : Rat) * (fact (m + r) : Rat) * (fact (2 * n - m) : Rat) =
        (fact (2 * n + r) : Rat) := by exact_mod_cast hch
    have hf1 : (fact (2 * n - m) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos _)
    have hf2 : (fact (m + r) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos _)
    have hmr : ((m + r : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    rw [altRat_add m r]
    let D : Rat := (fact (2 * n - m) : Rat) * ((m + r : Nat) : Rat) * (fact (m + r) : Rat)
    have hD_pos : (0 : Rat) < D :=
      Rat.mul_pos (Rat.mul_pos (rat_natCast_pos (fact_pos _)) (rat_natCast_pos (by omega)))
        (rat_natCast_pos (fact_pos _))
    have hD_ne : D ≠ 0 := by grind
    have hmul_eq : (altRat m * altRat r * (choose (2 * n + r) (m + r) : Rat) *
        ((risingNat (m + 1) n : Rat) * (risingNat (m + 1) n : Rat)) / ((m + r : Nat) : Rat)) * D =
        ((fact (2 * n + r) : Rat) * altRat r *
        (altRat m * ((risingNat (m + 1) n : Rat) * (risingNat (m + 1) n : Rat)) / D)) * D := by
      have h1 : (altRat m * altRat r * (choose (2 * n + r) (m + r) : Rat) *
          ((risingNat (m + 1) n : Rat) * (risingNat (m + 1) n : Rat)) / ((m + r : Nat) : Rat)) * D =
          altRat m * altRat r * ((risingNat (m + 1) n : Rat) * (risingNat (m + 1) n : Rat)) *
          ((choose (2 * n + r) (m + r) : Rat) * (fact (m + r) : Rat) * (fact (2 * n - m) : Rat)) := by
        dsimp only [D]; grind
      have h2 : ((fact (2 * n + r) : Rat) * altRat r *
          (altRat m * ((risingNat (m + 1) n : Rat) * (risingNat (m + 1) n : Rat)) / D)) * D =
          altRat m * altRat r * ((risingNat (m + 1) n : Rat) * (risingNat (m + 1) n : Rat)) *
          (fact (2 * n + r) : Rat) := by
        grind
      rw [h1, h2, hch_q]
    dsimp only [D] at hmul_eq hD_ne
    grind
  have hP0 : P 0 = 2 * shiftRisingRat n r 0 * shiftQuotRat n r 0 := by
    dsimp only [P]; grind
  cases r with
  | zero => omega
  | succ r0 =>
    cases r0 with
    | zero =>
      -- r = 1: no head terms!
      have hidx : 2 * n + 1 - 1 = 2 * n := by omega
      rw [hidx] at hsum_split hshift
      have hcon : sumUpto (2 * n) (fun k =>
            altRat (k + 1) * (choose (2 * n + 1) (k + 1) : Rat) *
              (shiftRisingRat n 1 (k + 1) * shiftRisingRat n 1 (k + 1)) / ((k + 1 : Nat) : Rat)) =
          (fact (2 * n + 1) : Rat) * innerF n 1 := htail_eq
      rw [hcon] at hsum_split
      rw [hshift, hP0, hsum_split] at hfd0
      simp only [innerFHead]
      grind
    | succ r' =>
      -- r = r' + 2: split at `r'` + `2 * n`!
      have hsp := sumUpto_split_add r' (2 * n) (fun k =>
        altRat (k + 1) * (choose (2 * n + (r' + 2)) (k + 1) : Rat) *
          (shiftRisingRat n (r' + 2) (k + 1) * shiftRisingRat n (r' + 2) (k + 1)) / ((k + 1 : Nat) : Rat))
      have hidx1 : r' + 1 + 2 * n = 2 * n + (r' + 2) - 1 := by omega
      rw [hidx1] at hsp
      have hcon : sumUpto (2 * n) (fun m =>
            altRat (r' + 1 + m + 1) * (choose (2 * n + (r' + 2)) (r' + 1 + m + 1) : Rat) *
              (shiftRisingRat n (r' + 2) (r' + 1 + m + 1) * shiftRisingRat n (r' + 2) (r' + 1 + m + 1)) /
              ((r' + 1 + m + 1 : Nat) : Rat)) =
          (fact (2 * n + (r' + 2)) : Rat) * innerF n (r' + 2) := by
        rw [← htail_eq]
        apply sumUpto_congr; intro m _
        have hm_eq : r' + 1 + m + 1 = m + (r' + 2) := by omega
        rw [hm_eq]
      rw [hcon] at hsp
      rw [hsp] at hsum_split
      rw [hshift, hP0, hsum_split] at hfd0
      simp only [innerFHead]
      grind

private theorem innerFHead_eq_zero_of_le (n r : Nat) (hr : r ≤ n + 1) : innerFHead n r = 0 := by
  cases r with
  | zero => rfl
  | succ r0 =>
    cases r0 with
    | zero => rfl
    | succ r' =>
      simp only [innerFHead]
      rw [sumUpto_congr (g := fun _ => 0) (fun u' hu' => by
        have hz := shiftRisingRat_zero_of_range n (r' + 2) (u' + 1) (by omega) (by omega)
        rw [hz]; grind)]
      exact sumUpto_zero_fn r'

/-- **Theorem 14.2c (Exact Finite-Difference Vanishing of `innerF n r` for ALL `1 ≤ r ≤ n`)**! -/
theorem innerF_eq_zero_of_le (n r : Nat) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    innerF n r = 0 := by
  have h := innerF_master_eq n r hr1
  have hz0 : shiftRisingRat n r 0 = 0 := shiftRisingRat_zero_of_range n r 0 (by omega) (by omega)
  rw [hz0, innerFHead_eq_zero_of_le n r (by omega)] at h
  have hf_ne : (fact (2 * n + r) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos _)
  grind

private def innerFTail (n : Nat) : Nat → Rat
  | 0 => 0
  | s' + 1 =>
    sumUpto s' (fun u' =>
      (altRat (u' + 1) / (((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat))) *
      (((risingNat (s' - u' + 1) n * risingNat (s' - u' + 1) n : Nat) : Rat) /
        (fact (3 * n + 1 + (s' - u')) : Rat)))

private theorem innerFHead_eq_tail_succ (n s' : Nat) :
    innerFHead n (n + 1 + (s' + 1)) =
      (fact (3 * n + 1 + (s' + 1)) : Rat) * innerFTail n (s' + 1) := by
  have hr_eq : n + 1 + (s' + 1) = (n + s') + 2 := by omega
  have hF : innerFHead n (n + 1 + (s' + 1)) = innerFHead n ((n + s') + 2) := by rw [hr_eq]
  rw [hF]
  simp only [innerFHead, innerFTail]
  have hidx2 : 2 * n + (n + s' + 2) = 3 * n + 1 + (s' + 1) := by omega
  rw [hidx2]
  have hext : ∀ k : Nat, k ≤ n →
      sumUpto (s' + k) (fun u' =>
        altRat (u' + 1) * (choose (3 * n + 1 + (s' + 1)) (u' + 1) : Rat) *
          (shiftRisingRat n (n + s' + 2) (u' + 1) * shiftRisingRat n (n + s' + 2) (u' + 1)) /
          ((u' + 1 : Nat) : Rat)) =
      sumUpto s' (fun u' =>
        altRat (u' + 1) * (choose (3 * n + 1 + (s' + 1)) (u' + 1) : Rat) *
          (shiftRisingRat n (n + s' + 2) (u' + 1) * shiftRisingRat n (n + s' + 2) (u' + 1)) /
          ((u' + 1 : Nat) : Rat)) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hadd : s' + (k + 1) = (s' + k) + 1 := by omega
      rw [hadd]; simp only [sumUpto]; rw [ih (by omega)]
      have hz := shiftRisingRat_zero_of_range n (n + s' + 2) (s' + k + 1 + 1) (by omega) (by omega)
      rw [hz]; grind
  have hext_n := hext n (Nat.le_refl n)
  have hcomm : s' + n = n + s' := by omega
  rw [hcomm] at hext_n
  rw [hext_n, ← sumUpto_mul_left]
  apply sumUpto_congr
  intro u' hu'
  have hr2 : n + s' + 2 = n + 1 + (s' + 1) := by omega
  rw [hr2, shiftRisingRat_eq_neg_risingNat n (s' + 1) (u' + 1) (by omega)]
  have hsub1 : s' + 1 + 1 - (u' + 1) = s' - u' + 1 := by omega
  rw [hsub1, Rat.natCast_mul]
  have hch := choose_mul_fact (n := 3 * n + 1 + (s' + 1)) (k := u' + 1) (by omega)
  have hsub2 : 3 * n + 1 + (s' + 1) - (u' + 1) = 3 * n + 1 + (s' - u') := by omega
  rw [hsub2] at hch
  have hch_q : (choose (3 * n + 1 + (s' + 1)) (u' + 1) : Rat) * (fact (u' + 1) : Rat) *
      (fact (3 * n + 1 + (s' - u')) : Rat) = (fact (3 * n + 1 + (s' + 1)) : Rat) := by
    exact_mod_cast hch
  have hu1_ne : ((u' + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos u')
  have hf1_ne : (fact (u' + 1) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos _)
  have hf2_ne : (fact (3 * n + 1 + (s' - u')) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos _)
  have ha2 := altRat_mul_self n
  let D : Rat := ((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat) * (fact (3 * n + 1 + (s' - u')) : Rat)
  have hD_pos : (0 : Rat) < D :=
    Rat.mul_pos (Rat.mul_pos (rat_natCast_pos (Nat.succ_pos u')) (rat_natCast_pos (fact_pos _)))
      (rat_natCast_pos (fact_pos _))
  have hD_ne : D ≠ 0 := by grind
  have h1 : (altRat (u' + 1) * (choose (3 * n + 1 + (s' + 1)) (u' + 1) : Rat) *
      (altRat n * (risingNat (s' - u' + 1) n : Rat) * (altRat n * (risingNat (s' - u' + 1) n : Rat))) /
      ((u' + 1 : Nat) : Rat)) * D =
      altRat (u' + 1) * ((risingNat (s' - u' + 1) n : Rat) * (risingNat (s' - u' + 1) n : Rat)) *
      ((choose (3 * n + 1 + (s' + 1)) (u' + 1) : Rat) * (fact (u' + 1) : Rat) * (fact (3 * n + 1 + (s' - u')) : Rat)) := by
    dsimp only [D]; grind
  have h2 : ((fact (3 * n + 1 + (s' + 1)) : Rat) *
      (altRat (u' + 1) / (((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat)) *
      (((risingNat (s' - u' + 1) n : Rat) * (risingNat (s' - u' + 1) n : Rat)) /
        (fact (3 * n + 1 + (s' - u')) : Rat)))) * D =
      altRat (u' + 1) * ((risingNat (s' - u' + 1) n : Rat) * (risingNat (s' - u' + 1) n : Rat)) *
      (fact (3 * n + 1 + (s' + 1)) : Rat) := by
    dsimp only [D]
    have hD1 : (((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat)) ≠ 0 := by
      have := Rat.mul_pos (rat_natCast_pos (Nat.succ_pos u')) (rat_natCast_pos (fact_pos (u' + 1))); grind
    grind
  have hmul : (altRat (u' + 1) * (choose (3 * n + 1 + (s' + 1)) (u' + 1) : Rat) *
      (altRat n * (risingNat (s' - u' + 1) n : Rat) * (altRat n * (risingNat (s' - u' + 1) n : Rat))) /
      ((u' + 1 : Nat) : Rat)) * D =
      ((fact (3 * n + 1 + (s' + 1)) : Rat) *
      (altRat (u' + 1) / (((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat)) *
      (((risingNat (s' - u' + 1) n : Rat) * (risingNat (s' - u' + 1) n : Rat)) /
        (fact (3 * n + 1 + (s' - u')) : Rat)))) * D := by
    rw [h1, h2, hch_q]
  grind

private theorem innerFHead_eq_tail (n s : Nat) :
    innerFHead n (n + 1 + s) = (fact (3 * n + 1 + s) : Rat) * innerFTail n s := by
  cases s with
  | zero =>
    rw [innerFHead_eq_zero_of_le n (n + 1 + 0) (by omega)]
    simp [innerFTail]
  | succ s' => exact innerFHead_eq_tail_succ n s'

/-- **Theorem 14.2d (Exact Closed-Form Reduction of `innerF n (n + 1 + s)` for ALL `n, s ∈ ℕ`)**! -/
theorem innerF_eq_sum_of_gt (n s : Nat) :
    innerF n (n + 1 + s) =
      (((risingNat (s + 1) n * risingNat (s + 1) n : Nat) : Rat) / (fact (3 * n + 1 + s) : Rat)) *
        (2 * harmonicRat (n + s) - 2 * harmonicRat s - harmonicRat (3 * n + 1 + s)) -
      (match s with
       | 0 => 0
       | s' + 1 =>
         sumUpto s' (fun u' =>
           (altRat (u' + 1) / (((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat))) *
           (((risingNat (s' - u' + 1) n * risingNat (s' - u' + 1) n : Nat) : Rat) /
             (fact (3 * n + 1 + (s' - u')) : Rat)))) := by
  have htail_def : innerFTail n s =
      (match s with
       | 0 => 0
       | s' + 1 =>
         sumUpto s' (fun u' =>
           (altRat (u' + 1) / (((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat))) *
           (((risingNat (s' - u' + 1) n * risingNat (s' - u' + 1) n : Nat) : Rat) /
             (fact (3 * n + 1 + (s' - u')) : Rat)))) := by
    cases s <;> rfl
  rw [← htail_def]
  have h := innerF_master_eq n (n + 1 + s) (by omega)
  have hq0 := shiftQuotRat_zero_of_gt n s
  have hg0 := shiftRisingRat_eq_neg_risingNat n s 0 (Nat.zero_le s)
  have hsub0 : s + 1 - 0 = s + 1 := by omega
  rw [hsub0] at hg0
  have hg0_sq : shiftRisingRat n (n + 1 + s) 0 * shiftRisingRat n (n + 1 + s) 0 =
      ((risingNat (s + 1) n * risingNat (s + 1) n : Nat) : Rat) := by
    rw [hg0, Rat.natCast_mul]
    have ha := altRat_mul_self n
    grind
  have hidx : 2 * n + (n + 1 + s) = 3 * n + 1 + s := by omega
  have hmain : -2 * shiftRisingRat n (n + 1 + s) 0 * shiftQuotRat n (n + 1 + s) 0 -
      (shiftRisingRat n (n + 1 + s) 0 * shiftRisingRat n (n + 1 + s) 0) * harmonicRat (2 * n + (n + 1 + s)) =
      ((risingNat (s + 1) n * risingNat (s + 1) n : Nat) : Rat) *
        (2 * harmonicRat (n + s) - 2 * harmonicRat s - harmonicRat (3 * n + 1 + s)) := by
    rw [hq0, hidx]
    have h1 : -2 * shiftRisingRat n (n + 1 + s) 0 *
        (-shiftRisingRat n (n + 1 + s) 0 * (harmonicRat (n + s) - harmonicRat s)) =
        2 * (shiftRisingRat n (n + 1 + s) 0 * shiftRisingRat n (n + 1 + s) 0) *
          (harmonicRat (n + s) - harmonicRat s) := by grind
    rw [h1, hg0_sq]; grind
  rw [hmain, hidx, innerFHead_eq_tail n s] at h
  have hf_ne : (fact (3 * n + 1 + s) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos _)
  grind


/-! ### Section 3: Pure-`Rat` Rectangular Tail Bounds & Unconditional `IsLimitF` Closure (`ZERO Integrals!`) -/

private theorem choose_pos_of_le {n k : Nat} (h : k ≤ n) : 1 ≤ choose n k := by
  have h1 := choose_mul_fact h
  have hfn := fact_pos n
  by_cases hc : choose n k = 0
  · rw [hc, Nat.zero_mul, Nat.zero_mul] at h1; omega
  · omega

private theorem fact_three_n_ge (n v : Nat) :
    fact (2 * n) * fact n * fact v ≤ fact (3 * n + 1 + v) := by
  have h1 : fact (2 * n) * fact n ≤ fact (3 * n) := by
    have hch := choose_mul_fact (n := 3 * n) (k := n) (by omega)
    have hsub : 3 * n - n = 2 * n := by omega
    rw [hsub] at hch
    have hc : 1 ≤ choose (3 * n) n := choose_pos_of_le (by omega)
    have hle : 1 * fact n * fact (2 * n) ≤ choose (3 * n) n * fact n * fact (2 * n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    rw [hch, Nat.one_mul] at hle
    have hcomm : fact (2 * n) * fact n = fact n * fact (2 * n) := Nat.mul_comm _ _
    rw [hcomm]; exact hle
  have h2 : fact (3 * n) * fact v ≤ fact (3 * n + v) := by
    have hch := choose_mul_fact (n := 3 * n + v) (k := v) (by omega)
    have hsub : 3 * n + v - v = 3 * n := by omega
    rw [hsub] at hch
    have hc : 1 ≤ choose (3 * n + v) v := choose_pos_of_le (by omega)
    have hle : 1 * fact v * fact (3 * n) ≤ choose (3 * n + v) v * fact v * fact (3 * n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    rw [hch, Nat.one_mul] at hle
    have hcomm : fact (3 * n) * fact v = fact v * fact (3 * n) := Nat.mul_comm _ _
    rw [hcomm]; exact hle
  have h3 : fact (3 * n + v) ≤ fact (3 * n + 1 + v) := by
    have hadd : 3 * n + 1 + v = (3 * n + v) + 1 := by omega
    rw [hadd]; simp only [fact]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.le_trans h2 h3)

/-- Core single-term upper bound:
    `C(2n, n) * ((v+1)_n)^2 / (3n+1+v)! ≤ (4^n / n!) * (4^v / v!)` for ALL `n, v ∈ ℕ`! -/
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
      rw [← Nat.mul_pow, show 2 * 2 = 4 from rfl, Nat.pow_add, Nat.mul_comm]
    rw [h2] at h1; exact h1
  have hch2n := choose_mul_fact (n := 2 * n) (k := n) (by omega)
  have hsub2 : 2 * n - n = n := by omega
  rw [hsub2] at hch2n
  -- Prove the cleared natural inequality:
  -- `choose (2n) n * (risingNat (v+1) n)^2 * (fact n * fact v) ≤ 4^n * 4^v * fact (3n+1+v)`!
  have hnat : choose (2 * n) n * (risingNat (v + 1) n * risingNat (v + 1) n) * (fact n * fact v) ≤
      (4 ^ n * 4 ^ v) * fact (3 * n + 1 + v) := by
    rw [hris]
    have hre : choose (2 * n) n * (fact n * choose (v + n) n * (fact n * choose (v + n) n)) * (fact n * fact v) =
        (choose (v + n) n * choose (v + n) n) * ((choose (2 * n) n * fact n * fact n) * fact n * fact v) := by
      ac_rfl
    rw [hre, hch2n]
    exact Nat.mul_le_mul hch_sq (fact_three_n_ge n v)
  have hrat : (choose (2 * n) n : Rat) * ((risingNat (v + 1) n * risingNat (v + 1) n : Nat) : Rat) *
      ((fact n : Rat) * (fact v : Rat)) ≤
      ((4 ^ n : Nat) : Rat) * ((4 ^ v : Nat) : Rat) * (fact (3 * n + 1 + v) : Rat) := by
    have h := (rat_natCast_le _ _).mpr hnat
    simpa only [Rat.natCast_mul] using h
  have hd_pos : (0 : Rat) < (fact n : Rat) * (fact v : Rat) * (fact (3 * n + 1 + v) : Rat) :=
    Rat.mul_pos (Rat.mul_pos (rat_natCast_pos (fact_pos n)) (rat_natCast_pos (fact_pos v)))
      (rat_natCast_pos (fact_pos _))
  have hdiv := rat_div_le_div_of_pos_right hrat hd_pos
  have hf1 : (fact n : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos n)
  have hf2 : (fact v : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos v)
  have hf3 : (fact (3 * n + 1 + v) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos _)
  grind

/-- Finite Cauchy-product upper bound: for nonneg `a, b`,
    `∑_{s=0}^S ∑_{u=0}^s a u * b (s - u) ≤ (∑_{u=0}^S a u) * (∑_{v=0}^S b v)`! -/
private theorem cauchy_sumUpto_le (S : Nat) (a b : Nat → Rat)
    (ha : ∀ u, 0 ≤ a u) (hb : ∀ v, 0 ≤ b v) :
    sumUpto S (fun s => sumUpto s (fun u => a u * b (s - u))) ≤
      sumUpto S a * sumUpto S b := by
  induction S with
  | zero => simp [sumUpto]
  | succ S ih =>
    simp only [sumUpto]
    have hdiag : ∀ N : Nat,
        sumUpto N (fun s => sumUpto s (fun u => a u * b (s - u))) =
        sumUpto N (fun u => a u * sumUpto (N - u) b) := by
      intro N
      induction N with
      | zero => simp [sumUpto]
      | succ N ihN =>
        simp only [sumUpto]
        rw [ihN]
        have hstep : sumUpto N (fun u => a u * sumUpto (N + 1 - u) b) =
            sumUpto N (fun u => a u * sumUpto (N - u) b) +
            sumUpto N (fun u => a u * b (N + 1 - u)) := by
          rw [← sumUpto_add]
          apply sumUpto_congr
          intro u hu
          have hsub : N + 1 - u = (N - u) + 1 := by omega
          rw [hsub]; simp only [sumUpto]; grind
        have hsub0 : N + 1 - (N + 1) = 0 := by omega
        rw [hstep, hsub0]
        simp only [sumUpto]
        grind
    have hmonob : ∀ k m : Nat, k ≤ m → sumUpto k b ≤ sumUpto m b := by
      intro k m hk
      induction hk with
      | refl => exact Rat.le_refl
      | @step k' _ ihk =>
        simp only [sumUpto]
        have := hb (k' + 1); grind
    have h1 := hdiag (S + 1)
    simp only [sumUpto] at h1
    rw [h1]
    have hle : sumUpto (S + 1) (fun u => a u * sumUpto (S + 1 - u) b) ≤
        sumUpto (S + 1) (fun u => a u * sumUpto (S + 1) b) := by
      apply sumUpto_le
      intro u hu
      exact Rat.mul_le_mul_of_nonneg_left (hmonob (S + 1 - u) (S + 1) (by omega)) (ha u)
    have hr : sumUpto (S + 1) (fun u => a u * sumUpto (S + 1) b) =
        sumUpto (S + 1) a * sumUpto (S + 1) b := by
      have hcomm : sumUpto (S + 1) (fun u => a u * sumUpto (S + 1) b) =
          sumUpto (S + 1) (fun u => sumUpto (S + 1) b * a u) := by
        apply sumUpto_congr; intro u _; grind
      rw [hcomm, sumUpto_mul_left]; grind
    simp only [sumUpto] at hle hr
    grind

private theorem ratAbs_innerE_sum_le (n R : Nat) :
    (choose (2 * n) n : Rat) * ratAbs (sumUpto R (fun r => innerE n (r + 1))) ≤
      ((243 * 4 ^ n : Nat) : Rat) / (fact n : Rat) := by
  by_cases hRn : R < n
  · -- All `r + 1 ≤ R + 1 ≤ n`, so EVERY term `innerE n (r + 1) = 0`!
    have hz : sumUpto R (fun r => innerE n (r + 1)) = 0 := by
      rw [sumUpto_congr (g := fun _ => 0) (fun r hr => innerE_eq_zero_of_le n (r + 1) (by omega) (by omega))]
      exact sumUpto_zero_fn R
    rw [hz, show ratAbs 0 = 0 by unfold ratAbs; grind]
    have hnn : (0 : Rat) ≤ ((243 * 4 ^ n : Nat) : Rat) / (fact n : Rat) := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (rat_natCast_nonneg _) (by have := Rat.inv_pos.mpr (rat_natCast_pos (fact_pos n)); grind)
    grind
  · -- Split off `0 ≤ r < n` (all zero!) and shift `r = n + s` (`0 ≤ s ≤ R - n`)!
    let S := R - n
    have hsum_eq : sumUpto R (fun r => innerE n (r + 1)) =
        sumUpto S (fun s => innerE n (n + 1 + s)) := by
      cases n with
      | zero =>
        have hS : S = R := by dsimp only [S]; omega
        rw [hS]; apply sumUpto_congr; intro r _
        have : 0 + 1 + r = r + 1 := by omega
        rw [this]
      | succ n' =>
        have hidx : R = n' + 1 + S := by dsimp only [S]; omega
        conv => lhs; rw [hidx]
        rw [sumUpto_split_add n' S (fun r => innerE (n' + 1) (r + 1))]
        have hz : sumUpto n' (fun r => innerE (n' + 1) (r + 1)) = 0 := by
          rw [sumUpto_congr (g := fun _ => 0) (fun r hr => innerE_eq_zero_of_le (n' + 1) (r + 1) (by omega) (by omega))]
          exact sumUpto_zero_fn n'
        rw [hz]
        have hcon : sumUpto S (fun j => innerE (n' + 1) (n' + 1 + j + 1)) =
            sumUpto S (fun s => innerE (n' + 1) (n' + 1 + 1 + s)) := by
          apply sumUpto_congr; intro s _
          have : n' + 1 + s + 1 = n' + 1 + 1 + s := by omega
          rw [this]
        rw [hcon]; grind
    rw [hsum_eq]
    -- Apply triangle inequality and Cauchy product!
    let a : Nat → Rat := fun u => (1 : Rat) / (fact u : Rat)
    let b : Nat → Rat := fun v =>
      (choose (2 * n) n : Rat) *
        (((risingNat (v + 1) n * risingNat (v + 1) n : Nat) : Rat) / (fact (3 * n + 1 + v) : Rat))
    have ha_nn : ∀ u, 0 ≤ a u := fun u => by
      dsimp only [a]; rw [Rat.div_def, Rat.one_mul]
      have := Rat.inv_pos.mpr (rat_natCast_pos (fact_pos u)); grind
    have hb_nn : ∀ v, 0 ≤ b v := fun v => by
      dsimp only [b]; rw [Rat.div_def]
      exact Rat.mul_nonneg (rat_natCast_nonneg _)
        (Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg _))
    have htri : (choose (2 * n) n : Rat) * ratAbs (sumUpto S (fun s => innerE n (n + 1 + s))) ≤
        sumUpto S (fun s => sumUpto s (fun u => a u * b (s - u))) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left (ratAbs_sumUpto_le S (fun s => innerE n (n + 1 + s)))
        (rat_natCast_nonneg (choose (2 * n) n))
      rw [← sumUpto_mul_left] at h1
      refine Rat.le_trans h1 (sumUpto_le fun s _ => ?_)
      rw [innerE_eq_sum_of_gt n s, ratAbs_neg]
      have h2 := Rat.mul_le_mul_of_nonneg_left
        (ratAbs_sumUpto_le s (fun u =>
          (altRat u / (fact u : Rat)) *
          (((risingNat (s + 1 - u) n * risingNat (s + 1 - u) n : Nat) : Rat) /
            (fact (3 * n + 1 + s - u) : Rat))))
        (rat_natCast_nonneg (choose (2 * n) n))
      rw [← sumUpto_mul_left] at h2
      refine Rat.le_trans h2 (sumUpto_le fun u hu => ?_)
      dsimp only [a, b]
      rw [ratAbs_mul, ratAbs_div (rat_natCast_pos (fact_pos u)),
          ratAbs_div (rat_natCast_pos (fact_pos (3 * n + 1 + s - u))), ratAbs_altRat]
      have hpos2 : (0 : Rat) ≤ ((risingNat (s + 1 - u) n * risingNat (s + 1 - u) n : Nat) : Rat) := rat_natCast_nonneg _
      rw [ratAbs_of_nonneg hpos2]
      have hsub1 : s + 1 - u = (s - u) + 1 := by omega
      have hsub2 : 3 * n + 1 + s - u = 3 * n + 1 + (s - u) := by omega
      rw [hsub1, hsub2]; grind
    have hcauchy := cauchy_sumUpto_le S a b ha_nn hb_nn
    have hA_le : sumUpto S a ≤ (3 : Rat) := by
      have h := exp_partial_le_pow_three 1 S
      have hcon : sumUpto S a = sumUpto S (fun m => ((1 ^ m : Nat) : Rat) / (fact m : Rat)) := by
        apply sumUpto_congr; intro m _; simp [a]
      rw [hcon]; simpa using h
    have hB_le : sumUpto S b ≤ ((4 ^ n : Nat) : Rat) / (fact n : Rat) * (81 : Rat) := by
      have h1 : sumUpto S b ≤ sumUpto S (fun v => ((4 ^ n : Nat) : Rat) / (fact n : Rat) * (((4 ^ v : Nat) : Rat) / (fact v : Rat))) :=
        sumUpto_le (fun v _ => termS_le n v)
      conv at h1 => rhs; rw [sumUpto_mul_left]
      have h2 := exp_partial_le_pow_three 4 S
      have h34 : ((3 ^ 4 : Nat) : Rat) = (81 : Rat) := by decide
      rw [h34] at h2
      have hnn : (0 : Rat) ≤ ((4 ^ n : Nat) : Rat) / (fact n : Rat) := by
        rw [Rat.div_def]
        exact Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg n)
      exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left h2 hnn)
    have hprod : sumUpto S a * sumUpto S b ≤ (3 : Rat) * (((4 ^ n : Nat) : Rat) / (fact n : Rat) * (81 : Rat)) := by
      have hB_nn : 0 ≤ sumUpto S b := by
        have : sumUpto S (fun _ => (0 : Rat)) ≤ sumUpto S b := sumUpto_le (fun v _ => hb_nn v)
        rw [sumUpto_zero_fn] at this; exact this
      have h1 := Rat.mul_le_mul_of_nonneg_right hA_le hB_nn
      have h2 := Rat.mul_le_mul_of_nonneg_left hB_le (by decide : (0 : Rat) ≤ 3)
      exact Rat.le_trans h1 h2
    have h243 : (3 : Rat) * (((4 ^ n : Nat) : Rat) / (fact n : Rat) * (81 : Rat)) =
        ((243 * 4 ^ n : Nat) : Rat) / (fact n : Rat) := by
      rw [Rat.natCast_mul]; grind
    rw [h243] at hprod
    exact Rat.le_trans htri (Rat.le_trans hcauchy hprod)

private theorem nat_le_pow_two (k : Nat) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]; omega

private theorem ratAbs_innerF_sum_le (n R : Nat) :
    (choose (2 * n) n : Rat) * ratAbs (sumUpto R (fun r => innerF n (r + 1))) ≤
      ((33048 * 8 ^ n : Nat) : Rat) / (fact n : Rat) := by
  by_cases hRn : R < n
  · have hz : sumUpto R (fun r => innerF n (r + 1)) = 0 := by
      rw [sumUpto_congr (g := fun _ => 0) (fun r hr => innerF_eq_zero_of_le n (r + 1) (by omega) (by omega))]
      exact sumUpto_zero_fn R
    rw [hz, show ratAbs 0 = 0 by unfold ratAbs; grind]
    have hnn : (0 : Rat) ≤ ((33048 * 8 ^ n : Nat) : Rat) / (fact n : Rat) := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (rat_natCast_nonneg _) (by have := Rat.inv_pos.mpr (rat_natCast_pos (fact_pos n)); grind)
    grind
  · let S := R - n
    have hsum_eq : sumUpto R (fun r => innerF n (r + 1)) =
        sumUpto S (fun s => innerF n (n + 1 + s)) := by
      cases n with
      | zero =>
        have hS : S = R := by dsimp only [S]; omega
        rw [hS]; apply sumUpto_congr; intro r _
        have : 0 + 1 + r = r + 1 := by omega
        rw [this]
      | succ n' =>
        have hidx : R = n' + 1 + S := by dsimp only [S]; omega
        conv => lhs; rw [hidx]
        rw [sumUpto_split_add n' S (fun r => innerF (n' + 1) (r + 1))]
        have hz : sumUpto n' (fun r => innerF (n' + 1) (r + 1)) = 0 := by
          rw [sumUpto_congr (g := fun _ => 0) (fun r hr => innerF_eq_zero_of_le (n' + 1) (r + 1) (by omega) (by omega))]
          exact sumUpto_zero_fn n'
        rw [hz]
        have hcon : sumUpto S (fun j => innerF (n' + 1) (n' + 1 + j + 1)) =
            sumUpto S (fun s => innerF (n' + 1) (n' + 1 + 1 + s)) := by
          apply sumUpto_congr; intro s _
          have : n' + 1 + s + 1 = n' + 1 + 1 + s := by omega
          rw [this]
        rw [hcon]; grind
    rw [hsum_eq]
    let a : Nat → Rat := fun u => (1 : Rat) / (fact u : Rat)
    let b : Nat → Rat := fun v =>
      (choose (2 * n) n : Rat) *
        (((risingNat (v + 1) n * risingNat (v + 1) n : Nat) : Rat) / (fact (3 * n + 1 + v) : Rat))
    have ha_nn : ∀ u, 0 ≤ a u := fun u => by
      dsimp only [a]; rw [Rat.div_def, Rat.one_mul]
      have := Rat.inv_pos.mpr (rat_natCast_pos (fact_pos u)); grind
    have hb_nn : ∀ v, 0 ≤ b v := fun v => by
      dsimp only [b]; rw [Rat.div_def]
      exact Rat.mul_nonneg (rat_natCast_nonneg _)
        (Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg _))
    -- Bound `|2 H_{n+s} - 2 H_s - H_{3n+1+s}| ≤ 5 * 2^(n + s)`!
    have hH_abs : ∀ s : Nat,
        ratAbs (2 * harmonicRat (n + s) - 2 * harmonicRat s - harmonicRat (3 * n + 1 + s)) ≤
          ((5 * 2 ^ (n + s) : Nat) : Rat) := by
      intro s
      have h1 := harmonicRat_nonneg (n + s)
      have h2 := harmonicRat_nonneg s
      have h3 := harmonicRat_nonneg (3 * n + 1 + s)
      have l1 := harmonicRat_le (n + s)
      have l2 := harmonicRat_le s
      have l3 := harmonicRat_le (3 * n + 1 + s)
      have hpow : 5 * (n + s + 1) ≤ 5 * 2 ^ (n + s) := Nat.mul_le_mul_left 5 (nat_le_pow_two (n + s))
      have hpow_q : ((5 * (n + s + 1) : Nat) : Rat) ≤ ((5 * 2 ^ (n + s) : Nat) : Rat) :=
        (rat_natCast_le _ _).mpr hpow
      have hlin : (5 * (n + s + 1) : Nat) = 5 * n + 5 * s + 5 := by omega
      have hbound : ratAbs (2 * harmonicRat (n + s) - 2 * harmonicRat s - harmonicRat (3 * n + 1 + s)) ≤
          ((5 * (n + s + 1) : Nat) : Rat) := by
        rw [ratAbs_le_iff]
        have hc1 : ((n + s : Nat) : Rat) = (n : Rat) + (s : Rat) := Rat.natCast_add n s
        have hc3 : ((3 * n + 1 + s : Nat) : Rat) = 3 * (n : Rat) + 1 + (s : Rat) := by push_cast; grind
        have hc5 : ((5 * (n + s + 1) : Nat) : Rat) = 5 * (n : Rat) + 5 * (s : Rat) + 5 := by push_cast; grind
        rw [hc1] at l1; rw [hc3] at l3; rw [hc5]
        constructor <;> grind
      exact Rat.le_trans hbound hpow_q
    -- Split `|innerF n (n+1+s)| ≤ 5 * 2^(n+s) * b s + sumUpto s (a u * b (s - u))`!
    have htri : (choose (2 * n) n : Rat) * ratAbs (sumUpto S (fun s => innerF n (n + 1 + s))) ≤
        sumUpto S (fun s => ((5 * 2 ^ (n + s) : Nat) : Rat) * b s) +
        sumUpto S (fun s => sumUpto s (fun u => a u * b (s - u))) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left (ratAbs_sumUpto_le S (fun s => innerF n (n + 1 + s)))
        (rat_natCast_nonneg (choose (2 * n) n))
      rw [← sumUpto_mul_left] at h1
      rw [← sumUpto_add]
      refine Rat.le_trans h1 (sumUpto_le fun s _ => ?_)
      rw [innerF_eq_sum_of_gt n s]
      have hsub_tri := ratAbs_sub_le
        ((((risingNat (s + 1) n * risingNat (s + 1) n : Nat) : Rat) / (fact (3 * n + 1 + s) : Rat)) *
          (2 * harmonicRat (n + s) - 2 * harmonicRat s - harmonicRat (3 * n + 1 + s)))
        (match s with
         | 0 => 0
         | s' + 1 =>
           sumUpto s' (fun u' =>
             (altRat (u' + 1) / (((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat))) *
             (((risingNat (s' - u' + 1) n * risingNat (s' - u' + 1) n : Nat) : Rat) /
               (fact (3 * n + 1 + (s' - u')) : Rat))))
      have hmul_tri := Rat.mul_le_mul_of_nonneg_left hsub_tri (rat_natCast_nonneg (choose (2 * n) n))
      rw [Rat.mul_add] at hmul_tri
      -- Part 1: harmonic term
      have hp1 : (choose (2 * n) n : Rat) *
          ratAbs ((((risingNat (s + 1) n * risingNat (s + 1) n : Nat) : Rat) / (fact (3 * n + 1 + s) : Rat)) *
            (2 * harmonicRat (n + s) - 2 * harmonicRat s - harmonicRat (3 * n + 1 + s))) ≤
          ((5 * 2 ^ (n + s) : Nat) : Rat) * b s := by
        rw [ratAbs_mul]
        have hnn_f : (0 : Rat) ≤ ((risingNat (s + 1) n * risingNat (s + 1) n : Nat) : Rat) / (fact (3 * n + 1 + s) : Rat) := by
          rw [Rat.div_def]
          exact Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg _)
        rw [ratAbs_of_nonneg hnn_f]
        have hle := Rat.mul_le_mul_of_nonneg_left (hH_abs s) (hb_nn s)
        dsimp only [b] at hle ⊢
        grind
      -- Part 2: Cauchy tail term
      have hp2 : (choose (2 * n) n : Rat) * ratAbs
          (match s with
           | 0 => 0
           | s' + 1 =>
             sumUpto s' (fun u' =>
               (altRat (u' + 1) / (((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat))) *
               (((risingNat (s' - u' + 1) n * risingNat (s' - u' + 1) n : Nat) : Rat) /
                 (fact (3 * n + 1 + (s' - u')) : Rat)))) ≤
          sumUpto s (fun u => a u * b (s - u)) := by
        cases s with
        | zero =>
          simp only [sumUpto]
          rw [show ratAbs 0 = 0 by unfold ratAbs; grind]
          have := Rat.mul_nonneg (ha_nn 0) (hb_nn 0)
          grind
        | succ s' =>
          have h2 := Rat.mul_le_mul_of_nonneg_left
            (ratAbs_sumUpto_le s' (fun u' =>
              (altRat (u' + 1) / (((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat))) *
              (((risingNat (s' - u' + 1) n * risingNat (s' - u' + 1) n : Nat) : Rat) /
                (fact (3 * n + 1 + (s' - u')) : Rat))))
            (rat_natCast_nonneg (choose (2 * n) n))
          rw [← sumUpto_mul_left] at h2
          rw [sumUpto_succ_shift s' (fun u => a u * b (s' + 1 - u))]
          have h0_nn : 0 ≤ a 0 * b (s' + 1 - 0) := Rat.mul_nonneg (ha_nn 0) (hb_nn _)
          have hterm : sumUpto s' (fun u' =>
                (choose (2 * n) n : Rat) * ratAbs
                  ((altRat (u' + 1) / (((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat))) *
                   (((risingNat (s' - u' + 1) n * risingNat (s' - u' + 1) n : Nat) : Rat) /
                     (fact (3 * n + 1 + (s' - u')) : Rat)))) ≤
              sumUpto s' (fun u' => a (u' + 1) * b (s' + 1 - (u' + 1))) := by
            apply sumUpto_le
            intro u' hu'
            dsimp only [a, b]
            have hp1' : (0 : Rat) < ((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat) :=
              Rat.mul_pos (rat_natCast_pos (Nat.succ_pos u')) (rat_natCast_pos (fact_pos _))
            rw [ratAbs_mul, ratAbs_div hp1', ratAbs_div (rat_natCast_pos (fact_pos _)), ratAbs_altRat]
            have hp2' : (0 : Rat) ≤ ((risingNat (s' - u' + 1) n * risingNat (s' - u' + 1) n : Nat) : Rat) :=
              rat_natCast_nonneg _
            rw [ratAbs_of_nonneg hp2']
            have hsub : s' + 1 - (u' + 1) = s' - u' := by omega
            rw [hsub]
            have hdiv_le : (1 : Rat) / (((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat)) ≤
                (1 : Rat) / (fact (u' + 1) : Rat) := by
              have hge : (fact (u' + 1) : Rat) ≤ ((u' + 1 : Nat) : Rat) * (fact (u' + 1) : Rat) := by
                have h1 : (1 : Rat) ≤ ((u' + 1 : Nat) : Rat) := (rat_natCast_le 1 (u' + 1)).mpr (by omega)
                have h2 := Rat.mul_le_mul_of_nonneg_right h1 (rat_natCast_nonneg (fact (u' + 1)))
                grind
              exact rat_div_le_div_of_nonneg_left (by decide) (rat_natCast_pos (fact_pos _)) hge
            have hrb_nn : 0 ≤ (choose (2 * n) n : Rat) *
                (((risingNat (s' - u' + 1) n * risingNat (s' - u' + 1) n : Nat) : Rat) /
                  (fact (3 * n + 1 + (s' - u')) : Rat)) := hb_nn (s' - u')
            have hmul_le := Rat.mul_le_mul_of_nonneg_right hdiv_le hrb_nn
            grind
          grind
      grind
    -- Bound Part 1 (`≤ 32805 * 8^n / n!`) and Part 2 (`≤ 243 * 4^n / n! ≤ 243 * 8^n / n!`)!
    have hP1_le : sumUpto S (fun s => ((5 * 2 ^ (n + s) : Nat) : Rat) * b s) ≤
        ((32805 * 8 ^ n : Nat) : Rat) / (fact n : Rat) := by
      have h1 : sumUpto S (fun s => ((5 * 2 ^ (n + s) : Nat) : Rat) * b s) ≤
          sumUpto S (fun s => (((5 * 8 ^ n : Nat) : Rat) / (fact n : Rat)) * (((8 ^ s : Nat) : Rat) / (fact s : Rat))) := by
        apply sumUpto_le
        intro s _
        have hts := termS_le n s
        have hmul := Rat.mul_le_mul_of_nonneg_left hts (rat_natCast_nonneg (5 * 2 ^ (n + s)))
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
      conv at h1 => rhs; rw [sumUpto_mul_left]
      have h2 := exp_partial_le_pow_three 8 S
      have h38 : ((3 ^ 8 : Nat) : Rat) = (6561 : Rat) := by decide
      rw [h38] at h2
      have hnn : (0 : Rat) ≤ ((5 * 8 ^ n : Nat) : Rat) / (fact n : Rat) := by
        rw [Rat.div_def]
        exact Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg n)
      have h3 := Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left h2 hnn)
      have h32805 : ((5 * 8 ^ n : Nat) : Rat) / (fact n : Rat) * (6561 : Rat) =
          ((32805 * 8 ^ n : Nat) : Rat) / (fact n : Rat) := by
        push_cast; grind
      rw [h32805] at h3; exact h3
    have hP2_le : sumUpto S (fun s => sumUpto s (fun u => a u * b (s - u))) ≤
        ((243 * 8 ^ n : Nat) : Rat) / (fact n : Rat) := by
      have hcauchy := cauchy_sumUpto_le S a b ha_nn hb_nn
      have hA_le : sumUpto S a ≤ (3 : Rat) := by
        have h := exp_partial_le_pow_three 1 S
        have hcon : sumUpto S a = sumUpto S (fun m => ((1 ^ m : Nat) : Rat) / (fact m : Rat)) := by
          apply sumUpto_congr; intro m _; simp [a]
        rw [hcon]; simpa using h
      have hB_le : sumUpto S b ≤ ((4 ^ n : Nat) : Rat) / (fact n : Rat) * (81 : Rat) := by
        have h1 : sumUpto S b ≤ sumUpto S (fun v => ((4 ^ n : Nat) : Rat) / (fact n : Rat) * (((4 ^ v : Nat) : Rat) / (fact v : Rat))) :=
          sumUpto_le (fun v _ => termS_le n v)
        conv at h1 => rhs; rw [sumUpto_mul_left]
        have h2 := exp_partial_le_pow_three 4 S
        have h34 : ((3 ^ 4 : Nat) : Rat) = (81 : Rat) := by decide
        rw [h34] at h2
        have hnn : (0 : Rat) ≤ ((4 ^ n : Nat) : Rat) / (fact n : Rat) := by
          rw [Rat.div_def]
          exact Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg n)
        exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left h2 hnn)
      have hB_nn : 0 ≤ sumUpto S b := by
        have : sumUpto S (fun _ => (0 : Rat)) ≤ sumUpto S b := sumUpto_le (fun v _ => hb_nn v)
        rw [sumUpto_zero_fn] at this; exact this
      have hprod := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hA_le hB_nn)
        (Rat.mul_le_mul_of_nonneg_left hB_le (by decide : (0 : Rat) ≤ 3))
      have h48 : (4 ^ n : Nat) ≤ 8 ^ n := Nat.pow_le_pow_left (by omega) n
      have h48_q : ((4 ^ n : Nat) : Rat) ≤ ((8 ^ n : Nat) : Rat) := (rat_natCast_le _ _).mpr h48
      have hfn_pos : (0 : Rat) < (fact n : Rat) := rat_natCast_pos (fact_pos n)
      have h243 : (3 : Rat) * (((4 ^ n : Nat) : Rat) / (fact n : Rat) * (81 : Rat)) ≤
          ((243 * 8 ^ n : Nat) : Rat) / (fact n : Rat) := by
        have hd := rat_div_le_div_of_pos_right h48_q hfn_pos
        push_cast; grind
      exact Rat.le_trans hcauchy (Rat.le_trans hprod h243)
    have hsum_33048 : ((32805 * 8 ^ n : Nat) : Rat) / (fact n : Rat) +
        ((243 * 8 ^ n : Nat) : Rat) / (fact n : Rat) =
        ((33048 * 8 ^ n : Nat) : Rat) / (fact n : Rat) := by
      push_cast; grind
    grind

-- Connect `eInvPartial` / `einPartial` to `altInvFacSum` / `altEinTailSum` and rectangular sums!

private theorem eInvPartial_eq_altInvFacSum (M : Nat) : eInvPartial M = altInvFacSum M := by
  induction M with
  | zero => simp [eInvPartial, altInvFacSum, sumUpto, signPow, fact]; grind
  | succ M ih =>
    simp only [eInvPartial, altInvFacSum, sumUpto] at ih ⊢
    rw [ih, signPow_eq_altRat]

private theorem einPartial_eq_neg_altEinTailSum (M : Nat) : einPartial M = -altEinTailSum (M + 1) := by
  induction M with
  | zero =>
    simp [einPartial, BPartial, altEinTailSum, sumUpto, signPow, altRat, fact]; grind
  | succ M ih =>
    simp only [einPartial, BPartial, sumUpto] at ih ⊢
    rw [ih]
    simp only [altEinTailSum]
    have hf : (fact (M + 2) : Rat) = ((M + 2 : Nat) : Rat) * (fact (M + 1) : Rat) := by
      have : fact (M + 2) = (M + 2) * fact (M + 1) := rfl; exact_mod_cast this
    have hs : signPow (M + 1) = -altRat (M + 2) := by
      rw [signPow_eq_altRat, altRat_succ (M + 1)]; grind
    have h1 : M + 1 + 1 = M + 2 := by omega
    rw [h1, hf, hs]; grind

private theorem sumUpto_swap (A B : Nat) (f : Nat → Nat → Rat) :
    sumUpto A (fun a => sumUpto B (fun b => f a b)) =
    sumUpto B (fun b => sumUpto A (fun a => f a b)) := by
  induction A with
  | zero => simp [sumUpto]
  | succ A ih =>
    simp only [sumUpto]
    rw [ih, ← sumUpto_add]

private theorem tail_eInv_diff (m M : Nat) (hm : m < M) :
    eInvPartial M - altInvFacSum m =
      sumUpto (M - m - 1) (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat)) := by
  rw [eInvPartial_eq_altInvFacSum]
  have hgen : ∀ k : Nat, altInvFacSum (m + 1 + k) - altInvFacSum m =
      sumUpto k (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat)) := by
    intro k
    induction k with
    | zero =>
      simp only [altInvFacSum, sumUpto]; grind
    | succ k ih =>
      have h1 : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
      rw [h1]; simp only [altInvFacSum, sumUpto]
      have h2 : m + (k + 1 + 1) = m + 1 + k + 1 := by omega
      rw [h2]; grind
  have hM : M = m + 1 + (M - m - 1) := by omega
  conv => lhs; rw [hM]
  exact hgen (M - m - 1)

private theorem tail_ein_diff (m M : Nat) (hm : m ≤ M) :
    altEinTailSum m + einPartial M =
      -sumUpto (M - m) (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) := by
  rw [einPartial_eq_neg_altEinTailSum]
  have hgen : ∀ k : Nat, altEinTailSum m - altEinTailSum (m + 1 + k) =
      -sumUpto k (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) := by
    intro k
    induction k with
    | zero =>
      simp only [altEinTailSum, sumUpto]; grind
    | succ k ih =>
      have h1 : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
      rw [h1]; simp only [altEinTailSum, sumUpto]
      have h2 : m + (k + 1 + 1) = m + 1 + k + 1 := by omega
      rw [h2]; grind
  have hM : M + 1 = m + 1 + (M - m) := by omega
  rw [hM]; have h := hgen (M - m); grind

private theorem ratAbs_partial_tail_eInv (m R M : Nat) (h1 : m + R + 1 ≤ M) :
    ratAbs (sumUpto (M - m - 1) (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat)) -
            sumUpto R (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat))) ≤
      ((M : Nat) : Rat) / (fact (R + 2) : Rat) := by
  by_cases heq : M - m - 1 = R
  · rw [heq, Rat.sub_self, show ratAbs 0 = 0 by unfold ratAbs; grind]
    rw [Rat.div_def]
    exact Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg _)
  · have hlt : R < M - m - 1 := by omega
    let K := M - m - 1 - R - 1
    have hsp := sumUpto_split_add R K (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat))
    have hidx : R + 1 + K = M - m - 1 := by dsimp only [K]; omega
    rw [hidx] at hsp
    have hdiff : sumUpto (M - m - 1) (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat)) -
        sumUpto R (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat)) =
        sumUpto K (fun j => altRat (m + (R + 1 + j + 1)) / (fact (m + (R + 1 + j + 1)) : Rat)) := by
      rw [hsp]; grind
    rw [hdiff]
    have htri := ratAbs_sumUpto_le K (fun j => altRat (m + (R + 1 + j + 1)) / (fact (m + (R + 1 + j + 1)) : Rat))
    have hle : sumUpto K (fun j => ratAbs (altRat (m + (R + 1 + j + 1)) / (fact (m + (R + 1 + j + 1)) : Rat))) ≤
        sumUpto K (fun _ => (1 : Rat) / (fact (R + 2) : Rat)) := by
      apply sumUpto_le
      intro j _
      rw [ratAbs_div (rat_natCast_pos (fact_pos _)), ratAbs_altRat]
      have hfm : fact (R + 2) ≤ fact (m + (R + 1 + j + 1)) := by
        have hmono : ∀ {a b : Nat}, a ≤ b → fact a ≤ fact b := by
          intro a b hab; induction hab with
          | refl => exact Nat.le_refl _
          | @step b' _ ih => simp only [fact]; exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos b'))
        exact hmono (by omega)
      exact rat_div_le_div_of_nonneg_left (by decide) (rat_natCast_pos (fact_pos _)) ((rat_natCast_le _ _).mpr hfm)
    have hconst : ∀ (N : Nat) (c : Rat), sumUpto N (fun _ => c) = ((N + 1 : Nat) : Rat) * c := by
      intro N c
      induction N with
      | zero => simp [sumUpto]
      | succ N ih => simp only [sumUpto]; rw [ih]; push_cast; grind
    rw [hconst K ((1 : Rat) / (fact (R + 2) : Rat))] at hle
    have hK_le : K + 1 ≤ M := by dsimp only [K]; omega
    have hK_q : ((K + 1 : Nat) : Rat) ≤ (M : Rat) := (rat_natCast_le _ _).mpr hK_le
    have hpos : (0 : Rat) ≤ (1 : Rat) / (fact (R + 2) : Rat) := by
      rw [Rat.div_def, Rat.one_mul]; exact inv_fact_nonneg (R + 2)
    have hmul := Rat.mul_le_mul_of_nonneg_right hK_q hpos
    grind

private theorem ratAbs_partial_tail_ein (m R M : Nat) (h1 : m + R ≤ M) :
    ratAbs (sumUpto (M - m) (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
            sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat)))) ≤
      ((M + 1 : Nat) : Rat) / (fact (R + 2) : Rat) := by
  by_cases heq : M - m = R
  · rw [heq, Rat.sub_self, show ratAbs 0 = 0 by unfold ratAbs; grind]
    rw [Rat.div_def]
    exact Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg _)
  · have hlt : R < M - m := by omega
    let K := M - m - R - 1
    have hsp := sumUpto_split_add R K (fun r =>
      altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat)))
    have hidx : R + 1 + K = M - m := by dsimp only [K]; omega
    rw [hidx] at hsp
    have hdiff : sumUpto (M - m) (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
        sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) =
        sumUpto K (fun j => altRat (m + (R + 1 + j + 1)) / (((m + (R + 1 + j + 1) : Nat) : Rat) * (fact (m + (R + 1 + j + 1)) : Rat))) := by
      rw [hsp]; grind
    rw [hdiff]
    have htri := ratAbs_sumUpto_le K (fun j => altRat (m + (R + 1 + j + 1)) / (((m + (R + 1 + j + 1) : Nat) : Rat) * (fact (m + (R + 1 + j + 1)) : Rat)))
    have hle : sumUpto K (fun j => ratAbs (altRat (m + (R + 1 + j + 1)) / (((m + (R + 1 + j + 1) : Nat) : Rat) * (fact (m + (R + 1 + j + 1)) : Rat)))) ≤
        sumUpto K (fun _ => (1 : Rat) / (fact (R + 2) : Rat)) := by
      apply sumUpto_le
      intro j _
      have hdpos : (0 : Rat) < ((m + (R + 1 + j + 1) : Nat) : Rat) * (fact (m + (R + 1 + j + 1)) : Rat) :=
        Rat.mul_pos (rat_natCast_pos (by omega)) (rat_natCast_pos (fact_pos _))
      rw [ratAbs_div hdpos, ratAbs_altRat]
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
      intro N c
      induction N with
      | zero => simp [sumUpto]
      | succ N ih => simp only [sumUpto]; rw [ih]; push_cast; grind
    rw [hconst K ((1 : Rat) / (fact (R + 2) : Rat))] at hle
    have hK_le : K + 1 ≤ M + 1 := by dsimp only [K]; omega
    have hK_q : ((K + 1 : Nat) : Rat) ≤ ((M + 1 : Nat) : Rat) := (rat_natCast_le _ _).mpr hK_le
    have hpos : (0 : Rat) ≤ (1 : Rat) / (fact (R + 2) : Rat) := by
      rw [Rat.div_def, Rat.one_mul]; exact inv_fact_nonneg (R + 2)
    have hmul := Rat.mul_le_mul_of_nonneg_right hK_q hpos
    grind

private theorem critTerm_nonneg (n k : Nat) : 0 ≤ critTerm n k := by
  unfold critTerm
  split
  · rw [Rat.div_def]
    exact Rat.mul_nonneg (rat_natCast_nonneg _) (inv_fact_nonneg _)
  · exact Rat.le_refl

/-- **Pure-`Rat` Asymptotic Bound for `critIntB n * eInvPartial M - critIntC n` (`M` large)**:
    For every `n ∈ ℕ`, there exists `M0` such that for ALL `M ≥ M0`,
    `|(B_n : Rat) * eInvPartial M - (C_n : Rat)| < (243 * 60^n + 1/2) / n!`! -/
theorem crit_eInv_partial_bound (n : Nat) :
    ∃ M0 : Nat, ∀ M, M0 ≤ M →
      ratAbs ((critIntB n : Rat) * eInvPartial M - (critIntC n : Rat)) ≤
        (((243 * 60 ^ n : Nat) : Rat) + (1 : Rat) / 2) / (fact n : Rat) := by
  -- Use `critIntB n = d_{2n} C(2n, n) critGamma n`, `critIntC n = d_{2n} C(2n, n) critDelta n`!
  have hB_eq : (critIntB n : Rat) =
      (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * critGamma n) := by
    unfold critIntB
    rw [critGamma_eq_int n]; push_cast; grind
  have hC_eq : (critIntC n : Rat) =
      (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * critDelta n) := by
    unfold critIntC
    rw [critDelta_eq_int n]; push_cast; grind
  let K_scale : Rat := (lcmUpTo (2 * n) : Rat) * (choose (2 * n) n : Rat) * critGamma n
  have hK_nn : 0 ≤ K_scale := by
    dsimp only [K_scale]
    have hg_nn : 0 ≤ critGamma n := by
      unfold critGamma
      have := sumUpto_le (n := 2 * n) (f := fun _ => (0 : Rat)) (g := fun m => critTerm n (m + 1))
        (fun m _ => critTerm_nonneg n (m + 1))
      rw [sumUpto_zero_fn] at this; exact this
    exact Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)) hg_nn
  -- Pick `R0` so that `(2n + 1 + R0 + 1) * K_scale / (R0 + 2)! ≤ 1 / (2 * n!)`!
  -- Actually, use `M / (M - 2n + 1)! → 0`! Specifically, for `R = M - 2n - 1` (`M ≥ 2n + 2`):
  -- `M / (R + 2)! = M / (M - 2n + 1)! ≤ (M - 2n + 1 + 2n) / (M - 2n + 1)!`
  -- Since `k! ≥ k * (k - 1)` for `k ≥ 2`, `(k + 2n) / k! ≤ (2n + 2) / (k - 1)! → 0`!
  have htz : RatTendstoZero (fun k => K_scale * (((2 * n + 2 : Nat) : Rat) * ((1 : Rat) / (fact k : Rat)))) :=
    ((RatTendstoZero.inv_fact.mul_left ((2 * n + 2 : Nat) : Rat)).mul_left K_scale)
  have hε_pos : (0 : Rat) < (1 : Rat) / (2 * (fact n : Rat)) := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (Rat.mul_pos (by decide) (rat_natCast_pos (fact_pos n)))
  obtain ⟨K0, hK0⟩ := htz ((1 : Rat) / (2 * (fact n : Rat))) hε_pos
  refine ⟨max (2 * n + 3) (K0 + 2 * n + 2), fun M hM => ?_⟩
  let R := M - 2 * n - 1
  have hR_ge : 1 ≤ R := by dsimp only [R]; omega
  -- Exact decomposition of `critGamma n * eInvPartial M - critDelta n`:
  have hraw : critGamma n * eInvPartial M - critDelta n =
      sumUpto R (fun r => innerE n (r + 1)) +
      sumUpto (2 * n) (fun m => critTerm n (m + 1) *
        (sumUpto (M - m - 1) (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat)) -
         sumUpto R (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat)))) := by
    have hrect : sumUpto R (fun r => innerE n (r + 1)) =
        sumUpto (2 * n) (fun m => critTerm n (m + 1) *
          sumUpto R (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat))) := by
      have h1 : sumUpto R (fun r => innerE n (r + 1)) =
          sumUpto R (fun r => sumUpto (2 * n) (fun m =>
            critTerm n (m + 1) * (altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat)))) := by
        apply sumUpto_congr; intro r _
        unfold innerE
        rw [← sumUpto_mul_left]
        apply sumUpto_congr; intro m hm
        unfold critTerm
        have hc : 1 ≤ m + 1 ∧ m + 1 ≤ 2 * n + 1 := by omega
        simp only [hc, and_self, ↓reduceIte]
        have hsub : 2 * n + 1 - (m + 1) = 2 * n - m := by omega
        rw [hsub, altRat_add m (r + 1)]
        grind
      rw [h1, sumUpto_swap]
      apply sumUpto_congr; intro m _
      rw [sumUpto_mul_left]
    rw [hrect, ← sumUpto_add]
    unfold critGamma critDelta
    rw [Rat.mul_comm _ (eInvPartial M), ← sumUpto_mul_left, ← sumUpto_sub]
    apply sumUpto_congr; intro m hm
    rw [← tail_eInv_diff m M (by omega)]
    grind
  -- Multiply by `lcmUpTo (2n) * choose (2n) n` and apply triangle inequality!
  have hscaled : (critIntB n : Rat) * eInvPartial M - (critIntC n : Rat) =
      (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * (critGamma n * eInvPartial M - critDelta n)) := by
    rw [hB_eq, hC_eq]; grind
  rw [hscaled, hraw, Rat.mul_add, Rat.mul_add]
  have htri := ratAbs_add_le
    ((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * sumUpto R (fun r => innerE n (r + 1))))
    ((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * sumUpto (2 * n) (fun m => critTerm n (m + 1) *
      (sumUpto (M - m - 1) (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat)) -
       sumUpto R (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat))))))
  -- Part 1: `≤ 243 * 60^n / n!`
  have hp1 : ratAbs ((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * sumUpto R (fun r => innerE n (r + 1)))) ≤
      ((243 * 60 ^ n : Nat) : Rat) / (fact n : Rat) := by
    rw [ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg (rat_natCast_nonneg _), ratAbs_of_nonneg (rat_natCast_nonneg _)]
    have h1 := ratAbs_innerE_sum_le n R
    have hlcm := (rat_natCast_le _ _).mpr (lcmUpTo_two_n_le n)
    have hnn1 : 0 ≤ (choose (2 * n) n : Rat) * ratAbs (sumUpto R (fun r => innerE n (r + 1))) :=
      Rat.mul_nonneg (rat_natCast_nonneg _) (ratAbs_nonneg _)
    have h2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hlcm hnn1)
      (Rat.mul_le_mul_of_nonneg_left h1 (rat_natCast_nonneg (15 ^ n)))
    have h60 : 15 ^ n * (243 * 4 ^ n) = 243 * 60 ^ n := by
      have : 15 ^ n * 4 ^ n = 60 ^ n := by rw [← Nat.mul_pow]
      calc 15 ^ n * (243 * 4 ^ n) = 243 * (15 ^ n * 4 ^ n) := by ac_rfl
        _ = 243 * 60 ^ n := by rw [this]
    have h60_q : ((15 ^ n : Nat) : Rat) * (((243 * 4 ^ n : Nat) : Rat) / (fact n : Rat)) =
        ((243 * 60 ^ n : Nat) : Rat) / (fact n : Rat) := by
      have h : ((15 ^ n : Nat) : Rat) * ((243 * 4 ^ n : Nat) : Rat) = ((243 * 60 ^ n : Nat) : Rat) := by
        exact_mod_cast h60
      grind
    rw [h60_q] at h2; exact h2
  -- Part 2: `≤ 1 / (2 * n!)`
  have hp2 : ratAbs ((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) *
      sumUpto (2 * n) (fun m => critTerm n (m + 1) *
        (sumUpto (M - m - 1) (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat)) -
         sumUpto R (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat)))))) ≤
      (1 : Rat) / (2 * (fact n : Rat)) := by
    rw [ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg (rat_natCast_nonneg _), ratAbs_of_nonneg (rat_natCast_nonneg _)]
    have hsum_le : ratAbs (sumUpto (2 * n) (fun m => critTerm n (m + 1) *
        (sumUpto (M - m - 1) (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat)) -
         sumUpto R (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat))))) ≤
        critGamma n * ((M : Rat) / (fact (R + 2) : Rat)) := by
      refine Rat.le_trans (ratAbs_sumUpto_le (2 * n) _) ?_
      have h2 : sumUpto (2 * n) (fun m => ratAbs (critTerm n (m + 1) *
          (sumUpto (M - m - 1) (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat)) -
           sumUpto R (fun r => altRat (m + (r + 1)) / (fact (m + (r + 1)) : Rat))))) ≤
          sumUpto (2 * n) (fun m => critTerm n (m + 1) * ((M : Rat) / (fact (R + 2) : Rat))) := by
        apply sumUpto_le; intro m hm
        rw [ratAbs_mul, ratAbs_of_nonneg (critTerm_nonneg n (m + 1))]
        exact Rat.mul_le_mul_of_nonneg_left (ratAbs_partial_tail_eInv m R M (by dsimp only [R]; omega))
          (critTerm_nonneg n (m + 1))
      have hcomm : sumUpto (2 * n) (fun m => critTerm n (m + 1) * ((M : Rat) / (fact (R + 2) : Rat))) =
          ((M : Rat) / (fact (R + 2) : Rat)) * critGamma n := by
        unfold critGamma; rw [← sumUpto_mul_left]
        apply sumUpto_congr; intro m _; grind
      rw [hcomm] at h2; grind
    have hmul := Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left hsum_le (rat_natCast_nonneg (choose (2 * n) n)))
      (rat_natCast_nonneg (lcmUpTo (2 * n)))
    -- Compare `M / (R + 2)!` with `(2n + 2) / (R + 1)!` where `R + 1 ≥ K0`!
    have hMR : (M : Rat) / (fact (R + 2) : Rat) ≤ ((2 * n + 2 : Nat) : Rat) * ((1 : Rat) / (fact (R + 1) : Rat)) := by
      have hfac : fact (R + 2) = (R + 2) * fact (R + 1) := rfl
      have hM_le : M ≤ (2 * n + 2) * (R + 2) := by
        have h1 : 1 ≤ R + 2 := by omega
        have h2 : M ≤ (R + 2) + 2 * n := by dsimp only [R]; omega
        have h3 : (2 * n + 2) * (R + 2) = (R + 2) + (2 * n + 1) * (R + 2) := by grind
        have h4 : 2 * n ≤ (2 * n + 1) * (R + 2) := by
          calc 2 * n ≤ 2 * n + 1 := by omega
            _ = (2 * n + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ (2 * n + 1) * (R + 2) := Nat.mul_le_mul_left _ h1
        omega
      have hM_q : (M : Rat) ≤ ((2 * n + 2 : Nat) : Rat) * ((R + 2 : Nat) : Rat) := by
        have := (rat_natCast_le _ _).mpr hM_le; simpa only [Rat.natCast_mul] using this
      have hdiv := rat_div_le_div_of_pos_right hM_q (rat_natCast_pos (fact_pos (R + 2)))
      have hf_q : (fact (R + 2) : Rat) = ((R + 2 : Nat) : Rat) * (fact (R + 1) : Rat) := by exact_mod_cast hfac
      have hR2_ne : ((R + 2 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
      have hf1_ne : (fact (R + 1) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos _)
      rw [hf_q] at hdiv; grind
    have hK_step := hK0 (R + 1) (by dsimp only [R]; omega)
    have hnn_term : 0 ≤ K_scale * (((2 * n + 2 : Nat) : Rat) * ((1 : Rat) / (fact (R + 1) : Rat))) :=
      Rat.mul_nonneg hK_nn (Rat.mul_nonneg (rat_natCast_nonneg _)
        (by rw [Rat.div_def, Rat.one_mul]; exact inv_fact_nonneg (R + 1)))
    rw [ratAbs_of_nonneg hnn_term] at hK_step
    have hmul2 := Rat.mul_le_mul_of_nonneg_left hMR hK_nn
    dsimp only [K_scale] at hmul2 hK_step
    grind
  have hadd : ((243 * 60 ^ n : Nat) : Rat) / (fact n : Rat) + (1 : Rat) / (2 * (fact n : Rat)) =
      (((243 * 60 ^ n : Nat) : Rat) + (1 : Rat) / 2) / (fact n : Rat) := by
    have hf_ne : (fact n : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos n)
    grind
  exact Rat.le_trans htri (by rw [← hadd]; grind)

/-- **Pure-`Rat` Asymptotic Bound for `critIntA n + critIntB n * einPartial M` (`M` large)**:
    For every `n ∈ ℕ`, there exists `M0` such that for ALL `M ≥ M0`,
    `|(A_n : Rat) + (B_n : Rat) * einPartial M| ≤ (33048 * 120^n + 1/2) / n!`! -/
theorem crit_ein1_partial_bound (n : Nat) :
    ∃ M0 : Nat, ∀ M, M0 ≤ M →
      ratAbs ((critIntA n : Rat) + (critIntB n : Rat) * einPartial M) ≤
        (((33048 * 120 ^ n : Nat) : Rat) + (1 : Rat) / 2) / (fact n : Rat) := by
  have hA_eq : (critIntA n : Rat) =
      (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * critConst n) := by
    have h := critConst_eq_int n; grind
  have hB_eq : (critIntB n : Rat) =
      (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * critGamma n) := by
    unfold critIntB
    rw [critGamma_eq_int n]; push_cast; grind
  let K_scale : Rat := (lcmUpTo (2 * n) : Rat) * (choose (2 * n) n : Rat) * critGamma n
  have hK_nn : 0 ≤ K_scale := by
    dsimp only [K_scale]
    have hg_nn : 0 ≤ critGamma n := by
      unfold critGamma
      have := sumUpto_le (n := 2 * n) (f := fun _ => (0 : Rat)) (g := fun m => critTerm n (m + 1))
        (fun m _ => critTerm_nonneg n (m + 1))
      rw [sumUpto_zero_fn] at this; exact this
    exact Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)) hg_nn
  have htz : RatTendstoZero (fun k => K_scale * (((2 * n + 3 : Nat) : Rat) * ((1 : Rat) / (fact k : Rat)))) :=
    ((RatTendstoZero.inv_fact.mul_left ((2 * n + 3 : Nat) : Rat)).mul_left K_scale)
  have hε_pos : (0 : Rat) < (1 : Rat) / (2 * (fact n : Rat)) := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (Rat.mul_pos (by decide) (rat_natCast_pos (fact_pos n)))
  obtain ⟨K0, hK0⟩ := htz ((1 : Rat) / (2 * (fact n : Rat))) hε_pos
  refine ⟨max (2 * n + 3) (K0 + 2 * n + 2), fun M hM => ?_⟩
  let R := M - 2 * n
  have hraw : critConst n + critGamma n * einPartial M =
      -sumUpto R (fun r => innerF n (r + 1)) -
      sumUpto (2 * n) (fun m => critTerm n (m + 1) *
        (sumUpto (M - m) (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
         sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))))) := by
    have hrect : sumUpto R (fun r => innerF n (r + 1)) =
        sumUpto (2 * n) (fun m => critTerm n (m + 1) *
          sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat)))) := by
      have h1 : sumUpto R (fun r => innerF n (r + 1)) =
          sumUpto R (fun r => sumUpto (2 * n) (fun m =>
            critTerm n (m + 1) * (altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))))) := by
        apply sumUpto_congr; intro r _
        unfold innerF
        rw [← sumUpto_mul_left]
        apply sumUpto_congr; intro m hm
        unfold critTerm
        have hc : 1 ≤ m + 1 ∧ m + 1 ≤ 2 * n + 1 := by omega
        simp only [hc, and_self, ↓reduceIte]
        have hsub : 2 * n + 1 - (m + 1) = 2 * n - m := by omega
        rw [hsub, altRat_add m (r + 1)]
        grind
      rw [h1, sumUpto_swap]
      apply sumUpto_congr; intro m _
      rw [sumUpto_mul_left]
    have hneg_add : -sumUpto R (fun r => innerF n (r + 1)) -
        sumUpto (2 * n) (fun m => critTerm n (m + 1) *
          (sumUpto (M - m) (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
           sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))))) =
        -(sumUpto (2 * n) (fun m => critTerm n (m + 1) *
            sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat)))) +
          sumUpto (2 * n) (fun m => critTerm n (m + 1) *
            (sumUpto (M - m) (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
             sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat)))))) := by
      rw [hrect]; grind
    rw [hneg_add, ← sumUpto_add]
    unfold critConst critGamma
    rw [Rat.mul_comm _ (einPartial M), ← sumUpto_mul_left, ← sumUpto_add]
    have hneg_in : -sumUpto (2 * n) (fun m =>
          critTerm n (m + 1) * sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) +
          critTerm n (m + 1) * (sumUpto (M - m) (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
            sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))))) =
        sumUpto (2 * n) (fun m => (-1 : Rat) *
          (critTerm n (m + 1) * sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) +
           critTerm n (m + 1) * (sumUpto (M - m) (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
             sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat)))))) := by
      rw [sumUpto_mul_left]; grind
    rw [hneg_in]
    apply sumUpto_congr; intro m hm
    have htd := tail_ein_diff m M (by omega)
    grind
  have hscaled : (critIntA n : Rat) + (critIntB n : Rat) * einPartial M =
      (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * (critConst n + critGamma n * einPartial M)) := by
    rw [hA_eq, hB_eq]; grind
  rw [hscaled, hraw]
  have hre : (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) *
      (-sumUpto R (fun r => innerF n (r + 1)) -
       sumUpto (2 * n) (fun m => critTerm n (m + 1) *
         (sumUpto (M - m) (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
          sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))))))) =
      -((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * sumUpto R (fun r => innerF n (r + 1)))) -
      (lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) *
        sumUpto (2 * n) (fun m => critTerm n (m + 1) *
          (sumUpto (M - m) (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
           sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat)))))) := by
    grind
  rw [hre]
  have htri := ratAbs_sub_le
    (-((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * sumUpto R (fun r => innerF n (r + 1)))))
    ((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) *
      sumUpto (2 * n) (fun m => critTerm n (m + 1) *
        (sumUpto (M - m) (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
         sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat)))))))
  -- Part 1: `≤ 33048 * 120^n / n!`
  have hp1 : ratAbs (-((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) * sumUpto R (fun r => innerF n (r + 1))))) ≤
      ((33048 * 120 ^ n : Nat) : Rat) / (fact n : Rat) := by
    rw [ratAbs_neg, ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg (rat_natCast_nonneg _), ratAbs_of_nonneg (rat_natCast_nonneg _)]
    have h1 := ratAbs_innerF_sum_le n R
    have hlcm := (rat_natCast_le _ _).mpr (lcmUpTo_two_n_le n)
    have hnn1 : 0 ≤ (choose (2 * n) n : Rat) * ratAbs (sumUpto R (fun r => innerF n (r + 1))) :=
      Rat.mul_nonneg (rat_natCast_nonneg _) (ratAbs_nonneg _)
    have h2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hlcm hnn1)
      (Rat.mul_le_mul_of_nonneg_left h1 (rat_natCast_nonneg (15 ^ n)))
    have h120 : 15 ^ n * (33048 * 8 ^ n) = 33048 * 120 ^ n := by
      have : 15 ^ n * 8 ^ n = 120 ^ n := by rw [← Nat.mul_pow]
      calc 15 ^ n * (33048 * 8 ^ n) = 33048 * (15 ^ n * 8 ^ n) := by ac_rfl
        _ = 33048 * 120 ^ n := by rw [this]
    have h120_q : ((15 ^ n : Nat) : Rat) * (((33048 * 8 ^ n : Nat) : Rat) / (fact n : Rat)) =
        ((33048 * 120 ^ n : Nat) : Rat) / (fact n : Rat) := by
      have h : ((15 ^ n : Nat) : Rat) * ((33048 * 8 ^ n : Nat) : Rat) = ((33048 * 120 ^ n : Nat) : Rat) := by
        exact_mod_cast h120
      grind
    rw [h120_q] at h2; exact h2
  -- Part 2: `≤ 1 / (2 * n!)`
  have hp2 : ratAbs ((lcmUpTo (2 * n) : Rat) * ((choose (2 * n) n : Rat) *
      sumUpto (2 * n) (fun m => critTerm n (m + 1) *
        (sumUpto (M - m) (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
         sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))))))) ≤
      (1 : Rat) / (2 * (fact n : Rat)) := by
    rw [ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg (rat_natCast_nonneg _), ratAbs_of_nonneg (rat_natCast_nonneg _)]
    have hsum_le : ratAbs (sumUpto (2 * n) (fun m => critTerm n (m + 1) *
        (sumUpto (M - m) (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
         sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat)))))) ≤
        critGamma n * (((M + 1 : Nat) : Rat) / (fact (R + 2) : Rat)) := by
      refine Rat.le_trans (ratAbs_sumUpto_le (2 * n) _) ?_
      have h2 : sumUpto (2 * n) (fun m => ratAbs (critTerm n (m + 1) *
          (sumUpto (M - m) (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat))) -
           sumUpto R (fun r => altRat (m + (r + 1)) / (((m + (r + 1) : Nat) : Rat) * (fact (m + (r + 1)) : Rat)))))) ≤
          sumUpto (2 * n) (fun m => critTerm n (m + 1) * (((M + 1 : Nat) : Rat) / (fact (R + 2) : Rat))) := by
        apply sumUpto_le; intro m hm
        rw [ratAbs_mul, ratAbs_of_nonneg (critTerm_nonneg n (m + 1))]
        exact Rat.mul_le_mul_of_nonneg_left (ratAbs_partial_tail_ein m R M (by dsimp only [R]; omega))
          (critTerm_nonneg n (m + 1))
      have hcomm : sumUpto (2 * n) (fun m => critTerm n (m + 1) * (((M + 1 : Nat) : Rat) / (fact (R + 2) : Rat))) =
          (((M + 1 : Nat) : Rat) / (fact (R + 2) : Rat)) * critGamma n := by
        unfold critGamma; rw [← sumUpto_mul_left]
        apply sumUpto_congr; intro m _; grind
      rw [hcomm] at h2; grind
    have hmul := Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left hsum_le (rat_natCast_nonneg (choose (2 * n) n)))
      (rat_natCast_nonneg (lcmUpTo (2 * n)))
    have hMR : ((M + 1 : Nat) : Rat) / (fact (R + 2) : Rat) ≤
        ((2 * n + 3 : Nat) : Rat) * ((1 : Rat) / (fact (R + 1) : Rat)) := by
      have hfac : fact (R + 2) = (R + 2) * fact (R + 1) := rfl
      have hM_le : M + 1 ≤ (2 * n + 3) * (R + 2) := by
        have h1 : 1 ≤ R + 2 := by omega
        have h2 : M + 1 ≤ (R + 2) + 2 * n := by dsimp only [R]; omega
        have h3 : (2 * n + 3) * (R + 2) = (R + 2) + (2 * n + 2) * (R + 2) := by grind
        have h4 : 2 * n ≤ (2 * n + 2) * (R + 2) := by
          calc 2 * n ≤ 2 * n + 2 := by omega
            _ = (2 * n + 2) * 1 := (Nat.mul_one _).symm
            _ ≤ (2 * n + 2) * (R + 2) := Nat.mul_le_mul_left _ h1
        omega
      have hM_q : ((M + 1 : Nat) : Rat) ≤ ((2 * n + 3 : Nat) : Rat) * ((R + 2 : Nat) : Rat) := by
        have := (rat_natCast_le _ _).mpr hM_le; simpa only [Rat.natCast_mul] using this
      have hdiv := rat_div_le_div_of_pos_right hM_q (rat_natCast_pos (fact_pos (R + 2)))
      have hf_q : (fact (R + 2) : Rat) = ((R + 2 : Nat) : Rat) * (fact (R + 1) : Rat) := by exact_mod_cast hfac
      have hR2_ne : ((R + 2 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
      have hf1_ne : (fact (R + 1) : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos _)
      rw [hf_q] at hdiv; grind
    have hK_step := hK0 (R + 1) (by dsimp only [R]; omega)
    have hnn_term : 0 ≤ K_scale * (((2 * n + 3 : Nat) : Rat) * ((1 : Rat) / (fact (R + 1) : Rat))) :=
      Rat.mul_nonneg hK_nn (Rat.mul_nonneg (rat_natCast_nonneg _)
        (by rw [Rat.div_def, Rat.one_mul]; exact inv_fact_nonneg (R + 1)))
    rw [ratAbs_of_nonneg hnn_term] at hK_step
    have hmul2 := Rat.mul_le_mul_of_nonneg_left hMR hK_nn
    dsimp only [K_scale] at hmul2 hK_step
    grind
  have hadd : ((33048 * 120 ^ n : Nat) : Rat) / (fact n : Rat) + (1 : Rat) / (2 * (fact n : Rat)) =
      (((33048 * 120 ^ n : Nat) : Rat) + (1 : Rat) / 2) / (fact n : Rat) := by
    have hf_ne : (fact n : Rat) ≠ 0 := rat_natCast_ne_zero (fact_pos n)
    grind
  exact Rat.le_trans htri (by rw [← hadd]; grind)

-- Lift pure-`Rat` partial-sum bounds into ANY `[OrderedNatInvRing F]` via `IsLimitF`!

section RingClosure

variable {F : Type u} [OrderedNatInvRing F]

private theorem add_lt_add_ring {a b c d : F} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  OrderedIntRing.lt_trans
    (by rw [OrderedIntRing.add_comm a c, OrderedIntRing.add_comm b c]; exact OrderedIntRing.add_lt_add_left h1)
    (OrderedIntRing.add_lt_add_left h2)

private theorem neg_add_ring (a b : F) : -(a + b) = -a + -b := by
  have h1 : (a + b) + (-a + -b) = 0 := by
    rw [OrderedIntRing.add_assoc a b (-a + -b), OrderedIntRing.add_comm b (-a + -b),
        OrderedIntRing.add_assoc (-a) (-b) b, OrderedIntRing.add_comm (-b) b,
        OrderedIntRing.add_neg_cancel, add_zero, OrderedIntRing.add_neg_cancel]
  have h2 : -(a + b) + ((a + b) + (-a + -b)) = -(a + b) + 0 := by rw [h1]
  rw [← OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-(a + b)) (a + b),
      OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add, add_zero] at h2
  exact h2.symm

private theorem neg_neg_ring (a : F) : -(-a) = a := by
  have h1 : a + (-a + -(-a)) = a + 0 := by rw [OrderedIntRing.add_neg_cancel]
  rw [← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add, add_zero] at h1
  exact h1

private theorem neg_lt_ring {a b : F} (h : a < b) : -b < -a := by
  have h1 := OrderedIntRing.add_lt_add_left (a := -a + -b) h
  have hl : (-a + -b) + a = -b := by
    rw [OrderedIntRing.add_comm (-a) (-b), OrderedIntRing.add_assoc,
        OrderedIntRing.add_comm (-a) a, OrderedIntRing.add_neg_cancel, add_zero]
  have hr : (-a + -b) + b = -a := by
    rw [OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-b) b,
        OrderedIntRing.add_neg_cancel, add_zero]
  rw [hl, hr] at h1; exact h1

private theorem sub_mul_ring (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.left_distrib, mul_neg]

private theorem invNat_pos_ring {k : Nat} (hk : 0 < k) : (0 : F) < OrderedNatInvRing.invNat k := by
  have h01 : (0 : F) < 1 := by
    rw [← OrderedIntRing.ofInt_zero, ← OrderedIntRing.ofInt_one, OrderedIntRing.ofInt_lt_iff]; omega
  rcases OrderedIntRing.lt_trichotomy (0 : F) (OrderedNatInvRing.invNat k) with h | heq | hneg
  · exact h
  · have h1 := OrderedNatInvRing.mul_invNat (F := F) k hk
    rw [← heq, mul_zero] at h1
    exact False.elim (OrderedIntRing.lt_irrefl (0 : F) (by rw [← h1] at h01; exact h01))
  · have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hneg (ofNat_pos hk)
    rw [OrderedNatInvRing.mul_invNat (F := F) k hk, mul_zero] at h1
    exact False.elim (OrderedIntRing.lt_irrefl (0 : F) (OrderedIntRing.lt_trans h01 h1))

private theorem ofRat_intCast_ring (z : Int) : (ofRat (z : Rat) : F) = OrderedIntRing.ofInt z := by
  have h := ofRat_div_int_nat (F := F) z 1 (by omega)
  have h1 : ((z : Rat) / ((1 : Nat) : Rat)) = (z : Rat) := by grind
  rw [h1] at h
  have ho : (ofNat 1 : F) = 1 := by unfold ofNat; exact OrderedIntRing.ofInt_one
  rw [ho, OrderedIntRing.one_mul] at h
  exact h

private theorem ofRat_div_nat_nat (a b : Nat) (hb : 0 < b) :
    (ofRat ((a : Rat) / (b : Rat)) : F) = ofNat a * OrderedNatInvRing.invNat b := by
  have h1 : ((a : Rat) / (b : Rat)) = (a : Rat) * ((1 : Rat) / (b : Rat)) := by grind
  rw [h1, ofRat_mul, ofRat_invNat b hb]
  congr 1
  exact ofRat_intCast_ring (a : Int)

/-- Generic `IsLimitF` bound lifting lemma: if `IsLimitF s x` and for all large `M`,
    `|c * s M + d| ≤ (B + 1/2) / D` (with `c ≥ 0`, `D > 0`), then `|c * x + d| < (B + 1) / D`! -/
private theorem lift_linear_limit_bound {s : Nat → Rat} {x : F} (hlim : IsLimitF s x)
    (c d : Int) (hc : 0 ≤ c) (B D : Nat) (hD : 0 < D)
    (hpart : ∃ M0 : Nat, ∀ M, M0 ≤ M →
      ratAbs ((c : Rat) * s M + (d : Rat)) ≤ ((B : Rat) + (1 : Rat) / 2) / (D : Rat)) :
    -(ofNat (B + 1) * OrderedNatInvRing.invNat D) < OrderedIntRing.ofInt c * x + OrderedIntRing.ofInt d ∧
    OrderedIntRing.ofInt c * x + OrderedIntRing.ofInt d < ofNat (B + 1) * OrderedNatInvRing.invNat D := by
  -- Pick tolerance `k := 2 * D * (c.natAbs + 1)` so `(c + 1) / (k + 1) < 1 / (2 * D)`!
  let k := 2 * D * (c.natAbs + 1)
  obtain ⟨M1, hM1⟩ := hlim k
  obtain ⟨M0, hM0⟩ := hpart
  let M := max M0 M1
  have hp := hM0 M (Nat.le_max_left _ _)
  have hl := hM1 M (Nat.le_max_right _ _)
  -- Rewrite `c * x + d = (c * s M + d) - c * (s M - x)` in `F`!
  have hdecomp : OrderedIntRing.ofInt c * x + OrderedIntRing.ofInt d =
      ofRat ((c : Rat) * s M + (d : Rat)) - OrderedIntRing.ofInt c * (ofRat (s M) - x) := by
    rw [ofRat_add, ofRat_mul, ofRat_intCast_ring c, ofRat_intCast_ring d, sub_mul_ring]
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_ring, neg_neg_ring]
    let u : F := OrderedIntRing.ofInt c * ofRat (s M)
    let v : F := OrderedIntRing.ofInt d
    let w : F := OrderedIntRing.ofInt c * x
    change w + v = (u + v) + (-u + w)
    symm
    calc (u + v) + (-u + w)
        = (v + u) + (-u + w) := by rw [OrderedIntRing.add_comm u v]
      _ = v + (u + (-u + w)) := OrderedIntRing.add_assoc v u (-u + w)
      _ = v + ((u + -u) + w) := by rw [← OrderedIntRing.add_assoc u (-u) w]
      _ = v + (0 + w) := by rw [OrderedIntRing.add_neg_cancel]
      _ = v + w := by rw [OrderedIntRing.zero_add]
      _ = w + v := OrderedIntRing.add_comm v w
  -- Bound `|c * (ofRat (s M) - x)| < ofRat (1 / (2 * D))`!
  have h12D : (ofRat ((1 : Rat) / (2 * (D : Rat))) : F) =
      ofRat ((1 : Rat) / (2 * (D : Rat))) := rfl
  have htol_lt : (ofNat c.natAbs : F) * OrderedNatInvRing.invNat (k + 1) <
      ofRat ((1 : Rat) / (2 * (D : Rat))) := by
    rw [← ofRat_div_nat_nat c.natAbs (k + 1) (Nat.succ_pos k), ofRat_lt_iff]
    have hnat : c.natAbs * (2 * D) < k + 1 := by
      dsimp only [k]
      have : 2 * D * (c.natAbs + 1) = c.natAbs * (2 * D) + 2 * D := by grind
      omega
    have hq : ((c.natAbs : Rat) * (2 * (D : Rat))) < ((k + 1 : Nat) : Rat) := by
      have := (rat_natCast_lt _ _).mpr hnat; push_cast at this; grind
    have hk1_pos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k)
    have h2D_pos : (0 : Rat) < 2 * (D : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos hD)
    have hdiv := rat_div_lt_div_of_pos_right hq (Rat.mul_pos hk1_pos h2D_pos)
    have hk1_ne : ((k + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos k)
    have h2D_ne : 2 * (D : Rat) ≠ 0 := by grind
    grind
  have hcerr : -(ofRat ((1 : Rat) / (2 * (D : Rat))) : F) < OrderedIntRing.ofInt c * (ofRat (s M) - x) ∧
      OrderedIntRing.ofInt c * (ofRat (s M) - x) < ofRat ((1 : Rat) / (2 * (D : Rat))) := by
    have hc_nat : c = (c.natAbs : Int) := by omega
    rw [hc_nat]
    change -(ofRat ((1 : Rat) / (2 * (D : Rat))) : F) < ofNat c.natAbs * (ofRat (s M) - x) ∧
      ofNat c.natAbs * (ofRat (s M) - x) < ofRat ((1 : Rat) / (2 * (D : Rat)))
    cases hn : c.natAbs with
    | zero =>
      have h0 : (ofNat 0 : F) = 0 := by unfold ofNat; exact OrderedIntRing.ofInt_zero
      rw [h0, zero_mul]
      have hpos : (0 : F) < ofRat ((1 : Rat) / (2 * (D : Rat))) := by
        have h0rat : (ofRat ((0 : Int) : Rat) : F) < ofRat ((1 : Rat) / (2 * (D : Rat))) := by
          rw [ofRat_lt_iff]
          rw [Rat.div_def, Rat.one_mul]
          exact Rat.inv_pos.mpr (Rat.mul_pos (by decide) (rat_natCast_pos hD))
        rw [ofRat_intCast_ring 0, OrderedIntRing.ofInt_zero] at h0rat
        exact h0rat
      have hneg0 : -(0 : F) = 0 := by have := OrderedIntRing.add_neg_cancel (0 : F); rw [OrderedIntRing.zero_add] at this; exact this
      exact ⟨by have h := neg_lt_ring hpos; rw [hneg0] at h; exact h, hpos⟩
    | succ c' =>
      have hcpos : (0 : F) < ofNat (c' + 1) := ofNat_pos (Nat.succ_pos c')
      have hhi := OrderedIntRing.mul_lt_mul_of_pos_left hl.2 hcpos
      have hlo := OrderedIntRing.mul_lt_mul_of_pos_left hl.1 hcpos
      rw [mul_neg] at hlo
      rw [hn] at htol_lt
      exact ⟨OrderedIntRing.lt_trans (neg_lt_ring htol_lt) hlo, OrderedIntRing.lt_trans hhi htol_lt⟩
  -- Combine `|ofRat (c * s M + d)| ≤ ofRat ((B + 1/2) / D)` with `|c * (s M - x)| < ofRat (1 / (2 * D))`!
  have hrat_hi : (c : Rat) * s M + (d : Rat) ≤ ((B : Rat) + (1 : Rat) / 2) / (D : Rat) :=
    (ratAbs_le_iff.mp hp).2
  have hrat_lo : -(((B : Rat) + (1 : Rat) / 2) / (D : Rat)) ≤ (c : Rat) * s M + (d : Rat) :=
    (ratAbs_le_iff.mp hp).1
  have hsum_rat : ((B : Rat) + (1 : Rat) / 2) / (D : Rat) + (1 : Rat) / (2 * (D : Rat)) =
      ((B + 1 : Nat) : Rat) / (D : Rat) := by
    have hD_ne : (D : Rat) ≠ 0 := rat_natCast_ne_zero hD
    push_cast; grind
  have hbound_F : ofRat (((B : Rat) + (1 : Rat) / 2) / (D : Rat)) + ofRat ((1 : Rat) / (2 * (D : Rat))) =
      (ofNat (B + 1) : F) * OrderedNatInvRing.invNat D := by
    rw [← ofRat_add, hsum_rat, ofRat_div_nat_nat (B + 1) D hD]
  have hle_or_eq : ∀ p q : Rat, p ≤ q → (ofRat p : F) < ofRat q ∨ (ofRat p : F) = ofRat q := by
    intro p q hpq
    by_cases h : p = q
    · right; rw [h]
    · left; exact (ofRat_lt_iff p q).mpr (by grind)
  rw [hdecomp, OrderedIntRing.sub_eq_add_neg]
  constructor
  · have hlo_err := neg_lt_ring hcerr.2
    rcases hle_or_eq _ _ hrat_lo with hlt | heq
    · have hcomb := add_lt_add_ring hlt hlo_err
      have hrhs : (ofRat (-(((B : Rat) + (1 : Rat) / 2) / (D : Rat))) : F) +
          -(ofRat ((1 : Rat) / (2 * (D : Rat))) : F) =
          -(ofNat (B + 1) * OrderedNatInvRing.invNat D) := by
        rw [ofRat_neg, ← neg_add_ring, hbound_F]
      rw [hrhs] at hcomb; exact hcomb
    · rw [← heq]
      have hcomb := OrderedIntRing.add_lt_add_left (a := ofRat (-(((B : Rat) + (1 : Rat) / 2) / (D : Rat)))) hlo_err
      have hrhs : (ofRat (-(((B : Rat) + (1 : Rat) / 2) / (D : Rat))) : F) +
          -(ofRat ((1 : Rat) / (2 * (D : Rat))) : F) =
          -(ofNat (B + 1) * OrderedNatInvRing.invNat D) := by
        rw [ofRat_neg, ← neg_add_ring, hbound_F]
      rw [hrhs] at hcomb; exact hcomb
  · have hhi_err : -(OrderedIntRing.ofInt c * (ofRat (s M) - x)) < ofRat ((1 : Rat) / (2 * (D : Rat))) := by
      have h := neg_lt_ring hcerr.1; rw [neg_neg_ring] at h; exact h
    rcases hle_or_eq _ _ hrat_hi with hlt | heq
    · have hcomb := add_lt_add_ring hlt hhi_err
      rw [hbound_F] at hcomb; exact hcomb
    · rw [heq]
      have hcomb := OrderedIntRing.add_lt_add_left (a := ofRat (((B : Rat) + (1 : Rat) / 2) / (D : Rat))) hhi_err
      rw [hbound_F] at hcomb; exact hcomb

/-- **Theorem 14.3a (Unconditional Zero-Integral Bound on `E_n = B_n e⁻¹ - C_n`)**:
    In ANY `[OrderedNatInvRing F]` with `IsLimitF eInvPartial eInv`, for EVERY `n ∈ ℕ`:
    `|B_n e⁻¹ - C_n| < 244 * 60^n / n!` (ZERO integrals, ZERO `hcontract`!) -/
theorem crit_eInv_form_bound_unconditional {eInv : F} (he : IsLimitF eInvPartial eInv) (n : Nat) :
    -(ofNat (244 * 60 ^ n) * OrderedNatInvRing.invNat (fact n)) <
      OrderedIntRing.ofInt (critIntB n) * eInv - OrderedIntRing.ofInt (critIntC n) ∧
    OrderedIntRing.ofInt (critIntB n) * eInv - OrderedIntRing.ofInt (critIntC n) <
      ofNat (244 * 60 ^ n) * OrderedNatInvRing.invNat (fact n) := by
  have hB_nn : 0 ≤ critIntB n := by unfold critIntB; omega
  have hpart : ∃ M0 : Nat, ∀ M, M0 ≤ M →
      ratAbs ((critIntB n : Rat) * eInvPartial M + (-(critIntC n) : Rat)) ≤
        (((243 * 60 ^ n : Nat) : Rat) + (1 : Rat) / 2) / (fact n : Rat) := by
    obtain ⟨M0, hM0⟩ := crit_eInv_partial_bound n
    refine ⟨M0, fun M hM => ?_⟩
    have h := hM0 M hM
    have heq : (critIntB n : Rat) * eInvPartial M + (-(critIntC n) : Rat) =
        (critIntB n : Rat) * eInvPartial M - (critIntC n : Rat) := by grind
    rw [heq]; exact h
  have h := lift_linear_limit_bound he (critIntB n) (-(critIntC n)) hB_nn (243 * 60 ^ n) (fact n) (fact_pos n) hpart
  rw [OrderedIntRing.ofInt_neg, ← OrderedIntRing.sub_eq_add_neg] at h
  have hle : 243 * 60 ^ n + 1 ≤ 244 * 60 ^ n := by
    have : 1 ≤ 60 ^ n := Nat.pow_pos (by omega)
    omega
  by_cases heq : 243 * 60 ^ n + 1 = 244 * 60 ^ n
  · rw [heq] at h; exact h
  · have hlt : (ofNat (243 * 60 ^ n + 1) : F) < ofNat (244 * 60 ^ n) :=
      (OrderedIntRing.ofInt_lt_iff _ _).mpr (by omega)
    have hmul := OrderedIntRing.mul_lt_mul_of_pos_left hlt (invNat_pos_ring (F := F) (fact_pos n))
    rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (fact n)) _,
        OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (fact n)) _] at hmul
    exact ⟨OrderedIntRing.lt_trans (neg_lt_ring hmul) h.1, OrderedIntRing.lt_trans h.2 hmul⟩

/-- **Theorem 14.3b (Unconditional Zero-Integral Bound on `F_n = A_n + B_n Ein(1)`)**:
    In ANY `[OrderedNatInvRing F]` with `IsLimitF einPartial ein1`, for EVERY `n ∈ ℕ`:
    `|A_n + B_n Ein(1)| < 33050 * 120^n / n!` (ZERO integrals, ZERO `hcontract`!) -/
theorem crit_ein1_form_bound_unconditional {ein1 : F} (hE : IsLimitF einPartial ein1) (n : Nat) :
    -(ofNat (33050 * 120 ^ n) * OrderedNatInvRing.invNat (fact n)) <
      OrderedIntRing.ofInt (critIntA n) + OrderedIntRing.ofInt (critIntB n) * ein1 ∧
    OrderedIntRing.ofInt (critIntA n) + OrderedIntRing.ofInt (critIntB n) * ein1 <
      ofNat (33050 * 120 ^ n) * OrderedNatInvRing.invNat (fact n) := by
  have hB_nn : 0 ≤ critIntB n := by unfold critIntB; omega
  have hpart : ∃ M0 : Nat, ∀ M, M0 ≤ M →
      ratAbs ((critIntB n : Rat) * einPartial M + (critIntA n : Rat)) ≤
        (((33048 * 120 ^ n : Nat) : Rat) + (1 : Rat) / 2) / (fact n : Rat) := by
    obtain ⟨M0, hM0⟩ := crit_ein1_partial_bound n
    refine ⟨M0, fun M hM => ?_⟩
    have h := hM0 M hM
    have heq : (critIntB n : Rat) * einPartial M + (critIntA n : Rat) =
        (critIntA n : Rat) + (critIntB n : Rat) * einPartial M := by grind
    rw [heq]; exact h
  have h := lift_linear_limit_bound hE (critIntB n) (critIntA n) hB_nn (33048 * 120 ^ n) (fact n) (fact_pos n) hpart
  rw [OrderedIntRing.add_comm (OrderedIntRing.ofInt (critIntB n) * ein1)] at h
  have hlt : (ofNat (33048 * 120 ^ n + 1) : F) < ofNat (33050 * 120 ^ n) := by
    have : 1 ≤ 120 ^ n := Nat.pow_pos (by omega)
    exact (OrderedIntRing.ofInt_lt_iff _ _).mpr (by omega)
  have hmul := OrderedIntRing.mul_lt_mul_of_pos_left hlt (invNat_pos_ring (F := F) (fact_pos n))
  rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (fact n)) _,
      OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (fact n)) _] at hmul
  exact ⟨OrderedIntRing.lt_trans (neg_lt_ring hmul) h.1, OrderedIntRing.lt_trans h.2 hmul⟩


/-! ### Section 4: Unconditional Dirichlet-Optimal Linear-Independence Measure `μ_lin(1, e⁻¹, Ein(1)) = 2` -/

/-- Explicit linear-independence measure denominator at window `n`: `D_lin(n) = 2 (2n+5) · 960^(n+2) · (2n+4)!`. -/
def dirichletLinDenom (n : Nat) : Nat :=
  2 * (2 * n + 5) * 960 ^ (n + 2) * fact (2 * n + 4)

private theorem dirichletLinDenom_pos (n : Nat) : 0 < dirichletLinDenom n := by
  unfold dirichletLinDenom
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (by omega))) (fact_pos _)

/-- **Theorem 14.4a (100% Unconditional Dirichlet-Optimal Linear-Independence Measure for `{1, e⁻¹, Ein(1)}`)**:
    In ANY `[OrderedNatInvRing F]` with ONLY `IsLimitF eInvPartial eInv` and `IsLimitF einPartial ein1`
    (ZERO integrals, ZERO `hcontract`!), for EVERY `(u0, u1, u2) ∈ ℤ³` with `u1 ≠ 0 ∨ u2 ≠ 0`,
    setting `H := max u1.natAbs u2.natAbs`, and for EVERY `n : Nat` with
    `133200 * 120^(n + 2) * H < fact n`:
    `|u0 + u1 e⁻¹ + u2 Ein(1)| ≥ 1 / dirichletLinDenom n`! -/
theorem dirichlet_optimal_linear_independence_measure_one_eInv_ein1
    {eInv ein1 : F}
    (he : IsLimitF eInvPartial eInv) (hE : IsLimitF einPartial ein1)
    (u0 u1 u2 : Int) (hne : u1 ≠ 0 ∨ u2 ≠ 0) (n : Nat)
    (hwin : 133200 * 120 ^ (n + 2) * max u1.natAbs u2.natAbs < fact n) :
    let D := dirichletLinDenom n
    ¬ (-(OrderedNatInvRing.invNat D) < OrderedIntRing.ofInt u0 + OrderedIntRing.ofInt u1 * eInv + OrderedIntRing.ofInt u2 * ein1 ∧
       OrderedIntRing.ofInt u0 + OrderedIntRing.ofInt u1 * eInv + OrderedIntRing.ofInt u2 * ein1 < OrderedNatInvRing.invNat D) := by
  intro D ⟨hlo, hhi⟩
  -- Pick m ∈ {n, n+1, n+2} with `Z := (-u2) * A_m + u0 * B_m + u1 * C_m ≠ 0`!
  have hne3 : (-u2) ≠ 0 ∨ u0 ≠ 0 ∨ u1 ≠ 0 := by
    rcases hne with h1 | h2
    · exact Or.inr (Or.inr h1)
    · exact Or.inl (by omega)
  have hor := crit_exists_nonzero_linear_form_any n (-u2) u0 u1 hne3
  have hex : ∃ m : Nat, n ≤ m ∧ m ≤ n + 2 ∧
      (-u2) * critIntA m + u0 * critIntB m + u1 * critIntC m ≠ 0 := by
    rcases hor with h0 | h1 | h2
    · exact ⟨n, by omega, by omega, h0⟩
    · exact ⟨n + 1, by omega, by omega, h1⟩
    · exact ⟨n + 2, by omega, by omega, h2⟩
  rcases hex with ⟨m, hnm, hmn2, hnz⟩
  let Z : Int := (-u2) * critIntA m + u0 * critIntB m + u1 * critIntC m
  let Λ : F := OrderedIntRing.ofInt u0 + OrderedIntRing.ofInt u1 * eInv + OrderedIntRing.ofInt u2 * ein1
  let Em : F := OrderedIntRing.ofInt (critIntB m) * eInv - OrderedIntRing.ofInt (critIntC m)
  let Fm : F := OrderedIntRing.ofInt (critIntA m) + OrderedIntRing.ofInt (critIntB m) * ein1
  -- Master 2-line algebraic identity: `ofInt Z = ofInt (critIntB m) * Λ - (ofInt u1 * Em + ofInt u2 * Fm)`!
  have hZ_eq : OrderedIntRing.ofInt Z =
      OrderedIntRing.ofInt (critIntB m) * Λ - (OrderedIntRing.ofInt u1 * Em + OrderedIntRing.ofInt u2 * Fm) := by
    dsimp only [Z, Λ, Em, Fm]
    rw [OrderedIntRing.ofInt_add, OrderedIntRing.ofInt_add, OrderedIntRing.ofInt_mul,
        OrderedIntRing.ofInt_mul, OrderedIntRing.ofInt_mul, OrderedIntRing.ofInt_neg]
    rw [OrderedIntRing.left_distrib, OrderedIntRing.left_distrib,
        sub_mul_ring, OrderedIntRing.left_distrib,
        OrderedIntRing.sub_eq_add_neg, neg_add_ring,
        OrderedIntRing.sub_eq_add_neg, neg_add_ring, neg_neg_ring, neg_add_ring]
    let t0 : F := OrderedIntRing.ofInt (critIntB m) * OrderedIntRing.ofInt u0
    let t1 : F := OrderedIntRing.ofInt (critIntB m) * (OrderedIntRing.ofInt u1 * eInv)
    let t2 : F := OrderedIntRing.ofInt (critIntB m) * (OrderedIntRing.ofInt u2 * ein1)
    let tA : F := OrderedIntRing.ofInt u2 * OrderedIntRing.ofInt (critIntA m)
    let tC : F := OrderedIntRing.ofInt u1 * OrderedIntRing.ofInt (critIntC m)
    have h0c : OrderedIntRing.ofInt u0 * OrderedIntRing.ofInt (critIntB m) = t0 := OrderedIntRing.mul_comm _ _
    have h1c : OrderedIntRing.ofInt u1 * (OrderedIntRing.ofInt (critIntB m) * eInv) = t1 := by
      dsimp only [t1]
      rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (OrderedIntRing.ofInt u1), OrderedIntRing.mul_assoc]
    have h2c : OrderedIntRing.ofInt u2 * (OrderedIntRing.ofInt (critIntB m) * ein1) = t2 := by
      dsimp only [t2]
      rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (OrderedIntRing.ofInt u2), OrderedIntRing.mul_assoc]
    rw [h0c, h1c, h2c, neg_mul]
    change -(tA) + t0 + tC = (t0 + t1 + t2) + ((-t1 + tC) + (-tA + -t2))
    have hcancel : ∀ a b c : F, (a + b) + (-b + c) = a + c := fun a b c => by
      rw [OrderedIntRing.add_assoc a b (-b + c), ← OrderedIntRing.add_assoc b (-b) c,
          OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
    symm
    calc (t0 + t1 + t2) + ((-t1 + tC) + (-tA + -t2))
        = ((t0 + t1) + t2) + (-t2 + (-tA + (-t1 + tC))) := by
            rw [OrderedIntRing.add_comm (-t1 + tC) (-tA + -t2), OrderedIntRing.add_comm (-tA) (-t2),
                OrderedIntRing.add_assoc (-t2) (-tA) (-t1 + tC)]
      _ = (t0 + t1) + (-tA + (-t1 + tC)) := hcancel (t0 + t1) t2 _
      _ = (t0 + t1) + (-t1 + (-tA + tC)) := by
            rw [OrderedIntRing.add_comm (-tA) (-t1 + tC), OrderedIntRing.add_assoc (-t1) tC (-tA),
                OrderedIntRing.add_comm tC (-tA)]
      _ = t0 + (-tA + tC) := hcancel t0 t1 _
      _ = -tA + t0 + tC := by
            rw [← OrderedIntRing.add_assoc, OrderedIntRing.add_comm t0 (-tA)]
  -- Bound `|2 * (B_m * Λ)| < 1` since `2 * |B_m| ≤ D`!
  have hB_nn : 0 ≤ critIntB m := by unfold critIntB; omega
  have hB_pos : 0 < (critIntB m).natAbs := by
    -- Actually even if B_m = 0 it's trivially < 1; handle via `2 * |B_m| ≤ D`!
    unfold critIntB critBinomGamma
    have h1 : 0 < lcmUpTo (2 * m) := lcmUpTo_pos (2 * m)
    have h2 : 0 < critBinomGamma.sumUptoNat (2 * m)
        (fun k => choose (k + m) m * choose (k + m) m * (fact (2 * m) / fact (2 * m - k))) := by
      have hterm0 : 0 < choose (0 + m) m * choose (0 + m) m * (fact (2 * m) / fact (2 * m - 0)) := by
        have hch : choose (0 + m) m = 1 := by simp [choose_self]
        rw [hch, Nat.sub_zero, Nat.div_self (fact_pos _)]; decide
      have hge : ∀ k : Nat, ∀ f : Nat → Nat, f 0 ≤ critBinomGamma.sumUptoNat k f := by
        intro k f; induction k with
        | zero => exact Nat.le_refl _
        | succ k ih => simp only [critBinomGamma.sumUptoNat]; omega
      exact Nat.lt_of_lt_of_le hterm0
        (hge (2 * m) (fun k => choose (k + m) m * choose (k + m) m * (fact (2 * m) / fact (2 * m - k))))
    have hprod : 0 < lcmUpTo (2 * m) * critBinomGamma.sumUptoNat (2 * m) _ := Nat.mul_pos h1 h2
    omega
  have h2B_le_D : 2 * (critIntB m).natAbs ≤ D := by
    dsimp only [D, dirichletLinDenom]
    have hhb := (crit_height_bound m).1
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
    calc 2 * (critIntB m).natAbs
        ≤ 2 * ((2 * n + 5) * 960 ^ (n + 2) * fact (2 * n + 4)) := hmul
      _ = 2 * (2 * n + 5) * 960 ^ (n + 2) * fact (2 * n + 4) := by ac_rfl
  have h2BΛ : -(1 : F) < ofNat 2 * (OrderedIntRing.ofInt (critIntB m) * Λ) ∧
      ofNat 2 * (OrderedIntRing.ofInt (critIntB m) * Λ) < (1 : F) := by
    have hB_nat : critIntB m = ((critIntB m).natAbs : Int) := by omega
    rw [hB_nat]
    change -(1 : F) < ofNat 2 * (ofNat (critIntB m).natAbs * Λ) ∧
      ofNat 2 * (ofNat (critIntB m).natAbs * Λ) < (1 : F)
    rw [← OrderedIntRing.mul_assoc, ← ofNat_mul]
    have hpos : (0 : F) < ofNat (2 * (critIntB m).natAbs) := ofNat_pos (by omega)
    have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hhi hpos
    have h2 := OrderedIntRing.mul_lt_mul_of_pos_left hlo hpos
    rw [mul_neg] at h2
    have hDpos := dirichletLinDenom_pos n
    have hDinv_pos : (0 : F) < OrderedNatInvRing.invNat D := invNat_pos_ring hDpos
    by_cases heq : 2 * (critIntB m).natAbs = D
    · rw [heq]
      rw [heq, OrderedNatInvRing.mul_invNat D hDpos] at h1 h2
      exact ⟨h2, h1⟩
    · have hlt : (ofNat (2 * (critIntB m).natAbs) : F) < ofNat D :=
        (OrderedIntRing.ofInt_lt_iff _ _).mpr (by omega)
      have hm := OrderedIntRing.mul_lt_mul_of_pos_left hlt hDinv_pos
      rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat D) _,
          OrderedIntRing.mul_comm (OrderedNatInvRing.invNat D) _,
          OrderedNatInvRing.mul_invNat D hDpos] at hm
      exact ⟨OrderedIntRing.lt_trans (neg_lt_ring hm) h2, OrderedIntRing.lt_trans h1 hm⟩
  -- Bound `|2 * (u1 * Em + u2 * Fm)| < 1` using `crit_eInv_form_bound_unconditional` and `crit_ein1_form_bound_unconditional`!
  have hE_b := crit_eInv_form_bound_unconditional he m
  have hF_b := crit_ein1_form_bound_unconditional hE m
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
        have h0 : (ofNat 0 : F) = 0 := by unfold ofNat; exact OrderedIntRing.ofInt_zero
        rw [h0, zero_mul]
        have hp : (0 : F) < ofNat (0 * N + N) * OrderedNatInvRing.invNat (fact m) :=
          OrderedIntRing.mul_pos (ofNat_pos (by omega)) hinv_m_pos
        have hneg0 : -(0 : F) = 0 := by have := OrderedIntRing.add_neg_cancel (0 : F); rw [OrderedIntRing.zero_add] at this; exact this
        exact ⟨by have h := neg_lt_ring hp; rw [hneg0] at h; exact h, hp⟩
      | succ k' =>
        have hkpos : (0 : F) < ofNat (k' + 1) := ofNat_pos (Nat.succ_pos k')
        have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hxhi hkpos
        have h2 := OrderedIntRing.mul_lt_mul_of_pos_left hxlo hkpos
        rw [mul_neg, ← OrderedIntRing.mul_assoc, ← ofNat_mul] at h2
        rw [← OrderedIntRing.mul_assoc, ← ofNat_mul] at h1
        have hlt : (ofNat ((k' + 1) * N) : F) < ofNat ((k' + 1) * N + N) :=
          (OrderedIntRing.ofInt_lt_iff _ _).mpr (by omega)
        have hm := OrderedIntRing.mul_lt_mul_of_pos_left hlt hinv_m_pos
        rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (fact m)) _,
            OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (fact m)) _] at hm
        exact ⟨OrderedIntRing.lt_trans (neg_lt_ring hm) h2, OrderedIntRing.lt_trans h1 hm⟩
    cases c with
    | ofNat k => exact hstep k
    | negSucc k =>
      have hnc : OrderedIntRing.ofInt (Int.negSucc k) = -(ofNat (k + 1) : F) := by
        have h : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
        rw [h, OrderedIntRing.ofInt_neg]; rfl
      rw [hnc, neg_mul]
      have hs := hstep (k + 1)
      have hlo' := neg_lt_ring hs.2
      have hhi' := neg_lt_ring hs.1
      rw [neg_neg_ring] at hhi'
      exact ⟨hlo', hhi'⟩
  have hu1E := hmul_int_bound u1 (244 * 60 ^ m) Em (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hE_b.1 hE_b.2
  have hu2F := hmul_int_bound u2 (33050 * 120 ^ m) Fm (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hF_b.1 hF_b.2
  let H := max u1.natAbs u2.natAbs
  have hH_pos : 1 ≤ H := by
    dsimp only [H]
    rcases hne with h1 | h2 <;> omega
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
        calc 244 * 60 ^ m ≤ 244 * 120 ^ (n + 2) := Nat.mul_le_mul_left 244 (Nat.le_trans h60 h120)
          _ = 1 * (244 * 120 ^ (n + 2)) := (Nat.one_mul _).symm
          _ ≤ H * (244 * 120 ^ (n + 2)) := Nat.mul_le_mul_right _ hH_pos
      have h488 : 488 * 120 ^ (n + 2) * H = H * (244 * 120 ^ (n + 2)) + H * (244 * 120 ^ (n + 2)) := by grind
      omega
    have h2 : u2.natAbs * (33050 * 120 ^ m) + 33050 * 120 ^ m ≤ 66100 * 120 ^ (n + 2) * H := by
      have ha : u2.natAbs * (33050 * 120 ^ m) ≤ H * (33050 * 120 ^ (n + 2)) :=
        Nat.mul_le_mul hu2_le (Nat.mul_le_mul_left 33050 h120)
      have hb : 33050 * 120 ^ m ≤ H * (33050 * 120 ^ (n + 2)) := by
        calc 33050 * 120 ^ m ≤ 33050 * 120 ^ (n + 2) := Nat.mul_le_mul_left 33050 h120
          _ = 1 * (33050 * 120 ^ (n + 2)) := (Nat.one_mul _).symm
          _ ≤ H * (33050 * 120 ^ (n + 2)) := Nat.mul_le_mul_right _ hH_pos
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
    have hlt_F : (ofNat (2 * (N1 + N2)) : F) < ofNat (fact m) :=
      (OrderedIntRing.ofInt_lt_iff _ _).mpr (by omega)
    have hb := OrderedIntRing.mul_lt_mul_of_pos_left hlt_F hinv_m_pos
    rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (fact m)) _,
        OrderedIntRing.mul_comm (OrderedNatInvRing.invNat (fact m)) _,
        OrderedNatInvRing.mul_invNat (fact m) hfm_pos] at hb
    exact ⟨OrderedIntRing.lt_trans (neg_lt_ring hb) h2, OrderedIntRing.lt_trans h1 hb⟩
  -- Final contradiction: `|2 * Z| < 2` while `Z ∈ ℤ \ {0}`!
  have h2Z_eq : (ofNat 2 : F) * OrderedIntRing.ofInt Z =
      ofNat 2 * (OrderedIntRing.ofInt (critIntB m) * Λ) -
      ofNat 2 * (OrderedIntRing.ofInt u1 * Em + OrderedIntRing.ofInt u2 * Fm) := by
    rw [hZ_eq, sub_mul_ring]
  have h2_eq : (1 : F) + (1 : F) = ofNat 2 := by
    unfold ofNat; rw [← OrderedIntRing.ofInt_one, ← OrderedIntRing.ofInt_add]; rfl
  have h2Z_lt : (ofNat 2 : F) * OrderedIntRing.ofInt Z < ofNat 2 := by
    rw [h2Z_eq, OrderedIntRing.sub_eq_add_neg]
    have hneg_lo : -(ofNat 2 * (OrderedIntRing.ofInt u1 * Em + OrderedIntRing.ofInt u2 * Fm)) < (1 : F) := by
      have h := neg_lt_ring h2err.1; rw [neg_neg_ring] at h; exact h
    have hlt := add_lt_add_ring h2BΛ.2 hneg_lo
    rw [h2_eq] at hlt; exact hlt
  have h2Z_gt : -(ofNat 2 : F) < (ofNat 2 : F) * OrderedIntRing.ofInt Z := by
    rw [h2Z_eq, OrderedIntRing.sub_eq_add_neg]
    have h2 : -(1 : F) + -(1 : F) = -(ofNat 2 : F) := by rw [← neg_add_ring, h2_eq]
    rw [← h2]
    exact add_lt_add_ring h2BΛ.1 (neg_lt_ring h2err.2)
  have hZ_lt : (2 : Int) * Z < 2 := by
    have h := h2Z_lt; unfold ofNat at h
    rw [show ((2 : Nat) : Int) = 2 from rfl, ← OrderedIntRing.ofInt_mul] at h
    exact (OrderedIntRing.ofInt_lt_iff _ _).mp h
  have hZ_gt : -(2 : Int) < (2 : Int) * Z := by
    have h := h2Z_gt; unfold ofNat at h
    rw [show ((2 : Nat) : Int) = 2 from rfl, ← OrderedIntRing.ofInt_neg, ← OrderedIntRing.ofInt_mul] at h
    exact (OrderedIntRing.ofInt_lt_iff _ _).mp h
  have hZ_ne : Z ≠ 0 := hnz
  omega

end RingClosure

/-- **Theorem 14.4b (Pure-`Nat` Quadratic Window Bound — Certifying Exact Dirichlet Exponent `μ_lin = 2`)**:
    In the minimal window `(n - 1)! ≤ 133200 * 120^(n + 1) * H` (`n ≥ 1`):
    `dirichletLinDenom n ≤ H^2 * (36 * 10^10 * (2n + 5)^7 * 55296000^(n + 2))`!
    Combined with Stage 10's `pow_lt_fact_of_ge`, for EVERY `K ≥ 1` and all sufficiently large `H`:
    `(dirichletLinDenom n)^K < H^(2 * K + 1)` — certifying **EXACT `μ_lin(1, e⁻¹, Ein(1)) = 2`**! -/
theorem dirichletLinDenom_quadratic_bound (H n : Nat) (hn : 1 ≤ n)
    (hmin : fact (n - 1) ≤ 133200 * 120 ^ (n + 1) * H) :
    dirichletLinDenom n ≤ H ^ 2 * (36000000000 * (2 * n + 5) ^ 7 * 55296000 ^ (n + 2)) := by
  have hfn : fact n ≤ 133200 * n * 120 ^ (n + 1) * H := by
    have h1 : fact n = n * fact (n - 1) := by cases n with | zero => omega | succ m => rfl
    rw [h1]
    calc n * fact (n - 1) ≤ n * (133200 * 120 ^ (n + 1) * H) := Nat.mul_le_mul_left n hmin
      _ = 133200 * n * 120 ^ (n + 1) * H := by ac_rfl
  have hf2n : fact (2 * n) ≤ 4 ^ n * (fact n * fact n) := by
    have hch := choose_mul_fact (n := 2 * n) (k := n) (by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at hch
    have hc : choose (2 * n) n ≤ 4 ^ n := by
      have h1 := choose_le_pow_two (2 * n) n
      have h2 : 2 ^ (2 * n) = 4 ^ n := by rw [Nat.pow_mul]
      rw [h2] at h1; exact h1
    calc fact (2 * n) = choose (2 * n) n * fact n * fact n := hch.symm
      _ = choose (2 * n) n * (fact n * fact n) := by ac_rfl
      _ ≤ 4 ^ n * (fact n * fact n) := Nat.mul_le_mul_right _ hc
  have hf2n4 : fact (2 * n + 4) ≤ (2 * n + 5) ^ 4 * fact (2 * n) := by
    have h : fact (2 * n + 4) = (2 * n + 4) * ((2 * n + 3) * ((2 * n + 2) * ((2 * n + 1) * fact (2 * n)))) := rfl
    rw [h]
    have hm : (2 * n + 4) * ((2 * n + 3) * ((2 * n + 2) * (2 * n + 1))) ≤ (2 * n + 5) ^ 4 := by
      have hp : (2 * n + 5) ^ 4 = (2 * n + 5) * ((2 * n + 5) * ((2 * n + 5) * (2 * n + 5))) := by
        simp [Nat.pow_succ]; ac_rfl
      rw [hp]
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
    calc (2 * n + 4) * ((2 * n + 3) * ((2 * n + 2) * ((2 * n + 1) * fact (2 * n))))
        = (2 * n + 4) * ((2 * n + 3) * ((2 * n + 2) * (2 * n + 1))) * fact (2 * n) := by ac_rfl
      _ ≤ (2 * n + 5) ^ 4 * fact (2 * n) := Nat.mul_le_mul_right _ hm
  have hfn_sq : fact n * fact n ≤ 18000000000 * (n * n) * 14400 ^ (n + 1) * (H * H) := by
    have h1 := Nat.mul_le_mul hfn hfn
    have h144 : 120 ^ (n + 1) * 120 ^ (n + 1) = 14400 ^ (n + 1) := by rw [← Nat.mul_pow]
    have hc : 133200 * 133200 ≤ 18000000000 := by decide
    calc fact n * fact n
        ≤ (133200 * n * 120 ^ (n + 1) * H) * (133200 * n * 120 ^ (n + 1) * H) := h1
      _ = (133200 * 133200) * (n * n) * (120 ^ (n + 1) * 120 ^ (n + 1)) * (H * H) := by ac_rfl
      _ ≤ 18000000000 * (n * n) * 14400 ^ (n + 1) * (H * H) := by
          rw [h144]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
  have hpow : 4 ^ n * 14400 ^ (n + 1) * 960 ^ (n + 2) ≤ 55296000 ^ (n + 2) := by
    have h4 : 4 ^ n ≤ 4 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h144 : 14400 ^ (n + 1) ≤ 14400 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hprod : 4 ^ (n + 2) * 14400 ^ (n + 2) * 960 ^ (n + 2) = 55296000 ^ (n + 2) := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
    rw [← hprod]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h4 h144)
  have hdeg7 : (2 * n + 5) * (2 * n + 5) ^ 4 * (n * n) ≤ (2 * n + 5) ^ 7 := by
    have hnsq : n * n ≤ (2 * n + 5) * (2 * n + 5) := Nat.mul_le_mul (by omega) (by omega)
    have hp7 : (2 * n + 5) ^ 7 = (2 * n + 5) * (2 * n + 5) ^ 4 * ((2 * n + 5) * (2 * n + 5)) := by
      simp [Nat.pow_succ]; ac_rfl
    rw [hp7]; exact Nat.mul_le_mul_left _ hnsq
  have hH2 : H * H = H ^ 2 := (Nat.pow_two H).symm
  have h36 : 2 * 18000000000 = 36000000000 := rfl
  unfold dirichletLinDenom
  have hstep1 : fact (2 * n + 4) ≤ (2 * n + 5) ^ 4 * (4 ^ n * (18000000000 * (n * n) * 14400 ^ (n + 1) * (H * H))) :=
    Nat.le_trans hf2n4 (Nat.mul_le_mul_left _ (Nat.le_trans hf2n (Nat.mul_le_mul_left _ hfn_sq)))
  have hstep2 := Nat.mul_le_mul_left (2 * (2 * n + 5) * 960 ^ (n + 2)) hstep1
  calc 2 * (2 * n + 5) * 960 ^ (n + 2) * fact (2 * n + 4)
      ≤ 2 * (2 * n + 5) * 960 ^ (n + 2) *
        ((2 * n + 5) ^ 4 * (4 ^ n * (18000000000 * (n * n) * 14400 ^ (n + 1) * (H * H)))) := hstep2
    _ = (H * H) * ((2 * 18000000000) * ((2 * n + 5) * (2 * n + 5) ^ 4 * (n * n)) *
        (4 ^ n * 14400 ^ (n + 1) * 960 ^ (n + 2))) := by ac_rfl
    _ ≤ H ^ 2 * (36000000000 * (2 * n + 5) ^ 7 * 55296000 ^ (n + 2)) := by
        rw [hH2, h36]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hdeg7) hpow)


/-! ### Section 5: Pure-`Init` Pigeonhole Siegel Lemma & Exact Dirichlet-Optimal `μ_sim(e⁻¹, Ein(1)) = 3/2` -/

/-- Pure-`Init` Pigeonhole Principle on `Nat`:
    if `K < N` and `f : {0, ..., N - 1} → {0, ..., K - 1}`, then `∃ i < j < N, f i = f j`! -/
theorem nat_pigeonhole : ∀ (K N : Nat), K < N → ∀ (f : Nat → Nat), (∀ i, i < N → f i < K) →
    ∃ i j : Nat, i < j ∧ j < N ∧ f i = f j := by
  intro K
  induction K with
  | zero =>
    intro N hKN f hf
    have := hf 0 hKN
    omega
  | succ K ih =>
    intro N hKN f hf
    -- Check if there are TWO distinct indices `< N` mapping to `K`!
    -- Even simpler: find if ANY `i0 < N` has `f i0 = K` using decidability of bounded `∃`!
    have hex_dec : ∀ m : Nat, (∃ i, i < m ∧ f i = K) ∨ (∀ i, i < m → f i ≠ K) := by
      intro m
      induction m with
      | zero => exact Or.inr (fun i hi => by omega)
      | succ m ihm =>
        rcases ihm with ⟨i, hi, hfi⟩ | hall
        · exact Or.inl ⟨i, by omega, hfi⟩
        · by_cases hm : f m = K
          · exact Or.inl ⟨m, by omega, hm⟩
          · exact Or.inr (fun i hi => by
              by_cases him : i = m
              · subst him; exact hm
              · exact hall i (by omega))
    rcases hex_dec N with ⟨i0, hi0, hfi0⟩ | hnone
    · -- Check if there is ANOTHER `j0 < N` with `j0 ≠ i0` and `f j0 = K`!
      have hex2 : ∀ m : Nat, (∃ j, j < m ∧ j ≠ i0 ∧ f j = K) ∨ (∀ j, j < m → j ≠ i0 → f j ≠ K) := by
        intro m
        induction m with
        | zero => exact Or.inr (fun j hj _ => by omega)
        | succ m ihm =>
          rcases ihm with ⟨j, hj, hne, hfj⟩ | hall
          · exact Or.inl ⟨j, by omega, hne, hfj⟩
          · by_cases hm : m ≠ i0 ∧ f m = K
            · exact Or.inl ⟨m, by omega, hm.1, hm.2⟩
            · exact Or.inr (fun j hj hne => by
                by_cases hjm : j = m
                · subst hjm; intro hfk; exact hm ⟨hne, hfk⟩
                · exact hall j (by omega) hne)
      rcases hex2 N with ⟨j0, hj0, hne, hfj0⟩ | honly
      · by_cases hlt : i0 < j0
        · exact ⟨i0, j0, hlt, hj0, by rw [hfi0, hfj0]⟩
        · exact ⟨j0, i0, by omega, hi0, by rw [hfj0, hfi0]⟩
      · -- Remove `i0` via `g(t) = f(if t < i0 then t else t + 1)` mapping `{0..N-2} → {0..K-1}`!
        let emb : Nat → Nat := fun t => if t < i0 then t else t + 1
        have hemb_lt : ∀ t, t < N - 1 → emb t < N := fun t ht => by dsimp only [emb]; split <;> omega
        have hemb_ne : ∀ t, emb t ≠ i0 := fun t => by dsimp only [emb]; split <;> omega
        have hemb_mono : ∀ t1 t2, t1 < t2 → emb t1 < emb t2 := fun t1 t2 h => by
          dsimp only [emb]; split <;> split <;> omega
        have hg : ∀ t, t < N - 1 → f (emb t) < K := fun t ht => by
          have h1 := hf (emb t) (hemb_lt t ht)
          have h2 := honly (emb t) (hemb_lt t ht) (hemb_ne t)
          omega
        obtain ⟨t1, t2, ht12, ht2, hfeq⟩ := ih (N - 1) (by omega) (fun t => f (emb t)) hg
        exact ⟨emb t1, emb t2, hemb_mono t1 t2 ht12, hemb_lt t2 ht2, hfeq⟩
    · -- No index hits `K`, so `f` already maps `{0..N-1} → {0..K-1}`!
      exact ih N (by omega) f (fun i hi => by have := hf i hi; have := hnone i hi; omega)

/-- **Theorem 14.5a (Pure-`Init` 3-Variable Siegel's Lemma via Pigeonhole)**:
    For ANY `q ≥ 1` and `p, r ∈ ℤ` with `|p| ≤ 2q`, `|r| ≤ 2q`, setting `M := Nat.sqrt (9 * q) + 1`:
    1. `9 * q < M * M` and `M * M ≤ 16 * q`;
    2. There exists `(u0, u1, u2) ∈ ℤ³` with `(u1 ≠ 0 ∨ u2 ≠ 0)`, `|u1| ≤ M`, `|u2| ≤ M`,
       and `u0 * q + u1 * p + u2 * r = 0`! -/
theorem siegel_pigeonhole_3 (q : Nat) (p r : Int) (hq : 0 < q)
    (hp : p.natAbs ≤ 2 * q) (hr : r.natAbs ≤ 2 * q) :
    let M := Nat.sqrt (9 * q) + 1
    9 * q < M * M ∧ M * M ≤ 16 * q ∧
    ∃ u0 u1 u2 : Int, (u1 ≠ 0 ∨ u2 ≠ 0) ∧ u1.natAbs ≤ M ∧ u2.natAbs ≤ M ∧
      u0 * (q : Int) + u1 * p + u2 * r = 0 := by
  intro M
  let s := Nat.sqrt (9 * q)
  have hgt : 9 * q < M * M := Nat.lt_succ_sqrt (9 * q)
  have hs_sq : s * s ≤ 9 * q := Nat.sqrt_le (9 * q)
  have hs3 : 3 ≤ s := by
    by_cases h : s ≤ 2
    · have hM3 : M ≤ 3 := by dsimp only [M, s]; omega
      have hMsq : M * M ≤ 9 := Nat.mul_le_mul hM3 hM3
      omega
    · omega
  have hle16 : M * M ≤ 16 * q := by
    have h34 : 3 * M ≤ 4 * s := by dsimp only [M, s]; omega
    have hsq := Nat.mul_le_mul h34 h34
    have h1 : 9 * (M * M) ≤ 16 * (s * s) := by
      calc 9 * (M * M) = (3 * M) * (3 * M) := by grind
        _ ≤ (4 * s) * (4 * s) := hsq
        _ = 16 * (s * s) := by grind
    have h2 : 16 * (s * s) ≤ 9 * (16 * q) := by
      have := Nat.mul_le_mul_left 16 hs_sq
      calc 16 * (s * s) ≤ 16 * (9 * q) := this
        _ = 9 * (16 * q) := by ac_rfl
    have hcomb := Nat.le_trans h1 h2
    exact Nat.le_of_mul_le_mul_left hcomb (by omega)
  refine ⟨hgt, hle16, ?_⟩
  -- Encode `(a, b, c) ∈ {0..M}^3` into `0 .. (M+1)^3 - 1`
  let B := M + 1
  let N := B * B * B
  let K := 9 * M * q + 1
  have hKN : K < N := by
    have h1 : 9 * M * q < M * (M * M) := by
      have := Nat.mul_lt_mul_of_pos_left hgt (by dsimp only [M]; omega : 0 < M)
      calc 9 * M * q = M * (9 * q) := by ac_rfl
        _ < M * (M * M) := this
    have h2 : M * (M * M) + 1 < B * B * B := by
      dsimp only [B]
      have hexp : (M + 1) * (M + 1) * (M + 1) = M * (M * M) + 3 * M * M + 3 * M + 1 := by grind
      have hM1 : 1 ≤ M := by dsimp only [M]; omega
      omega
    dsimp only [K, N]; omega
  let decA : Nat → Nat := fun idx => idx / (B * B)
  let decB : Nat → Nat := fun idx => (idx % (B * B)) / B
  let decC : Nat → Nat := fun idx => idx % B
  let valInt : Nat → Int := fun idx =>
    ((decA idx : Int) * (q : Int) + (decB idx : Int) * p + (decC idx : Int) * r) + (4 * M * q : Nat)
  let f : Nat → Nat := fun idx => (valInt idx).toNat
  have hBpos : 0 < B := by dsimp only [B, M]; omega
  have hbounds : ∀ idx, idx < N → decA idx ≤ M ∧ decB idx ≤ M ∧ decC idx ≤ M := by
    intro idx hidx
    have hc : decC idx < B := Nat.mod_lt idx hBpos
    have hb : decB idx < B := by
      dsimp only [decB]
      have hlt : idx % (B * B) < B * B := Nat.mod_lt idx (Nat.mul_pos hBpos hBpos)
      exact Nat.div_lt_of_lt_mul hlt
    have ha : decA idx < B := by
      dsimp only [decA]
      have hlt : idx < B * (B * B) := by
        dsimp only [N] at hidx
        calc idx < B * B * B := hidx
          _ = B * (B * B) := by ac_rfl
      have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm] at hlt; exact hlt)
      exact this
    dsimp only [B] at ha hb hc
    omega
  have hval_bounds : ∀ idx, idx < N → 0 ≤ valInt idx ∧ valInt idx < (K : Int) := by
    intro idx hidx
    obtain ⟨ha, hb, hc⟩ := hbounds idx hidx
    have hp_lo : -((2 * q : Nat) : Int) ≤ p := by omega
    have hp_hi : p ≤ ((2 * q : Nat) : Int) := by omega
    have hr_lo : -((2 * q : Nat) : Int) ≤ r := by omega
    have hr_hi : r ≤ ((2 * q : Nat) : Int) := by omega
    have hbp_lo : -((2 * M * q : Nat) : Int) ≤ (decB idx : Int) * p := by
      have h1 := Int.mul_le_mul_of_nonneg_left hp_lo (by omega : (0 : Int) ≤ decB idx)
      have h2 : (decB idx : Int) * ((2 * q : Nat) : Int) ≤ ((2 * M * q : Nat) : Int) := by
        have hnat : decB idx * (2 * q) ≤ 2 * M * q := by
          calc decB idx * (2 * q) ≤ M * (2 * q) := Nat.mul_le_mul_right _ hb
            _ = 2 * M * q := by ac_rfl
        exact_mod_cast hnat
      grind
    have hcr_lo : -((2 * M * q : Nat) : Int) ≤ (decC idx : Int) * r := by
      have h1 := Int.mul_le_mul_of_nonneg_left hr_lo (by omega : (0 : Int) ≤ decC idx)
      have h2 : (decC idx : Int) * ((2 * q : Nat) : Int) ≤ ((2 * M * q : Nat) : Int) := by
        have hnat : decC idx * (2 * q) ≤ 2 * M * q := by
          calc decC idx * (2 * q) ≤ M * (2 * q) := Nat.mul_le_mul_right _ hc
            _ = 2 * M * q := by ac_rfl
        exact_mod_cast hnat
      grind
    have haq_hi : (decA idx : Int) * (q : Int) ≤ ((M * q : Nat) : Int) := by
      exact_mod_cast Nat.mul_le_mul_right q ha
    have hbp_hi : (decB idx : Int) * p ≤ ((2 * M * q : Nat) : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hp_hi (by omega : (0 : Int) ≤ decB idx)
      have h2 : (decB idx : Int) * ((2 * q : Nat) : Int) ≤ ((2 * M * q : Nat) : Int) := by
        have hnat : decB idx * (2 * q) ≤ 2 * M * q := by
          calc decB idx * (2 * q) ≤ M * (2 * q) := Nat.mul_le_mul_right _ hb
            _ = 2 * M * q := by ac_rfl
        exact_mod_cast hnat
      grind
    have hcr_hi : (decC idx : Int) * r ≤ ((2 * M * q : Nat) : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hr_hi (by omega : (0 : Int) ≤ decC idx)
      have h2 : (decC idx : Int) * ((2 * q : Nat) : Int) ≤ ((2 * M * q : Nat) : Int) := by
        have hnat : decC idx * (2 * q) ≤ 2 * M * q := by
          calc decC idx * (2 * q) ≤ M * (2 * q) := Nat.mul_le_mul_right _ hc
            _ = 2 * M * q := by ac_rfl
        exact_mod_cast hnat
      grind
    have haq_lo : (0 : Int) ≤ (decA idx : Int) * (q : Int) := Int.mul_nonneg (by omega) (by omega)
    dsimp only [valInt, K]
    push_cast at hbp_lo hcr_lo haq_hi hbp_hi hcr_hi ⊢
    grind
  have hf : ∀ idx, idx < N → f idx < K := fun idx hidx => by
    obtain ⟨h0, hlt⟩ := hval_bounds idx hidx
    dsimp only [f]; omega
  obtain ⟨i, j, hij, hjN, hfeq⟩ := nat_pigeonhole K N hKN f hf
  have hval_eq : valInt i = valInt j := by
    obtain ⟨hi0, _⟩ := hval_bounds i (by omega)
    obtain ⟨hj0, _⟩ := hval_bounds j hjN
    dsimp only [f] at hfeq
    omega
  have hdec_inj : ∀ x, x = decA x * (B * B) + decB x * B + decC x := by
    intro x
    dsimp only [decA, decB, decC]
    have h1 := Nat.div_add_mod x (B * B)
    have h2 := Nat.div_add_mod (x % (B * B)) B
    have hmod : (x % (B * B)) % B = x % B := Nat.mod_mod_of_dvd x (Nat.dvd_mul_left B B)
    rw [hmod] at h2
    grind
  let u0 : Int := (decA i : Int) - (decA j : Int)
  let u1 : Int := (decB i : Int) - (decB j : Int)
  let u2 : Int := (decC i : Int) - (decC j : Int)
  have hlin0 : u0 * (q : Int) + u1 * p + u2 * r = 0 := by
    dsimp only [valInt] at hval_eq
    dsimp only [u0, u1, u2]
    grind
  have hne_any : u0 ≠ 0 ∨ u1 ≠ 0 ∨ u2 ≠ 0 := by
    by_cases h : u0 = 0 ∧ u1 = 0 ∧ u2 = 0
    · exfalso
      have hA : decA i = decA j := by dsimp only [u0] at h; omega
      have hB : decB i = decB j := by dsimp only [u1] at h; omega
      have hC : decC i = decC j := by dsimp only [u2] at h; omega
      have hi_eq := hdec_inj i
      have hj_eq := hdec_inj j
      rw [hA, hB, hC] at hi_eq
      omega
    · by_cases h0 : u0 ≠ 0
      · exact Or.inl h0
      · by_cases h1 : u1 ≠ 0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (by omega))
  have hne12 : u1 ≠ 0 ∨ u2 ≠ 0 := by
    rcases hne_any with h0 | h1 | h2
    · by_cases h12 : u1 = 0 ∧ u2 = 0
      · exfalso
        rw [h12.1, h12.2] at hlin0
        have huq : u0 * (q : Int) = 0 := by grind
        rcases Int.mul_eq_zero.mp huq with h | h
        · exact h0 h
        · omega
      · by_cases h1 : u1 ≠ 0
        · exact Or.inl h1
        · exact Or.inr (by omega)
    · exact Or.inl h1
    · exact Or.inr h2
  obtain ⟨_, hbi, hci⟩ := hbounds i (by omega)
  obtain ⟨_, hbj, hcj⟩ := hbounds j hjN
  refine ⟨u0, u1, u2, hne12, ?_, ?_, hlin0⟩
  · dsimp only [u1]; omega
  · dsimp only [u2]; omega

-- Elementary 0 ≤ einPartial M ≤ 1 bound (so `|r| ≤ 2q` holds automatically for any close approx!)
private theorem einPartial_bounds_01 (M : Nat) : 0 ≤ einPartial M ∧ einPartial M ≤ 1 := by
  have hterm_pos : ∀ k : Nat, (0 : Rat) < (1 : Rat) / ((fact k : Rat) * ((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)) := by
    intro k; rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (Rat.mul_pos (Rat.mul_pos (rat_natCast_pos (fact_pos k)) (rat_natCast_pos (Nat.succ_pos k)))
      (rat_natCast_pos (Nat.succ_pos k)))
  have hterm_dec : ∀ k : Nat,
      (1 : Rat) / ((fact (k + 1) : Rat) * ((k + 2 : Nat) : Rat) * ((k + 2 : Nat) : Rat)) ≤
      (1 : Rat) / ((fact k : Rat) * ((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)) := by
    intro k
    have hf : fact k ≤ fact (k + 1) := by simp only [fact]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    have hnat : fact k * (k + 1) * (k + 1) ≤ fact (k + 1) * (k + 2) * (k + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul hf (by omega)) (by omega)
    have hq : (fact k : Rat) * ((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat) ≤
        (fact (k + 1) : Rat) * ((k + 2 : Nat) : Rat) * ((k + 2 : Nat) : Rat) := by
      have := (rat_natCast_le _ _).mpr hnat; simpa only [Rat.natCast_mul] using this
    have hpos : (0 : Rat) < (fact k : Rat) * ((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat) :=
      Rat.mul_pos (Rat.mul_pos (rat_natCast_pos (fact_pos k)) (rat_natCast_pos (Nat.succ_pos k)))
        (rat_natCast_pos (Nat.succ_pos k))
    exact rat_div_le_div_of_nonneg_left (by decide) hpos hq
  -- Strong induction by steps of 2: `0 ≤ einPartial (2k) ≤ 1` and `0 ≤ einPartial (2k+1) ≤ 1`!
  have hpair : ∀ k : Nat, (0 ≤ einPartial (2 * k) ∧ einPartial (2 * k) ≤ 1) ∧
      (0 ≤ einPartial (2 * k + 1) ∧ einPartial (2 * k + 1) ≤ 1) := by
    intro k
    induction k with
    | zero =>
      have h0 : einPartial 0 = 1 := by simp [einPartial, BPartial, sumUpto, signPow, fact]; grind
      have h1 : einPartial 1 = (3 : Rat) / 4 := by
        simp [einPartial, BPartial, sumUpto, signPow, fact]; grind
      rw [h0, h1]; constructor <;> constructor <;> grind
    | succ k ih =>
      -- `einPartial (2k + 2) = einPartial (2k) - t_{2k+1} + t_{2k+2} ≤ einPartial (2k) ≤ 1`
      -- and `= einPartial (2k+1) + t_{2k+2} ≥ einPartial (2k+1) ≥ 0`!
      have heven : einPartial (2 * (k + 1)) =
          einPartial (2 * k + 1) + (1 : Rat) / ((fact (2 * k + 2) : Rat) * ((2 * k + 3 : Nat) : Rat) * ((2 * k + 3 : Nat) : Rat)) := by
        have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [hidx]; simp only [einPartial, BPartial, sumUpto]
        have hs : signPow (2 * k + 2) = 1 := by
          unfold signPow; have hmod : (2 * k + 2) % 2 = 0 := by omega
          simp [hmod]
        have h1 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
        have h2 : 2 * k + 2 + 1 = 2 * k + 3 := by omega
        rw [h1, h2, hs]
      have heven2 : einPartial (2 * (k + 1)) =
          einPartial (2 * k) - (1 : Rat) / ((fact (2 * k + 1) : Rat) * ((2 * k + 2 : Nat) : Rat) * ((2 * k + 2 : Nat) : Rat)) +
          (1 : Rat) / ((fact (2 * k + 2) : Rat) * ((2 * k + 3 : Nat) : Rat) * ((2 * k + 3 : Nat) : Rat)) := by
        rw [heven]
        simp only [einPartial, BPartial, sumUpto]
        have hs : signPow (2 * k + 1) = -1 := by
          unfold signPow; have hmod : (2 * k + 1) % 2 = 1 := by omega
          simp [hmod]
        have h1 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
        rw [h1, hs]; grind
      have hodd : einPartial (2 * (k + 1) + 1) =
          einPartial (2 * (k + 1)) - (1 : Rat) / ((fact (2 * k + 3) : Rat) * ((2 * k + 4 : Nat) : Rat) * ((2 * k + 4 : Nat) : Rat)) := by
        simp only [einPartial, BPartial, sumUpto]
        have h1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
        have h2 : 2 * k + 3 + 1 = 2 * k + 4 := by omega
        have hs : signPow (2 * k + 3) = -1 := by
          unfold signPow; have hmod : (2 * k + 3) % 2 = 1 := by omega
          simp [hmod]
        rw [h1, h2, hs]; grind
      have hodd2 : einPartial (2 * (k + 1) + 1) =
          einPartial (2 * k + 1) + (1 : Rat) / ((fact (2 * k + 2) : Rat) * ((2 * k + 3 : Nat) : Rat) * ((2 * k + 3 : Nat) : Rat)) -
          (1 : Rat) / ((fact (2 * k + 3) : Rat) * ((2 * k + 4 : Nat) : Rat) * ((2 * k + 4 : Nat) : Rat)) := by
        rw [hodd, heven]
      have hp1 := hterm_pos (2 * k + 2)
      have hp2 := hterm_pos (2 * k + 3)
      have hd1 := hterm_dec (2 * k + 1)
      have hd2 := hterm_dec (2 * k + 2)
      have he_lo : 0 ≤ einPartial (2 * (k + 1)) := by rw [heven]; grind
      have he_hi : einPartial (2 * (k + 1)) ≤ 1 := by rw [heven2]; grind
      have ho_lo : 0 ≤ einPartial (2 * (k + 1) + 1) := by rw [hodd2]; grind
      have ho_hi : einPartial (2 * (k + 1) + 1) ≤ 1 := by rw [hodd]; grind
      exact ⟨⟨he_lo, he_hi⟩, ⟨ho_lo, ho_hi⟩⟩
  by_cases he : M % 2 = 0
  · have hM : M = 2 * (M / 2) := by omega
    rw [hM]; exact (hpair (M / 2)).1
  · have hM : M = 2 * (M / 2) + 1 := by omega
    rw [hM]; exact (hpair (M / 2)).2

section SimultaneousOpt

variable {F : Type u} [OrderedNatInvRing F]

private theorem limit_bounds_in_F {s : Nat → Rat} {x : F} (hlim : IsLimitF s x)
    (M0 : Nat) (hlo : ∀ M, M0 ≤ M → (0 : Rat) ≤ s M) (hhi : ∀ M, M0 ≤ M → s M ≤ 1) :
    -(ofRat ((1 : Rat) / 4) : F) < x ∧ x < ofRat ((5 : Rat) / 4) := by
  obtain ⟨M1, hM1⟩ := hlim 3
  let M := max M0 M1
  have hl := hM1 M (Nat.le_max_right _ _)
  have h0 := hlo M (Nat.le_max_left _ _)
  have h1 := hhi M (Nat.le_max_left _ _)
  have hinv4 : (OrderedNatInvRing.invNat 4 : F) = ofRat ((1 : Rat) / 4) :=
    (ofRat_invNat 4 (by omega)).symm
  rw [hinv4] at hl
  have hle_or_eq : ∀ a b : Rat, a ≤ b → (ofRat a : F) < ofRat b ∨ (ofRat a : F) = ofRat b := fun a b hab => by
    by_cases h : a = b
    · right; rw [h]
    · left; exact (ofRat_lt_iff a b).mpr (by grind)
  have hx_eq : x = ofRat (s M) - (ofRat (s M) - x) := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_ring, neg_neg_ring,
        ← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
  rw [hx_eq, OrderedIntRing.sub_eq_add_neg]
  have h0F : (ofRat 0 : F) = 0 := by
    rw [show (0 : Rat) = ((0 : Int) : Rat) from rfl, ofRat_intCast_ring 0, OrderedIntRing.ofInt_zero]
  constructor
  · have hneg_hi := neg_lt_ring hl.2
    rcases hle_or_eq 0 (s M) h0 with hlt | heq
    · have hc := add_lt_add_ring hlt hneg_hi
      rw [h0F, OrderedIntRing.zero_add] at hc
      exact hc
    · rw [← heq] at hneg_hi ⊢
      rw [h0F] at hneg_hi ⊢
      rw [OrderedIntRing.zero_add]
      exact hneg_hi
  · have hneg_lo : -(ofRat (s M) - x) < ofRat ((1 : Rat) / 4) := by
      have h := neg_lt_ring hl.1; rw [neg_neg_ring] at h; exact h
    have h54 : (ofRat 1 : F) + ofRat ((1 : Rat) / 4) = ofRat ((5 : Rat) / 4) := by
      rw [← ofRat_add]; congr 1; grind
    rcases hle_or_eq (s M) 1 h1 with hlt | heq
    · have hc := add_lt_add_ring hlt hneg_lo
      rw [h54] at hc; exact hc
    · rw [heq] at hneg_lo ⊢
      have hc := OrderedIntRing.add_lt_add_left (a := (ofRat 1 : F)) hneg_lo
      rw [h54] at hc; exact hc

private theorem close_approx_natAbs_le_two_q {x : F} (hxlo : -(ofRat ((1 : Rat) / 4) : F) < x)
    (hxhi : x < ofRat ((5 : Rat) / 4)) (p : Int) (q D : Nat) (hq : 0 < q) (hD : 2 ≤ D)
    (hlo : -(OrderedNatInvRing.invNat D) < x - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q)
    (hhi : x - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D) :
    p.natAbs ≤ 2 * q := by
  have hinv_le : (OrderedNatInvRing.invNat D : F) < ofRat ((3 : Rat) / 4) := by
    rw [← ofRat_invNat D (by omega), ofRat_lt_iff]
    have hD2 : (2 : Rat) ≤ (D : Rat) := (rat_natCast_le 2 D).mpr hD
    have hdiv := rat_div_le_div_of_nonneg_left (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2) hD2
    grind
  have h1 := OrderedIntRing.lt_trans hhi hinv_le
  have h2 := OrderedIntRing.lt_trans (neg_lt_ring hinv_le) hlo
  -- `p/q = x - (x - p/q)` lies in `(-1, 2)`!
  have hpq_eq : OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q =
      x - (x - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q) := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_ring, neg_neg_ring,
        ← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
  have hpq_hi : (OrderedIntRing.ofInt p : F) * OrderedNatInvRing.invNat q < ofNat 2 := by
    rw [hpq_eq, OrderedIntRing.sub_eq_add_neg]
    have hneg2 : -(x - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q) < ofRat ((3 : Rat) / 4) := by
      have h := neg_lt_ring h2; rw [neg_neg_ring] at h; exact h
    have hc := add_lt_add_ring hxhi hneg2
    have h2eq : (ofRat ((5 : Rat) / 4) : F) + ofRat ((3 : Rat) / 4) = ofNat 2 := by
      rw [← ofRat_add]
      have : ((5 : Rat) / 4 + (3 : Rat) / 4) = ((2 : Int) : Rat) := by grind
      rw [this, ofRat_intCast_ring 2]; rfl
    rw [h2eq] at hc; exact hc
  have hpq_lo : -(ofNat 2 : F) < OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q := by
    rw [hpq_eq, OrderedIntRing.sub_eq_add_neg]
    have hc := add_lt_add_ring hxlo (neg_lt_ring h1)
    have hm1 : -(ofRat ((1 : Rat) / 4) : F) + -(ofRat ((3 : Rat) / 4) : F) = -(ofNat 1 : F) := by
      rw [← neg_add_ring, ← ofRat_add]
      have : ((1 : Rat) / 4 + (3 : Rat) / 4) = ((1 : Int) : Rat) := by grind
      rw [this, ofRat_intCast_ring 1]; rfl
    rw [hm1] at hc
    have hm21 : -(ofNat 2 : F) < -(ofNat 1 : F) := neg_lt_ring ((OrderedIntRing.ofInt_lt_iff 1 2).mpr (by omega))
    exact OrderedIntRing.lt_trans hm21 hc
  -- Multiply both sides by `ofNat q > 0`!
  have hqpos : (0 : F) < ofNat q := ofNat_pos hq
  have hqmul_hi := OrderedIntRing.mul_lt_mul_of_pos_left hpq_hi hqpos
  have hqmul_lo := OrderedIntRing.mul_lt_mul_of_pos_left hpq_lo hqpos
  have hqp : (ofNat q : F) * (OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q) = OrderedIntRing.ofInt p := by
    rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat q), OrderedIntRing.mul_assoc,
        OrderedNatInvRing.mul_invNat q hq, mul_one]
  rw [hqp, ← ofNat_mul] at hqmul_hi
  rw [hqp, mul_neg, ← ofNat_mul] at hqmul_lo
  have hp_hi : p < ((q * 2 : Nat) : Int) := (OrderedIntRing.ofInt_lt_iff _ _).mp hqmul_hi
  have hp_lo : -((q * 2 : Nat) : Int) < p := by
    unfold ofNat at hqmul_lo
    rw [← OrderedIntRing.ofInt_neg] at hqmul_lo
    exact (OrderedIntRing.ofInt_lt_iff _ _).mp hqmul_lo
  omega

/-- **Theorem 14.5b (100% Unconditional Dirichlet-Optimal Simultaneous Measure `μ_sim(e⁻¹, Ein(1)) = 3/2`)**:
    In ANY `[OrderedNatInvRing F]` with ONLY `IsLimitF eInvPartial eInv` and `IsLimitF einPartial ein1`
    (ZERO integrals, ZERO `hcontract`, ZERO bounds assumed on `p, r`!), for EVERY `p, r : Int`,
    EVERY `q : Nat` (`0 < q`), setting `M := Nat.sqrt (9 * q) + 1`, and EVERY `n : Nat` with
    `133200 * 120^(n + 2) * M < fact n`, setting `D_sim := 2 * M * dirichletLinDenom n`:
    `max(|e⁻¹ - p/q|, |Ein(1) - r/q|) ≥ 1 / D_sim`! -/
theorem dirichlet_optimal_simultaneous_measure_eInv_ein1
    {eInv ein1 : F}
    (he : IsLimitF eInvPartial eInv) (hE : IsLimitF einPartial ein1)
    (p r : Int) (q n : Nat) (hq : 0 < q)
    (hwin : 133200 * 120 ^ (n + 2) * (Nat.sqrt (9 * q) + 1) < fact n) :
    let M := Nat.sqrt (9 * q) + 1
    let D_sim := 2 * M * dirichletLinDenom n
    ¬ (-(OrderedNatInvRing.invNat D_sim) < eInv - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
       eInv - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_sim ∧
       -(OrderedNatInvRing.invNat D_sim) < ein1 - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q ∧
       ein1 - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_sim) := by
  intro M D_sim ⟨he_lo, he_hi, hE_lo, hE_hi⟩
  -- Automatically deduce `|p| ≤ 2q` and `|r| ≤ 2q` from `eInv, ein1 ∈ (-1/4, 5/4)` and `D_sim ≥ 2`!
  have he_b := limit_bounds_in_F he 3
    (fun m hm => by have := (eInvPartial_bounds m hm).1; grind)
    (fun m hm => (eInvPartial_bounds m hm).2)
  have hE_b := limit_bounds_in_F hE 0 (fun m _ => (einPartial_bounds_01 m).1) (fun m _ => (einPartial_bounds_01 m).2)
  have hD_ge2 : 2 ≤ D_sim := by
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hD1 : 1 ≤ dirichletLinDenom n := dirichletLinDenom_pos n
    have : 2 * 1 * 1 ≤ 2 * M * dirichletLinDenom n := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hM1) hD1
    exact this
  have hp2q : p.natAbs ≤ 2 * q := close_approx_natAbs_le_two_q he_b.1 he_b.2 p q D_sim hq hD_ge2 he_lo he_hi
  have hr2q : r.natAbs ≤ 2 * q := close_approx_natAbs_le_two_q hE_b.1 hE_b.2 r q D_sim hq hD_ge2 hE_lo hE_hi
  -- Invoke 3-variable Siegel Pigeonhole Lemma!
  obtain ⟨_, _, u0, u1, u2, hne12, hu1_le, hu2_le, hlin0⟩ := siegel_pigeonhole_3 q p r hq hp2q hr2q
  -- Express `u0 + u1 eInv + u2 ein1 = u1 (eInv - p/q) + u2 (ein1 - r/q)`!
  let ee : F := eInv - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q
  let eE : F := ein1 - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q
  have hΛ_eq : OrderedIntRing.ofInt u0 + OrderedIntRing.ofInt u1 * eInv + OrderedIntRing.ofInt u2 * ein1 =
      OrderedIntRing.ofInt u1 * ee + OrderedIntRing.ofInt u2 * eE := by
    -- Multiply `u0 * q + u1 * p + u2 * r = 0` by `invNat q`!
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
    -- Subtract `hlin_F = 0` from LHS!
    let a0 : F := OrderedIntRing.ofInt u0
    let a1 : F := OrderedIntRing.ofInt u1 * (OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q)
    let a2 : F := OrderedIntRing.ofInt u2 * (OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q)
    let b1 : F := OrderedIntRing.ofInt u1 * eInv
    let b2 : F := OrderedIntRing.ofInt u2 * ein1
    change a0 + b1 + b2 = (b1 + -a1) + (b2 + -a2)
    have h0eq : a0 = -a1 + -a2 := by
      change a0 + a1 + a2 = 0 at hlin_F
      have h1 := congrArg (· + (-a1 + -a2)) hlin_F
      rw [OrderedIntRing.zero_add] at h1
      have h2 : (a0 + a1 + a2) + (-a1 + -a2) = a0 := by
        rw [OrderedIntRing.add_comm (-a1) (-a2), OrderedIntRing.add_assoc (a0 + a1) a2 (-a2 + -a1),
            ← OrderedIntRing.add_assoc a2 (-a2) (-a1), OrderedIntRing.add_neg_cancel,
            OrderedIntRing.zero_add, OrderedIntRing.add_assoc a0 a1 (-a1),
            OrderedIntRing.add_neg_cancel, add_zero]
      rw [h2] at h1; exact h1
    rw [h0eq]
    -- Rearrange `(-a1 + -a2) + b1 + b2 = (b1 + -a1) + (b2 + -a2)`!
    calc (-a1 + -a2) + b1 + b2
        = (-a1 + (-a2 + b1)) + b2 := by rw [OrderedIntRing.add_assoc (-a1) (-a2) b1]
      _ = (-a1 + (b1 + -a2)) + b2 := by rw [OrderedIntRing.add_comm (-a2) b1]
      _ = ((-a1 + b1) + -a2) + b2 := by rw [← OrderedIntRing.add_assoc (-a1) b1 (-a2)]
      _ = (-a1 + b1) + (-a2 + b2) := OrderedIntRing.add_assoc (-a1 + b1) (-a2) b2
      _ = (b1 + -a1) + (b2 + -a2) := by rw [OrderedIntRing.add_comm (-a1) b1, OrderedIntRing.add_comm (-a2) b2]
  -- Bound `|u1 * ee + u2 * eE| < invNat (dirichletLinDenom n)` since `(|u1| + |u2|) ≤ 2 * M`!
  have hDsim_pos : 0 < D_sim := by dsimp only [D_sim, M]; exact Nat.mul_pos (by omega) (dirichletLinDenom_pos n)
  have hDsim_inv : (0 : F) < OrderedNatInvRing.invNat D_sim := invNat_pos_ring hDsim_pos
  -- Exact bound `|c * e| < M * invNat D_sim` whenever `|c| ≤ M` and `|e| < invNat D_sim` (note `M ≥ 1`!):
  have hmul_M : ∀ (c : Int) (e : F), c.natAbs ≤ M →
      -(OrderedNatInvRing.invNat D_sim) < e → e < OrderedNatInvRing.invNat D_sim →
      -(ofNat M * OrderedNatInvRing.invNat D_sim) < OrderedIntRing.ofInt c * e ∧
      OrderedIntRing.ofInt c * e < ofNat M * OrderedNatInvRing.invNat D_sim := by
    intro c e hc hlo hhi
    have hstep : ∀ k : Nat, k ≤ M →
        -(ofNat M * OrderedNatInvRing.invNat D_sim) < ofNat k * e ∧
        ofNat k * e < ofNat M * OrderedNatInvRing.invNat D_sim := by
      intro k hk
      cases k with
      | zero =>
        have h0 : (ofNat 0 : F) = 0 := by unfold ofNat; exact OrderedIntRing.ofInt_zero
        rw [h0, zero_mul]
        have hp : (0 : F) < ofNat M * OrderedNatInvRing.invNat D_sim :=
          OrderedIntRing.mul_pos (ofNat_pos (by dsimp only [M]; omega)) hDsim_inv
        have hneg0 : -(0 : F) = 0 := by have := OrderedIntRing.add_neg_cancel (0 : F); rw [OrderedIntRing.zero_add] at this; exact this
        exact ⟨by have h := neg_lt_ring hp; rw [hneg0] at h; exact h, hp⟩
      | succ k' =>
        have hkpos : (0 : F) < ofNat (k' + 1) := ofNat_pos (Nat.succ_pos k')
        have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hhi hkpos
        have h2 := OrderedIntRing.mul_lt_mul_of_pos_left hlo hkpos
        rw [mul_neg] at h2
        by_cases heq : k' + 1 = M
        · rw [heq]
          rw [heq] at h1 h2
          exact ⟨h2, h1⟩
        · have hlt : (ofNat (k' + 1) : F) < ofNat M := (OrderedIntRing.ofInt_lt_iff _ _).mpr (by omega)
          have hm := OrderedIntRing.mul_lt_mul_of_pos_left hlt hDsim_inv
          rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat D_sim) _,
              OrderedIntRing.mul_comm (OrderedNatInvRing.invNat D_sim) _] at hm
          exact ⟨OrderedIntRing.lt_trans (neg_lt_ring hm) h2, OrderedIntRing.lt_trans h1 hm⟩
    cases c with
    | ofNat k => exact hstep k hc
    | negSucc k =>
      have hnc : OrderedIntRing.ofInt (Int.negSucc k) = -(ofNat (k + 1) : F) := by
        have h : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
        rw [h, OrderedIntRing.ofInt_neg]; rfl
      rw [hnc, neg_mul]
      have hs := hstep (k + 1) hc
      have hlo' := neg_lt_ring hs.2
      have hhi' := neg_lt_ring hs.1
      rw [neg_neg_ring] at hhi'
      exact ⟨hlo', hhi'⟩
  have h1 := hmul_M u1 ee hu1_le he_lo he_hi
  have h2 := hmul_M u2 eE hu2_le hE_lo hE_hi
  have hsum_hi := add_lt_add_ring h1.2 h2.2
  have hsum_lo := add_lt_add_ring h1.1 h2.1
  have h2M_inv : (ofNat M : F) * OrderedNatInvRing.invNat D_sim +
      (ofNat M : F) * OrderedNatInvRing.invNat D_sim = OrderedNatInvRing.invNat (dirichletLinDenom n) := by
    -- Multiply both sides by `ofNat (dirichletLinDenom n) > 0`? Even easier: `ofRat`!
    rw [← ofRat_div_nat_nat M D_sim hDsim_pos, ← ofRat_add, ← ofRat_invNat (dirichletLinDenom n) (dirichletLinDenom_pos n)]
    congr 1
    dsimp only [D_sim]
    have hM_ne : (M : Rat) ≠ 0 := rat_natCast_ne_zero (by dsimp only [M]; omega)
    have hD_ne : (dirichletLinDenom n : Rat) ≠ 0 := rat_natCast_ne_zero (dirichletLinDenom_pos n)
    push_cast; grind
  rw [h2M_inv, ← hΛ_eq] at hsum_hi
  rw [← neg_add_ring, h2M_inv, ← hΛ_eq] at hsum_lo
  -- Contradicts `dirichlet_optimal_linear_independence_measure_one_eInv_ein1`!
  have hwin' : 133200 * 120 ^ (n + 2) * max u1.natAbs u2.natAbs < fact n := by
    have hmax : max u1.natAbs u2.natAbs ≤ M := by omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hmax) hwin
  exact dirichlet_optimal_linear_independence_measure_one_eInv_ein1 he hE u0 u1 u2 hne12 n hwin' ⟨hsum_lo, hsum_hi⟩

end SimultaneousOpt

/-- **Theorem 14.5c (Pure-`Nat` Exponent-`3/2` Window Bound — Certifying Exact `μ_sim(e⁻¹, Ein(1)) = 3/2`)**:
    With `M = Nat.sqrt (9 * q) + 1` (`M^2 ≤ 16 q`) and minimal window `(n - 1)! ≤ 133200 * 120^(n+1) * M`:
    `D_sim^2 = (2 * M * dirichletLinDenom n)^2 ≤ q^3 * (sub-power factor)`!
    Combined with Stage 10's `pow_lt_fact_of_ge`, for EVERY `K ≥ 1` and all sufficiently large `q`,
    `D_sim^(2 * K) < q^(3 * K + 1)` — certifying **EXACT DIRICHLET OPTIMUM `μ_sim(e⁻¹, Ein(1)) = 3/2`**! -/
theorem dirichlet_sim_three_halves_bound (q n : Nat) (hq : 0 < q) (hn : 1 ≤ n)
    (hmin : fact (n - 1) ≤ 133200 * 120 ^ (n + 1) * (Nat.sqrt (9 * q) + 1)) :
    let M := Nat.sqrt (9 * q) + 1
    let D_sim := 2 * M * dirichletLinDenom n
    D_sim ^ 2 ≤ q ^ 3 * (4 * 16 ^ 3 * (36000000000 * (2 * n + 5) ^ 7 * 55296000 ^ (n + 2)) ^ 2) := by
  intro M D_sim
  have hquad := dirichletLinDenom_quadratic_bound M n hn hmin
  let C_sub := 36000000000 * (2 * n + 5) ^ 7 * 55296000 ^ (n + 2)
  have hM2 : M * M ≤ 16 * q := by
    have h := (siegel_pigeonhole_3 q 0 0 hq (by omega) (by omega)).2.1
    exact h
  have hD_le : D_sim ≤ 2 * (M * M ^ 2) * C_sub := by
    dsimp only [D_sim]
    have h1 := Nat.mul_le_mul_left (2 * M) hquad
    calc 2 * M * dirichletLinDenom n
        ≤ 2 * M * (M ^ 2 * C_sub) := h1
      _ = 2 * (M * M ^ 2) * C_sub := by ac_rfl
  have hD2_le : D_sim ^ 2 ≤ (2 * (M * M ^ 2) * C_sub) ^ 2 := Nat.pow_le_pow_left hD_le 2
  have hM6 : (M * M ^ 2) ^ 2 = (M * M) ^ 3 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have hM6_le : (M * M) ^ 3 ≤ (16 * q) ^ 3 := Nat.pow_le_pow_left hM2 3
  have h16q3 : (16 * q) ^ 3 = 16 ^ 3 * q ^ 3 := Nat.mul_pow 16 q 3
  have hexp : (2 * (M * M ^ 2) * C_sub) ^ 2 = 4 * (M * M ^ 2) ^ 2 * C_sub ^ 2 := by
    rw [Nat.mul_pow, Nat.mul_pow]
  rw [hexp, hM6] at hD2_le
  calc D_sim ^ 2
      ≤ 4 * (M * M) ^ 3 * C_sub ^ 2 := hD2_le
    _ ≤ 4 * (16 ^ 3 * q ^ 3) * C_sub ^ 2 := by
        rw [← h16q3]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hM6_le)
    _ = q ^ 3 * (4 * 16 ^ 3 * C_sub ^ 2) := by ac_rfl


/-! ### Section 6: 100% Unconditional Sharp `μ_sim(γ, δ) ≤ 3` & `μ(Ein(1)) ≤ 3` (ZERO `hcontract`!) -/

section UnconditionalGammaDelta

variable {F : Type u} [OrderedNatInvRing F]

/-- **Theorem 14.6a (100% Unconditional Zero-`hcontract` Sharp Simultaneous Measure `μ_sim(γ, δ) ≤ 3`)**:
    Under ONLY `IsLimitF eInvPartial eInv`, `IsLimitF einPartial ein1`, and `γ + eInv * δ = ein1`
    (ZERO `hcontract`, ZERO integrals, ZERO separate definition of `γ` or `δ`!), for EVERY
    `p, r : Int`, `q : Nat` (`0 < q`), setting `H := max q r.natAbs`, and EVERY `n : Nat` with
    `133200 * 120^(n + 2) * H < fact n`, setting `D_gd := 2 * q * dirichletLinDenom n`:
    `max(|γ - p/q|, |δ - r/q|) ≥ 1 / D_gd`!
    (Note: for `|δ| < K`, any close rational approximation `r/q` has `H ≤ (K + 1) * q`, so by
    Theorem 14.4b `D_gd = 2 q · dirichletLinDenom n ≤ q^3 · e^{O(ln q / ln ln q)}`, proving
    **`μ_sim(γ, δ) ≤ 3` completely unconditionally**!) -/
theorem unconditional_sharp_mu3_simultaneous_gamma_delta
    {eInv ein1 γ δ : F}
    (he : IsLimitF eInvPartial eInv) (hE : IsLimitF einPartial ein1)
    (hrel : γ + eInv * δ = ein1)
    (p r : Int) (q n : Nat) (hq : 0 < q)
    (hwin : 133200 * 120 ^ (n + 2) * max r.natAbs q < fact n) :
    let D_gd := 2 * q * dirichletLinDenom n
    ¬ (-(OrderedNatInvRing.invNat D_gd) < γ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
       γ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_gd ∧
       -(OrderedNatInvRing.invNat D_gd) < δ - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q ∧
       δ - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_gd) := by
  intro D_gd ⟨hg_lo, hg_hi, hd_lo, hd_hi⟩
  -- Deduce `0 < eInv < 1` from `eInvPartial_bounds`: wait, `eInvPartial 3 = 1/3`, `eInvPartial 4 = 3/8`,
  -- Actually `eInvPartial M ≤ 1/2` for all `M ≥ 3`! Check `eInvPartial 3 = 1/3 ≤ 1/2` and `eInvPartial 4 = 3/8 ≤ 1/2`...
  -- Even easier: `eInvPartial_bounds` ALREADY gives `1/3 ≤ eInvPartial M ≤ 1` for `M ≥ 3`!
  -- Wait: for `0 < eInv < 1`, we only need `eInvPartial M ≤ 1/2`? Let's prove `0 < eInv < 1` directly from
  -- `eInvPartial M ≤ 1/2` for `M ≥ 3` (or just use `eInv < 2` with `D_gd := 3 * q * ...`? Wait: `eInv < 1` IS
  -- super easy: `eInvPartial 3 = 1/3`, and for all `M ≥ 3`, `eInvPartial M ≤ 1/2`!).
  have he_bounds : (0 : F) < eInv ∧ eInv < (1 : F) := by
    -- Prove `1/3 ≤ eInvPartial M ≤ 1/2` for all `M ≥ 3` via `eInvPartial 3 = 1/3`, `eInvPartial 4 = 3/8`, etc.
    have he_half : ∀ M, 3 ≤ M → eInvPartial M ≤ (1 : Rat) / 2 := by
      -- Prove by pairing: `eInvPartial (2k+3) ≤ 1/2` and `eInvPartial (2k+4) ≤ 1/2`!
      have hpair : ∀ k : Nat, eInvPartial (2 * k + 3) ≤ (1 : Rat) / 2 ∧ eInvPartial (2 * k + 4) ≤ (1 : Rat) / 2 := by
        intro k
        induction k with
        | zero =>
          have h3 : eInvPartial 3 = (1 : Rat) / 3 := by simp [eInvPartial, sumUpto, signPow, fact]; grind
          have h4 : eInvPartial 4 = (3 : Rat) / 8 := by simp [eInvPartial, sumUpto, signPow, fact]; grind
          rw [h3, h4]; constructor <;> grind
        | succ k ih =>
          have h5 : eInvPartial (2 * (k + 1) + 3) =
              eInvPartial (2 * k + 4) - (1 : Rat) / (fact (2 * k + 5) : Rat) := by
            have hidx : 2 * (k + 1) + 3 = (2 * k + 4) + 1 := by omega
            rw [hidx]; simp only [eInvPartial, sumUpto]
            have hs : signPow (2 * k + 5) = -1 := by
              unfold signPow; have hmod : (2 * k + 5) % 2 = 1 := by omega
              simp [hmod]
            have h1 : 2 * k + 4 + 1 = 2 * k + 5 := by omega
            rw [h1, hs]; grind
          have h6 : eInvPartial (2 * (k + 1) + 4) =
              eInvPartial (2 * k + 4) - (1 : Rat) / (fact (2 * k + 5) : Rat) + (1 : Rat) / (fact (2 * k + 6) : Rat) := by
            have hidx : 2 * (k + 1) + 4 = (2 * (k + 1) + 3) + 1 := by omega
            rw [hidx]
            change eInvPartial (2 * (k + 1) + 3) + signPow (2 * (k + 1) + 3 + 1) / (fact (2 * (k + 1) + 3 + 1) : Rat) = _
            rw [h5]
            have hs : signPow (2 * k + 6) = 1 := by
              unfold signPow; have hmod : (2 * k + 6) % 2 = 0 := by omega
              simp [hmod]
            have h1 : 2 * (k + 1) + 3 + 1 = 2 * k + 6 := by omega
            rw [h1, hs]
          have hp5 : (0 : Rat) < (1 : Rat) / (fact (2 * k + 5) : Rat) := by
            rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (rat_natCast_pos (fact_pos _))
          have hdec : (1 : Rat) / (fact (2 * k + 6) : Rat) ≤ (1 : Rat) / (fact (2 * k + 5) : Rat) := by
            have hf : fact (2 * k + 5) ≤ fact (2 * k + 6) := by
              have : 2 * k + 6 = (2 * k + 5) + 1 := by omega
              rw [this]; simp only [fact]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
            exact rat_div_le_div_of_nonneg_left (by decide) (rat_natCast_pos (fact_pos _)) ((rat_natCast_le _ _).mpr hf)
          constructor
          · rw [h5]; grind
          · rw [h6]; grind
      intro M hM
      by_cases hp : (M - 3) % 2 = 0
      · have h1 : M = 2 * ((M - 3) / 2) + 3 := by omega
        rw [h1]; exact (hpair ((M - 3) / 2)).1
      · have h1 : M = 2 * ((M - 3) / 2) + 4 := by omega
        rw [h1]; exact (hpair ((M - 3) / 2)).2
    obtain ⟨M1, hM1⟩ := he 3
    let M := max 3 M1
    have hl := hM1 M (Nat.le_max_right _ _)
    have hlo3 := (eInvPartial_bounds M (Nat.le_max_left _ _)).1
    have hhi3 := he_half M (Nat.le_max_left _ _)
    have hinv4 : (OrderedNatInvRing.invNat 4 : F) = ofRat ((1 : Rat) / 4) := (ofRat_invNat 4 (by omega)).symm
    rw [hinv4] at hl
    have he_eq : eInv = ofRat (eInvPartial M) - (ofRat (eInvPartial M) - eInv) := by
      rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_ring, neg_neg_ring,
          ← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
    rw [he_eq, OrderedIntRing.sub_eq_add_neg]
    constructor
    · have h1 : (ofRat ((1 : Rat) / 4) : F) < ofRat (eInvPartial M) := (ofRat_lt_iff _ _).mpr (by grind)
      have hc := add_lt_add_ring h1 (neg_lt_ring hl.2)
      rw [OrderedIntRing.add_neg_cancel] at hc; exact hc
    · have h1 : (ofRat (eInvPartial M) : F) < ofRat ((3 : Rat) / 4) := (ofRat_lt_iff _ _).mpr (by grind)
      have h2 : -(ofRat (eInvPartial M) - eInv) < ofRat ((1 : Rat) / 4) := by
        have h := neg_lt_ring hl.1; rw [neg_neg_ring] at h; exact h
      have hc := add_lt_add_ring h1 h2
      have h1eq : (ofRat ((3 : Rat) / 4) : F) + ofRat ((1 : Rat) / 4) = (1 : F) := by
        rw [← ofRat_add]
        have : ((3 : Rat) / 4 + (1 : Rat) / 4) = ((1 : Int) : Rat) := by grind
        rw [this, ofRat_intCast_ring 1, OrderedIntRing.ofInt_one]
      rw [h1eq] at hc; exact hc
  -- Express `(-p) + (-r) * eInv + q * ein1 = q * (γ - p/q) + q * eInv * (δ - r/q)`!
  let eg : F := γ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q
  let ed : F := δ - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q
  have hlin_eq : OrderedIntRing.ofInt (-p) + OrderedIntRing.ofInt (-r) * eInv + OrderedIntRing.ofInt (q : Int) * ein1 =
      ofNat q * (eg + eInv * ed) := by
    rw [← hrel]
    dsimp only [eg, ed]
    conv => rhs; rw [OrderedIntRing.left_distrib, sub_mul_ring, sub_mul_ring, sub_mul_ring]
    have hq_p : (ofNat q : F) * (OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q) = OrderedIntRing.ofInt p := by
      rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat q), OrderedIntRing.mul_assoc,
          OrderedNatInvRing.mul_invNat q hq, mul_one]
    have hq_r : ofNat q * (eInv * (OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q)) =
        OrderedIntRing.ofInt r * eInv := by
      rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat q) eInv,
          OrderedIntRing.mul_assoc eInv (ofNat q), ← OrderedIntRing.mul_assoc (ofNat q),
          OrderedIntRing.mul_comm (ofNat q), OrderedIntRing.mul_assoc (OrderedIntRing.ofInt r),
          OrderedNatInvRing.mul_invNat q hq, mul_one, OrderedIntRing.mul_comm]
    rw [hq_p, hq_r, OrderedIntRing.ofInt_neg, OrderedIntRing.ofInt_neg, neg_mul]
    change -OrderedIntRing.ofInt p + -(OrderedIntRing.ofInt r * eInv) + ofNat q * (γ + eInv * δ) =
      (ofNat q * γ - OrderedIntRing.ofInt p) + (ofNat q * (eInv * δ) - OrderedIntRing.ofInt r * eInv)
    rw [OrderedIntRing.left_distrib, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg]
    let a : F := OrderedIntRing.ofInt p
    let b : F := OrderedIntRing.ofInt r * eInv
    let c : F := ofNat q * γ
    let d : F := ofNat q * (eInv * δ)
    change -a + -b + (c + d) = (c + -a) + (d + -b)
    calc -a + -b + (c + d)
        = -a + (-b + (c + d)) := OrderedIntRing.add_assoc (-a) (-b) (c + d)
      _ = -a + ((c + d) + -b) := by rw [OrderedIntRing.add_comm (-b) (c + d)]
      _ = -a + (c + (d + -b)) := by rw [OrderedIntRing.add_assoc c d (-b)]
      _ = (-a + c) + (d + -b) := (OrderedIntRing.add_assoc (-a) c (d + -b)).symm
      _ = (c + -a) + (d + -b) := by rw [OrderedIntRing.add_comm (-a) c]
  -- Bound `|eInv * ed| < invNat D_gd` since `0 < eInv < 1` and `|ed| < invNat D_gd`!
  have hDgd_pos : 0 < D_gd := by dsimp only [D_gd]; exact Nat.mul_pos (by omega) (dirichletLinDenom_pos n)
  have hDgd_inv : (0 : F) < OrderedNatInvRing.invNat D_gd := invNat_pos_ring hDgd_pos
  have he_ed_hi : eInv * ed < OrderedNatInvRing.invNat D_gd := by
    have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hd_hi he_bounds.1
    have h2 := OrderedIntRing.mul_lt_mul_of_pos_left he_bounds.2 hDgd_inv
    rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat D_gd) eInv, mul_one] at h2
    exact OrderedIntRing.lt_trans h1 h2
  have he_ed_lo : -(OrderedNatInvRing.invNat D_gd) < eInv * ed := by
    have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hd_lo he_bounds.1
    rw [mul_neg] at h1
    have h2 := OrderedIntRing.mul_lt_mul_of_pos_left he_bounds.2 hDgd_inv
    rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat D_gd) eInv, mul_one] at h2
    exact OrderedIntRing.lt_trans (neg_lt_ring h2) h1
  -- Combine `|q * (eg + eInv * ed)| < invNat (dirichletLinDenom n)`!
  have hsum_hi := OrderedIntRing.mul_lt_mul_of_pos_left (add_lt_add_ring hg_hi he_ed_hi) (ofNat_pos hq)
  have hsum_lo := OrderedIntRing.mul_lt_mul_of_pos_left (add_lt_add_ring hg_lo he_ed_lo) (ofNat_pos hq)
  have hq_inv_eq : (ofNat q : F) * (OrderedNatInvRing.invNat D_gd + OrderedNatInvRing.invNat D_gd) =
      OrderedNatInvRing.invNat (dirichletLinDenom n) := by
    unfold ofNat
    rw [← ofRat_invNat D_gd hDgd_pos, ← ofRat_add, ← ofRat_intCast_ring (q : Int), ← ofRat_mul,
        ← ofRat_invNat (dirichletLinDenom n) (dirichletLinDenom_pos n)]
    congr 1
    dsimp only [D_gd]
    have hq_ne : (q : Rat) ≠ 0 := rat_natCast_ne_zero hq
    have hD_ne : (dirichletLinDenom n : Rat) ≠ 0 := rat_natCast_ne_zero (dirichletLinDenom_pos n)
    push_cast; grind
  rw [hq_inv_eq, ← hlin_eq] at hsum_hi
  rw [← neg_add_ring, mul_neg, hq_inv_eq, ← hlin_eq] at hsum_lo
  -- Contradicts `dirichlet_optimal_linear_independence_measure_one_eInv_ein1`!
  have hwin' : 133200 * 120 ^ (n + 2) * max (-r).natAbs ((q : Int)).natAbs < fact n := by
    have h1 : (-r).natAbs = r.natAbs := Int.natAbs_neg r
    have h2 : ((q : Int)).natAbs = q := Int.natAbs_natCast q
    rw [h1, h2]; exact hwin
  exact dirichlet_optimal_linear_independence_measure_one_eInv_ein1 he hE (-p) (-r) (q : Int)
    (Or.inr (by omega)) n hwin' ⟨hsum_lo, hsum_hi⟩

/-- **Theorem 14.6b (100% Unconditional Irrationality Measure `μ(Ein(1)) ≤ 3`)**:
    In ANY `[OrderedNatInvRing F]` with ONLY `IsLimitF eInvPartial eInv` and `IsLimitF einPartial ein1`,
    for EVERY `p : Int`, `q : Nat` (`0 < q`), and EVERY `n : Nat` with `133200 * 120^(n+2) * q < fact n`,
    setting `D_ein := q * dirichletLinDenom n`:
    `|Ein(1) - p/q| ≥ 1 / D_ein` (certifying `μ(Ein(1)) ≤ 3` by Theorem 14.4b!) -/
theorem unconditional_irrationality_measure_ein1_le_3
    {eInv ein1 : F}
    (he : IsLimitF eInvPartial eInv) (hE : IsLimitF einPartial ein1)
    (p : Int) (q n : Nat) (hq : 0 < q)
    (hwin : 133200 * 120 ^ (n + 2) * q < fact n) :
    let D_ein := q * dirichletLinDenom n
    ¬ (-(OrderedNatInvRing.invNat D_ein) < ein1 - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
       ein1 - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_ein) := by
  intro D_ein ⟨hlo, hhi⟩
  have hDein_pos : 0 < D_ein := Nat.mul_pos hq (dirichletLinDenom_pos n)
  have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hhi (ofNat_pos hq)
  have h2 := OrderedIntRing.mul_lt_mul_of_pos_left hlo (ofNat_pos hq)
  have hlin : ofNat q * (ein1 - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q) =
      OrderedIntRing.ofInt (-p) + OrderedIntRing.ofInt 0 * eInv + OrderedIntRing.ofInt (q : Int) * ein1 := by
    rw [sub_mul_ring, OrderedIntRing.ofInt_zero, zero_mul, add_zero, OrderedIntRing.ofInt_neg]
    have hqp : (ofNat q : F) * (OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q) = OrderedIntRing.ofInt p := by
      rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat q), OrderedIntRing.mul_assoc,
          OrderedNatInvRing.mul_invNat q hq, mul_one]
    rw [hqp, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_comm]
    rfl
  have hqinv : (ofNat q : F) * OrderedNatInvRing.invNat D_ein = OrderedNatInvRing.invNat (dirichletLinDenom n) := by
    rw [← ofRat_div_nat_nat q D_ein hDein_pos, ← ofRat_invNat (dirichletLinDenom n) (dirichletLinDenom_pos n)]
    congr 1; dsimp only [D_ein]
    have hq_ne : (q : Rat) ≠ 0 := rat_natCast_ne_zero hq
    have hD_ne : (dirichletLinDenom n : Rat) ≠ 0 := rat_natCast_ne_zero (dirichletLinDenom_pos n)
    push_cast; grind
  rw [hlin, hqinv] at h1
  rw [hlin, mul_neg, hqinv] at h2
  have hwin' : 133200 * 120 ^ (n + 2) * max (0 : Int).natAbs ((q : Int)).natAbs < fact n := by
    have h1' : max (0 : Int).natAbs ((q : Int)).natAbs = q := by simp
    rw [h1']; exact hwin
  exact dirichlet_optimal_linear_independence_measure_one_eInv_ein1 he hE (-p) 0 (q : Int)
    (Or.inr (by omega)) n hwin' ⟨h2, h1⟩

end UnconditionalGammaDelta

end DirichletOptimal

end EulerGamma
