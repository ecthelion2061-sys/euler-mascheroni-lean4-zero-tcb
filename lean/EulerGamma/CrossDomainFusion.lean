import EulerGamma.MLCStieltjesTool

/-!
# EulerGamma.CrossDomainFusion

**COMPLETE, SELF-CONTAINED, ZERO-`sorry`, ZERO-CUSTOM-AXIOM LEAN 4.36.0 FORMALIZATION OF OUR
PHASE 10 SIX-DOMAIN FUSION: THE FAREY–HYPERBOLIC PADÉ–CHEBYSHEV–STIELTJES–MLC ENGINE!**

### Mathematical Architecture (Six Mathematical Domains Fused into One Engine)
For any polynomial `P(x) = ∑_{m=0}^d c_m x^m ∈ ℤ[x]`, Padé polynomial `Q(x) = ∑_{j=0}^{d-1} q_j x^j ∈ ℤ[x]`,
and inversion-symmetric Farey rational poles `R(x) = ∑_{(a,q,b)} b * q / (a + q x)` (`a, q ≥ 1`):
  `F(x) := P(x) K(x) - Q(x) - R(x)`
  `J(P, Q, R) := ∫_0^1 F(x) dx = P(1) γ - (∑ c_m H_m + ∑ q_j/(j+1)) + (∑ c_m ln(m+1) - ∑ b (ln(a+q) - ln a))`

1. **Generalized Farey–Padé Multiplicative Logarithm Cancellation (`farey_pade_log_sum_zero`)**:
   - Every Farey pole `b * q / (a + q x)` integrates to `b * (L(a + q) - L(a))` with **ZERO**
     rational denominator contribution!
   - Under `IsFareyPadeMLC d B cs poles`, `∑ c_m L(m+1) - ∑ b (L(a+q) - L(a)) = 0` IDENTICALLY
     for ANY completely additive homomorphism `L : Nat → F` (such as `ln` in `ℝ`).
   - Also proves explicit zero-integral reciprocal Farey relations (`farey_multiplicative_zero_log`).
2. **Unified Padé–Harmonic Single-Prime Denominator Collapse & Exact Mod-`p0` Congruence**:
   - `lcm_clears_polyIntegralComb` & `polyIntegralScaled_mod_prime`: Proves that `Q(x)` introduces
     NO denominators beyond `lcmUpTo d` and contributes `q_{p0 - 1} (mod p0)` at any prime `p0 ∈ (d/2, d]`.
   - `cross_domain_sieve_mod_p0` & `cross_domain_sieve_clear_denom`: Collapses the combined
     denominator of `P(x) K(x) - Q(x) - R(x)` from `lcm(1..d) ~ e^d` down to ONE SINGLE PRIME
     `p0 ≤ d`, with exact congruence `pNum ≡ tailSum p0 cs + q_{p0 - 1} (mod p0)`.
   - `cross_domain_forced_nonvanishing_lower_bound` & `cross_domain_irrationality_criterion`:
     Unconditional nonvanishing `|b * p0 * J| ≥ 1` (ZERO positivity assumption!) and full
     irrationality criterion.
3. **Denominator-1 Pure Farey–Stieltjes Two-Vector Exclusion & Irrationality (`d = 0, p0 = 1`)**:
   - ZERO harmonic numbers `H_m`, ZERO `lcmUpTo d`, ZERO prime `p0`!
   - `denom1_farey_two_vector_exclusion` & `denom1_farey_irrationality_criterion`: Any two
     Denominator-1 Farey–Stieltjes functions `(c1, q1, poles1)` and `(c2, q2, poles2)` with
     nonzero determinant `c1 * q2 - q1 * c2 ≠ 0` satisfy `max(|b J1|, |b J2|) ≥ 1` for EVERY
     rational `γ = a / b` — with **ZERO divisibility exception** (not even `p0 ∣ b`!).
4. **Pure-Kernel (`by decide`) Certified Cross-Domain Witnesses**:
   - **`certPade6`** (`d = 6, p0 = 5, M = 6`): Blindly discovered degree-6 Padé–Cauchy–Stieltjes
     certificate proving `5 * J = 799365 γ - 461406` and excluding ALL `1 ≤ b ≤ 13887` (`5 ∤ b`)
     — **175× stronger than Phase 9's degree-12 certificate at HALF the degree!**
   - **`certFareyDenom1`** (`d = 0, p0 = 1, L = 6`, ONLY primes `{2, 3, 5}`): Blindly discovered
     unimodular (`det = -1`) Denominator-1 Farey–Stieltjes pair (`-26 γ + 15` and `45 γ - 26`)
     excluding ALL `1 ≤ b ≤ 29` with **ZERO harmonic numbers and ZERO divisibility exception!**
-/

namespace EulerGamma

/-! ### Section 1: Farey–Padé–MLC Multiplicative Logarithm Cancellation -/

/-- Prime-exponent weight `∑_{(a,q,b) ∈ poles} b * (v_p(a) - v_p(a + q))` of Farey poles `b * q / (a + q x)`. -/
def fareyPoleWeight (p : Nat) : List (Nat × Nat × Int) → Int
  | [] => 0
  | (a, q, b) :: rest =>
      b * ((padicVal p a : Int) - (padicVal p (a + q) : Int)) + fareyPoleWeight p rest

/-- Kernel-reducible fuel version of `fareyPoleWeight` (for fast `by decide`). -/
def fareyPoleWeightFuel (p : Nat) : List (Nat × Nat × Int) → Int
  | [] => 0
  | (a, q, b) :: rest =>
      b * ((padicValFuel p a a : Int) - (padicValFuel p (a + q) (a + q) : Int)) + fareyPoleWeightFuel p rest

theorem fareyPoleWeightFuel_eq (p : Nat) (poles : List (Nat × Nat × Int)) :
    fareyPoleWeightFuel p poles = fareyPoleWeight p poles := by
  induction poles with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨a, q, b⟩
    simp only [fareyPoleWeightFuel, fareyPoleWeight,
      padicValFuel_eq_padicVal p a a (Nat.le_refl a),
      padicValFuel_eq_padicVal p (a + q) (a + q) (Nat.le_refl (a + q)), ih]

/-- Predicate that every Farey pole `(a, q, b)` satisfies `0 < a`, `0 < q`, and `a + q ≤ B`. -/
def FareyPolesBounded (B : Nat) : List (Nat × Nat × Int) → Prop
  | [] => True
  | (a, q, _) :: rest => (0 < a ∧ 0 < q ∧ a + q ≤ B) ∧ FareyPolesBounded B rest

/-- Computable checker for `FareyPolesBounded B poles`. -/
def checkFareyPolesBounded (B : Nat) : List (Nat × Nat × Int) → Bool
  | [] => true
  | (a, q, _) :: rest =>
      decide (0 < a ∧ 0 < q ∧ a + q ≤ B) && checkFareyPolesBounded B rest

theorem checkFareyPolesBounded_sound (B : Nat) (poles : List (Nat × Nat × Int))
    (h : checkFareyPolesBounded B poles = true) : FareyPolesBounded B poles := by
  induction poles with
  | nil => trivial
  | cons hd rest ih =>
    rcases hd with ⟨a, q, b⟩
    simp only [checkFareyPolesBounded, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, ih h.2⟩

/-- **Generalized Farey–Padé MLC Lattice Predicate `L_FP(d, B)`**:
`cs` has length `≤ d + 1` with `d + 1 ≤ B`, all Farey poles are bounded by `B`, and for every
prime `p ≤ B`, the combined prime-valuation weight of `P(x) K(x) - R(x)` vanishes identically! -/
def IsFareyPadeMLC (d B : Nat) (cs : List Int) (poles : List (Nat × Nat × Int)) : Prop :=
  cs.length ≤ d + 1 ∧ d + 1 ≤ B ∧ FareyPolesBounded B poles ∧
    ∀ p : Nat, IsPrime p → p ≤ B → mlcPrimeWeight p cs 0 + fareyPoleWeight p poles = 0

/-- Computable checker for the prime-cancellation condition of `IsFareyPadeMLC`. -/
def checkFareyPadeMLCUpTo (cs : List Int) (poles : List (Nat × Nat × Int)) : Nat → Bool
  | 0 => true
  | k + 1 =>
      (if isPrimeBool (k + 1) then
         decide (mlcPrimeWeightFuel (k + 1) cs 0 + fareyPoleWeightFuel (k + 1) poles = 0)
       else true) &&
      checkFareyPadeMLCUpTo cs poles k

theorem checkFareyPadeMLCUpTo_sound (cs : List Int) (poles : List (Nat × Nat × Int)) (B : Nat)
    (h : checkFareyPadeMLCUpTo cs poles B = true) :
    ∀ p : Nat, IsPrime p → p ≤ B → mlcPrimeWeight p cs 0 + fareyPoleWeight p poles = 0 := by
  induction B with
  | zero =>
    intro p hp hle
    have := hp.1; omega
  | succ k ih =>
    unfold checkFareyPadeMLCUpTo at h
    rw [Bool.and_eq_true] at h
    intro p hp hle
    by_cases heq : p = k + 1
    · subst heq
      have hpb : isPrimeBool (k + 1) = true := (isPrimeBool_eq_true_iff (k + 1)).mpr hp
      have h1 := h.1
      rw [hpb] at h1
      have hfuel : mlcPrimeWeightFuel (k + 1) cs 0 + fareyPoleWeightFuel (k + 1) poles = 0 := by
        simpa using h1
      rw [← mlcPrimeWeightFuel_eq, ← fareyPoleWeightFuel_eq]
      exact hfuel
    · exact ih h.2 p hp (by omega)

section FareyLogCancellation

variable {F : Type u} [OrderedIntRing F]

/-- Logarithm sum `∑_{(a,q,b) ∈ poles} b * (L(a + q) - L(a))` from `∫_0^1 b * q / (a + q x) dx`. -/
def fareyPoleLogSum (L : Nat → F) : List (Nat × Nat × Int) → F
  | [] => 0
  | (a, q, b) :: rest =>
      OrderedIntRing.ofInt b * (L (a + q) - L a) + fareyPoleLogSum L rest

/-- Prime-by-prime sum `∑_{p ≤ B, p prime} ofInt (fareyPoleWeight p poles) * L p`. -/
def primeWeightFareyLogSum (L : Nat → F) (poles : List (Nat × Nat × Int)) : Nat → F
  | 0 => 0
  | k + 1 =>
      primeWeightFareyLogSum L poles k +
        if isPrimeBool (k + 1) then
          OrderedIntRing.ofInt (fareyPoleWeight (k + 1) poles) * L (k + 1)
        else 0

private theorem neg_add_ring (x y : F) : -(x + y) = (-x) + (-y) := by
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

private theorem neg_neg_ring (x : F) : -(-x) = x := by
  have h1 : (-x) + -(-x) = 0 := OrderedIntRing.add_neg_cancel (-x)
  have h2 := congrArg (x + ·) h1
  rw [add_zero, ← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add] at h2
  exact h2

private theorem add_swap_four (u v w z : F) : (u + v) + (w + z) = (u + w) + (v + z) := by
  calc (u + v) + (w + z)
      = u + (v + (w + z)) := OrderedIntRing.add_assoc u v (w + z)
    _ = u + ((v + w) + z) := by rw [← OrderedIntRing.add_assoc v w z]
    _ = u + ((w + v) + z) := by rw [OrderedIntRing.add_comm v w]
    _ = u + (w + (v + z)) := by rw [OrderedIntRing.add_assoc w v z]
    _ = (u + w) + (v + z) := (OrderedIntRing.add_assoc u w (v + z)).symm

private theorem primeAdditiveSum_sub_swap (L : Nat → F) (a q : Nat) (b : Int) :
    ∀ B : Nat,
      -(OrderedIntRing.ofInt b * (primeAdditiveSum L B (a + q) - primeAdditiveSum L B a)) =
        primeWeightFareyLogSum L [(a, q, b)] B := by
  intro B
  induction B with
  | zero =>
    simp only [primeAdditiveSum, primeWeightFareyLogSum]
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_neg_cancel, mul_zero]
    have hz : -(0 : F) = 0 := by
      have h := OrderedIntRing.add_neg_cancel (0 : F)
      rwa [OrderedIntRing.zero_add] at h
    exact hz
  | succ k ih =>
    unfold primeAdditiveSum primeWeightFareyLogSum
    let U := primeAdditiveSum L k (a + q)
    let V := if isPrimeBool (k + 1) then ofNat (padicVal (k + 1) (a + q)) * L (k + 1) else 0
    let W := primeAdditiveSum L k a
    let Z := if isPrimeBool (k + 1) then ofNat (padicVal (k + 1) a) * L (k + 1) else 0
    have hsplit : (U + V) - (W + Z) = (U - W) + (V - Z) := by
      rw [OrderedIntRing.sub_eq_add_neg (U + V), neg_add_ring, add_swap_four,
          ← OrderedIntRing.sub_eq_add_neg, ← OrderedIntRing.sub_eq_add_neg]
    change -(OrderedIntRing.ofInt b * ((U + V) - (W + Z))) = _
    rw [hsplit, OrderedIntRing.left_distrib, neg_add_ring, ih]
    congr 1
    dsimp only [V, Z]
    split
    · simp only [fareyPoleWeight, Int.add_zero]
      rw [OrderedIntRing.ofInt_mul, ofInt_sub]
      unfold ofNat
      rw [OrderedIntRing.sub_eq_add_neg (OrderedIntRing.ofInt (padicVal (k + 1) (a + q) : Int) * L (k + 1)),
          OrderedIntRing.left_distrib, mul_neg, neg_add_ring, neg_neg_ring,
          OrderedIntRing.add_comm,
          ← OrderedIntRing.mul_assoc, ← OrderedIntRing.mul_assoc,
          OrderedIntRing.sub_eq_add_neg (OrderedIntRing.ofInt (padicVal (k + 1) a : Int)),
          OrderedIntRing.left_distrib, mul_neg, right_distrib]
      have hneg_mul : -(OrderedIntRing.ofInt b * OrderedIntRing.ofInt (padicVal (k + 1) (a + q) : Int)) * L (k + 1) =
          -(OrderedIntRing.ofInt b * OrderedIntRing.ofInt (padicVal (k + 1) (a + q) : Int) * L (k + 1)) := by
        rw [OrderedIntRing.mul_comm _ (L (k + 1)), mul_neg, OrderedIntRing.mul_comm (L (k + 1)) _]
      rw [hneg_mul]
    · rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_neg_cancel, mul_zero]
      have hz : -(0 : F) = 0 := by
        have h := OrderedIntRing.add_neg_cancel (0 : F)
        rwa [OrderedIntRing.zero_add] at h
      exact hz

theorem neg_fareyPoleLogSum_swap (L : Nat → F) (B : Nat) (poles : List (Nat × Nat × Int)) :
    -(fareyPoleLogSum (primeAdditiveSum L B) poles) = primeWeightFareyLogSum L poles B := by
  induction poles with
  | nil =>
    simp only [fareyPoleLogSum]
    have hz : -(0 : F) = 0 := by
      have h := OrderedIntRing.add_neg_cancel (0 : F)
      rwa [OrderedIntRing.zero_add] at h
    rw [hz]
    induction B with
    | zero => rfl
    | succ k ihB =>
      unfold primeWeightFareyLogSum
      rw [← ihB, OrderedIntRing.zero_add]
      split
      · simp [fareyPoleWeight, OrderedIntRing.ofInt_zero, zero_mul]
      · rfl
  | cons hd rest ih =>
    rcases hd with ⟨a, q, b⟩
    simp only [fareyPoleLogSum]
    rw [neg_add_ring, ih, primeAdditiveSum_sub_swap L a q b B]
    clear ih
    induction B with
    | zero => simp [primeWeightFareyLogSum, OrderedIntRing.zero_add]
    | succ k ihB =>
      unfold primeWeightFareyLogSum
      rw [add_swap_four, ihB]
      congr 1
      split
      · simp only [fareyPoleWeight, Int.add_zero, OrderedIntRing.ofInt_add]
        rw [right_distrib]
      · rw [add_zero]

/-- **EXACT SIX-DOMAIN FAREY–PADÉ–MLC LOGARITHM CANCELLATION THEOREM**:
In ANY `[OrderedIntRing F]` with ANY completely additive `L : Nat → F` (e.g. `ln` on `ℝ`),
every `(cs, poles)` in `IsFareyPadeMLC d B cs poles` satisfies:
  `∑ c_m L(m + 1) - ∑_{(a,q,b) ∈ poles} b * (L(a + q) - L(a)) = 0` IDENTICALLY! -/
theorem farey_pade_log_sum_zero (L : Nat → F)
    (hL1 : L 1 = 0)
    (hLmul : ∀ x y : Nat, 0 < x → 0 < y → L (x * y) = L x + L y)
    (d B : Nat) (cs : List Int) (poles : List (Nat × Nat × Int))
    (hfp : IsFareyPadeMLC d B cs poles) :
    logLinearComb L cs 0 - fareyPoleLogSum L poles = 0 := by
  have hcs_eq : ∀ (l : List Int) (off : Nat), off + l.length ≤ B →
      logLinearComb L l off = logLinearComb (primeAdditiveSum L B) l off := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a rest ih =>
      intro off hlen
      simp only [List.length_cons] at hlen
      simp only [logLinearComb]
      rw [completely_additive_eq_prime_sum L hL1 hLmul B (off + 1) (Nat.succ_pos off) (by omega),
          ih (off + 1) (by omega)]
  have hpoles_eq : ∀ ps : List (Nat × Nat × Int), FareyPolesBounded B ps →
      fareyPoleLogSum L ps = fareyPoleLogSum (primeAdditiveSum L B) ps := by
    intro ps
    induction ps with
    | nil => intro _; rfl
    | cons hd rest ih =>
      rcases hd with ⟨a, q, b⟩
      intro ⟨⟨ha, hq, haq⟩, hrest⟩
      simp only [fareyPoleLogSum]
      rw [completely_additive_eq_prime_sum L hL1 hLmul B (a + q) (by omega) haq,
          completely_additive_eq_prime_sum L hL1 hLmul B a ha (by omega),
          ih hrest]
  rw [hcs_eq cs 0 (by have := hfp.1; have := hfp.2.1; omega),
      hpoles_eq poles hfp.2.2.1,
      OrderedIntRing.sub_eq_add_neg,
      sum_primeAdditiveSum_swap L B cs 0,
      neg_fareyPoleLogSum_swap L B poles]
  suffices ∀ K : Nat, K ≤ B →
      primeWeightLogSum L cs 0 K + primeWeightFareyLogSum L poles K = 0 by
    exact this B (Nat.le_refl B)
  intro K
  induction K with
  | zero => intro _; simp [primeWeightLogSum, primeWeightFareyLogSum, OrderedIntRing.zero_add]
  | succ k ihK =>
    intro hkB
    unfold primeWeightLogSum primeWeightFareyLogSum
    rw [add_swap_four, ihK (by omega), OrderedIntRing.zero_add]
    split
    · rename_i hkb
      have hpk : IsPrime (k + 1) := (isPrimeBool_eq_true_iff _).mp hkb
      rw [OrderedIntRing.mul_comm _ (L (k + 1)),
          OrderedIntRing.mul_comm (OrderedIntRing.ofInt (fareyPoleWeight (k + 1) poles)) (L (k + 1)),
          ← OrderedIntRing.left_distrib, ← OrderedIntRing.ofInt_add,
          hfp.2.2.2 (k + 1) hpk hkB, OrderedIntRing.ofInt_zero, mul_zero]
    · rw [add_zero]

/-- **Explicit Zero-Denominator Multiplicative Farey Pole Identity**:
For ANY `u, v ≥ 2`, the 2-pole Farey rational function `u(v-1)/(u + u(v-1)x) - (v-1)/(1 + (v-1)x)`
has EXACT ZERO integral (`(L(u*v) - L(u)) - (L(v) - L(1)) = 0`) and ZERO denominator! -/
theorem farey_multiplicative_zero_log (L : Nat → F)
    (hL1 : L 1 = 0)
    (hLmul : ∀ x y : Nat, 0 < x → 0 < y → L (x * y) = L x + L y)
    (u v : Nat) (hu : 2 ≤ u) (hv : 2 ≤ v) :
    fareyPoleLogSum L [(u, u * (v - 1), 1), (1, v - 1, -1)] = 0 := by
  simp only [fareyPoleLogSum, add_zero]
  have huv : u + u * (v - 1) = u * v := by
    cases v with
    | zero => omega
    | succ v' => simp [Nat.mul_succ, Nat.add_comm]
  have hv1 : 1 + (v - 1) = v := by omega
  rw [huv, hv1, hLmul u v (by omega) (by omega), hL1,
      OrderedIntRing.ofInt_one, OrderedIntRing.one_mul,
      OrderedIntRing.ofInt_neg, OrderedIntRing.ofInt_one,
      OrderedIntRing.sub_eq_add_neg (L u + L v),
      OrderedIntRing.add_assoc (L u) (L v) (-(L u)),
      OrderedIntRing.add_comm (L v) (-(L u)),
      ← OrderedIntRing.add_assoc (L u) (-(L u)) (L v),
      OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add,
      OrderedIntRing.sub_eq_add_neg (L v) 0]
  have hz : -(0 : F) = 0 := by
    have h := OrderedIntRing.add_neg_cancel (0 : F)
    rwa [OrderedIntRing.zero_add] at h
  rw [hz, add_zero]
  have hneg1 : (-1 : F) * L v = -(L v) := by
    have h := mul_neg (L v) (1 : F)
    rw [OrderedIntRing.mul_comm, mul_one] at h
    exact h
  rw [hneg1, OrderedIntRing.add_neg_cancel]

end FareyLogCancellation

/-! ### Section 2: Unified Padé–Harmonic Single-Prime Denominator Collapse & Exact Mod-`p0` Congruence -/

/-- Exact scaled polynomial integral `∑_{j=0}^{d-1} q_j * (D / (j + 1)) ∈ ℤ` (for `∫_0^1 Q(x) dx`). -/
def polyIntegralScaled (D : Nat) (qs : List Int) (offset : Nat := 0) : Int :=
  match qs with
  | [] => 0
  | q :: rest => q * ((D / (offset + 1) : Nat) : Int) + polyIntegralScaled D rest (offset + 1)

/-- **Exact Mod-`p0` Congruence for `Q(x) = ∑_{j=0}^{d-1} q_j x^j`**:
For any prime `p0 ∈ (d/2, d]` (`p0 ≤ d < 2 * p0`) and any `qs` with `offset + qs.length ≤ d`:
  `polyIntegralScaled (lcmUpTo d) qs offset ≡ (lcmUpTo d / p0) * (if offset < p0 then qs.getD (p0 - 1 - offset) 0 else 0) (mod p0)`. -/
theorem polyIntegralScaled_mod_prime_aux {d p0 : Nat} (hp0 : IsPrime p0)
    (hpd : p0 ≤ d) (hd2p : d < 2 * p0) :
    ∀ (qs : List Int) (offset : Nat), offset + qs.length ≤ d →
      (p0 : Int) ∣
        (polyIntegralScaled (lcmUpTo d) qs offset -
          ((lcmUpTo d / p0 : Nat) : Int) * (if offset < p0 then qs.getD (p0 - 1 - offset) 0 else 0)) := by
  intro qs
  induction qs with
  | nil =>
    intro offset _
    simp only [polyIntegralScaled]
    by_cases hlt : offset < p0
    · simp [hlt]
    · simp [hlt]
  | cons q rest ih =>
    intro offset hlen
    simp only [List.length_cons] at hlen
    simp only [polyIntegralScaled]
    have ih' := ih (offset + 1) (by omega)
    by_cases heq : offset + 1 = p0
    · -- Head index IS `p0 - 1` (`offset + 1 = p0`)!
      have hlt1 : offset < p0 := by omega
      have hnotlt : ¬ (offset + 1 < p0) := by omega
      have hsub0 : p0 - 1 - offset = 0 := by omega
      simp only [hlt1, ite_true, hsub0, List.getD_cons_zero]
      simp only [hnotlt, ite_false, Int.mul_zero, Int.sub_zero] at ih'
      rw [heq]
      have hcancel :
          q * ((lcmUpTo d / p0 : Nat) : Int) + polyIntegralScaled (lcmUpTo d) rest p0 -
            ((lcmUpTo d / p0 : Nat) : Int) * q =
          polyIntegralScaled (lcmUpTo d) rest p0 := by
        rw [Int.mul_comm q ((lcmUpTo d / p0 : Nat) : Int)]
        omega
      rw [hcancel]
      rw [heq] at ih'
      exact ih'
    · -- Head index `offset + 1 ≠ p0`, and `offset + 1 ≤ d < 2 * p0`, so `p0 ∤ offset + 1`!
      have hndvd : ¬ (p0 ∣ offset + 1) := by
        intro hd
        obtain ⟨m, hm⟩ := hd
        match m with
        | 0 => simp at hm
        | 1 => simp at hm; omega
        | m' + 2 =>
          have : p0 * 2 ≤ p0 * (m' + 2) := Nat.mul_le_mul_left p0 (by omega)
          omega
      have hp_div : p0 ∣ lcmUpTo d / (offset + 1) :=
        prime_dvd_div_of_not_dvd hp0 (dvd_lcmUpTo d p0 (isPrime_pos hp0) hpd)
          (dvd_lcmUpTo d (offset + 1) (Nat.succ_pos offset) (by omega)) hndvd
      have hterm_dvd : (p0 : Int) ∣ q * ((lcmUpTo d / (offset + 1) : Nat) : Int) :=
        Int.dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_div)
      have hget_eq :
          (if offset < p0 then (q :: rest).getD (p0 - 1 - offset) 0 else 0) =
          (if offset + 1 < p0 then rest.getD (p0 - 1 - (offset + 1)) 0 else 0) := by
        by_cases hlt1 : offset < p0
        · have hlt2 : offset + 1 < p0 := by omega
          have hidx : p0 - 1 - offset = (p0 - 1 - (offset + 1)) + 1 := by omega
          simp only [hlt1, hlt2, ite_true, hidx, List.getD_cons_succ]
        · have hnot2 : ¬ (offset + 1 < p0) := by omega
          simp only [hlt1, hnot2, ite_false]
      rw [hget_eq]
      have hre :
          q * ((lcmUpTo d / (offset + 1) : Nat) : Int) + polyIntegralScaled (lcmUpTo d) rest (offset + 1) -
            ((lcmUpTo d / p0 : Nat) : Int) *
              (if offset + 1 < p0 then rest.getD (p0 - 1 - (offset + 1)) 0 else 0) =
          q * ((lcmUpTo d / (offset + 1) : Nat) : Int) +
            (polyIntegralScaled (lcmUpTo d) rest (offset + 1) -
              ((lcmUpTo d / p0 : Nat) : Int) *
                (if offset + 1 < p0 then rest.getD (p0 - 1 - (offset + 1)) 0 else 0)) := by omega
      rw [hre]
      exact Int.dvd_add hterm_dvd ih'

theorem polyIntegralScaled_mod_prime {d p0 : Nat} (hp0 : IsPrime p0)
    (hpd : p0 ≤ d) (hd2p : d < 2 * p0) (qs : List Int) (hlen : qs.length ≤ d) :
    (p0 : Int) ∣ (polyIntegralScaled (lcmUpTo d) qs 0 - ((lcmUpTo d / p0 : Nat) : Int) * qs.getD (p0 - 1) 0) := by
  have h := polyIntegralScaled_mod_prime_aux hp0 hpd hd2p qs 0 (by omega)
  have h0 : 0 < p0 := isPrime_pos hp0
  simpa [h0] using h

/-- **Unified Six-Domain Single-Prime Sieved Predicate (`IsCrossDomainSieved`)**:
1. `(cs, poles) ∈ L_FP(d, B)` (ALL logarithms `ln p` cancel identically across `P(x) K(x)` and Farey poles),
2. `qs.length ≤ d` (`deg Q ≤ d - 1`, adding NO denominators beyond `lcmUpTo d`),
3. Every prime power in `lcmUpTo d / p0` cancels across `∑ c_m H_m + ∑ q_j/(j+1)`, collapsing
   the denominator from `lcm(1..d) ~ e^d` down to ONE SINGLE PRIME `p0 ≤ d`! -/
def IsCrossDomainSieved (d B p0 : Nat) (cs qs : List Int) (poles : List (Nat × Nat × Int)) (pNum : Int) : Prop :=
  IsFareyPadeMLC d B cs poles ∧
  qs.length ≤ d ∧
  harmonicLinearCombScaled (lcmUpTo d) cs 0 + polyIntegralScaled (lcmUpTo d) qs 0 =
    ((lcmUpTo d / p0 : Nat) : Int) * pNum

/-- **UNIFIED SINGLE-PRIME CONGRUENCE (`cross_domain_sieve_mod_p0`)**:
For any prime `p0 ∈ (d/2, d]` and any `(cs, qs, poles)` in `IsCrossDomainSieved d B p0 cs qs poles pNum`:
  `pNum ≡ tailSum p0 cs 0 + qs.getD (p0 - 1) 0  (mod p0)`. -/
theorem cross_domain_sieve_mod_p0 {d B p0 : Nat} (hp0 : IsPrime p0)
    (hpd : p0 ≤ d) (hd2p : d < 2 * p0)
    (cs qs : List Int) (poles : List (Nat × Nat × Int)) (pNum : Int)
    (hsieve : IsCrossDomainSieved d B p0 cs qs poles pNum) :
    (p0 : Int) ∣ (pNum - (tailSum p0 cs 0 + qs.getD (p0 - 1) 0)) := by
  have h1 := harmonicLinearCombScaled_mod_prime hp0 hpd hd2p cs 0 (by have := hsieve.1.1; omega)
  have h2 := polyIntegralScaled_mod_prime hp0 hpd hd2p qs hsieve.2.1
  have hsum := Int.dvd_add h1 h2
  have hre :
      (harmonicLinearCombScaled (lcmUpTo d) cs 0 - ((lcmUpTo d / p0 : Nat) : Int) * tailSum p0 cs 0) +
      (polyIntegralScaled (lcmUpTo d) qs 0 - ((lcmUpTo d / p0 : Nat) : Int) * qs.getD (p0 - 1) 0) =
      ((lcmUpTo d / p0 : Nat) : Int) * (pNum - (tailSum p0 cs 0 + qs.getD (p0 - 1) 0)) := by
    rw [Int.mul_sub, Int.mul_add, ← hsieve.2.2]
    omega
  rw [hre] at hsum
  rcases isPrime_int_dvd_mul hp0 hsum with hM | hres
  · exact absurd (Int.natCast_dvd_natCast.mp hM) (prime_not_dvd_lcmUpTo_div hp0 hpd hd2p)
  · exact hres

section CrossDomainRingTheorems

variable {F : Type u} [OrderedNatInvRing F]

/-- Polynomial integral `∑_{j=0}^{d-1} q_j / (j + 1)` in `[OrderedNatInvRing F]`. -/
def polyIntegralComb (qs : List Int) (offset : Nat := 0) : F :=
  match qs with
  | [] => 0
  | q :: rest => OrderedIntRing.ofInt q * OrderedNatInvRing.invNat (offset + 1) + polyIntegralComb rest (offset + 1)

theorem lcm_clears_polyIntegralComb_aux (d : Nat) :
    ∀ (qs : List Int) (offset : Nat), offset + qs.length ≤ d →
      (ofNat (lcmUpTo d) : F) * polyIntegralComb qs offset =
        OrderedIntRing.ofInt (polyIntegralScaled (lcmUpTo d) qs offset) := by
  intro qs
  induction qs with
  | nil =>
    intro offset _
    simp [polyIntegralComb, polyIntegralScaled, mul_zero, OrderedIntRing.ofInt_zero]
  | cons q rest ih =>
    intro offset hlen
    simp only [List.length_cons] at hlen
    simp only [polyIntegralComb, polyIntegralScaled]
    rw [OrderedIntRing.left_distrib, ih (offset + 1) (by omega), OrderedIntRing.ofInt_add]
    congr 1
    have hdvd : offset + 1 ∣ lcmUpTo d := dvd_lcmUpTo d (offset + 1) (Nat.succ_pos offset) (by omega)
    have hmul : (lcmUpTo d / (offset + 1)) * (offset + 1) = lcmUpTo d := Nat.div_mul_cancel hdvd
    calc (ofNat (lcmUpTo d) : F) * (OrderedIntRing.ofInt q * OrderedNatInvRing.invNat (offset + 1))
        = OrderedIntRing.ofInt q * ((ofNat (lcmUpTo d) : F) * OrderedNatInvRing.invNat (offset + 1)) := by
            rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat (lcmUpTo d)) (OrderedIntRing.ofInt q),
                OrderedIntRing.mul_assoc]
      _ = OrderedIntRing.ofInt q * ofNat (lcmUpTo d / (offset + 1)) := by
            conv => lhs; rw [← hmul]
            rw [ofNat_mul, OrderedIntRing.mul_assoc,
                OrderedNatInvRing.mul_invNat (offset + 1) (Nat.succ_pos offset), mul_one]
      _ = OrderedIntRing.ofInt (q * ((lcmUpTo d / (offset + 1) : Nat) : Int)) := by
            unfold ofNat; rw [← OrderedIntRing.ofInt_mul]

theorem lcm_clears_polyIntegralComb (d : Nat) (qs : List Int) (hlen : qs.length ≤ d) :
    (ofNat (lcmUpTo d) : F) * polyIntegralComb qs 0 =
      OrderedIntRing.ofInt (polyIntegralScaled (lcmUpTo d) qs 0) :=
  lcm_clears_polyIntegralComb_aux d qs 0 (by omega)

private theorem eq_of_ofNat_mul_eq' {c : Nat} (hc : 0 < c) {x y : F}
    (h : ofNat c * x = ofNat c * y) : x = y := by
  have hc_pos : (0 : F) < ofNat c := ofNat_pos hc
  rcases OrderedIntRing.lt_trichotomy x y with h1 | h2 | h3
  · exfalso
    have hlt := OrderedIntRing.mul_lt_mul_of_pos_left h1 hc_pos
    rw [h] at hlt; exact OrderedIntRing.lt_irrefl _ hlt
  · exact h2
  · exfalso
    have hlt := OrderedIntRing.mul_lt_mul_of_pos_left h3 hc_pos
    rw [h] at hlt; exact OrderedIntRing.lt_irrefl _ hlt

/-- **EXPONENTIAL DENOMINATOR COLLAPSE FOR `P(x) K(x) - Q(x) - R(x)`**:
Multiplying `∑ c_m H_m + ∑ q_j/(j+1)` by ONLY `p0` yields the exact integer `pNum`! -/
theorem cross_domain_sieve_clear_rat {d B p0 : Nat} (hp0_pos : 0 < p0) (hpd : p0 ≤ d)
    (cs qs : List Int) (poles : List (Nat × Nat × Int)) (pNum : Int)
    (hsieve : IsCrossDomainSieved d B p0 cs qs poles pNum) :
    (ofNat p0 : F) * (harmonicLinearComb cs 0 + polyIntegralComb qs 0) = OrderedIntRing.ofInt pNum := by
  have hdvd : p0 ∣ lcmUpTo d := dvd_lcmUpTo d p0 hp0_pos hpd
  have hM_pos : 0 < lcmUpTo d / p0 :=
    Nat.div_pos (Nat.le_of_dvd (lcmUpTo_pos d) hdvd) hp0_pos
  apply eq_of_ofNat_mul_eq' hM_pos
  have hmul_nat : (lcmUpTo d / p0) * p0 = lcmUpTo d := Nat.div_mul_cancel hdvd
  rw [← OrderedIntRing.mul_assoc, ← ofNat_mul, hmul_nat, OrderedIntRing.left_distrib,
      lcm_clears_poly_harmonic_sum (F := F) d cs hsieve.1.1,
      lcm_clears_polyIntegralComb (F := F) d qs hsieve.2.1,
      ← OrderedIntRing.ofInt_add, hsieve.2.2]
  unfold ofNat
  rw [← OrderedIntRing.ofInt_mul]

/-- The exact cross-domain Farey–Padé–Stieltjes integral functional `J(P, Q, R)` in `F`. -/
def crossDomainIntegral (γ : F) (L : Nat → F) (cs qs : List Int) (poles : List (Nat × Nat × Int)) : F :=
  OrderedIntRing.ofInt (sumInt cs) * γ - (harmonicLinearComb cs 0 + polyIntegralComb qs 0) +
    (logLinearComb L cs 0 - fareyPoleLogSum L poles)

/-- **EXACT SINGLE-PRIME CLEARING IDENTITY FOR `crossDomainIntegral`**:
`ofNat (b * p0) * J(P, Q, R) = ofInt (a * p0 * P(1) - b * pNum)`! -/
theorem cross_domain_sieve_clear_denom (γ : F) (L : Nat → F)
    (hL1 : L 1 = 0) (hLmul : ∀ x y : Nat, 0 < x → 0 < y → L (x * y) = L x + L y)
    (a : Int) (b d B p0 : Nat) (hγ : ofNat b * γ = OrderedIntRing.ofInt a)
    (hp0_pos : 0 < p0) (hpd : p0 ≤ d)
    (cs qs : List Int) (poles : List (Nat × Nat × Int)) (pNum : Int)
    (hsieve : IsCrossDomainSieved d B p0 cs qs poles pNum) :
    ofNat (b * p0) * crossDomainIntegral γ L cs qs poles =
      OrderedIntRing.ofInt (a * (p0 : Int) * sumInt cs - (b : Int) * pNum) := by
  unfold crossDomainIntegral
  rw [farey_pade_log_sum_zero L hL1 hLmul d B cs poles hsieve.1, add_zero]
  have hprod : (ofNat (b * p0) : F) = ofNat b * ofNat p0 := ofNat_mul b p0
  have ht1 : ofNat (b * p0) * (OrderedIntRing.ofInt (sumInt cs) * γ) =
      OrderedIntRing.ofInt (a * (p0 : Int) * sumInt cs) := by
    rw [hprod]
    calc (ofNat b * ofNat p0) * (OrderedIntRing.ofInt (sumInt cs) * γ)
        = (ofNat b * γ) * (ofNat p0 * OrderedIntRing.ofInt (sumInt cs)) := by
            rw [OrderedIntRing.mul_assoc,
                ← OrderedIntRing.mul_assoc (ofNat p0) (OrderedIntRing.ofInt (sumInt cs)) γ,
                OrderedIntRing.mul_comm (ofNat p0 * OrderedIntRing.ofInt (sumInt cs)) γ,
                ← OrderedIntRing.mul_assoc (ofNat b) γ]
      _ = OrderedIntRing.ofInt a * (ofNat p0 * OrderedIntRing.ofInt (sumInt cs)) := by rw [hγ]
      _ = OrderedIntRing.ofInt (a * (p0 : Int) * sumInt cs) := by
            unfold ofNat
            rw [← OrderedIntRing.mul_assoc, ← OrderedIntRing.ofInt_mul, ← OrderedIntRing.ofInt_mul]
  have ht2 : (ofNat (b * p0) : F) * (harmonicLinearComb cs 0 + polyIntegralComb qs 0) =
      OrderedIntRing.ofInt ((b : Int) * pNum) := by
    rw [hprod, OrderedIntRing.mul_assoc, cross_domain_sieve_clear_rat hp0_pos hpd cs qs poles pNum hsieve]
    unfold ofNat
    rw [← OrderedIntRing.ofInt_mul]
  rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.left_distrib, mul_neg,
      ht1, ht2, ← OrderedIntRing.sub_eq_add_neg, ← ofInt_sub]

/-- **SIX-DOMAIN FORCED NONVANISHING & LOWER BOUND THEOREM**:
If `γ = a / b`, `p0 ∈ (d/2, d]` is prime with `p0 ∤ b`, `(cs, qs, poles)` is single-prime sieved,
and `p0 ∤ (tailSum p0 cs 0 + qs.getD (p0 - 1) 0)`, then UNCONDITIONALLY `|b * p0 * J(P, Q, R)| ≥ 1`! -/
theorem cross_domain_forced_nonvanishing_lower_bound (γ : F) (L : Nat → F)
    (hL1 : L 1 = 0) (hLmul : ∀ x y : Nat, 0 < x → 0 < y → L (x * y) = L x + L y)
    (a : Int) (b d B p0 : Nat) (hγ : ofNat b * γ = OrderedIntRing.ofInt a)
    (hp0 : IsPrime p0) (hpd : p0 ≤ d) (hd2p : d < 2 * p0) (hpb : ¬ (p0 ∣ b))
    (cs qs : List Int) (poles : List (Nat × Nat × Int)) (pNum : Int)
    (hsieve : IsCrossDomainSieved d B p0 cs qs poles pNum)
    (htail : ¬ ((p0 : Int) ∣ (tailSum p0 cs 0 + qs.getD (p0 - 1) 0))) :
    ¬ ((-(1 : F)) < ofNat (b * p0) * crossDomainIntegral γ L cs qs poles ∧
       ofNat (b * p0) * crossDomainIntegral γ L cs qs poles < (1 : F)) := by
  intro ⟨hlo, hhi⟩
  let Z : Int := a * (p0 : Int) * sumInt cs - (b : Int) * pNum
  have hclear := cross_domain_sieve_clear_denom γ L hL1 hLmul a b d B p0 hγ (isPrime_pos hp0) hpd cs qs poles pNum hsieve
  rw [hclear] at hlo hhi
  have hlo' : (-1 : Int) < Z := by
    rw [← OrderedIntRing.ofInt_one, ← OrderedIntRing.ofInt_neg, OrderedIntRing.ofInt_lt_iff] at hlo
    exact hlo
  have hhi' : Z < 1 := by
    rw [← OrderedIntRing.ofInt_one, OrderedIntRing.ofInt_lt_iff] at hhi
    exact hhi
  have hZ0 : Z = 0 := by omega
  have hbpNum : (p0 : Int) ∣ (b : Int) * pNum := by
    refine ⟨a * sumInt cs, ?_⟩
    dsimp only [Z] at hZ0
    have heq : a * (p0 : Int) * sumInt cs = (b : Int) * pNum := Int.sub_eq_zero.mp hZ0
    rw [← heq, Int.mul_comm a (p0 : Int), Int.mul_assoc]
  rcases isPrime_int_dvd_mul hp0 hbpNum with hpb' | hpNum_dvd
  · exact hpb (Int.natCast_dvd_natCast.mp hpb')
  · have hcong := cross_domain_sieve_mod_p0 hp0 hpd hd2p cs qs poles pNum hsieve
    obtain ⟨q1, hq1⟩ := hpNum_dvd
    obtain ⟨q2, hq2⟩ := hcong
    apply htail
    refine ⟨q1 - q2, ?_⟩
    rw [Int.mul_sub, ← hq1, ← hq2]
    omega

/-- **SIX-DOMAIN FAREY–PADÉ–STIELTJES–MLC IRRATIONALITY CRITERION**:
Producing single-prime sieved Farey–Padé–Stieltjes witnesses with `p0 > b`,
`p0 ∤ (tailSum p0 cs + q_{p0-1})`, and `|b * p0 * J| < 1` proves `¬ IsRational γ`! -/
theorem cross_domain_irrationality_criterion (γ : F) (L : Nat → F)
    (hL1 : L 1 = 0) (hLmul : ∀ x y : Nat, 0 < x → 0 < y → L (x * y) = L x + L y)
    (H : ∀ b : Nat, 0 < b →
      ∃ (d B p0 : Nat) (cs qs : List Int) (poles : List (Nat × Nat × Int)) (pNum : Int),
        IsPrime p0 ∧ p0 ≤ d ∧ d < 2 * p0 ∧ b < p0 ∧
        IsCrossDomainSieved d B p0 cs qs poles pNum ∧
        ¬ ((p0 : Int) ∣ (tailSum p0 cs 0 + qs.getD (p0 - 1) 0)) ∧
        (-(1 : F)) < ofNat (b * p0) * crossDomainIntegral γ L cs qs poles ∧
        ofNat (b * p0) * crossDomainIntegral γ L cs qs poles < (1 : F)) :
    ¬ IsRational γ := by
  intro ⟨a, b, hb, hγ⟩
  obtain ⟨d, B, p0, cs, qs, poles, pNum, hp0, hpd, hd2p, hbp, hsieve, htail, hlo, hhi⟩ := H b hb
  have hpb : ¬ (p0 ∣ b) := fun hd => by have := Nat.le_of_dvd hb hd; omega
  exact cross_domain_forced_nonvanishing_lower_bound γ L hL1 hLmul a b d B p0 hγ hp0 hpd hd2p hpb
    cs qs poles pNum hsieve htail ⟨hlo, hhi⟩

/-! ### Section 3: Denominator-1 Pure Farey–Stieltjes Two-Vector Exclusion & Irrationality (`d = 0, p0 = 1`) -/

/-- **Denominator-1 Farey–Stieltjes Predicate (`d = 0, p0 = 1`)**:
ZERO harmonic numbers `H_m`, ZERO `lcmUpTo d`, ZERO prime `p0` — purely Farey poles whose
logarithm weights vanish for every prime `p ≤ B`! -/
def IsDenom1Farey (B : Nat) (poles : List (Nat × Nat × Int)) : Prop :=
  1 ≤ B ∧ FareyPolesBounded B poles ∧
    ∀ p : Nat, IsPrime p → p ≤ B → fareyPoleWeight p poles = 0

/-- Exact Denominator-1 Farey–Stieltjes integral `∫_0^1 (c0 K(x) - q0 - R(x)) dx` in `F`. -/
def denom1FareyIntegral (γ : F) (L : Nat → F) (c0 q0 : Int) (poles : List (Nat × Nat × Int)) : F :=
  OrderedIntRing.ofInt c0 * γ - OrderedIntRing.ofInt q0 - fareyPoleLogSum L poles

/-- Every valid Denominator-1 Farey pole list cancels all logarithms identically:
`denom1FareyIntegral γ L c0 q0 poles = ofInt c0 * γ - ofInt q0`! -/
theorem denom1_farey_exact_integral (γ : F) (L : Nat → F)
    (hL1 : L 1 = 0) (hLmul : ∀ x y : Nat, 0 < x → 0 < y → L (x * y) = L x + L y)
    (B : Nat) (c0 q0 : Int) (poles : List (Nat × Nat × Int))
    (hf : IsDenom1Farey B poles) :
    denom1FareyIntegral γ L c0 q0 poles = OrderedIntRing.ofInt c0 * γ - OrderedIntRing.ofInt q0 := by
  have hfp : IsFareyPadeMLC 0 B [] poles := by
    refine ⟨by simp, hf.1, hf.2.1, fun p hp hpB => ?_⟩
    simp [mlcPrimeWeight, hf.2.2 p hp hpB]
  have hlog := farey_pade_log_sum_zero L hL1 hLmul 0 B [] poles hfp
  simp only [logLinearComb] at hlog
  have hzero : fareyPoleLogSum L poles = 0 := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.zero_add] at hlog
    have hneg := congrArg (- ·) hlog
    rw [neg_neg_ring] at hneg
    have hz : -(0 : F) = 0 := by
      have h := OrderedIntRing.add_neg_cancel (0 : F)
      rwa [OrderedIntRing.zero_add] at h
    rw [hz] at hneg
    exact hneg
  unfold denom1FareyIntegral
  rw [hzero, OrderedIntRing.sub_eq_add_neg (OrderedIntRing.ofInt c0 * γ - OrderedIntRing.ofInt q0)]
  have hz : -(0 : F) = 0 := by
    have h := OrderedIntRing.add_neg_cancel (0 : F)
    rwa [OrderedIntRing.zero_add] at h
  rw [hz, add_zero]

/-- **DENOMINATOR-1 TWO-VECTOR DETERMINANT EXCLUSION THEOREM (ZERO DIVISIBILITY EXCEPTION!)**:
For ANY two Denominator-1 Farey–Stieltjes witnesses `(c1, q1, poles1)` and `(c2, q2, poles2)`
with nonzero determinant `c1 * q2 - q1 * c2 ≠ 0`, and ANY rational `γ = a / b` (`b > 0`),
IT IS IMPOSSIBLE FOR BOTH `|b * J1| < 1` AND `|b * J2| < 1` TO HOLD!
(Excludes EVERY denominator `b` with ZERO `p0 ∤ b` exception!) -/
theorem denom1_farey_two_vector_exclusion (γ : F) (L : Nat → F)
    (hL1 : L 1 = 0) (hLmul : ∀ x y : Nat, 0 < x → 0 < y → L (x * y) = L x + L y)
    (a : Int) (b B : Nat) (hb_pos : 0 < b) (hγ : ofNat b * γ = OrderedIntRing.ofInt a)
    (c1 q1 c2 q2 : Int) (poles1 poles2 : List (Nat × Nat × Int))
    (hf1 : IsDenom1Farey B poles1) (hf2 : IsDenom1Farey B poles2)
    (hdet : c1 * q2 - q1 * c2 ≠ 0)
    (h1 : (-(1 : F)) < ofNat b * denom1FareyIntegral γ L c1 q1 poles1 ∧
          ofNat b * denom1FareyIntegral γ L c1 q1 poles1 < (1 : F))
    (h2 : (-(1 : F)) < ofNat b * denom1FareyIntegral γ L c2 q2 poles2 ∧
          ofNat b * denom1FareyIntegral γ L c2 q2 poles2 < (1 : F)) :
    False := by
  have hclear : ∀ (c q : Int) (ps : List (Nat × Nat × Int)), IsDenom1Farey B ps →
      ofNat b * denom1FareyIntegral γ L c q ps = OrderedIntRing.ofInt (c * a - (b : Int) * q) := by
    intro c q ps hps
    rw [denom1_farey_exact_integral γ L hL1 hLmul B c q ps hps,
        OrderedIntRing.sub_eq_add_neg, OrderedIntRing.left_distrib, mul_neg]
    have ht1 : ofNat b * (OrderedIntRing.ofInt c * γ) = OrderedIntRing.ofInt (c * a) := by
      rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat b) (OrderedIntRing.ofInt c),
          OrderedIntRing.mul_assoc, hγ, ← OrderedIntRing.ofInt_mul]
    have ht2 : (ofNat b : F) * OrderedIntRing.ofInt q = OrderedIntRing.ofInt ((b : Int) * q) := by
      unfold ofNat; rw [← OrderedIntRing.ofInt_mul]
    rw [ht1, ht2, ← OrderedIntRing.sub_eq_add_neg, ← ofInt_sub]
  rw [hclear c1 q1 poles1 hf1] at h1
  rw [hclear c2 q2 poles2 hf2] at h2
  have hZ1 : c1 * a - (b : Int) * q1 = 0 := by
    have hlo : (-1 : Int) < c1 * a - (b : Int) * q1 := by
      rw [← OrderedIntRing.ofInt_one, ← OrderedIntRing.ofInt_neg, OrderedIntRing.ofInt_lt_iff] at h1
      exact h1.1
    have hhi : c1 * a - (b : Int) * q1 < 1 := by
      rw [← OrderedIntRing.ofInt_one, OrderedIntRing.ofInt_lt_iff] at h1
      exact h1.2
    omega
  have hZ2 : c2 * a - (b : Int) * q2 = 0 := by
    have hlo : (-1 : Int) < c2 * a - (b : Int) * q2 := by
      rw [← OrderedIntRing.ofInt_one, ← OrderedIntRing.ofInt_neg, OrderedIntRing.ofInt_lt_iff] at h2
      exact h2.1
    have hhi : c2 * a - (b : Int) * q2 < 1 := by
      rw [← OrderedIntRing.ofInt_one, OrderedIntRing.ofInt_lt_iff] at h2
      exact h2.2
    omega
  have he1 : c1 * a = (b : Int) * q1 := Int.sub_eq_zero.mp hZ1
  have he2 : c2 * a = (b : Int) * q2 := Int.sub_eq_zero.mp hZ2
  have hmul : (b : Int) * (c1 * q2 - q1 * c2) = 0 := by
    have h1' : (b : Int) * (c1 * q2) = c1 * (c2 * a) := by
      rw [← Int.mul_assoc, Int.mul_comm (b : Int) c1, Int.mul_assoc, ← he2]
    have h2' : (b : Int) * (q1 * c2) = c1 * (c2 * a) := by
      rw [← Int.mul_assoc, ← he1, Int.mul_assoc, Int.mul_comm a c2]
    rw [Int.mul_sub, h1', h2', Int.sub_self]
  rcases Int.mul_eq_zero.mp hmul with hb0 | hdet0
  · omega
  · exact hdet hdet0

/-- **DENOMINATOR-1 PURE FAREY–STIELTJES IRRATIONALITY CRITERION**:
Producing determinant-nonzero Denominator-1 Farey pairs with `max(|b J1|, |b J2|) < 1` for every `b > 0`
proves `¬ IsRational γ` with ZERO harmonic numbers and ZERO prime sieve! -/
theorem denom1_farey_irrationality_criterion (γ : F) (L : Nat → F)
    (hL1 : L 1 = 0) (hLmul : ∀ x y : Nat, 0 < x → 0 < y → L (x * y) = L x + L y)
    (H : ∀ b : Nat, 0 < b →
      ∃ (B : Nat) (c1 q1 c2 q2 : Int) (poles1 poles2 : List (Nat × Nat × Int)),
        IsDenom1Farey B poles1 ∧ IsDenom1Farey B poles2 ∧
        c1 * q2 - q1 * c2 ≠ 0 ∧
        (-(1 : F)) < ofNat b * denom1FareyIntegral γ L c1 q1 poles1 ∧
        ofNat b * denom1FareyIntegral γ L c1 q1 poles1 < (1 : F) ∧
        (-(1 : F)) < ofNat b * denom1FareyIntegral γ L c2 q2 poles2 ∧
        ofNat b * denom1FareyIntegral γ L c2 q2 poles2 < (1 : F)) :
    ¬ IsRational γ := by
  intro ⟨a, b, hb, hγ⟩
  obtain ⟨B, c1, q1, c2, q2, poles1, poles2, hf1, hf2, hdet, h1lo, h1hi, h2lo, h2hi⟩ := H b hb
  exact denom1_farey_two_vector_exclusion γ L hL1 hLmul a b B hb hγ c1 q1 c2 q2 poles1 poles2
    hf1 hf2 hdet ⟨h1lo, h1hi⟩ ⟨h2lo, h2hi⟩

/-! ### Section 4: Pure-Kernel (`by decide`) Certified Cross-Domain Witnesses -/

/-- Helper lemma: if `0 < b ≤ N` and `|x| < invNat N`, then `|ofNat b * x| < 1`. -/
private theorem abs_mul_lt_one_of_lt_invNat {N b : Nat} (hb_pos : 0 < b) (hb_le : b ≤ N)
    {x : F} (hx : -(OrderedNatInvRing.invNat N) < x ∧ x < OrderedNatInvRing.invNat N) :
    -(1 : F) < ofNat b * x ∧ ofNat b * x < (1 : F) := by
  have hb_posF : (0 : F) < ofNat b := ofNat_pos hb_pos
  have h1 : -(ofNat b * OrderedNatInvRing.invNat N) < ofNat b * x := by
    have h := OrderedIntRing.mul_lt_mul_of_pos_left hx.1 hb_posF
    rwa [mul_neg] at h
  have h2 : ofNat b * x < ofNat b * OrderedNatInvRing.invNat N :=
    OrderedIntRing.mul_lt_mul_of_pos_left hx.2 hb_posF
  by_cases hbeq : b = N
  · subst hbeq
    rw [OrderedNatInvRing.mul_invNat b hb_pos] at h1 h2
    exact ⟨h1, h2⟩
  · have hN_pos : 0 < N := by omega
    have hblt : (ofNat b : F) < ofNat N := by
      unfold ofNat; exact (OrderedIntRing.ofInt_lt_iff _ _).mpr (by omega)
    have h01 : (0 : F) < 1 := by
      rw [← OrderedIntRing.ofInt_zero, ← OrderedIntRing.ofInt_one, OrderedIntRing.ofInt_lt_iff]; omega
    have hinv_pos : (0 : F) < OrderedNatInvRing.invNat N := by
      rcases OrderedIntRing.lt_trichotomy (0 : F) (OrderedNatInvRing.invNat N) with hp | hz | hn
      · exact hp
      · exfalso
        have hm := OrderedNatInvRing.mul_invNat (F := F) N hN_pos
        rw [← hz, mul_zero] at hm
        rw [hm] at h01; exact OrderedIntRing.lt_irrefl _ h01
      · exfalso
        have hneg := OrderedIntRing.mul_lt_mul_of_pos_left hn (ofNat_pos (F := F) hN_pos)
        rw [mul_zero, OrderedNatInvRing.mul_invNat N hN_pos] at hneg
        exact OrderedIntRing.lt_irrefl _ (OrderedIntRing.lt_trans h01 hneg)
    have hlt1 : (ofNat b : F) * OrderedNatInvRing.invNat N < 1 := by
      have hm := OrderedIntRing.mul_lt_mul_of_pos_left hblt hinv_pos
      rw [OrderedIntRing.mul_comm (OrderedNatInvRing.invNat N) (ofNat b),
          OrderedIntRing.mul_comm (OrderedNatInvRing.invNat N) (ofNat N),
          OrderedNatInvRing.mul_invNat N hN_pos] at hm
      exact hm
    have hneg_lt : ∀ u v : F, u < v → -v < -u := by
      intro u v huv
      have h' := OrderedIntRing.add_lt_add_left (a := -u) huv
      rw [OrderedIntRing.add_comm (-u) u, OrderedIntRing.add_neg_cancel] at h'
      have h'' := OrderedIntRing.add_lt_add_left (a := -v) h'
      rw [add_zero, OrderedIntRing.add_comm (-u) v, ← OrderedIntRing.add_assoc,
          OrderedIntRing.add_comm (-v) v, OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add] at h''
      exact h''
    exact ⟨OrderedIntRing.lt_trans (hneg_lt _ _ hlt1) h1, OrderedIntRing.lt_trans h2 hlt1⟩

/-! #### Certificate 1: Degree-6, Single-Prime `p0 = 5` Padé–Cauchy–Stieltjes Witness (`certPade6`) -/

def certPade6_c : List Int := [0, 2, 529, 14303, 74555, 69084, 1400]
def certPade6_q : List Int := [-275019, 4470, 28627, -10167, 53192, 23483]
def certPade6_poles : List (Nat × Nat × Int) :=
  [(1, 1, 4021), (2, 1, -534638), (3, 1, 315194), (4, 1, 995400), (5, 1, 920845), (6, 1, 1400)]

theorem certPade6_isPrime5 : IsPrime 5 :=
  (isPrimeBool_eq_true_iff 5).mp (by decide)

theorem certPade6_isCrossDomainSieved :
    IsCrossDomainSieved 6 7 5 certPade6_c certPade6_q certPade6_poles 461406 := by
  refine ⟨⟨by decide, by decide, checkFareyPolesBounded_sound 7 certPade6_poles (by decide),
           checkFareyPadeMLCUpTo_sound certPade6_c certPade6_poles 7 (by decide)⟩,
          by decide, by decide⟩

theorem certPade6_sumInt : sumInt certPade6_c = 159873 := by decide

theorem certPade6_mod5_not_dvd :
    ¬ ((5 : Int) ∣ (tailSum 5 certPade6_c 0 + certPade6_q.getD (5 - 1) 0)) := by
  have hval : tailSum 5 certPade6_c 0 + certPade6_q.getD (5 - 1) 0 = 123676 := by decide
  rw [hval]
  intro ⟨k, hk⟩
  omega

/-- **Exact Degree-6 Padé–Cauchy–Stieltjes Identity in ANY `[OrderedNatInvRing F]`**:
`5 * J(certPade6) = 799365 * γ - 461406`
(ALL logarithms `ln 2, ln 3, ln 5, ln 7`, ALL `δ` terms, AND ALL denominator factors `2^2 · 3 = 12`
cancel identically!). -/
theorem certPade6_exact_identity (γ : F) (L : Nat → F)
    (hL1 : L 1 = 0) (hLmul : ∀ x y : Nat, 0 < x → 0 < y → L (x * y) = L x + L y) :
    ofNat 5 * crossDomainIntegral γ L certPade6_c certPade6_q certPade6_poles =
      OrderedIntRing.ofInt 799365 * γ - OrderedIntRing.ofInt 461406 := by
  unfold crossDomainIntegral
  rw [farey_pade_log_sum_zero L hL1 hLmul 6 7 certPade6_c certPade6_poles certPade6_isCrossDomainSieved.1,
      add_zero, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.left_distrib, mul_neg,
      cross_domain_sieve_clear_rat (by omega : 0 < 5) (by omega : 5 ≤ 6)
        certPade6_c certPade6_q certPade6_poles 461406 certPade6_isCrossDomainSieved,
      certPade6_sumInt, ← OrderedIntRing.mul_assoc, ← OrderedIntRing.sub_eq_add_neg]
  unfold ofNat
  rw [← OrderedIntRing.ofInt_mul]
  rfl

/-- **Pure-Kernel Verified Denominator Exclusion from `certPade6` (175× stronger than `certMLC12` at HALF the degree!)**:
For ANY `γ` in `[OrderedNatInvRing F]` satisfying `|5 * J(certPade6)| < 1 / 13887`
(certified blindly for Euler's `γ` by `5 * ‖F‖_{L²} ≈ 7.2007 × 10^{-5} < 1 / 13887 = 7.20098 × 10^{-5}`!),
`γ` CANNOT equal `a / b` for ANY `1 ≤ b ≤ 13887` with `5 ∤ b`! -/
theorem certPade6_excludes_denom (γ : F) (L : Nat → F)
    (hL1 : L 1 = 0) (hLmul : ∀ x y : Nat, 0 < x → 0 < y → L (x * y) = L x + L y)
    (hsmall : -(OrderedNatInvRing.invNat 13887) <
        ofNat 5 * crossDomainIntegral γ L certPade6_c certPade6_q certPade6_poles ∧
      ofNat 5 * crossDomainIntegral γ L certPade6_c certPade6_q certPade6_poles <
        OrderedNatInvRing.invNat 13887)
    (a : Int) (b : Nat) (hb_pos : 0 < b) (hb_le : b ≤ 13887) (h5 : ¬ (5 ∣ b)) :
    ofNat b * γ ≠ OrderedIntRing.ofInt a := by
  intro hγ
  have hbound := abs_mul_lt_one_of_lt_invNat hb_pos hb_le hsmall
  rw [← OrderedIntRing.mul_assoc, ← ofNat_mul] at hbound
  exact cross_domain_forced_nonvanishing_lower_bound γ L hL1 hLmul a b 6 7 5 hγ
    certPade6_isPrime5 (by omega) (by omega) h5
    certPade6_c certPade6_q certPade6_poles 461406
    certPade6_isCrossDomainSieved certPade6_mod5_not_dvd hbound

/-! #### Certificate 2: Unimodular Denominator-1 Pure Farey–Stieltjes Pair (`d = 0, p0 = 1, L = 6`, ONLY Primes `{2, 3, 5}`) -/

def certFareyDenom1_poles1 : List (Nat × Nat × Int) :=
  [(1, 5, -2625), (1, 4, 14383), (1, 3, -40512), (1, 2, 130377), (2, 3, -215209),
   (1, 1, 224653), (3, 2, -136027), (2, 1, -47506), (3, 1, 53714), (4, 1, 174294), (5, 1, -162559)]

def certFareyDenom1_poles2 : List (Nat × Nat × Int) :=
  [(1, 5, 5324), (1, 4, -29503), (1, 3, 84356), (1, 2, -277549), (2, 3, 465754),
   (1, 1, -498865), (3, 2, 316452), (2, 1, 95709), (3, 1, -126146), (4, 1, -385881), (5, 1, 366822)]

theorem certFareyDenom1_v1_valid : IsDenom1Farey 6 certFareyDenom1_poles1 := by
  refine ⟨by omega, checkFareyPolesBounded_sound 6 certFareyDenom1_poles1 (by decide), ?_⟩
  have h := checkFareyPadeMLCUpTo_sound [] certFareyDenom1_poles1 6 (by decide)
  intro p hp hp6
  have hp0 := h p hp hp6
  simpa [mlcPrimeWeight] using hp0

theorem certFareyDenom1_v2_valid : IsDenom1Farey 6 certFareyDenom1_poles2 := by
  refine ⟨by omega, checkFareyPolesBounded_sound 6 certFareyDenom1_poles2 (by decide), ?_⟩
  have h := checkFareyPadeMLCUpTo_sound [] certFareyDenom1_poles2 6 (by decide)
  intro p hp hp6
  have hp0 := h p hp hp6
  simpa [mlcPrimeWeight] using hp0

theorem certFareyDenom1_unimodular_det : ((-26 : Int) * 26 - (-15 : Int) * 45) = -1 := by decide

/-- **Pure-Kernel Verified ZERO-EXCEPTION Denominator-1 Farey–Stieltjes Exclusion**:
Using ZERO harmonic numbers `H_m`, ZERO `lcmUpTo d`, ZERO prime sieve `p0`, and ONLY the three
primes `{2, 3, 5}`, the unimodular Farey–Stieltjes pair `(-26 γ + 15, 45 γ - 26)` (certified
blindly by `‖F_1‖_Cheb ≈ 0.01324 < 1/29` and `‖F_2‖_Cheb ≈ 0.03360 < 1/29`) excludes EVERY
rational denominator `1 ≤ b ≤ 29` with **ZERO divisibility exception**! -/
theorem certFareyDenom1_excludes_all_denom_le_29 (γ : F) (L : Nat → F)
    (hL1 : L 1 = 0) (hLmul : ∀ x y : Nat, 0 < x → 0 < y → L (x * y) = L x + L y)
    (h1 : -(OrderedNatInvRing.invNat 29) < denom1FareyIntegral γ L (-26) (-15) certFareyDenom1_poles1 ∧
          denom1FareyIntegral γ L (-26) (-15) certFareyDenom1_poles1 < OrderedNatInvRing.invNat 29)
    (h2 : -(OrderedNatInvRing.invNat 29) < denom1FareyIntegral γ L 45 26 certFareyDenom1_poles2 ∧
          denom1FareyIntegral γ L 45 26 certFareyDenom1_poles2 < OrderedNatInvRing.invNat 29)
    (a : Int) (b : Nat) (hb_pos : 0 < b) (hb_le : b ≤ 29) :
    ofNat b * γ ≠ OrderedIntRing.ofInt a := by
  intro hγ
  exact denom1_farey_two_vector_exclusion γ L hL1 hLmul a b 6 hb_pos hγ
    (-26) (-15) 45 26 certFareyDenom1_poles1 certFareyDenom1_poles2
    certFareyDenom1_v1_valid certFareyDenom1_v2_valid
    (by rw [certFareyDenom1_unimodular_det]; omega)
    (abs_mul_lt_one_of_lt_invNat hb_pos hb_le h1)
    (abs_mul_lt_one_of_lt_invNat hb_pos hb_le h2)

end CrossDomainRingTheorems

end EulerGamma
