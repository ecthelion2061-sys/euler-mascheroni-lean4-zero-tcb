import EulerGamma.Criteria
import EulerGamma.PrimeFreeMahler
import EulerGamma.ChebyshevLCM

/-!
# EulerGamma.PrimeTailAndLattice

Zero-`sorry`, zero-custom-axiom Lean 4.36.0 formalization of our **Phase 4–5 Pure Number Theory
Discoveries** on the Euler–Mascheroni constant `γ`:

1. **Prime-Tail Nonvanishing Congruence (`prime_tail_nonvanishing_congruence`, `prime_tail_nonzero_of_not_dvd`)**:
   If `γ = a / b ∈ ℚ` (`b > 0`), `d ≥ 2`, and `p` is ANY prime with `d / 2 < p ≤ d` and `p ∤ b`
   (automatic whenever `b < p`), then for EVERY integer polynomial `A(u) = ∑_{k=0}^d a_k u^k`:
     `b * d_d * (A(1) γ - ∑_{k=0}^d a_k H_k) ≡ -b * (d_d / p) * (∑_{k=p}^d a_k)  (mod p)`.
   Consequently, `p ∤ ∑_{k=p}^d a_k` **unconditionally forces** `I(A) ≠ 0` and `|b * d_d * I(A)| ≥ 1`
   WITHOUT needing any positivity condition `g(u) > 0`!
2. **Prime-Tail Gap Irrationality Criterion (`prime_tail_gap_irrationality_criterion`)**:
   Pure prime-arithmetic criterion reducing `¬ IsRational γ` to producing, for each `b > 0`,
   a single polynomial `A` escaping the prime-tail congruence sublattice `L_bad` with `|b d_d I(A)| < 1`.
3. **Successive-Minima Denominator Exclusion & Irrationality Theorem
   (`successive_minima_denominator_lower_bound`, `successive_minima_irrationality_criterion`)**:
   Formalizes the exact 5-line theorem underlying our Phase 4 endpoint-vanishing lattice
   `L(d, D, Z_0, K)` experiments (which rigorously exclude all rational denominators `b ≤ 9.92 × 10^9`
   at `d = 20, D = 100` using a purely spanning short basis and explicit witness `v_* = u^{Z_0}(1-u)^{K+1}`).
-/

namespace EulerGamma

/-! ### Section 1: Exact `p`-adic Structure of `lcmUpTo d` and `harmonicScaled` for `d/2 < p ≤ d` -/

/-- If `p` is prime and `p ∣ a` and `p ∤ k` and `k ∣ a`, then `p ∣ a / k`. -/
theorem prime_dvd_div_of_not_dvd {p a k : Nat} (hp : IsPrime p)
    (hpa : p ∣ a) (hka : k ∣ a) (hpk : ¬ (p ∣ k)) :
    p ∣ a / k := by
  have hmul : k * (a / k) = a := Nat.mul_div_cancel' hka
  have hpdvd : p ∣ k * (a / k) := by rw [hmul]; exact hpa
  rcases hp.dvd_mul hpdvd with h1 | h2
  · exact absurd h1 hpk
  · exact h2

/-- If `p` is prime and `p ^ 2 ∣ Nat.lcm a b` with `0 < a` and `0 < b`,
then `p ^ 2 ∣ a` or `p ^ 2 ∣ b`. -/
theorem prime_sq_dvd_lcm_iff {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b)
    (h : p * p ∣ Nat.lcm a b) : p * p ∣ a ∨ p * p ∣ b := by
  have hlcm_pos : 0 < Nat.lcm a b := by
    have hprod : 0 < a * b := Nat.mul_pos ha hb
    have hg := Nat.gcd_mul_lcm a b
    cases h0 : Nat.lcm a b with
    | zero => rw [h0, Nat.mul_zero] at hg; omega
    | succ _ => exact Nat.succ_pos _
  have h2 : p ^ 2 ∣ Nat.lcm a b := by simpa [Nat.pow_two] using h
  have hv_ge : 2 ≤ padicVal p (Nat.lcm a b) :=
    (pow_dvd_iff_le_padicVal hp hlcm_pos).mp h2
  -- Show `padicVal p (Nat.lcm a b) ≤ max (padicVal p a) (padicVal p b)`!
  -- Because `gcd a b * lcm a b = a * b`, and `padicVal p (gcd a b) = min ...` (actually `min ≤ padicVal p (gcd a b)`!).
  have hmin_dvd : p ^ (min (padicVal p a) (padicVal p b)) ∣ Nat.gcd a b := by
    apply Nat.dvd_gcd
    · exact (pow_dvd_iff_le_padicVal hp ha).mpr (Nat.min_le_left _ _)
    · exact (pow_dvd_iff_le_padicVal hp hb).mpr (Nat.min_le_right _ _)
  have hgcd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hv_gcd : min (padicVal p a) (padicVal p b) ≤ padicVal p (Nat.gcd a b) :=
    (pow_dvd_iff_le_padicVal hp hgcd_pos).mp hmin_dvd
  have hv_eq : padicVal p (Nat.gcd a b) + padicVal p (Nat.lcm a b) =
      padicVal p a + padicVal p b := by
    rw [← padicVal_mul hp hgcd_pos hlcm_pos, Nat.gcd_mul_lcm, padicVal_mul hp ha hb]
  have hmax : 2 ≤ padicVal p a ∨ 2 ≤ padicVal p b := by omega
  rcases hmax with hA | hB
  · left
    have := (pow_dvd_iff_le_padicVal hp ha).mpr hA
    simpa [Nat.pow_two] using this
  · right
    have := (pow_dvd_iff_le_padicVal hp hb).mpr hB
    simpa [Nat.pow_two] using this

/-- If `p` is prime and `d < 2 * p`, then `p * p` does NOT divide `lcmUpTo d`. -/
theorem not_sq_dvd_lcmUpTo_of_lt_two_mul {p d : Nat} (hp : IsPrime p) (hd : d < 2 * p) :
    ¬ (p * p ∣ lcmUpTo d) := by
  induction d with
  | zero =>
    intro h
    have hle : p * p ≤ 1 := Nat.le_of_dvd (by omega) h
    have hp2 : 2 ≤ p := hp.1
    have : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
    omega
  | succ m ih =>
    intro h
    simp only [lcmUpTo] at h
    rcases prime_sq_dvd_lcm_iff hp (lcmUpTo_pos m) (Nat.succ_pos m) h with hL | hR
    · exact ih (by omega) hL
    · have hle : p * p ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) hR
      have hp2 : 2 ≤ p := hp.1
      have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
      omega

/-- Consequently, for prime `p` with `p ≤ d < 2 * p`, `p` does NOT divide `lcmUpTo d / p`. -/
theorem prime_not_dvd_lcmUpTo_div {p d : Nat} (hp : IsPrime p) (hpd : p ≤ d) (hd : d < 2 * p) :
    ¬ (p ∣ lcmUpTo d / p) := by
  intro h
  apply not_sq_dvd_lcmUpTo_of_lt_two_mul hp hd
  obtain ⟨q, hq⟩ := h
  have hdvd : p ∣ lcmUpTo d := dvd_lcmUpTo d p (isPrime_pos hp) hpd
  have hmul : p * (lcmUpTo d / p) = lcmUpTo d := Nat.mul_div_cancel' hdvd
  refine ⟨q, ?_⟩
  rw [← hmul, hq, Nat.mul_assoc]

/-- For prime `p` with `p ≤ d < 2 * p` and `k < p`, `p ∣ harmonicScaled (lcmUpTo d) k`. -/
theorem prime_dvd_harmonicScaled_lt {p d k : Nat} (hp : IsPrime p)
    (hpd : p ≤ d) (hkp : k < p) :
    p ∣ harmonicScaled (lcmUpTo d) k := by
  induction k with
  | zero =>
    simp [harmonicScaled]
  | succ m ih =>
    simp only [harmonicScaled]
    apply Nat.dvd_add (ih (by omega))
    have hpa : p ∣ lcmUpTo d := dvd_lcmUpTo d p (isPrime_pos hp) hpd
    have hka : m + 1 ∣ lcmUpTo d := dvd_lcmUpTo d (m + 1) (Nat.succ_pos m) (by omega)
    have hpk : ¬ (p ∣ m + 1) := by
      intro h
      have := Nat.le_of_dvd (Nat.succ_pos m) h
      omega
    exact prime_dvd_div_of_not_dvd hp hpa hka hpk

/-- For prime `p` with `p ≤ k ≤ d < 2 * p`,
`harmonicScaled (lcmUpTo d) k ≡ lcmUpTo d / p (mod p)`. -/
theorem harmonicScaled_sub_div_dvd_prime {p d k : Nat} (hp : IsPrime p)
    (hpk : p ≤ k) (hkd : k ≤ d) (hd2p : d < 2 * p) :
    (p : Int) ∣ (harmonicScaled (lcmUpTo d) k : Int) - ((lcmUpTo d / p : Nat) : Int) := by
  -- Induct on `t = k - p`!
  suffices ∀ t : Nat, p + t ≤ d →
      (p : Int) ∣ (harmonicScaled (lcmUpTo d) (p + t) : Int) - ((lcmUpTo d / p : Nat) : Int) by
    have hkeq : p + (k - p) = k := by omega
    rw [← hkeq]
    exact this (k - p) (by omega)
  intro t
  induction t with
  | zero =>
    intro hle
    have hp_pos : 0 < p := isPrime_pos hp
    have hp_eq : p + 0 = (p - 1) + 1 := by omega
    rw [hp_eq, harmonicScaled, show (p - 1) + 1 = p by omega]
    have hlt : p ∣ harmonicScaled (lcmUpTo d) (p - 1) :=
      prime_dvd_harmonicScaled_lt hp (by omega) (by omega)
    obtain ⟨q, hq⟩ := hlt
    refine ⟨(q : Int), ?_⟩
    rw [hq]
    push_cast
    grind
  | succ t ih =>
    intro hle
    have hstep : p + (t + 1) = (p + t) + 1 := by omega
    rw [hstep, harmonicScaled]
    have hprev := ih (by omega)
    have hpa : p ∣ lcmUpTo d := dvd_lcmUpTo d p (isPrime_pos hp) (by omega)
    have hka : (p + t + 1) ∣ lcmUpTo d := dvd_lcmUpTo d (p + t + 1) (by omega) (by omega)
    have hnot : ¬ (p ∣ p + t + 1) := by
      intro h
      obtain ⟨q, hq⟩ := h
      have hq_ge : 2 ≤ q := by
        cases q with
        | zero => simp at hq
        | succ q' =>
          cases q' with
          | zero => simp at hq; omega
          | succ _ => omega
      have h2p : 2 * p ≤ p * q := by rw [Nat.mul_comm p q]; exact Nat.mul_le_mul_right p hq_ge
      omega
    have hterm : p ∣ lcmUpTo d / (p + t + 1) := prime_dvd_div_of_not_dvd hp hpa hka hnot
    obtain ⟨q1, hq1⟩ := hprev
    obtain ⟨q2, hq2⟩ := hterm
    refine ⟨q1 + (q2 : Int), ?_⟩
    rw [Int.natCast_add, hq2, Int.natCast_mul]
    grind

/-! ### Section 2: Prime-Tail Nonvanishing Congruence Theorem (Phase 4–5 Discovery) -/

/-- Prime tail sum `∑_{k ≥ p} a_k` of a polynomial coefficient list starting at `offset`. -/
def tailSum (p : Nat) (coeffs : List Int) (offset : Nat := 0) : Int :=
  match coeffs with
  | [] => 0
  | a :: rest => (if p ≤ offset then a else 0) + tailSum p rest (offset + 1)

/-- Congruence of the scaled harmonic sum modulo a large prime `p ∈ (d/2, d]`:
`harmonicLinearCombScaled d_d coeffs offset ≡ (d_d / p) * tailSum p coeffs offset  (mod p)`. -/
theorem harmonicLinearCombScaled_mod_prime {p d : Nat} (hp : IsPrime p)
    (hpd : p ≤ d) (hd2p : d < 2 * p)
    (coeffs : List Int) (offset : Nat) (hbound : offset + coeffs.length ≤ d + 1) :
    (p : Int) ∣ harmonicLinearCombScaled (lcmUpTo d) coeffs offset -
      ((lcmUpTo d / p : Nat) : Int) * tailSum p coeffs offset := by
  induction coeffs generalizing offset with
  | nil =>
    simp [harmonicLinearCombScaled, tailSum]
  | cons a rest ih =>
    simp only [harmonicLinearCombScaled, tailSum, List.length_cons] at *
    have hrest := ih (offset + 1) (by omega)
    obtain ⟨qR, hqR⟩ := hrest
    by_cases hpo : p ≤ offset
    · simp only [hpo, ite_true]
      have hterm := harmonicScaled_sub_div_dvd_prime hp hpo (by omega) hd2p
      obtain ⟨qT, hqT⟩ := hterm
      refine ⟨a * qT + qR, ?_⟩
      grind
    · simp only [hpo, ite_false]
      have hlt : p ∣ harmonicScaled (lcmUpTo d) offset :=
        prime_dvd_harmonicScaled_lt hp hpd (by omega)
      obtain ⟨qT, hqT⟩ := hlt
      refine ⟨a * (qT : Int) + qR, ?_⟩
      rw [hqT, Int.natCast_mul]
      grind

/-- **PRIME-TAIL NONVANISHING CONGRUENCE THEOREM (Phase 4–5 Pure Number Theory)**:
If `γ = a / b` (`b > 0`), `p` is prime with `d/2 < p ≤ d`, and `A(u) = ∑_{k=0}^d a_k u^k`,
then the integer `Z = a * d_d * A(1) - b * (d_d * ∑ a_k H_k)` satisfies
  `Z ≡ -b * (d_d / p) * tailSum p A  (mod p)`. -/
theorem prime_tail_nonvanishing_congruence {p d : Nat} (hp : IsPrime p)
    (hpd : p ≤ d) (hd2p : d < 2 * p) (a : Int) (b : Nat)
    (coeffs : List Int) (hdeg : coeffs.length ≤ d + 1) :
    (p : Int) ∣ (a * (lcmUpTo d : Int) * sumInt coeffs -
        (b : Int) * harmonicLinearCombScaled (lcmUpTo d) coeffs 0) +
      (b : Int) * ((lcmUpTo d / p : Nat) : Int) * tailSum p coeffs 0 := by
  have h1 : p ∣ lcmUpTo d := dvd_lcmUpTo d p (isPrime_pos hp) hpd
  obtain ⟨qd, hqd⟩ := h1
  have h2 := harmonicLinearCombScaled_mod_prime hp hpd hd2p coeffs 0 (by omega)
  obtain ⟨qh, hqh⟩ := h2
  refine ⟨a * (qd : Int) * sumInt coeffs - (b : Int) * qh, ?_⟩
  rw [hqd, Int.natCast_mul]
  grind

/-- Euclid's lemma lifted to `Int` for prime `p : Nat`. -/
theorem isPrime_int_dvd_mul {p : Nat} (hp : IsPrime p) {x y : Int}
    (h : (p : Int) ∣ x * y) : (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  have hnat : p ∣ x.natAbs * y.natAbs := by
    have h1 : ((p : Int).natAbs) ∣ (x * y).natAbs := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_mul] using h1
  rcases hp.dvd_mul hnat with hx | hy
  · left; exact Int.natAbs_dvd_natAbs.mp (by simpa using hx)
  · right; exact Int.natAbs_dvd_natAbs.mp (by simpa using hy)

/-- Exact clearing identity in any `[OrderedNatInvRing F]` for `I(A) = A(1) * γ - ∑ a_k H_k`. -/
theorem clear_denom_gamma_form {F : Type u} [OrderedNatInvRing F]
    (γ : F) (a : Int) (b d : Nat) (hγ : ofNat b * γ = OrderedIntRing.ofInt a)
    (coeffs : List Int) (hdeg : coeffs.length ≤ d + 1) :
    ofNat (b * lcmUpTo d) *
        (OrderedIntRing.ofInt (sumInt coeffs) * γ - harmonicLinearComb coeffs 0) =
      OrderedIntRing.ofInt
        (a * (lcmUpTo d : Int) * sumInt coeffs -
          (b : Int) * harmonicLinearCombScaled (lcmUpTo d) coeffs 0) := by
  have hprod : (ofNat (b * lcmUpTo d) : F) = ofNat b * ofNat (lcmUpTo d) := ofNat_mul b (lcmUpTo d)
  have ht1 : ofNat (b * lcmUpTo d) * (OrderedIntRing.ofInt (sumInt coeffs) * γ) =
      OrderedIntRing.ofInt (a * (lcmUpTo d : Int) * sumInt coeffs) := by
    rw [hprod]
    calc (ofNat b * ofNat (lcmUpTo d)) * (OrderedIntRing.ofInt (sumInt coeffs) * γ)
        = (ofNat b * γ) * (ofNat (lcmUpTo d) * OrderedIntRing.ofInt (sumInt coeffs)) := by
            rw [OrderedIntRing.mul_assoc,
                ← OrderedIntRing.mul_assoc (ofNat (lcmUpTo d)) (OrderedIntRing.ofInt (sumInt coeffs)) γ,
                OrderedIntRing.mul_comm (ofNat (lcmUpTo d) * OrderedIntRing.ofInt (sumInt coeffs)) γ,
                ← OrderedIntRing.mul_assoc (ofNat b) γ]
      _ = OrderedIntRing.ofInt a * (ofNat (lcmUpTo d) * OrderedIntRing.ofInt (sumInt coeffs)) := by
            rw [hγ]
      _ = OrderedIntRing.ofInt (a * (lcmUpTo d : Int) * sumInt coeffs) := by
            unfold ofNat
            rw [← OrderedIntRing.mul_assoc, ← OrderedIntRing.ofInt_mul, ← OrderedIntRing.ofInt_mul]
  have ht2 : (ofNat (b * lcmUpTo d) : F) * harmonicLinearComb coeffs 0 =
      OrderedIntRing.ofInt ((b : Int) * harmonicLinearCombScaled (lcmUpTo d) coeffs 0) := by
    rw [hprod, OrderedIntRing.mul_assoc, lcm_clears_poly_harmonic_sum (F := F) d coeffs hdeg]
    unfold ofNat
    rw [← OrderedIntRing.ofInt_mul]
  rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.left_distrib, mul_neg,
      ht1, ht2, ← OrderedIntRing.sub_eq_add_neg, ← ofInt_sub]

/-- **PRIME-TAIL FORCED NONVANISHING & LOWER BOUND**:
If `γ = a / b` (`b > 0`), `p` is prime with `d/2 < p ≤ d` and `p ∤ b`, AND
`p ∤ ∑_{k=p}^d a_k`, then `I(A) = A(1) γ - ∑ a_k H_k` is AUTOMATICALLY NONZERO
and CANNOT satisfy `-1 < b * d_d * I(A) < 1` (zero positivity hypothesis needed!). -/
theorem prime_tail_nonzero_of_not_dvd {F : Type u} [OrderedNatInvRing F]
    (γ : F) (a : Int) (b d p : Nat) (hγ : ofNat b * γ = OrderedIntRing.ofInt a)
    (hp : IsPrime p) (hpd : p ≤ d) (hd2p : d < 2 * p) (hpb : ¬ (p ∣ b))
    (coeffs : List Int) (hdeg : coeffs.length ≤ d + 1)
    (htail : ¬ ((p : Int) ∣ tailSum p coeffs 0)) :
    ¬ ((-(1 : F)) < ofNat (b * lcmUpTo d) *
          (OrderedIntRing.ofInt (sumInt coeffs) * γ - harmonicLinearComb coeffs 0) ∧
       ofNat (b * lcmUpTo d) *
          (OrderedIntRing.ofInt (sumInt coeffs) * γ - harmonicLinearComb coeffs 0) < (1 : F)) := by
  intro ⟨hlo, hhi⟩
  let Z : Int := a * (lcmUpTo d : Int) * sumInt coeffs -
    (b : Int) * harmonicLinearCombScaled (lcmUpTo d) coeffs 0
  have hclear := clear_denom_gamma_form γ a b d hγ coeffs hdeg
  rw [hclear] at hlo hhi
  have hlo' : (-1 : Int) < Z := by
    rw [← OrderedIntRing.ofInt_one, ← OrderedIntRing.ofInt_neg, OrderedIntRing.ofInt_lt_iff] at hlo
    exact hlo
  have hhi' : Z < 1 := by
    rw [← OrderedIntRing.ofInt_one, OrderedIntRing.ofInt_lt_iff] at hhi
    exact hhi
  have hZ0 : Z = 0 := by omega
  have hcong := prime_tail_nonvanishing_congruence hp hpd hd2p a b coeffs hdeg
  change (p : Int) ∣ Z + (b : Int) * ((lcmUpTo d / p : Nat) : Int) * tailSum p coeffs 0 at hcong
  rw [hZ0, Int.zero_add] at hcong
  rcases isPrime_int_dvd_mul hp hcong with h1 | h2
  · rcases isPrime_int_dvd_mul hp h1 with hpb' | hpm'
    · exact hpb (Int.natCast_dvd_natCast.mp hpb')
    · exact prime_not_dvd_lcmUpTo_div hp hpd hd2p (Int.natCast_dvd_natCast.mp hpm')
  · exact htail h2

/-- **PRIME-TAIL GAP IRRATIONALITY CRITERION**:
If for every positive integer `b`, there exist `d`, a prime `p ∈ (d/2, d]` with `b < p`,
and an integer polynomial `A(u)` of degree `≤ d` escaping the prime-tail congruence
(`p ∤ ∑_{k=p}^d a_k`) such that `|b * d_d * (A(1) γ - ∑ a_k H_k)| < 1`,
then `γ` is irrational! -/
theorem prime_tail_gap_irrationality_criterion {F : Type u} [OrderedNatInvRing F] (γ : F)
    (H : ∀ b : Nat, 0 < b →
      ∃ (d p : Nat) (coeffs : List Int),
        IsPrime p ∧ p ≤ d ∧ d < 2 * p ∧ b < p ∧ coeffs.length ≤ d + 1 ∧
        ¬ ((p : Int) ∣ tailSum p coeffs 0) ∧
        (-(1 : F)) < ofNat (b * lcmUpTo d) *
          (OrderedIntRing.ofInt (sumInt coeffs) * γ - harmonicLinearComb coeffs 0) ∧
        ofNat (b * lcmUpTo d) *
          (OrderedIntRing.ofInt (sumInt coeffs) * γ - harmonicLinearComb coeffs 0) < (1 : F)) :
    ¬ IsRational γ := by
  intro ⟨a, b, hb, hγ⟩
  obtain ⟨d, p, coeffs, hp, hpd, hd2p, hbp, hdeg, htail, hlo, hhi⟩ := H b hb
  have hpb : ¬ (p ∣ b) := by
    intro h
    have := Nat.le_of_dvd hb h
    omega
  exact prime_tail_nonzero_of_not_dvd γ a b d p hγ hp hpd hd2p hpb coeffs hdeg htail ⟨hlo, hhi⟩

/-! ### Section 3: Successive-Minima Denominator Exclusion & Irrationality Theorem (Phase 4 Discovery) -/

/-- Helper: if `0 < b ≤ B` and `|B * x| < 1` in `F`, then `|b * x| < 1`. -/
private theorem abs_lt_one_of_le_mul {F : Type u} [OrderedIntRing F]
    {b B : Nat} {x : F} (hb : 0 < b) (hbB : b ≤ B)
    (hlo : -(1 : F) < ofNat B * x) (hhi : ofNat B * x < (1 : F)) :
    -(1 : F) < ofNat b * x ∧ ofNat b * x < (1 : F) := by
  have hb_pos : (0 : F) < ofNat b := ofNat_pos hb
  have hB_pos : (0 : F) < ofNat B := ofNat_pos (by omega)
  have hB_ge_b : (ofNat b : F) = ofNat B ∨ (ofNat b : F) < ofNat B := by
    by_cases heq : b = B
    · left; rw [heq]
    · right
      unfold ofNat
      exact (OrderedIntRing.ofInt_lt_iff _ _).mpr (by omega)
  rcases hB_ge_b with heq | hlt
  · rw [heq]; exact ⟨hlo, hhi⟩
  · -- Split on sign of `x` via trichotomy!
    rcases OrderedIntRing.lt_trichotomy x 0 with hxneg | hx0 | hxpos
    · have hnx : 0 < -x := OrderedIntRing.neg_pos_of_neg hxneg
      have hmul : (-x) * ofNat b < (-x) * ofNat B :=
        OrderedIntRing.mul_lt_mul_of_pos_left hlt hnx
      rw [OrderedIntRing.mul_comm (-x) (ofNat b), OrderedIntRing.mul_comm (-x) (ofNat B),
          mul_neg, mul_neg] at hmul
      -- From `-(ofNat b * x) < -(ofNat B * x)` deduce `ofNat B * x < ofNat b * x`!
      have hstep : ofNat B * x < ofNat b * x := by
        have h1 := OrderedIntRing.add_lt_add_left (a := ofNat b * x) hmul
        rw [OrderedIntRing.add_neg_cancel] at h1
        have h2 := OrderedIntRing.add_lt_add_left (a := ofNat B * x) h1
        rw [add_zero, OrderedIntRing.add_comm (ofNat b * x) (-(ofNat B * x)),
            ← OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel,
            OrderedIntRing.zero_add] at h2
        exact h2
      have hneg_bx : ofNat b * x < 0 := by
        have h1 : 0 < ofNat b * (-x) := OrderedIntRing.mul_pos hb_pos hnx
        rw [mul_neg] at h1
        have h2 := OrderedIntRing.add_lt_add_left (a := ofNat b * x) h1
        rw [add_zero, OrderedIntRing.add_neg_cancel] at h2
        exact h2
      have h01 : (0 : F) < 1 := by
        rw [← OrderedIntRing.ofInt_zero, ← OrderedIntRing.ofInt_one, OrderedIntRing.ofInt_lt_iff]
        omega
      exact ⟨OrderedIntRing.lt_trans hlo hstep, OrderedIntRing.lt_trans hneg_bx h01⟩
    · subst hx0
      rw [mul_zero]
      have h01 : (0 : F) < 1 := by
        rw [← OrderedIntRing.ofInt_zero, ← OrderedIntRing.ofInt_one, OrderedIntRing.ofInt_lt_iff]
        omega
      have hn10 : -(1 : F) < 0 := by
        rw [← OrderedIntRing.ofInt_one, ← OrderedIntRing.ofInt_neg, ← OrderedIntRing.ofInt_zero,
            OrderedIntRing.ofInt_lt_iff]
        omega
      exact ⟨hn10, h01⟩
    · have hmul : x * ofNat b < x * ofNat B :=
        OrderedIntRing.mul_lt_mul_of_pos_left hlt hxpos
      rw [OrderedIntRing.mul_comm x (ofNat b), OrderedIntRing.mul_comm x (ofNat B)] at hmul
      have hpos_bx : 0 < ofNat b * x := OrderedIntRing.mul_pos hb_pos hxpos
      have hn10 : -(1 : F) < 0 := by
        rw [← OrderedIntRing.ofInt_one, ← OrderedIntRing.ofInt_neg, ← OrderedIntRing.ofInt_zero,
            OrderedIntRing.ofInt_lt_iff]
        omega
      exact ⟨OrderedIntRing.lt_trans hn10 hpos_bx, OrderedIntRing.lt_trans hmul hhi⟩

/-- Integer-weighted linear combination of a list of values `xs : List F`. -/
def intDotF {F : Type u} [OrderedIntRing F] : List Int → List F → F
  | [], _ => 0
  | _, [] => 0
  | c :: cs, x :: xs => OrderedIntRing.ofInt c * x + intDotF cs xs

theorem intDotF_eq_zero_of_all_zero {F : Type u} [OrderedIntRing F]
    (cs : List Int) (xs : List F) (h0 : ∀ x, x ∈ xs → x = 0) :
    intDotF cs xs = 0 := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [intDotF]
      have hx : x = 0 := h0 x (by simp)
      have hxs : intDotF cs xs = 0 := ih xs (fun y hy => h0 y (by simp [hy]))
      rw [hx, mul_zero, hxs, OrderedIntRing.zero_add]

/-- **SUCCESSIVE-MINIMA DENOMINATOR EXCLUSION THEOREM (Phase 4 Discovery)**:
Let `d, B : Nat` (`B > 0`), and let `vs : List (List Int)` be a finite family of degree-`≤ d`
polynomials spanning a witness `v* = ∑ c_i v_i` with `I(v*) ≠ 0` (such as `u^{Z_0}(1-u)^{K+1}`
in our endpoint-vanishing lattice `L(d, D, Z_0, K)`!).
If EVERY `v ∈ vs` satisfies `-(1 : F) < B * d_d * I(v) < 1`, then NO rational number `a / b`
with `0 < b ≤ B` can equal `γ`! -/
theorem successive_minima_denominator_lower_bound {F : Type u} [OrderedNatInvRing F]
    (γ : F) (d B : Nat)
    (vs : List (List Int)) (cs : List Int)
    (hdeg : ∀ v, v ∈ vs → v.length ≤ d + 1)
    (hwitness : intDotF cs (vs.map fun v =>
        OrderedIntRing.ofInt (sumInt v) * γ - harmonicLinearComb v 0) ≠ 0)
    (hsmall : ∀ v, v ∈ vs →
        (-(1 : F)) < ofNat (B * lcmUpTo d) *
            (OrderedIntRing.ofInt (sumInt v) * γ - harmonicLinearComb v 0) ∧
        ofNat (B * lcmUpTo d) *
            (OrderedIntRing.ofInt (sumInt v) * γ - harmonicLinearComb v 0) < (1 : F)) :
    ∀ (a : Int) (b : Nat), 0 < b → b ≤ B → ofNat b * γ ≠ OrderedIntRing.ofInt a := by
  intro a b hb hbB hγ
  apply hwitness
  apply intDotF_eq_zero_of_all_zero
  intro x hx
  -- Unpack `x = I(v)` for some `v ∈ vs`!
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  have hv_small := hsmall v hv
  have hprod_B : (ofNat (B * lcmUpTo d) : F) = ofNat B * ofNat (lcmUpTo d) := ofNat_mul B (lcmUpTo d)
  have hprod_b : (ofNat (b * lcmUpTo d) : F) = ofNat b * ofNat (lcmUpTo d) := ofNat_mul b (lcmUpTo d)
  rw [hprod_B, OrderedIntRing.mul_assoc] at hv_small
  have hsmall_b := abs_lt_one_of_le_mul hb hbB hv_small.1 hv_small.2
  rw [← OrderedIntRing.mul_assoc, ← hprod_b] at hsmall_b
  have hclear := clear_denom_gamma_form γ a b d hγ v (hdeg v hv)
  let Z : Int := a * (lcmUpTo d : Int) * sumInt v -
    (b : Int) * harmonicLinearCombScaled (lcmUpTo d) v 0
  change _ = OrderedIntRing.ofInt Z at hclear
  rw [hclear] at hsmall_b
  have hlo' : (-1 : Int) < Z := by
    have h1 := hsmall_b.1
    rw [← OrderedIntRing.ofInt_one, ← OrderedIntRing.ofInt_neg, OrderedIntRing.ofInt_lt_iff] at h1
    exact h1
  have hhi' : Z < 1 := by
    have h2 := hsmall_b.2
    rw [← OrderedIntRing.ofInt_one, OrderedIntRing.ofInt_lt_iff] at h2
    exact h2
  have hZ0 : Z = 0 := by omega
  rw [hZ0, OrderedIntRing.ofInt_zero] at hclear
  -- Cancel `ofNat (b * lcmUpTo d) > 0`!
  have hbd_pos : (0 : F) < ofNat (b * lcmUpTo d) := ofNat_pos (Nat.mul_pos hb (lcmUpTo_pos d))
  rcases OrderedIntRing.lt_trichotomy
      (OrderedIntRing.ofInt (sumInt v) * γ - harmonicLinearComb v 0) 0 with hneg | h0 | hpos
  · exfalso
    have hnx := OrderedIntRing.neg_pos_of_neg hneg
    have hm := OrderedIntRing.mul_pos hbd_pos hnx
    rw [mul_neg, hclear] at hm
    have h00 : -(0 : F) = 0 := by
      have h := OrderedIntRing.add_neg_cancel (0 : F)
      rw [OrderedIntRing.zero_add] at h; exact h
    rw [h00] at hm
    exact OrderedIntRing.lt_irrefl 0 hm
  · exact h0
  · exfalso
    have hm := OrderedIntRing.mul_pos hbd_pos hpos
    rw [hclear] at hm
    exact OrderedIntRing.lt_irrefl 0 hm

/-- **SUCCESSIVE-MINIMA IRRATIONALITY CRITERION**:
If for every `B > 0`, there exists a degree `d` and a spanning family `vs` (e.g. an LLL basis of
our endpoint-vanishing lattice `L(d, D, Z_0, K)`) with `|B * d_d * I(v)| < 1` for all `v ∈ vs`
and an explicit nonzero combination `I(v*) ≠ 0`, then `γ` is irrational (`¬ IsRational γ`). -/
theorem successive_minima_irrationality_criterion {F : Type u} [OrderedNatInvRing F] (γ : F)
    (H : ∀ B : Nat, 0 < B →
      ∃ (d : Nat) (vs : List (List Int)) (cs : List Int),
        (∀ v, v ∈ vs → v.length ≤ d + 1) ∧
        intDotF cs (vs.map fun v =>
            OrderedIntRing.ofInt (sumInt v) * γ - harmonicLinearComb v 0) ≠ 0 ∧
        (∀ v, v ∈ vs →
            (-(1 : F)) < ofNat (B * lcmUpTo d) *
                (OrderedIntRing.ofInt (sumInt v) * γ - harmonicLinearComb v 0) ∧
            ofNat (B * lcmUpTo d) *
                (OrderedIntRing.ofInt (sumInt v) * γ - harmonicLinearComb v 0) < (1 : F))) :
    ¬ IsRational γ := by
  intro ⟨a, b, hb, hγ⟩
  obtain ⟨d, vs, cs, hdeg, hwit, hsmall⟩ := H b hb
  exact successive_minima_denominator_lower_bound γ d b vs cs hdeg hwit hsmall a b hb (Nat.le_refl b) hγ

end EulerGamma
