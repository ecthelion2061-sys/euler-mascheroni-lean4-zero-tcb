import EulerGamma.Criteria

/-!
# EulerGamma.Phase26MultiplicativeRankObstructions

**STAGE 20 — PHASE 26: ZERO-MATHLIB (`Init` ONLY) FORMALIZATION OF TWO EXACT ARITHMETIC-COMBINATORIAL
OBSTRUCTION THEOREMS FOR MULTIPLICATIVE DIRICHLET DETERMINANTS AND CYCLOTOMIC `q`-DEFORMATIONS:**

1. **Multiplicative Dirichlet-Convolution Large-Prime Polar & Full-Rank Obstruction (`∀ M, ∀ p`)**:
   - `harmonic_eq_polar_add_pfree`: Exact universal identity
     `H_n = (1 / p) * H_{n / p} + H_n^{(p-free)}` for all `p > 0`, `n : Nat`.
   - `harmonicPFree_p_integral` & `harmonic_lt_prime_p_integral`: Pure-`Init` proof via Euclid's
     lemma that `H_n^{(p-free)}` (for all `n`) and `H_n` (for all `n < p`) admit integer
     denominators `D` coprime to `p` (`¬ (p ∣ D)`).
   - `mult_dirichlet_polar_eq_hyperbolic_step`: For EVERY `M`, EVERY prime `p` with `M^2 < 2 * p`,
     and EVERY `1 ≤ a, b ≤ M`:
       `H_{a*b - 1} = (if p < a * b then 1 else 0) / p + r_{a,b}` with `p`-integral `r_{a,b}`.
   - `binet_em_shift_p_integral`: For EVERY prime `p > max M 3` and ALL `1 ≤ a, b ≤ M`, any
     Binet / Euler–Maclaurin shift `c1 / (2ab) + c2 / (12 (ab)^2) + c3 / (ab)` is `p`-integral,
     leaving the `p⁻¹` polar matrix `T^(p)_{a,b} = 1_{ab > p}` completely invariant mod `p`.
   - `separable_unit_scaling_preserves_lin_indep_fp`: Over `𝔽_p` (for ANY prime `p`), scaling
     rows and columns by separable `p`-unit weights (`w(a), v(b) ≢ 0 (mod p)`) strictly preserves
     linear independence of rows.
   - `hypStep_2r_rows_lin_indep_mod_p` (**UNCONDITIONAL `𝔽_p`-RANK LOWER BOUND**): For EVERY
     `M ≥ 1`, EVERY prime `p` with `p < M^2`, setting `b0 := p / M + 1`, `b1 := Nat.sqrt p`,
     `r := b1 + 1 - b0`, the `2 * r` rows indexed by `{b0, ..., b1} ∪ {p/b + 1 : b ∈ [b0, b1]}`
     of the hyperbolic divisor step matrix `T^(p)_{a,b} = 1_{ab > p}` form an explicit
     `2r × 2r` block-antidiagonal unit-triangular submatrix over `ℤ` and are therefore
     **`𝔽_p`-linearly independent for EVERY prime `p`**!
   - `hypStep_rank_linear_in_M`: For ALL `M ≥ 8` and ALL primes `p` in the bulk window
     `9 * M^2 ≤ 16 * p ∧ 8 * p ≤ 5 * M^2` (where `M^2 < 2 * p` holds automatically),
     `M ≤ 4 * (2 * r) + 8`, proving `rank_{𝔽_p}(T^(p)) ≥ M / 4 - 2 = Ω(M)` uniformly across
     a positive density of primes `p ∈ (M^2/2, M^2)`!

2. **Universal Quadratic Degree Lower Bound for Cyclotomic LCM `D_N(q) = ∏_{d=2}^N Φ_d(q)` (`∀ N`)**:
   - `sum_divisors_totient_eq`: Elementary zero-Mathlib proof of Gauss's totient identity
     `∑_{d ∣ k} φ(d) = k` for all `k ≥ 1`.
   - `totientSum_le_half_sq`: Elementary proof of `2 * ∑_{d=1}^m φ(d) ≤ m^2` for all `m ≥ 2`.
   - `totientSum_quadratic_lower_bound`: Unconditional proof of `N^2 ≤ 8 * ∑_{d=1}^N φ(d)`
     for ALL `N : Nat`, certifying `deg(D_N(q)) = ∑_{d=2}^N φ(d) ≥ N^2 / 8 - 1 = Ω(N^2)`!

Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace EulerGamma

namespace Phase26Obstructions

/-! ### Section 0: Elementary Primality & Euclid's Lemma (Self-Contained `Init`) -/

/-- Primality predicate in pure `Nat`. -/
def IsPrimeN (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem prime_pos {p : Nat} (hp : IsPrimeN p) : 0 < p := by
  have := hp.1; omega

/-- Bezout / Euclid's lemma in pure `Init`: if `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeN p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hgcd_dvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hgcd_dvd with h1 | hp_eq
  · right
    exact (Nat.Coprime.dvd_of_dvd_mul_left h1) hdvd
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

theorem prime_not_dvd_of_pos_lt {p k : Nat} (hk0 : 0 < k) (hkp : k < p) : ¬ (p ∣ k) := by
  intro ⟨t, ht⟩
  cases t with
  | zero => simp at ht; omega
  | succ t' =>
    have : p ≤ p * (t' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos t')
    omega

theorem prime_not_dvd_mul {p a b : Nat} (hp : IsPrimeN p) (ha : ¬ (p ∣ a)) (hb : ¬ (p ∣ b)) :
    ¬ (p ∣ a * b) := fun h =>
  match prime_dvd_mul hp h with
  | Or.inl h1 => ha h1
  | Or.inr h2 => hb h2

theorem prime_not_dvd_pow {p a k : Nat} (hp : IsPrimeN p) (ha : ¬ (p ∣ a)) :
    ¬ (p ∣ a ^ k) := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero]
    intro h
    have := Nat.le_of_dvd (by omega) h
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ]
    exact prime_not_dvd_mul hp ih ha

/-! ### Section 1: Exact Harmonic `p`-adic Polar Decomposition (`∀ p, ∀ n`) -/

/-- Exact rational harmonic number `H_n = ∑_{k=1}^n 1/k`. -/
def harmonicQ : Nat → Rat
  | 0 => 0
  | n + 1 => harmonicQ n + (1 : Rat) / ((n + 1 : Nat) : Rat)

/-- The `p`-free part of `H_n`: `H_n^{(p-free)} = ∑_{1 ≤ k ≤ n, p ∤ k} 1/k`. -/
def harmonicPFree (p : Nat) : Nat → Rat
  | 0 => 0
  | n + 1 =>
    harmonicPFree p n + if (n + 1) % p = 0 then 0 else (1 : Rat) / ((n + 1 : Nat) : Rat)

/-- Product of all `1 ≤ k ≤ n` not divisible by `p` (explicit `p`-coprime clearing denominator). -/
def pFreeProd (p : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => pFreeProd p n * if (n + 1) % p = 0 then 1 else (n + 1)

private theorem pFreeProd_pos (p n : Nat) : 0 < pFreeProd p n := by
  induction n with
  | zero => simp [pFreeProd]
  | succ n ih =>
    unfold pFreeProd
    split
    · omega
    · exact Nat.mul_pos ih (Nat.succ_pos n)

private theorem pFreeProd_not_dvd {p : Nat} (hp : IsPrimeN p) (n : Nat) :
    ¬ (p ∣ pFreeProd p n) := by
  induction n with
  | zero =>
    simp only [pFreeProd]
    intro h; have := Nat.le_of_dvd (by omega) h; have := hp.1; omega
  | succ n ih =>
    unfold pFreeProd
    split
    · simpa [Nat.mul_one] using ih
    · next hmod =>
      apply prime_not_dvd_mul hp ih
      intro hdvd
      exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

/-- A rational number `r` is `p`-integral if there exists an integer numerator `num` and
    positive denominator `den` with `¬ (p ∣ den)` such that `r = num / den`. -/
def IsPIntegral (p : Nat) (r : Rat) : Prop :=
  ∃ (num : Int) (den : Nat), 0 < den ∧ ¬ (p ∣ den) ∧ r = (num : Rat) / (den : Rat)

private theorem isPIntegral_zero {p : Nat} (hp : IsPrimeN p) : IsPIntegral p 0 := by
  refine ⟨0, 1, by omega, ?_, by grind⟩
  intro h; have := Nat.le_of_dvd (by omega) h; have := hp.1; omega

private theorem isPIntegral_unit_inv {p k : Nat} (hk : 0 < k) (hnd : ¬ (p ∣ k)) :
    IsPIntegral p ((1 : Rat) / (k : Rat)) :=
  ⟨1, k, hk, hnd, by grind⟩

private theorem rat_natCast_ne_zero {n : Nat} (hn : 0 < n) : (n : Rat) ≠ 0 := by
  intro h
  have h0 : (n : Rat) = ((0 : Nat) : Rat) := h
  exact absurd (Rat.natCast_inj.mp h0) (by omega)

theorem isPIntegral_add {p : Nat} (hp : IsPrimeN p) {x y : Rat}
    (hx : IsPIntegral p x) (hy : IsPIntegral p y) :
    IsPIntegral p (x + y) := by
  rcases hx with ⟨nx, dx, hdx, hndx, rfl⟩
  rcases hy with ⟨ny, dy, hdy, hndy, rfl⟩
  refine ⟨nx * (dy : Int) + ny * (dx : Int), dx * dy, Nat.mul_pos hdx hdy,
    prime_not_dvd_mul hp hndx hndy, ?_⟩
  have hdx_ne : (dx : Rat) ≠ 0 := rat_natCast_ne_zero hdx
  have hdy_ne : (dy : Rat) ≠ 0 := rat_natCast_ne_zero hdy
  push_cast
  grind

theorem isPIntegral_int_mul {p : Nat} {x : Rat} (c : Int) (hx : IsPIntegral p x) :
    IsPIntegral p ((c : Rat) * x) := by
  rcases hx with ⟨nx, dx, hdx, hndx, rfl⟩
  refine ⟨c * nx, dx, hdx, hndx, ?_⟩
  push_cast; grind

/-- **Theorem 26.1a (Exact Harmonic `p`-adic Polar Decomposition, `∀ p > 0, ∀ n`)**:
    `H_n = (1 / p) * H_{n / p} + H_n^{(p-free)}` identically in `Rat`! -/
theorem harmonic_eq_polar_add_pfree (p n : Nat) (hp : 0 < p) :
    harmonicQ n = ((1 : Rat) / (p : Rat)) * harmonicQ (n / p) + harmonicPFree p n := by
  induction n with
  | zero =>
    simp [harmonicQ, harmonicPFree]; grind
  | succ n ih =>
    simp only [harmonicQ, harmonicPFree]
    by_cases hdiv : (n + 1) % p = 0
    · have hq_step : (n + 1) / p = n / p + 1 := by
        have h1 : p ∣ (n + 1) := Nat.dvd_of_mod_eq_zero hdiv
        rcases h1 with ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ k' =>
          have hmul : p * (k' + 1) = p * k' + p := Nat.mul_succ p k'
          have hn1 : (n + 1) / p = k' + 1 := by rw [hk, Nat.mul_div_right _ hp]
          have hn0 : n / p = k' := by
            have hn_eq : n = p * k' + (p - 1) := by omega
            rw [hn_eq, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega)]; omega
          omega
      have hk_mul : ((n + 1 : Nat) : Rat) = (p : Rat) * (((n / p + 1 : Nat) : Rat)) := by
        have hnat : n + 1 = p * (n / p + 1) := by
          have := Nat.div_add_mod (n + 1) p
          rw [hdiv, hq_step] at this; omega
        have hq : ((n + 1 : Nat) : Rat) = ((p * (n / p + 1) : Nat) : Rat) := by rw [hnat]
        simpa [Rat.natCast_mul] using hq
      rw [hq_step, harmonicQ, ih]
      simp only [hdiv, ↓reduceIte, Rat.add_zero]
      have hp_ne : (p : Rat) ≠ 0 := rat_natCast_ne_zero hp
      have hnp_ne : ((n / p + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos _)
      rw [hk_mul]
      grind
    · have hq_same : (n + 1) / p = n / p := by
        have hmod_lt : n % p + 1 < p := by
          have hlt : n % p < p := Nat.mod_lt n hp
          by_cases heq : n % p + 1 = p
          · exfalso
            have h1 : (n + 1) % p = (n % p + 1) % p := by
              have hL := Nat.add_mod n 1 p
              have hR := Nat.add_mod (n % p) 1 p
              rw [Nat.mod_mod] at hR
              omega
            rw [heq, Nat.mod_self] at h1
            exact hdiv h1
          · omega
        have hde : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
        have hn1 : n + 1 = p * (n / p) + (n % p + 1) := by omega
        rw [hn1, Nat.mul_add_div hp, Nat.div_eq_of_lt hmod_lt]; omega
      rw [hq_same, ih]
      simp only [hdiv, ↓reduceIte]
      grind

/-- **Theorem 26.1b (`p`-Integrality of `H_n^{(p-free)}` for ALL primes `p` and ALL `n`)**. -/
theorem harmonicPFree_p_integral {p : Nat} (hp : IsPrimeN p) (n : Nat) :
    IsPIntegral p (harmonicPFree p n) := by
  induction n with
  | zero => exact isPIntegral_zero hp
  | succ n ih =>
    unfold harmonicPFree
    split
    · simpa [Rat.add_zero] using ih
    · next hmod =>
      apply isPIntegral_add hp ih
      apply isPIntegral_unit_inv (Nat.succ_pos n)
      intro hdvd
      exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

/-- **Theorem 26.1c (`p`-Integrality of `H_n` for ALL `n < p`)**. -/
theorem harmonic_lt_prime_p_integral {p n : Nat} (hp : IsPrimeN p) (hnp : n < p) :
    IsPIntegral p (harmonicQ n) := by
  have hdiv0 : n / p = 0 := Nat.div_eq_of_lt hnp
  rw [harmonic_eq_polar_add_pfree p n (prime_pos hp), hdiv0, harmonicQ]
  have h0 : ((1 : Rat) / (p : Rat)) * 0 + harmonicPFree p n = harmonicPFree p n := by grind
  rw [h0]
  exact harmonicPFree_p_integral hp n

/-- **Theorem 26.1d (Exact Hyperbolic-Step Polar Identity for ALL `n < 2p`)**:
    For EVERY prime `p` and EVERY `n < 2 * p`,
    `H_n = (if p ≤ n then 1 / p else 0) + r` where `r` is `p`-integral! -/
theorem harmonic_hyperbolic_polar_indicator {p n : Nat} (hp : IsPrimeN p) (h2p : n < 2 * p) :
    ∃ r : Rat, IsPIntegral p r ∧
      harmonicQ n = (if p ≤ n then (1 : Rat) / (p : Rat) else 0) + r := by
  refine ⟨harmonicPFree p n, harmonicPFree_p_integral hp n, ?_⟩
  rw [harmonic_eq_polar_add_pfree p n (prime_pos hp)]
  by_cases hpn : p ≤ n
  · have hq1 : n / p = 1 := by
      have h1 : 1 ≤ n / p := (Nat.le_div_iff_mul_le (prime_pos hp)).mpr (by omega)
      have h2 : n / p < 2 := (Nat.div_lt_iff_lt_mul (prime_pos hp)).mpr (by omega)
      omega
    rw [hq1]
    simp only [hpn, ↓reduceIte, harmonicQ]
    grind
  · have hq0 : n / p = 0 := Nat.div_eq_of_lt (by omega)
    rw [hq0]
    simp only [hpn, ↓reduceIte, harmonicQ]
    grind

/-- **Theorem 26.1e (Multiplicative Dirichlet Matrix Polar Identity for ALL `p > M^2 / 2`)**:
    For EVERY `M`, EVERY prime `p` with `M^2 < 2 * p`, and ALL `1 ≤ a, b ≤ M`:
    `H_{a*b - 1} = (if p < a * b then 1 / p else 0) + r_{a,b}` with `p`-integral `r_{a,b}`! -/
theorem mult_dirichlet_polar_eq_hyperbolic_step {M p a b : Nat}
    (hp : IsPrimeN p) (hM2 : M * M < 2 * p)
    (ha1 : 1 ≤ a) (haM : a ≤ M) (hb1 : 1 ≤ b) (hbM : b ≤ M) :
    ∃ r : Rat, IsPIntegral p r ∧
      harmonicQ (a * b - 1) = (if p < a * b then (1 : Rat) / (p : Rat) else 0) + r := by
  have hab_pos : 1 ≤ a * b := Nat.mul_pos ha1 hb1
  have hab_le : a * b ≤ M * M := Nat.mul_le_mul haM hbM
  have hlt : a * b - 1 < 2 * p := by omega
  obtain ⟨r, hr, heq⟩ := harmonic_hyperbolic_polar_indicator hp hlt
  have hiff : (p ≤ a * b - 1) ↔ (p < a * b) := by omega
  refine ⟨r, hr, ?_⟩
  rw [heq]
  by_cases h : p < a * b
  · have h' : p ≤ a * b - 1 := hiff.mpr h
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ (p ≤ a * b - 1) := fun hle => h (hiff.mp hle)
    simp only [h, h', ↓reduceIte]

/-- **Theorem 26.2 (Invariance of Large-Prime Polar Matrix Under ALL Binet / Euler–Maclaurin Shifts)**:
    For EVERY prime `p > M` with `p > 3`, ALL `1 ≤ a, b ≤ M`, and ANY integers `c1, c2, c3 : Int`,
    the shift `c1 / (2ab) + c2 / (12 (ab)^2) + c3 / (ab)` is `p`-integral — so it leaves the
    `p⁻¹` polar matrix of `H_{ab - 1}` **100% invariant modulo `p`**! -/
theorem binet_em_shift_p_integral {M p a b : Nat} (c1 c2 c3 : Int)
    (hp : IsPrimeN p) (hpM : M < p) (hp3 : 3 < p)
    (ha1 : 1 ≤ a) (haM : a ≤ M) (hb1 : 1 ≤ b) (hbM : b ≤ M) :
    IsPIntegral p
      ((c1 : Rat) * ((1 : Rat) / ((2 * (a * b) : Nat) : Rat)) +
       (c2 : Rat) * ((1 : Rat) / ((12 * ((a * b) * (a * b)) : Nat) : Rat)) +
       (c3 : Rat) * ((1 : Rat) / ((a * b : Nat) : Rat))) := by
  have hnda : ¬ (p ∣ a) := prime_not_dvd_of_pos_lt ha1 (by omega)
  have hndb : ¬ (p ∣ b) := prime_not_dvd_of_pos_lt hb1 (by omega)
  have hndab : ¬ (p ∣ a * b) := prime_not_dvd_mul hp hnda hndb
  have hnd2 : ¬ (p ∣ 2) := prime_not_dvd_of_pos_lt (by omega) (by omega)
  have hnd3 : ¬ (p ∣ 3) := prime_not_dvd_of_pos_lt (by omega) (by omega)
  have hnd12 : ¬ (p ∣ 12) := by
    have h12 : (12 : Nat) = 2 * (2 * 3) := rfl
    rw [h12]
    exact prime_not_dvd_mul hp hnd2 (prime_not_dvd_mul hp hnd2 hnd3)
  have hab_pos : 0 < a * b := Nat.mul_pos ha1 hb1
  have h1 : IsPIntegral p ((c1 : Rat) * ((1 : Rat) / ((2 * (a * b) : Nat) : Rat))) :=
    isPIntegral_int_mul c1 (isPIntegral_unit_inv (Nat.mul_pos (by omega) hab_pos)
      (prime_not_dvd_mul hp hnd2 hndab))
  have h2 : IsPIntegral p ((c2 : Rat) * ((1 : Rat) / ((12 * ((a * b) * (a * b)) : Nat) : Rat))) :=
    isPIntegral_int_mul c2 (isPIntegral_unit_inv
      (Nat.mul_pos (by omega) (Nat.mul_pos hab_pos hab_pos))
      (prime_not_dvd_mul hp hnd12 (prime_not_dvd_mul hp hndab hndab)))
  have h3 : IsPIntegral p ((c3 : Rat) * ((1 : Rat) / ((a * b : Nat) : Rat))) :=
    isPIntegral_int_mul c3 (isPIntegral_unit_inv hab_pos hndab)
  exact isPIntegral_add hp (isPIntegral_add hp h1 h2) h3


/-! ### Section 2: Unconditional `𝔽_p`-Rank Lower Bound for the Hyperbolic Divisor Matrix `T^(p)` -/

/-- The hyperbolic divisor indicator matrix `T^(p)_{a,b} = 1_{ab > p}` in `Int`. -/
def hypStep (p a b : Nat) : Int :=
  if p < a * b then 1 else 0

theorem hypStep_symm (p a b : Nat) : hypStep p a b = hypStep p b a := by
  unfold hypStep; rw [Nat.mul_comm]

/-- Finite integer sum `∑_{i=0}^{k-1} f i`. -/
def sumIntRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumIntRange k f + f k

private theorem sumIntRange_congr {k : Nat} {f g : Nat → Int}
    (h : ∀ i, i < k → f i = g i) :
    sumIntRange k f = sumIntRange k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumIntRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumIntRange_zero (k : Nat) : sumIntRange k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumIntRange, ih]

private theorem sumIntRange_mul_right (k : Nat) (f : Nat → Int) (c : Int) :
    sumIntRange k (fun i => f i * c) = sumIntRange k f * c := by
  induction k with
  | zero => simp [sumIntRange]
  | succ k ih => simp only [sumIntRange, ih]; grind

private theorem sumIntRange_dvd {k : Nat} {p : Int} {f : Nat → Int}
    (h : ∀ i, i < k → p ∣ f i) : p ∣ sumIntRange k f := by
  induction k with
  | zero => exact Int.dvd_zero p
  | succ k ih =>
    simp only [sumIntRange]
    exact Int.dvd_add (ih (fun i hi => h i (by omega))) (h k (by omega))

private theorem sumIntRange_split_last {k : Nat} (f : Nat → Int) (j : Nat) (hj : j < k)
    (hzero : ∀ i, i < k → i ≠ j → f i = 0) :
    sumIntRange k f = f j := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [sumIntRange]
    by_cases hjk : j = k
    · subst hjk
      have hz : sumIntRange j f = 0 := by
        rw [sumIntRange_congr (fun i hi => hzero i (by omega) (by omega)), sumIntRange_zero]
      omega
    · have hjlt : j < k := by omega
      have hfk : f k = 0 := hzero k (by omega) (by omega)
      rw [ih hjlt (fun i hi hne => hzero i (by omega) hne), hfk]
      omega

private theorem prime_int_dvd_mul {p : Nat} {a b : Int} (hp : IsPrimeN p)
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp h
  rcases prime_dvd_mul hp hnat with ha | hb
  · exact Or.inl (Int.ofNat_dvd_left.mpr ha)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hb)

/-- **Theorem 26.3a (Separable `p`-Unit Row/Column Scaling Preserves `𝔽_p`-Linear Independence)**:
    For ANY prime `p`, ANY matrix `A`, ANY row-index list `R` (`r` rows), and ANY separable
    weights `w_row, w_col : Nat → Int` with `p ∤ w_row(i)` and `p ∤ w_col(j)`:
    if the rows `{R(i)}` of `A` are `𝔽_p`-linearly independent over columns `j ∈ C`, then
    the rescaled rows of `w_row(a) * w_col(b) * A(a, b)` are STILL `𝔽_p`-linearly independent! -/
theorem separable_unit_scaling_preserves_lin_indep_fp
    {p r : Nat} (hp : IsPrimeN p)
    (A : Nat → Nat → Int) (rowIdx : Nat → Nat) (colPred : Nat → Prop)
    (wRow wCol : Nat → Int)
    (hwRow : ∀ i, i < r → ¬ ((p : Int) ∣ wRow (rowIdx i)))
    (hwCol : ∀ b, colPred b → ¬ ((p : Int) ∣ wCol b))
    (hindep : ∀ c : Nat → Int,
      (∀ b, colPred b → (p : Int) ∣ sumIntRange r (fun i => c i * A (rowIdx i) b)) →
      ∀ i, i < r → (p : Int) ∣ c i) :
    ∀ c : Nat → Int,
      (∀ b, colPred b →
        (p : Int) ∣ sumIntRange r (fun i => c i * (wRow (rowIdx i) * wCol b * A (rowIdx i) b))) →
      ∀ i, i < r → (p : Int) ∣ c i := by
  intro c hrel
  have hrel' : ∀ b, colPred b →
      (p : Int) ∣ sumIntRange r (fun i => (c i * wRow (rowIdx i)) * A (rowIdx i) b) := by
    intro b hb
    have hfac : sumIntRange r (fun i => c i * (wRow (rowIdx i) * wCol b * A (rowIdx i) b)) =
        sumIntRange r (fun i => (c i * wRow (rowIdx i)) * A (rowIdx i) b) * wCol b := by
      rw [← sumIntRange_mul_right]
      exact sumIntRange_congr fun i _ => by grind
    have hd := hrel b hb
    rw [hfac] at hd
    rcases prime_int_dvd_mul hp hd with h1 | h2
    · exact h1
    · exact absurd h2 (hwCol b hb)
  have hcw := hindep (fun i => c i * wRow (rowIdx i)) hrel'
  intro i hi
  rcases prime_int_dvd_mul hp (hcw i hi) with hc | hw
  · exact hc
  · exact absurd hw (hwRow i hi)

/-! #### Explicit `2r × 2r` Block-Antidiagonal Unit-Triangular Submatrix of `T^(p)` -/

/-- Key square-root & floor inequalities for `b ∈ [p/M + 1, √p]` and `a(b) = p/b + 1`. -/
private theorem hypBlock_bounds {M p b : Nat} (hM : 0 < M)
    (hb_lo : p / M + 1 ≤ b) (hb_hi : b ≤ Nat.sqrt p) :
    1 ≤ b ∧ b ≤ M ∧ Nat.sqrt p + 1 ≤ p / b + 1 ∧ p / b + 1 ≤ M := by
  have hb_pos : 0 < b := Nat.lt_of_lt_of_le (Nat.succ_pos (p / M)) hb_lo
  have hsq_le : b * b ≤ p :=
    Nat.le_trans (Nat.mul_le_mul hb_hi hb_hi) (Nat.sqrt_le p)
  have hb_le_div : b ≤ p / b := (Nat.le_div_iff_mul_le hb_pos).mpr hsq_le
  have hlt_bM : p < b * M := by
    have h1 : p < (p / M + 1) * M := by
      have hdm := Nat.div_add_mod p M
      have hml := Nat.mod_lt p hM
      have hmul : (p / M + 1) * M = M * (p / M) + M := by grind
      omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right M hb_lo)
  have hdiv_lt_M : p / b < M := (Nat.div_lt_iff_lt_mul hb_pos).mpr (by rw [Nat.mul_comm]; exact hlt_bM)
  have hsqrt_le_div : Nat.sqrt p ≤ p / b :=
    (Nat.le_div_iff_mul_le hb_pos).mpr
      (Nat.le_trans (Nat.mul_le_mul_left (Nat.sqrt p) hb_hi) (Nat.sqrt_le p))
  have hb_le_M : b ≤ M := Nat.le_trans hb_le_div (Nat.le_of_lt hdiv_lt_M)
  refine ⟨hb_pos, hb_le_M, Nat.add_le_add_right hsqrt_le_div 1, hdiv_lt_M⟩

/-- On the diagonal `(a(b), b)`: `a(b) * b = (p / b + 1) * b > p`, so `hypStep p (a(b)) b = 1`! -/
theorem hypStep_diag_one {p b : Nat} (hb : 0 < b) :
    hypStep p (p / b + 1) b = 1 := by
  unfold hypStep
  have hgt : p < (p / b + 1) * b := by
    have hdm := Nat.div_add_mod p b
    have hml := Nat.mod_lt p hb
    have hmul : (p / b + 1) * b = b * (p / b) + b := by grind
    omega
  simp only [hgt, ↓reduceIte]

/-- Strictly below the diagonal (`b' < b ≤ √p`): `a(b) * b' ≤ p`, so `hypStep p (a(b)) b' = 0`! -/
theorem hypStep_strict_lower_zero {p b b' : Nat} (hb_hi : b ≤ Nat.sqrt p) (hlt : b' < b) :
    hypStep p (p / b + 1) b' = 0 := by
  unfold hypStep
  have hb_pos : 0 < b := by omega
  have hsq : b * b ≤ p := Nat.le_trans (Nat.mul_le_mul hb_hi hb_hi) (Nat.sqrt_le p)
  have hb_le_q : b ≤ p / b := (Nat.le_div_iff_mul_le hb_pos).mpr hsq
  have hle : (p / b + 1) * b' ≤ p := by
    have h1 : (p / b + 1) * b' ≤ (p / b + 1) * (b - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (p / b + 1) * (b - 1) + (p / b + 1) = (p / b + 1) * b := by
      have : (b - 1) + 1 = b := by omega
      calc (p / b + 1) * (b - 1) + (p / b + 1)
          = (p / b + 1) * ((b - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = (p / b + 1) * b := by rw [this]
    have h3 : (p / b) * b ≤ p := by
      have := Nat.div_add_mod p b; rw [Nat.mul_comm]; omega
    have h4 : (p / b + 1) * b = (p / b) * b + b := by grind
    omega
  have hnot : ¬ (p < (p / b + 1) * b') := by omega
  simp only [hnot, ↓reduceIte]

/-- On the `(b, b')` square (`b, b' ≤ √p`): `b * b' ≤ p`, so `hypStep p b b' = 0` identically! -/
theorem hypStep_small_block_zero {p b b' : Nat}
    (hb : b ≤ Nat.sqrt p) (hb' : b' ≤ Nat.sqrt p) :
    hypStep p b b' = 0 := by
  unfold hypStep
  have hle : b * b' ≤ p := Nat.le_trans (Nat.mul_le_mul hb hb') (Nat.sqrt_le p)
  have hnot : ¬ (p < b * b') := by omega
  simp only [hnot, ↓reduceIte]

/-- **Theorem 26.3b (EXACT UNCONDITIONAL `2r`-ROW `𝔽_p`-LINEAR INDEPENDENCE OF `T^(p)`)**:
    For EVERY `M ≥ 1`, EVERY prime `p`, setting `b0 := p / M + 1`, `b1 := Nat.sqrt p`, and
    `r := b1 + 1 - b0` (so `b0 + i ≤ b1` for `0 ≤ i < r`), let:
    - the first `r` rows be `b(i) := b0 + i ∈ [1, M]`,
    - the next `r` rows be `a(i) := p / (b0 + i) + 1 ∈ [1, M]` (strictly disjoint from `{b(i)}`).
    Then for ANY `λ, μ : Nat → Int`, if the linear combination of these `2 * r` rows of
    `T^(p)_{x, y} = 1_{xy > p}` vanishes modulo `p` on every column `y ∈ {1, ..., M}`, then
    **EVERY coefficient `λ(i)` and `μ(i)` (`0 ≤ i < r`) is divisible by `p`**!
    (In particular, `rank_{𝔽_p}(T^(p)) ≥ 2 * (Nat.sqrt p - p / M)` for EVERY `M` and EVERY prime `p`!) -/
theorem hypStep_2r_rows_lin_indep_mod_p
    {M p : Nat} (hM : 0 < M)
    (lam mu : Nat → Int)
    (hrel : ∀ y : Nat, 1 ≤ y → y ≤ M →
      let b0 := p / M + 1
      let r := Nat.sqrt p + 1 - b0
      (p : Int) ∣
        (sumIntRange r (fun i => lam i * hypStep p (b0 + i) y) +
         sumIntRange r (fun i => mu i * hypStep p (p / (b0 + i) + 1) y))) :
    let b0 := p / M + 1
    let r := Nat.sqrt p + 1 - b0
    (∀ i, i < r → (p : Int) ∣ lam i) ∧ (∀ i, i < r → (p : Int) ∣ mu i) := by
  intro b0 r
  -- Step 1: Prove `∀ i < r, (p : Int) ∣ mu i` by descending induction from `r - 1` down to `0`!
  -- Evaluating at column `y = b0 + j` (`j < r`):
  --   * All `lam i` terms are `0` since `b0 + i ≤ √p` and `b0 + j ≤ √p` (`hypStep_small_block_zero`)!
  --   * All `mu i` terms with `i > j` are `0` since `b0 + j < b0 + i ≤ √p` (`hypStep_strict_lower_zero`)!
  --   * The `i = j` term has `hypStep p (p/(b0+j)+1) (b0+j) = 1` (`hypStep_diag_one`)!
  -- Wait: for `i < j`, `hypStep` can be `1`, so use STRONG ASCENDING induction on `j = 0, 1, ..., r - 1`!
  -- Let's check: at `y = b0 + j`:
  --   * `i > j` => `b0 + j < b0 + i ≤ √p` => `hypStep p (a(b0+i)) (b0+j) = 0`!
  --   * `i = j` => `hypStep = 1`!
  --   * `i < j` => ALREADY proved `(p : Int) ∣ mu i` by strong ascending induction!
  -- YES!! Strong ascending induction on `j` kills ALL `mu j` cleanly!
  have hmu : ∀ j, j < r → (p : Int) ∣ mu j := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      have hb_lo : p / M + 1 ≤ b0 + j := by dsimp only [b0]; omega
      have hb_hi : b0 + j ≤ Nat.sqrt p := by dsimp only [b0, r] at hj ⊢; omega
      have hbd := hypBlock_bounds hM hb_lo hb_hi
      have hcol := hrel (b0 + j) hbd.1 hbd.2.1
      dsimp only at hcol
      change (p : Int) ∣
        (sumIntRange r (fun i => lam i * hypStep p (b0 + i) (b0 + j)) +
         sumIntRange r (fun i => mu i * hypStep p (p / (b0 + i) + 1) (b0 + j))) at hcol
      -- First sum (lam) vanishes identically on column `b0 + j`:
      have hlam0 : sumIntRange r (fun i => lam i * hypStep p (b0 + i) (b0 + j)) = 0 := by
        rw [sumIntRange_congr (g := fun _ => 0) (fun i hi => by
          have hi_hi : b0 + i ≤ Nat.sqrt p := by dsimp only [b0, r] at hi ⊢; omega
          rw [hypStep_small_block_zero hi_hi hb_hi]; simp), sumIntRange_zero]
      rw [hlam0, Int.zero_add] at hcol
      -- In the `mu` sum, split off the `i = j` term (`mu j * 1 = mu j`):
      -- All `i > j` are `0`, all `i < j` are divisible by `p` by `ih`!
      have hdiff : sumIntRange r (fun i => mu i * hypStep p (p / (b0 + i) + 1) (b0 + j)) - mu j =
          sumIntRange r (fun i => if i = j then 0 else mu i * hypStep p (p / (b0 + i) + 1) (b0 + j)) := by
        have hdiag : mu j * hypStep p (p / (b0 + j) + 1) (b0 + j) = mu j := by
          rw [hypStep_diag_one hbd.1]; omega
        -- Prove general `sum f - f j = sum (if i = j then 0 else f i)`
        have hsub : ∀ (k : Nat) (f : Nat → Int), j < k →
            sumIntRange k f - f j = sumIntRange k (fun i => if i = j then 0 else f i) := by
          intro k f hjk
          induction k with
          | zero => omega
          | succ k ihk =>
            simp only [sumIntRange]
            by_cases heq : k = j
            · subst heq
              simp only [↓reduceIte]
              have hsame : sumIntRange k f = sumIntRange k (fun i => if i = k then 0 else f i) :=
                sumIntRange_congr fun i hi => by
                  have hne : i ≠ k := by omega
                  simp only [hne, ↓reduceIte]
              rw [hsame]; omega
            · simp only [heq, ↓reduceIte]
              have hlt : j < k := by omega
              have h1 := ihk hlt
              omega
        have hs := hsub r (fun i => mu i * hypStep p (p / (b0 + i) + 1) (b0 + j)) hj
        rw [hdiag] at hs
        exact hs
      have hrest_dvd : (p : Int) ∣
          sumIntRange r (fun i => if i = j then 0 else mu i * hypStep p (p / (b0 + i) + 1) (b0 + j)) := by
        apply sumIntRange_dvd
        intro i hi
        by_cases heq : i = j
        · simp only [heq, ↓reduceIte]; exact Int.dvd_zero _
        · simp only [heq, ↓reduceIte]
          by_cases hlt : i < j
          · exact Int.dvd_mul_of_dvd_left (ih i hlt (by omega))
          · have hgt : j < i := by omega
            have hi_hi : b0 + i ≤ Nat.sqrt p := by dsimp only [b0, r] at hi ⊢; omega
            rw [hypStep_strict_lower_zero hi_hi (by omega)]
            simp only [Int.mul_zero]; exact Int.dvd_zero _
      rw [← hdiff] at hrest_dvd
      have hmuj : mu j = sumIntRange r (fun i => mu i * hypStep p (p / (b0 + i) + 1) (b0 + j)) -
          (sumIntRange r (fun i => mu i * hypStep p (p / (b0 + i) + 1) (b0 + j)) - mu j) := by omega
      rw [hmuj]
      exact Int.dvd_sub hcol hrest_dvd
  -- Step 2: Now that EVERY `mu i` is divisible by `p`, evaluate at column `y = a(b0 + j) = p/(b0+j) + 1`!
  -- By symmetry `hypStep p (b0 + i) (a(b0 + j)) = hypStep p (a(b0 + j)) (b0 + i)`:
  --   * For `i < j`: `b0 + i < b0 + j ≤ √p` => `hypStep = 0`!
  --   * For `i = j`: `hypStep = 1`!
  --   * For `i > j`: ALREADY proved `(p : Int) ∣ lam i` by DESCENDING induction (`t = r - 1 - j`)!
  have hlam : ∀ j, j < r → (p : Int) ∣ lam j := by
    -- Strong induction on `t := r - 1 - j`!
    have hdesc : ∀ t : Nat, ∀ j : Nat, j < r → r - 1 - j = t → (p : Int) ∣ lam j := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t iht =>
        intro j hj ht
        have hb_lo : p / M + 1 ≤ b0 + j := by dsimp only [b0]; omega
        have hb_hi : b0 + j ≤ Nat.sqrt p := by dsimp only [b0, r] at hj ⊢; omega
        have hbd := hypBlock_bounds hM hb_lo hb_hi
        let y := p / (b0 + j) + 1
        have hy1 : 1 ≤ y := by dsimp only [y]; omega
        have hyM : y ≤ M := hbd.2.2.2
        have hcol := hrel y hy1 hyM
        dsimp only at hcol
        change (p : Int) ∣
          (sumIntRange r (fun i => lam i * hypStep p (b0 + i) y) +
           sumIntRange r (fun i => mu i * hypStep p (p / (b0 + i) + 1) y)) at hcol
        have hmu_sum_dvd : (p : Int) ∣ sumIntRange r (fun i => mu i * hypStep p (p / (b0 + i) + 1) y) :=
          sumIntRange_dvd fun i hi => Int.dvd_mul_of_dvd_left (hmu i hi)
        have hlam_sum_dvd : (p : Int) ∣ sumIntRange r (fun i => lam i * hypStep p (b0 + i) y) := by
          have heq : sumIntRange r (fun i => lam i * hypStep p (b0 + i) y) =
              (sumIntRange r (fun i => lam i * hypStep p (b0 + i) y) +
               sumIntRange r (fun i => mu i * hypStep p (p / (b0 + i) + 1) y)) -
              sumIntRange r (fun i => mu i * hypStep p (p / (b0 + i) + 1) y) := by omega
          rw [heq]; exact Int.dvd_sub hcol hmu_sum_dvd
        have hdiag : lam j * hypStep p (b0 + j) y = lam j := by
          dsimp only [y]; rw [hypStep_symm, hypStep_diag_one hbd.1]; omega
        have hsub : ∀ (k : Nat) (f : Nat → Int), j < k →
            sumIntRange k f - f j = sumIntRange k (fun i => if i = j then 0 else f i) := by
          intro k f hjk
          induction k with
          | zero => omega
          | succ k ihk =>
            simp only [sumIntRange]
            by_cases heq : k = j
            · subst heq
              simp only [↓reduceIte]
              have hsame : sumIntRange k f = sumIntRange k (fun i => if i = k then 0 else f i) :=
                sumIntRange_congr fun i hi => by
                  have hne : i ≠ k := by omega
                  simp only [hne, ↓reduceIte]
              rw [hsame]; omega
            · simp only [heq, ↓reduceIte]
              have h1 := ihk (by omega)
              omega
        have hdiff := hsub r (fun i => lam i * hypStep p (b0 + i) y) hj
        rw [hdiag] at hdiff
        have hrest_dvd : (p : Int) ∣
            sumIntRange r (fun i => if i = j then 0 else lam i * hypStep p (b0 + i) y) := by
          apply sumIntRange_dvd
          intro i hi
          by_cases heq : i = j
          · simp only [heq, ↓reduceIte]; exact Int.dvd_zero _
          · simp only [heq, ↓reduceIte]
            by_cases hlt : i < j
            · dsimp only [y]
              rw [hypStep_symm, hypStep_strict_lower_zero hb_hi (by omega)]
              simp only [Int.mul_zero]; exact Int.dvd_zero _
            · have hgt : j < i := by omega
              have hti : r - 1 - i < t := by omega
              exact Int.dvd_mul_of_dvd_left (iht (r - 1 - i) hti i hi rfl)
        rw [← hdiff] at hrest_dvd
        have hlamj : lam j = sumIntRange r (fun i => lam i * hypStep p (b0 + i) y) -
            (sumIntRange r (fun i => lam i * hypStep p (b0 + i) y) - lam j) := by omega
        rw [hlamj]
        exact Int.dvd_sub hlam_sum_dvd hrest_dvd
    intro j hj
    exact hdesc (r - 1 - j) j hj rfl
  exact ⟨hlam, hmu⟩

/-- **Theorem 26.3c (Explicit Linear-in-`M` Rank Floor `2 * r ≥ M / 4 - 2` on the Bulk Prime Window)**:
    For EVERY `M ≥ 8` and EVERY `p` in the bulk window `9 * M^2 ≤ 16 * p` and `8 * p ≤ 5 * M^2`:
    1. `M * M < 2 * p` (so Theorem 26.1e applies: the `p⁻¹` polar matrix of `H_{ab-1}` IS `T^(p)`!);
    2. `M ≤ 4 * (2 * (Nat.sqrt p + 1 - (p / M + 1))) + 8` — certifying `rank_{𝔽_p}(T^(p)) ≥ M / 4 - 2`
       uniformly across EVERY prime `p ∈ [9 M^2 / 16, 5 M^2 / 8]`! -/
theorem hypStep_rank_linear_in_M {M p : Nat} (hM : 8 ≤ M)
    (hlo : 9 * (M * M) ≤ 16 * p) (hhi : 8 * p ≤ 5 * (M * M)) :
    M * M < 2 * p ∧ M ≤ 4 * (2 * (Nat.sqrt p + 1 - (p / M + 1))) + 8 := by
  have hMpos : 0 < M := by omega
  have hM2_2p : M * M < 2 * p := by
    have : 9 * (M * M) < 16 * (M * M) := by
      have : 0 < M * M := Nat.mul_pos hMpos hMpos
      omega
    omega
  -- Show `3 * M / 4 ≤ Nat.sqrt p`: `(3 * M / 4)^2 ≤ 9 * M^2 / 16 ≤ p`!
  have hsqrt_lo : 3 * M / 4 ≤ Nat.sqrt p := by
    have h4 : 4 * (3 * M / 4) ≤ 3 * M := Nat.mul_div_le (3 * M) 4
    have hsq16 : 16 * ((3 * M / 4) * (3 * M / 4)) ≤ 9 * (M * M) := by
      have h1 : (4 * (3 * M / 4)) * (4 * (3 * M / 4)) ≤ (3 * M) * (3 * M) :=
        Nat.mul_le_mul h4 h4
      have h2 : (4 * (3 * M / 4)) * (4 * (3 * M / 4)) = 16 * ((3 * M / 4) * (3 * M / 4)) := by grind
      have h3 : (3 * M) * (3 * M) = 9 * (M * M) := by grind
      omega
    have hsq : (3 * M / 4) * (3 * M / 4) ≤ p := by omega
    by_cases h : 3 * M / 4 ≤ Nat.sqrt p
    · exact h
    · exfalso
      have hlt : Nat.sqrt p + 1 ≤ 3 * M / 4 := by omega
      have hmul := Nat.mul_le_mul hlt hlt
      have hgt : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := Nat.lt_succ_sqrt p
      omega
  -- Show `p / M ≤ 5 * M / 8`: `8 * M * (p / M) ≤ 8 * p ≤ 5 * M * M`, so `8 * (p / M) ≤ 5 * M`!
  have hdiv_hi : p / M ≤ 5 * M / 8 := by
    have h1 : M * (p / M) ≤ p := Nat.mul_div_le p M
    have h2 : M * (8 * (p / M)) ≤ M * (5 * M) := by
      have : M * (8 * (p / M)) = 8 * (M * (p / M)) := by grind
      have : M * (5 * M) = 5 * (M * M) := by grind
      omega
    have h3 : 8 * (p / M) ≤ 5 * M := Nat.le_of_mul_le_mul_left h2 hMpos
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 8)).mpr (by omega)
  exact ⟨hM2_2p, by omega⟩


/-! ### Section 3: Universal Quadratic Degree Lower Bound for Cyclotomic LCM `D_N(q) = ∏_{d=2}^N Φ_d(q)` -/

/-- Count of `1 ≤ a ≤ n` with `Nat.gcd a n = 1` (Euler's totient `φ(n)`). -/
def countCoprime (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countCoprime n k + if Nat.gcd (k + 1) n = 1 then 1 else 0

def totient (n : Nat) : Nat := countCoprime n n

/-- Partial sum `Φ(N) = ∑_{d=1}^N φ(d)` (so `deg(∏_{d=2}^N Φ_d(q)) = Φ(N) - 1`). -/
def totientSum : Nat → Nat
  | 0 => 0
  | n + 1 => totientSum n + totient (n + 1)

/-- Divisor sum `∑_{d=1}^k (if d ∣ k then φ(d) else 0)`. -/
def sumDivTotient (k : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => sumDivTotient k d + if (d + 1) ∣ k then totient (d + 1) else 0

/-- Natural-number sum `∑_{i=1}^n f i`. -/
def sumNat1 (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat1 f n + f (n + 1)

private theorem sumNat1_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, 1 ≤ i → i ≤ n → f i = g i) :
    sumNat1 f n = sumNat1 g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat1]
    rw [ih (fun i hi1 hin => h i hi1 (by omega)), h (n + 1) (by omega) (by omega)]

private theorem sumNat1_zero (n : Nat) : sumNat1 (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat1, ih]

private theorem sumNat1_add (f g : Nat → Nat) (n : Nat) :
    sumNat1 (fun i => f i + g i) n = sumNat1 f n + sumNat1 g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat1, ih]; omega

private theorem sumNat1_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumNat1 (fun i => sumNat1 (fun j => f i j) n) m =
    sumNat1 (fun j => sumNat1 (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [sumNat1]
    exact (sumNat1_zero n).symm
  | succ m ih =>
    simp only [sumNat1]
    rw [ih, ← sumNat1_add]

private theorem sumNat1_id_mul_two (n : Nat) :
    2 * sumNat1 (fun k => k) n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat1]; grind

/-- Count of `1 ≤ a ≤ bound` with `Nat.gcd a k = g`. -/
def countWithGcd (k g : Nat) : Nat → Nat
  | 0 => 0
  | a + 1 => countWithGcd k g a + if Nat.gcd (a + 1) k = g then 1 else 0

private theorem countWithGcd_add_nonmult {k g base r : Nat} (hr : r < g) :
    countWithGcd k g (base * g + r) = countWithGcd k g (base * g) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : base * g + (r + 1) = (base * g + r) + 1 := by omega
    rw [hstep, countWithGcd, ← hstep]
    have hnot : Nat.gcd (base * g + (r + 1)) k ≠ g := by
      intro heq
      have hdvd : g ∣ (base * g + (r + 1)) := by
        have h := Nat.gcd_dvd_left (base * g + (r + 1)) k
        rwa [heq] at h
      have hmod : (base * g + (r + 1)) % g = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hmod2 : (base * g + (r + 1)) % g = r + 1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [hnot, ↓reduceIte, Nat.add_zero]
    exact ih (by omega)

private theorem countWithGcd_eq_countCoprime {k d m : Nat}
    (hk : 0 < k) (_hd : 0 < d) (hdk : d ∣ k) :
    countWithGcd k (k / d) (m * (k / d)) = countCoprime d m := by
  let g := k / d
  have hdg : d * g = k := Nat.mul_div_cancel' hdk
  have hg : 0 < g := Nat.pos_of_ne_zero fun hg0 => by
    rw [hg0, Nat.mul_zero] at hdg; omega
  change countWithGcd k g (m * g) = countCoprime d m
  induction m with
  | zero => simp [countWithGcd, countCoprime]
  | succ m ih =>
    have hstep : (m + 1) * g = (m * g + (g - 1)) + 1 := by
      have : (m + 1) * g = m * g + g := Nat.succ_mul m g
      omega
    rw [hstep, countWithGcd, countWithGcd_add_nonmult (by omega : g - 1 < g), ih, countCoprime]
    have hmul_eq : m * g + (g - 1) + 1 = (m + 1) * g := by omega
    rw [hmul_eq]
    have hgcd_eq : Nat.gcd ((m + 1) * g) k = Nat.gcd (m + 1) d * g := by
      rw [← hdg, Nat.gcd_mul_right]
    rw [hgcd_eq]
    have hiff : (Nat.gcd (m + 1) d * g = g) ↔ (Nat.gcd (m + 1) d = 1) := by
      constructor
      · intro h
        have h1 : Nat.gcd (m + 1) d * g = 1 * g := by simpa [Nat.one_mul] using h
        exact Nat.eq_of_mul_eq_mul_right hg h1
      · intro h; rw [h, Nat.one_mul]
    by_cases h1 : Nat.gcd (m + 1) d = 1
    · simp only [h1, Nat.one_mul, ↓reduceIte]
    · have h2 : ¬ (Nat.gcd (m + 1) d * g = g) := fun h => h1 (hiff.mp h)
      simp only [h2, h1, ↓reduceIte]

private theorem countWithGcd_eq_sumNat1 (k g n : Nat) :
    countWithGcd k g n = sumNat1 (fun a => if Nat.gcd a k = g then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countWithGcd, sumNat1, ih]

/-- **Theorem 26.4a (Gauss's Totient Divisor-Sum Identity `∑_{d ∣ k} φ(d) = k` in pure `Init`)**. -/
theorem sum_divisors_totient_eq {k : Nat} (hk : 0 < k) :
    sumNat1 (fun d => if d ∣ k then totient d else 0) k = k := by
  -- For every `d ∈ [1, k]`, `(if d ∣ k then totient d else 0) = sumNat1 (fun a => if k / gcd a k = d then 1 else 0) k`!
  have hterm : ∀ d, 1 ≤ d → d ≤ k →
      (if d ∣ k then totient d else 0) =
        sumNat1 (fun a => if k / Nat.gcd a k = d then 1 else 0) k := by
    intro d hd1 hdk_le
    by_cases hdk : d ∣ k
    · simp only [hdk, ↓reduceIte]
      have hdg : d * (k / d) = k := Nat.mul_div_cancel' hdk
      have hcnt := countWithGcd_eq_countCoprime (m := d) hk hd1 hdk
      rw [hdg] at hcnt
      unfold totient
      rw [← hcnt, countWithGcd_eq_sumNat1]
      apply sumNat1_congr
      intro a ha1 hak
      have hgk_dvd : Nat.gcd a k ∣ k := Nat.gcd_dvd_right a k
      have hgk_pos : 0 < Nat.gcd a k := Nat.gcd_pos_of_pos_left k ha1
      have hiff : (Nat.gcd a k = k / d) ↔ (k / Nat.gcd a k = d) := by
        constructor
        · intro heq
          rw [heq]
          have h1 : (k / d) * d = k := by rw [Nat.mul_comm]; exact hdg
          have hg_pos : 0 < k / d := by rw [← heq]; exact hgk_pos
          calc k / (k / d) = ((k / d) * d) / (k / d) := by rw [h1]
            _ = d := Nat.mul_div_right d hg_pos
        · intro heq
          have h1 : Nat.gcd a k * (k / Nat.gcd a k) = k := Nat.mul_div_cancel' hgk_dvd
          rw [heq, Nat.mul_comm] at h1
          exact Nat.eq_of_mul_eq_mul_left hd1 (by rw [h1, hdg])
      by_cases h1 : Nat.gcd a k = k / d
      · have h2 : k / Nat.gcd a k = d := hiff.mp h1
        have hL : (if Nat.gcd a k = k / d then 1 else 0) = 1 := by simp [h1]
        have hR : (if k / Nat.gcd a k = d then 1 else 0) = 1 := by simp [h2]
        rw [hL, hR]
      · have h2 : ¬ (k / Nat.gcd a k = d) := fun h => h1 (hiff.mpr h)
        have hL : (if Nat.gcd a k = k / d then 1 else 0) = 0 := by simp [h1]
        have hR : (if k / Nat.gcd a k = d then 1 else 0) = 0 := by simp [h2]
        rw [hL, hR]
    · simp only [hdk, ↓reduceIte]
      symm
      rw [sumNat1_congr (g := fun _ => 0) (fun a ha1 hak => by
        have hne : k / Nat.gcd a k ≠ d := by
          intro heq
          have hgk_dvd : Nat.gcd a k ∣ k := Nat.gcd_dvd_right a k
          have hmul : Nat.gcd a k * (k / Nat.gcd a k) = k := Nat.mul_div_cancel' hgk_dvd
          rw [heq] at hmul
          exact hdk ⟨Nat.gcd a k, by rw [Nat.mul_comm]; exact hmul.symm⟩
        simp only [hne, ↓reduceIte]), sumNat1_zero]
  rw [sumNat1_congr hterm, sumNat1_swap]
  have hinner : ∀ a, 1 ≤ a → a ≤ k →
      sumNat1 (fun d => if k / Nat.gcd a k = d then 1 else 0) k = 1 := by
    intro a ha1 hak
    have hgk_pos : 0 < Nat.gcd a k := Nat.gcd_pos_of_pos_left k ha1
    have hgk_le : Nat.gcd a k ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_right a k)
    have hq1 : 1 ≤ k / Nat.gcd a k := (Nat.le_div_iff_mul_le hgk_pos).mpr (by omega)
    have hqk : k / Nat.gcd a k ≤ k := Nat.div_le_self k (Nat.gcd a k)
    have hind : ∀ (n v : Nat), 1 ≤ v → v ≤ n →
        sumNat1 (fun d => if v = d then 1 else 0) n = 1 := by
      intro n v hv1 hvn
      induction n with
      | zero => omega
      | succ n ihn =>
        simp only [sumNat1]
        by_cases heq : v = n + 1
        · have hz : sumNat1 (fun d => if v = d then 1 else 0) n = 0 := by
            rw [sumNat1_congr (g := fun _ => 0) (fun d hd1 hdn => by
              have hne : v ≠ d := by omega
              simp only [hne, ↓reduceIte]), sumNat1_zero]
          rw [hz, Nat.zero_add]
          simp [heq]
        · simp only [heq, ↓reduceIte, Nat.add_zero]
          exact ihn (by omega)
    exact hind k (k / Nat.gcd a k) hq1 hqk
  rw [sumNat1_congr hinner]
  clear hterm hinner hk
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumNat1, ih]

/-- `countCoprime n k ≤ k` for all `n, k`. -/
private theorem countCoprime_le (n k : Nat) : countCoprime n k ≤ k := by
  induction k with
  | zero => simp [countCoprime]
  | succ k ih => unfold countCoprime; split <;> omega

/-- For `d ≥ 2`, `totient d ≤ d - 1` (since `gcd d d = d ≠ 1`). -/
theorem totient_le_pred {d : Nat} (hd : 2 ≤ d) : totient d ≤ d - 1 := by
  unfold totient
  cases d with
  | zero => omega
  | succ d' =>
    simp only [countCoprime]
    have hgcd : Nat.gcd (d' + 1) (d' + 1) = d' + 1 := Nat.gcd_self (d' + 1)
    have hne : Nat.gcd (d' + 1) (d' + 1) ≠ 1 := by rw [hgcd]; omega
    simp only [hne, ↓reduceIte, Nat.add_zero]
    have := countCoprime_le (d' + 1) d'
    omega

/-- **Theorem 26.4b (Elementary Upper Bound `2 * Φ(m) ≤ m^2` for ALL `m ≥ 2`)**. -/
theorem totientSum_le_half_sq {m : Nat} (hm : 2 ≤ m) :
    2 * totientSum m ≤ m * m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m < 2
    · have hm1 : m = 1 := by omega
      subst hm1
      decide
    · have ih' := ih (by omega)
      simp only [totientSum]
      have hphi := totient_le_pred (d := m + 1) (by omega)
      have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by grind
      omega

private theorem totientSum_eq_sumNat1 (N : Nat) :
    totientSum N = sumNat1 totient N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [totientSum, sumNat1, ih]

private theorem sum_div_indicator_eq_div (N d : Nat) (hd : 1 ≤ d) :
    sumNat1 (fun k => if d ∣ k then 1 else 0) N = N / d := by
  induction N with
  | zero => simp [sumNat1]
  | succ N ih =>
    simp only [sumNat1, ih]
    by_cases hdiv : d ∣ (N + 1)
    · simp only [hdiv, ↓reduceIte]
      rcases hdiv with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q' =>
        have hq1 : (N + 1) / d = q' + 1 := by rw [hq, Nat.mul_div_right _ hd]
        have hq0 : N / d = q' := by
          have hN : N = d * q' + (d - 1) := by
            have : d * (q' + 1) = d * q' + d := Nat.mul_succ d q'
            omega
          rw [hN, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega)]; omega
        omega
    · simp only [hdiv, ↓reduceIte, Nat.add_zero]
      have hmod_ne : (N + 1) % d ≠ 0 := fun hm => hdiv (Nat.dvd_of_mod_eq_zero hm)
      have hlt : N % d + 1 < d := by
        have hm := Nat.mod_lt N hd
        by_cases heq : N % d + 1 = d
        · exfalso
          have h1 : (N + 1) % d = (N % d + 1) % d := by
            have hL := Nat.add_mod N 1 d
            have hR := Nat.add_mod (N % d) 1 d
            rw [Nat.mod_mod] at hR
            omega
          rw [heq, Nat.mod_self] at h1
          exact hmod_ne h1
        · omega
      have hde : N = d * (N / d) + N % d := (Nat.div_add_mod N d).symm
      have hN1 : N + 1 = d * (N / d) + (N % d + 1) := by omega
      rw [hN1, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt]; omega

private theorem sumNat1_mul_const (n : Nat) (f : Nat → Nat) (c : Nat) :
    sumNat1 (fun i => c * f i) n = c * sumNat1 f n := by
  induction n with
  | zero => simp [sumNat1]
  | succ n ih => simp only [sumNat1, ih, Nat.mul_add]

private theorem sumNat1_le_of_le {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, 1 ≤ i → i ≤ n → f i ≤ g i) :
    sumNat1 f n ≤ sumNat1 g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumNat1]
    exact Nat.add_le_add (ih (fun i h1 h2 => h i h1 (by omega))) (h (n + 1) (by omega) (by omega))

private theorem sum_totient_div_eq_sum_totientSum (N : Nat) :
    sumNat1 (fun d => totient d * (N / d)) N =
    sumNat1 (fun j => totientSum (N / j)) N := by
  -- Express both sides as `sumNat1 (fun d => sumNat1 (fun j => if j * d ≤ N then totient d else 0) N) N`!
  have hL : sumNat1 (fun d => totient d * (N / d)) N =
      sumNat1 (fun d => sumNat1 (fun j => if j * d ≤ N then totient d else 0) N) N := by
    apply sumNat1_congr
    intro d hd1 hdN
    have hcnt : ∀ m, sumNat1 (fun j => if j * d ≤ N then totient d else 0) m =
        totient d * min m (N / d) := by
      intro m
      induction m with
      | zero => simp [sumNat1]
      | succ m ihm =>
        simp only [sumNat1, ihm]
        have hiff : ((m + 1) * d ≤ N) ↔ (m + 1 ≤ N / d) :=
          (Nat.le_div_iff_mul_le hd1).symm
        by_cases h1 : (m + 1) * d ≤ N
        · have h2 := hiff.mp h1
          simp only [h1, ↓reduceIte]
          have hm1 : min m (N / d) = m := Nat.min_eq_left (by omega)
          have hm2 : min (m + 1) (N / d) = m + 1 := Nat.min_eq_left h2
          rw [hm1, hm2, Nat.mul_succ]
        · have h2 : ¬ (m + 1 ≤ N / d) := fun h => h1 (hiff.mpr h)
          simp only [h1, ↓reduceIte, Nat.add_zero]
          have hm1 : min m (N / d) = N / d := Nat.min_eq_right (by omega)
          have hm2 : min (m + 1) (N / d) = N / d := Nat.min_eq_right (by omega)
          rw [hm1, hm2]
    rw [hcnt N, Nat.min_eq_right (Nat.div_le_self N d)]
  have hR : sumNat1 (fun j => totientSum (N / j)) N =
      sumNat1 (fun j => sumNat1 (fun d => if j * d ≤ N then totient d else 0) N) N := by
    apply sumNat1_congr
    intro j hj1 hjN
    rw [totientSum_eq_sumNat1]
    have hcnt : ∀ m, sumNat1 (fun d => if j * d ≤ N then totient d else 0) m =
        sumNat1 totient (min m (N / j)) := by
      intro m
      induction m with
      | zero => simp [sumNat1]
      | succ m ihm =>
        simp only [sumNat1, ihm]
        have hiff : (j * (m + 1) ≤ N) ↔ (m + 1 ≤ N / j) := by
          rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hj1).symm
        by_cases h1 : j * (m + 1) ≤ N
        · have h2 := hiff.mp h1
          simp only [h1, ↓reduceIte]
          have hm1 : min m (N / j) = m := Nat.min_eq_left (by omega)
          have hm2 : min (m + 1) (N / j) = m + 1 := Nat.min_eq_left h2
          rw [hm1, hm2, sumNat1]
        · have h2 : ¬ (m + 1 ≤ N / j) := fun h => h1 (hiff.mpr h)
          simp only [h1, ↓reduceIte, Nat.add_zero]
          have hm1 : min m (N / j) = N / j := Nat.min_eq_right (by omega)
          have hm2 : min (m + 1) (N / j) = N / j := Nat.min_eq_right (by omega)
          rw [hm1, hm2]
    rw [hcnt N, Nat.min_eq_right (Nat.div_le_self N j)]
  rw [hL, hR, sumNat1_swap]

/-- Exact Möbius-free totient-sum identity: `2 * ∑_{j=1}^N Φ(N / j) = N * (N + 1)`! -/
theorem sum_totientSum_div_eq_tri (N : Nat) :
    2 * sumNat1 (fun j => totientSum (N / j)) N = N * (N + 1) := by
  rw [← sum_totient_div_eq_sum_totientSum]
  have hswap : sumNat1 (fun d => totient d * (N / d)) N = sumNat1 (fun k => k) N := by
    have h1 : sumNat1 (fun d => totient d * (N / d)) N =
        sumNat1 (fun d => sumNat1 (fun k => if d ∣ k then totient d else 0) N) N := by
      apply sumNat1_congr
      intro d hd1 hdN
      rw [← sum_div_indicator_eq_div N d hd1, ← sumNat1_mul_const]
      apply sumNat1_congr
      intro k _ _
      split <;> simp
    rw [h1, sumNat1_swap]
    apply sumNat1_congr
    intro k hk1 hkN
    have hsplit : sumNat1 (fun d => if d ∣ k then totient d else 0) N =
        sumNat1 (fun d => if d ∣ k then totient d else 0) k := by
      have hgen : ∀ t, sumNat1 (fun d => if d ∣ k then totient d else 0) (k + t) =
          sumNat1 (fun d => if d ∣ k then totient d else 0) k := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht =>
          have hidx : k + (t + 1) = (k + t) + 1 := by omega
          rw [hidx, sumNat1, iht]
          have hnd : ¬ ((k + t + 1) ∣ k) := fun hd => by
            have := Nat.le_of_dvd hk1 hd; omega
          simp only [hnd, ↓reduceIte, Nat.add_zero]
      have hN : N = k + (N - k) := by omega
      rw [hN]; exact hgen (N - k)
    rw [hsplit]
    exact sum_divisors_totient_eq hk1
  rw [hswap]
  exact sumNat1_id_mul_two N

/-- Exact telescoping rational sum `∑_{j=3}^K 1/(j*(j-1)) = 1/2 - 1/K` for `K ≥ 2`. -/
private def sumRatFrom3 (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => if n + 1 < 3 then 0 else sumRatFrom3 f n + f (n + 1)

private theorem sumRatFrom3_telescope {K : Nat} (hK : 2 ≤ K) :
    sumRatFrom3 (fun j => (1 : Rat) / (((j - 1 : Nat) : Rat) * (j : Rat))) K =
      (1 : Rat) / 2 - (1 : Rat) / (K : Rat) := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hK2 : K < 2
    · have hK1 : K = 1 := by omega
      subst hK1
      simp only [sumRatFrom3]; grind
    · have ih' := ih (by omega)
      have hge3 : ¬ (K + 1 < 3) := by omega
      simp only [sumRatFrom3, hge3, ↓reduceIte, ih']
      have hKpos : (K : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
      have hK1pos : ((K + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos K)
      have hsub : K + 1 - 1 = K := by omega
      rw [hsub]
      push_cast at hK1pos ⊢
      grind

private theorem rat_natCast_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  have h1 : (a : Int) ≤ (b : Int) := Int.ofNat_le.mpr h
  exact_mod_cast h1

private theorem sumRatFrom3_le {K : Nat} {f g : Nat → Rat}
    (h : ∀ j, 3 ≤ j → j ≤ K → f j ≤ g j) :
    sumRatFrom3 f K ≤ sumRatFrom3 g K := by
  induction K with
  | zero => exact Rat.le_refl
  | succ K ih =>
    by_cases hlt : K + 1 < 3
    · simp only [sumRatFrom3, hlt, ↓reduceIte]; exact Rat.le_refl
    · simp only [sumRatFrom3, hlt, ↓reduceIte]
      have h1 := ih (fun j hj3 hjK => h j hj3 (by omega))
      have h2 := h (K + 1) (by omega) (by omega)
      grind

private theorem sumNat1_split_from3 {N : Nat} (hN : 2 ≤ N) (f : Nat → Nat) :
    ((sumNat1 f N : Nat) : Rat) =
      (f 1 : Rat) + (f 2 : Rat) + sumRatFrom3 (fun j => (f j : Rat)) N := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hN2 : N < 2
    · have hN1 : N = 1 := by omega
      subst hN1
      simp only [sumNat1, sumRatFrom3]
      push_cast; grind
    · have ih' := ih (by omega)
      have hge3 : ¬ (N + 1 < 3) := by omega
      simp only [sumNat1, sumRatFrom3, hge3, ↓reduceIte]
      push_cast
      rw [ih']; grind

private theorem sumRatFrom3_split {K N : Nat} (hK : 2 ≤ K) (hKN : K ≤ N) (f : Nat → Rat) :
    sumRatFrom3 f N =
      sumRatFrom3 (fun j => if j ≤ K then f j else 0) N +
      sumRatFrom3 (fun j => if j ≤ K then 0 else f j) N := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hlt : N + 1 < 3
    · simp only [sumRatFrom3, hlt, ↓reduceIte]; grind
    · by_cases hKN' : K ≤ N
      · have ih' := ih hKN'
        simp only [sumRatFrom3, hlt, ↓reduceIte, ih']
        split <;> grind
      · have heq : K = N + 1 := by omega
        subst heq
        have hA : sumRatFrom3 (fun j => if j ≤ N + 1 then f j else 0) (N + 1) = sumRatFrom3 f (N + 1) := by
          have hgen : ∀ m, m ≤ N + 1 →
              sumRatFrom3 (fun j => if j ≤ N + 1 then f j else 0) m = sumRatFrom3 f m := by
            intro m hm
            induction m with
            | zero => rfl
            | succ m ihm =>
              by_cases hltm : m + 1 < 3
              · simp only [sumRatFrom3, hltm, ↓reduceIte]
              · simp only [sumRatFrom3, hltm, ↓reduceIte, ihm (by omega)]
                have hle : m + 1 ≤ N + 1 := by omega
                simp only [hle, ↓reduceIte]
          exact hgen (N + 1) (Nat.le_refl _)
        have hB : sumRatFrom3 (fun j => if j ≤ N + 1 then 0 else f j) (N + 1) = 0 := by
          have hgen : ∀ m, m ≤ N + 1 →
              sumRatFrom3 (fun j => if j ≤ N + 1 then 0 else f j) m = 0 := by
            intro m hm
            induction m with
            | zero => rfl
            | succ m ihm =>
              by_cases hltm : m + 1 < 3
              · simp only [sumRatFrom3, hltm, ↓reduceIte]
              · simp only [sumRatFrom3, hltm, ↓reduceIte, ihm (by omega)]
                have hle : m + 1 ≤ N + 1 := by omega
                simp only [hle, ↓reduceIte]; grind
          exact hgen (N + 1) (Nat.le_refl _)
        rw [hA, hB]; grind

private theorem sumRatFrom3_const_tail {K N : Nat} (hK : 2 ≤ K) (hKN : K ≤ N) (c : Rat) :
    sumRatFrom3 (fun j => if j ≤ K then 0 else c) N = ((N - K : Nat) : Rat) * c := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hKN' : K ≤ N
    · have ih' := ih hKN'
      have hge3 : ¬ (N + 1 < 3) := by omega
      have hgt : ¬ (N + 1 ≤ K) := by omega
      simp only [sumRatFrom3, hge3, hgt, ↓reduceIte, ih']
      have hsub : N + 1 - K = (N - K) + 1 := by omega
      rw [hsub]; push_cast; grind
    · have heq : K = N + 1 := by omega
      subst heq
      have hB : ∀ m, m ≤ N + 1 → sumRatFrom3 (fun j => if j ≤ N + 1 then 0 else c) m = 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          by_cases hltm : m + 1 < 3
          · simp only [sumRatFrom3, hltm, ↓reduceIte]
          · simp only [sumRatFrom3, hltm, ↓reduceIte, ihm (by omega)]
            have hle : m + 1 ≤ N + 1 := by omega
            simp only [hle, ↓reduceIte]; grind
      rw [hB (N + 1) (Nat.le_refl _), Nat.sub_self]
      grind

private theorem sumRatFrom3_prefix_eq {K N : Nat} (hKN : K ≤ N) (f : Nat → Rat) :
    sumRatFrom3 (fun j => if j ≤ K then f j else 0) N = sumRatFrom3 f K := by
  induction N with
  | zero =>
    have : K = 0 := by omega
    subst this; rfl
  | succ N ih =>
    by_cases hKN' : K ≤ N
    · have hge3_or : N + 1 < 3 ∨ ¬ (N + 1 < 3) := Classical.em _
      by_cases hlt : N + 1 < 3
      · have hKlt : K < 3 := by omega
        simp only [sumRatFrom3, hlt, ↓reduceIte]
        cases K with
        | zero => rfl
        | succ k' =>
          have : k' + 1 < 3 := by omega
          simp only [sumRatFrom3, this, ↓reduceIte]
      · have hgt : ¬ (N + 1 ≤ K) := by omega
        simp only [sumRatFrom3, hlt, hgt, ↓reduceIte, ih hKN']; grind
    · have heq : K = N + 1 := by omega
      subst heq
      have hgen : ∀ m, m ≤ N + 1 →
          sumRatFrom3 (fun j => if j ≤ N + 1 then f j else 0) m = sumRatFrom3 f m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          by_cases hltm : m + 1 < 3
          · simp only [sumRatFrom3, hltm, ↓reduceIte]
          · simp only [sumRatFrom3, hltm, ↓reduceIte, ihm (by omega)]
            have hle : m + 1 ≤ N + 1 := by omega
            simp only [hle, ↓reduceIte]
      exact hgen (N + 1) (Nat.le_refl _)

private theorem sumRatFrom3_mul_left (c : Rat) (f : Nat → Rat) (N : Nat) :
    sumRatFrom3 (fun j => c * f j) N = c * sumRatFrom3 f N := by
  induction N with
  | zero => simp [sumRatFrom3]
  | succ N ih =>
    by_cases hlt : N + 1 < 3
    · simp only [sumRatFrom3, hlt, ↓reduceIte]; grind
    · simp only [sumRatFrom3, hlt, ↓reduceIte, ih]; grind

/-- **Theorem 26.4c (UNCONDITIONAL QUADRATIC DEGREE LOWER BOUND `N^2 ≤ 8 * Φ(N)` FOR ALL `N : Nat`)**:
    For EVERY `N : Nat`, `N * N ≤ 8 * totientSum N`!
    Since `deg(∏_{d=2}^N Φ_d(q)) = ∑_{d=2}^N φ(d) = totientSum N - 1`, this proves unconditionally
    in zero-Mathlib Lean 4 that the cyclotomic LCM `D_N(q) = lcm_{1 ≤ k ≤ N} [k]_q ∈ ℤ[q]` has
    strictly quadratic polynomial degree `deg D_N(q) ≥ N^2 / 8 - 1 = Ω(N^2)`! -/
theorem totientSum_quadratic_lower_bound (N : Nat) :
    N * N ≤ 8 * totientSum N := by
  by_cases hsmall : N < 6
  · have hcases : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · -- For `N ≥ 6`, let `K := N / 2 ≥ 3`.
    -- From `2 * ∑_{j=1}^N Φ(N/j) = N(N+1)`, multiply by 4:
    --   `4 N^2 + 4 N = 8 Φ(N) + 8 Φ(N/2) + ∑_{j=3}^K 8 Φ(N/j) + ∑_{j=K+1}^N 8 Φ(1)`.
    -- We bound:
    --   * `8 Φ(N/2) ≤ 4 (N/2)^2 ≤ N^2`;
    --   * `∑_{j=3}^K 8 Φ(N/j) ≤ 4 N^2 (1/2 - 1/K) = 2 N^2 - 4 N^2 / K ≤ 2 N^2 - 8 N` (since `2 K ≤ N`);
    --   * `∑_{j=K+1}^N 8 Φ(1) = 8 (N - K) ≤ 4 N + 4` (since `N - K ≤ (N + 1) / 2`).
    -- Total for `j ≥ 2` is `≤ 3 N^2 - 4 N + 4`, leaving `8 Φ(N) ≥ N^2 + 8 N - 4 ≥ N^2`!
    let K := N / 2
    have hK3 : 3 ≤ K := by dsimp only [K]; omega
    have hK2 : 2 ≤ K := by omega
    have hKN : K ≤ N := by dsimp only [K]; omega
    have htri := sum_totientSum_div_eq_tri N
    have htri_q : (4 : Rat) * (N : Rat) * (N : Rat) + 4 * (N : Rat) =
        8 * ((sumNat1 (fun j => totientSum (N / j)) N : Nat) : Rat) := by
      have hnat : 8 * sumNat1 (fun j => totientSum (N / j)) N = 4 * (N * (N + 1)) := by omega
      have hq : ((8 * sumNat1 (fun j => totientSum (N / j)) N : Nat) : Rat) =
          ((4 * (N * (N + 1)) : Nat) : Rat) := by rw [hnat]
      push_cast at hq; grind
    rw [sumNat1_split_from3 (by omega : 2 ≤ N)] at htri_q
    have hdiv1 : N / 1 = N := Nat.div_one N
    rw [hdiv1] at htri_q
    -- Bound term `j = 2`: `8 * Φ(K) ≤ N^2`
    have hj2 : (8 : Rat) * (totientSum K : Rat) ≤ (N : Rat) * (N : Rat) := by
      have h1 : 8 * totientSum K ≤ 4 * (K * K) := by
        have := totientSum_le_half_sq (m := K) (by omega); omega
      have h2 : 4 * (K * K) ≤ N * N := by
        have h2K : 2 * K ≤ N := by dsimp only [K]; omega
        have hmul := Nat.mul_le_mul h2K h2K
        have : (2 * K) * (2 * K) = 4 * (K * K) := by grind
        omega
      have hnat : 8 * totientSum K ≤ N * N := Nat.le_trans h1 h2
      have hq := rat_natCast_le hnat
      push_cast at hq; exact hq
    -- Split `sumRatFrom3` at `K`:
    have hsplit := sumRatFrom3_split hK2 hKN (fun j => (totientSum (N / j) : Rat))
    -- Prefix `3 ≤ j ≤ K`: `8 * Φ(N/j) ≤ 4 * N^2 / ((j-1)*j)`!
    have hpref : (8 : Rat) * sumRatFrom3 (fun j => if j ≤ K then (totientSum (N / j) : Rat) else 0) N ≤
        2 * (N : Rat) * (N : Rat) - 8 * (N : Rat) := by
      rw [sumRatFrom3_prefix_eq hKN, ← sumRatFrom3_mul_left]
      have hterm_le : ∀ j, 3 ≤ j → j ≤ K →
          (8 : Rat) * (totientSum (N / j) : Rat) ≤
            (4 * (N : Rat) * (N : Rat)) * ((1 : Rat) / (((j - 1 : Nat) : Rat) * (j : Rat))) := by
        intro j hj3 hjK
        have hNj_ge2 : 2 ≤ N / j := by
          apply (Nat.le_div_iff_mul_le (by omega : 0 < j)).mpr
          have : 2 * j ≤ 2 * K := Nat.mul_le_mul_left 2 hjK
          have : 2 * K ≤ N := by dsimp only [K]; omega
          omega
        have hphi_le : 8 * totientSum (N / j) ≤ 4 * ((N / j) * (N / j)) := by
          have := totientSum_le_half_sq hNj_ge2; omega
        have hq_le : (N / j) * (N / j) * ((j - 1) * j) ≤ N * N := by
          have h1 : j * (N / j) ≤ N := Nat.mul_div_le N j
          have h2 : (j - 1) * (N / j) ≤ j * (N / j) := Nat.mul_le_mul_right _ (by omega)
          have h3 : ((j - 1) * (N / j)) * (j * (N / j)) ≤ N * N :=
            Nat.mul_le_mul (Nat.le_trans h2 h1) h1
          have h4 : ((j - 1) * (N / j)) * (j * (N / j)) = (N / j) * (N / j) * ((j - 1) * j) := by grind
          omega
        have hnat : 8 * totientSum (N / j) * ((j - 1) * j) ≤ 4 * (N * N) := by
          have h1 := Nat.mul_le_mul_right ((j - 1) * j) hphi_le
          have h2 := Nat.mul_le_mul_left 4 hq_le
          have h3 : 4 * ((N / j) * (N / j)) * ((j - 1) * j) = 4 * ((N / j) * (N / j) * ((j - 1) * j)) := by grind
          omega
        have hq := rat_natCast_le hnat
        push_cast at hq
        have hden_pos : (0 : Rat) < ((j - 1 : Nat) : Rat) * (j : Rat) := by
          have h1 : (0 : Rat) < ((j - 1 : Nat) : Rat) := by
            have : (1 : Nat) ≤ j - 1 := by omega
            have := rat_natCast_le this; grind
          have h2 : (0 : Rat) < (j : Rat) := by
            have : (1 : Nat) ≤ j := by omega
            have := rat_natCast_le this; grind
          exact Rat.mul_pos h1 h2
        have hden_ne : ((j - 1 : Nat) : Rat) * (j : Rat) ≠ 0 := by grind
        have hinv_nn : (0 : Rat) ≤ (1 : Rat) / (((j - 1 : Nat) : Rat) * (j : Rat)) := by
          rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr hden_pos)
        have hmul := Rat.mul_le_mul_of_nonneg_right hq hinv_nn
        have hL : ((8 : Rat) * (totientSum (N / j) : Rat) * (((j - 1 : Nat) : Rat) * (j : Rat))) *
            ((1 : Rat) / (((j - 1 : Nat) : Rat) * (j : Rat))) =
            (8 : Rat) * (totientSum (N / j) : Rat) := by grind
        rw [hL] at hmul
        grind
      have hsum_le := sumRatFrom3_le hterm_le
      rw [sumRatFrom3_mul_left (4 * (N : Rat) * (N : Rat)), sumRatFrom3_telescope hK2] at hsum_le
      -- Now show `4 N^2 (1/2 - 1/K) ≤ 2 N^2 - 8 N`, i.e., `8 N ≤ 4 N^2 / K`, i.e., `2 K ≤ N`!
      have h2K : (2 : Rat) * (K : Rat) ≤ (N : Rat) := by
        have h := rat_natCast_le (show 2 * K ≤ N by dsimp only [K]; omega)
        push_cast at h; exact h
      have hK_pos : (0 : Rat) < (K : Rat) := by
        have := rat_natCast_le (show 1 ≤ K by omega); grind
      have hK_ne : (K : Rat) ≠ 0 := by grind
      have hN_nn : (0 : Rat) ≤ (N : Rat) := rat_natCast_le (Nat.zero_le N)
      have hstep1 : (8 : Rat) * (N : Rat) * (K : Rat) ≤ 4 * (N : Rat) * (N : Rat) := by
        have := Rat.mul_le_mul_of_nonneg_left h2K hN_nn
        grind
      have hstep2 : (8 : Rat) * (N : Rat) ≤ 4 * (N : Rat) * (N : Rat) * ((1 : Rat) / (K : Rat)) := by
        have hinv : (0 : Rat) ≤ (1 : Rat) / (K : Rat) := by
          rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr hK_pos)
        have hm := Rat.mul_le_mul_of_nonneg_right hstep1 hinv
        have hL : (8 : Rat) * (N : Rat) * (K : Rat) * ((1 : Rat) / (K : Rat)) = 8 * (N : Rat) := by grind
        rw [hL] at hm; exact hm
      grind
    -- Tail `K < j ≤ N`: `N / j = 1`, so `Φ(1) = 1`, contributing `8 * (N - K) ≤ 4 N + 4`!
    have htail : (8 : Rat) * sumRatFrom3 (fun j => if j ≤ K then 0 else (totientSum (N / j) : Rat)) N ≤
        4 * (N : Rat) + 4 := by
      have hle_const : sumRatFrom3 (fun j => if j ≤ K then 0 else (totientSum (N / j) : Rat)) N ≤
          sumRatFrom3 (fun j => if j ≤ K then 0 else (1 : Rat)) N := by
        apply sumRatFrom3_le
        intro j hj3 hjN
        by_cases hjk : j ≤ K
        · simp only [hjk, ↓reduceIte]; exact Rat.le_refl
        · simp only [hjk, ↓reduceIte]
          have hq1 : N / j = 1 := by
            have h1 : 1 ≤ N / j := (Nat.le_div_iff_mul_le (by omega : 0 < j)).mpr (by omega)
            have h2 : N / j < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < j)).mpr (by
              have : N < 2 * (K + 1) := by dsimp only [K]; omega
              omega)
            omega
          rw [hq1]
          have hphi1 : totientSum 1 = 1 := rfl
          rw [hphi1]; exact Rat.le_refl
      rw [sumRatFrom3_const_tail hK2 hKN 1] at hle_const
      have hNK : 8 * (N - K) ≤ 4 * N + 4 := by dsimp only [K]; omega
      have hNK_q := rat_natCast_le hNK
      push_cast at hNK_q
      grind
    -- Combine all bounds in `Rat` to obtain `(N : Rat)^2 ≤ 8 * (totientSum N : Rat)`!
    have hq_final : ((N * N : Nat) : Rat) ≤ ((8 * totientSum N : Nat) : Rat) := by
      have hN6 : ((6 : Nat) : Rat) ≤ (N : Rat) := rat_natCast_le (by omega)
      dsimp only [K] at hj2 hpref htail hsplit
      push_cast at hN6 ⊢
      rw [hsplit] at htri_q
      grind
    have hint : ((N * N : Nat) : Int) ≤ ((8 * totientSum N : Nat) : Int) := by
      exact_mod_cast hq_final
    exact Int.ofNat_le.mp hint

/-- **Corollary 26.4d (Cyclotomic LCM Degree Bound `N^2 ≤ 8 * (deg D_N(q) + 1)`)**:
    For every `N ≥ 1`, letting `cyclotomicLcmDeg N := totientSum N - 1 = ∑_{d=2}^N φ(d)`,
    we have unconditionally `N * N ≤ 8 * (cyclotomicLcmDeg N + 1)`! -/
theorem cyclotomic_lcm_deg_quadratic {N : Nat} (hN : 1 ≤ N) :
    N * N ≤ 8 * ((totientSum N - 1) + 1) := by
  have h1 : 1 ≤ totientSum N := by
    cases N with
    | zero => omega
    | succ m =>
      have hrec : ∀ k, 1 ≤ totientSum (k + 1) := by
        intro k
        induction k with
        | zero => decide
        | succ k ih =>
          have hstep : totientSum (k + 1 + 1) = totientSum (k + 1) + totient (k + 1 + 1) := rfl
          omega
      exact hrec m
  have heq : totientSum N - 1 + 1 = totientSum N := by omega
  rw [heq]
  exact totientSum_quadratic_lower_bound N

end Phase26Obstructions

end EulerGamma
