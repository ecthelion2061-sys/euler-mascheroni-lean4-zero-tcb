import EulerGamma.PrimeFreeMahler

/-!
# EulerGamma.ChebyshevLCM

Completely self-contained, zero-`sorry`, zero-custom-axiom elementary proof in pure `Nat` of
the Chebyshev-type exponential upper bound on `d_n = lcm(1, 2, ..., n)`:

  `theorem lcmUpTo_bound (n : Nat) : 4 ^ n * lcmUpTo n ≤ 15 ^ n`

(i.e. `d_n ≤ (15/4)^n` for ALL `n ∈ ℕ`).

Proof architecture (zero calculus, zero logarithms, zero Mathlib):
1. Elementary prime divisibility and `padicVal p n` (exact `p`-adic valuation on `Nat`).
2. Legendre's formula `padicVal p (fact n) = ∑_{j=1}^n (n / p^j)`.
3. Chebyshev's 6-multinomial `C6(n) = n! / ((n/2)! (n/3)! (n/6)!)` satisfies:
   - `lcmUpTo n ∣ lcmUpTo (n / 6) * C6 n` (via `e_6(x) = x - x/2 - x/3 - x/6 ≥ 1` on `1 ≤ x < 6`),
   - `(C6 n)^6 ≤ n^12 * 432^n` (via the two-step pure-`Nat` binomial bound `(3+2)^k = 5^k`, `(5+1)^m = 6^m`).
4. Strong induction on `n` with kernel-verified base `n < 103` and contraction `6635520 < 11390625 = 15^6`.
-/

namespace EulerGamma

/-! ### Section 1: Factorials, Binomials, and the Pure-`Nat` Trinomial Bound -/

/-- Factorial `n!` in `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem fact_ne_zero (n : Nat) : fact n ≠ 0 := Nat.ne_of_gt (fact_pos n)

/-- Binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h1 : choose n k = 0 := ih (k := k) (by omega)
      have h2 : choose n (k + 1) = 0 := ih (k := k + 1) (by omega)
      simp [choose, h1, h2]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [choose, ih, choose_eq_zero_of_lt (by omega : n < n + 1)]

theorem choose_mul_fact {n k : Nat} (h : k ≤ n) :
    choose n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; decide
  | succ n ih =>
    cases k with
    | zero => simp [choose, fact]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        simp [choose_self, fact]
      · have ih1 := ih (k := k) (by omega)
        have ih2 := ih (k := k + 1) (by omega)
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub]
        simp only [choose, Nat.add_mul]
        have term1 : choose n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
          simp only [fact]
          calc choose n k * ((k + 1) * fact k) * fact (n - k)
              = (k + 1) * (choose n k * fact k * fact (n - k)) := by grind
            _ = (k + 1) * fact n := by rw [ih1]
        have term2 : choose n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
          calc choose n (k + 1) * fact (k + 1) * fact (n - k)
              = choose n (k + 1) * fact (k + 1) * fact ((n - (k + 1)) + 1) := by rw [hsub2]
            _ = ((n - (k + 1)) + 1) * (choose n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by
                  simp only [fact]; grind
            _ = ((n - (k + 1)) + 1) * fact n := by rw [ih2]
            _ = (n - k) * fact n := by rw [← hsub2]
        rw [term1, term2, ← Nat.add_mul, fact]
        have hkn_sum : k + 1 + (n - k) = n + 1 := by omega
        rw [hkn_sum]

/-- Pure-`Nat` binomial term upper bound: `C(a + b, a) * x^a * y^b ≤ (x + y)^(a + b)`. -/
theorem choose_pow_le_add_pow (x y a b : Nat) :
    choose (a + b) a * x ^ a * y ^ b ≤ (x + y) ^ (a + b) := by
  suffices ∀ n k, k ≤ n → choose n k * x ^ k * y ^ (n - k) ≤ (x + y) ^ n by
    simpa [Nat.add_sub_cancel_left] using this (a + b) a (Nat.le_add_right a b)
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; simp [choose]
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [choose, Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
      exact Nat.pow_le_pow_left (Nat.le_add_left y x) (n + 1)
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        simp only [choose_self, Nat.one_mul, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
        exact Nat.pow_le_pow_left (Nat.le_add_right x y) (k + 1)
      · have ih1 := ih k (by omega)
        have ih2 := ih (k + 1) (by omega)
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        have t1 : choose n k * x ^ (k + 1) * y ^ (n - k) ≤ (x + y) ^ n * x := by
          rw [Nat.pow_succ]
          calc choose n k * (x ^ k * x) * y ^ (n - k)
              = (choose n k * x ^ k * y ^ (n - k)) * x := by grind
            _ ≤ (x + y) ^ n * x := Nat.mul_le_mul_right x ih1
        have t2 : choose n (k + 1) * x ^ (k + 1) * y ^ (n - k) ≤ (x + y) ^ n * y := by
          calc choose n (k + 1) * x ^ (k + 1) * y ^ (n - k)
              = choose n (k + 1) * x ^ (k + 1) * y ^ ((n - (k + 1)) + 1) := by rw [hsub2]
            _ = (choose n (k + 1) * x ^ (k + 1) * y ^ (n - (k + 1))) * y := by
                  rw [Nat.pow_succ]; grind
            _ ≤ (x + y) ^ n * y := Nat.mul_le_mul_right y ih2
        rw [hsub, choose, Nat.add_mul, Nat.add_mul, Nat.pow_succ (x + y) n, Nat.mul_add]
        exact Nat.add_le_add t1 t2

/-- Exact pure-`Nat` trinomial bound: `(a + b + c)! ≤ a! * b! * c! * 2^a * 3^b * 6^c`. -/
theorem trinomial_fact_bound (a b c : Nat) :
    fact (a + b + c) ≤ fact a * fact b * fact c * 2 ^ a * 3 ^ b * 6 ^ c := by
  have h1 : choose (a + b) a * 3 ^ a * 2 ^ b ≤ 5 ^ (a + b) := choose_pow_le_add_pow 3 2 a b
  have h2 : choose (a + b + c) (a + b) * 5 ^ (a + b) * 1 ^ c ≤ 6 ^ (a + b + c) :=
    choose_pow_le_add_pow 5 1 (a + b) c
  simp only [Nat.one_pow, Nat.mul_one] at h2
  have h12 : choose (a + b + c) (a + b) * (choose (a + b) a * 3 ^ a * 2 ^ b) ≤ 6 ^ (a + b + c) :=
    Nat.le_trans (Nat.mul_le_mul_left _ h1) h2
  have hmul : fact (a + b + c) * (3 ^ a * 2 ^ b) ≤
      (fact a * fact b * fact c) * 6 ^ (a + b + c) := by
    have hfac1 : choose (a + b) a * fact a * fact b = fact (a + b) := by
      simpa [Nat.add_sub_cancel_left] using choose_mul_fact (n := a + b) (k := a) (Nat.le_add_right a b)
    have hfac2 : choose (a + b + c) (a + b) * fact (a + b) * fact c = fact (a + b + c) := by
      simpa [Nat.add_sub_cancel_left] using
        choose_mul_fact (n := a + b + c) (k := a + b) (Nat.le_add_right (a + b) c)
    have hstep := Nat.mul_le_mul_left (fact a * fact b * fact c) h12
    have hlhs : fact a * fact b * fact c *
        (choose (a + b + c) (a + b) * (choose (a + b) a * 3 ^ a * 2 ^ b)) =
        fact (a + b + c) * (3 ^ a * 2 ^ b) := by
      calc fact a * fact b * fact c *
            (choose (a + b + c) (a + b) * (choose (a + b) a * 3 ^ a * 2 ^ b))
          = (choose (a + b + c) (a + b) * (choose (a + b) a * fact a * fact b) * fact c) *
              (3 ^ a * 2 ^ b) := by grind
        _ = fact (a + b + c) * (3 ^ a * 2 ^ b) := by rw [hfac1, hfac2]
    rw [hlhs] at hstep
    exact hstep
  have h6 : 6 ^ (a + b + c) = (3 ^ a * 2 ^ b) * (2 ^ a * 3 ^ b * 6 ^ c) := by
    rw [Nat.pow_add, Nat.pow_add]
    have h6a : 6 ^ a = 3 ^ a * 2 ^ a := by rw [← Nat.mul_pow]
    have h6b : 6 ^ b = 2 ^ b * 3 ^ b := by rw [← Nat.mul_pow]
    rw [h6a, h6b]
    grind
  rw [h6] at hmul
  have hpos : 0 < 3 ^ a * 2 ^ b := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hmul' : fact (a + b + c) * (3 ^ a * 2 ^ b) ≤
      (fact a * fact b * fact c * 2 ^ a * 3 ^ b * 6 ^ c) * (3 ^ a * 2 ^ b) := by
    have : fact a * fact b * fact c * (3 ^ a * 2 ^ b * (2 ^ a * 3 ^ b * 6 ^ c)) =
        fact a * fact b * fact c * 2 ^ a * 3 ^ b * 6 ^ c * (3 ^ a * 2 ^ b) := by grind
    rw [← this]; exact hmul
  exact Nat.le_of_mul_le_mul_right hmul' hpos

/-- Exact divisibility: `a! * b! * c! ∣ (a + b + c)!`. -/
theorem trinomial_fact_dvd (a b c : Nat) :
    fact a * fact b * fact c ∣ fact (a + b + c) := by
  have hfac1 : choose (a + b) a * fact a * fact b = fact (a + b) := by
    simpa [Nat.add_sub_cancel_left] using choose_mul_fact (n := a + b) (k := a) (Nat.le_add_right a b)
  have hfac2 : choose (a + b + c) (a + b) * fact (a + b) * fact c = fact (a + b + c) := by
    simpa [Nat.add_sub_cancel_left] using
      choose_mul_fact (n := a + b + c) (k := a + b) (Nat.le_add_right (a + b) c)
  refine ⟨choose (a + b + c) (a + b) * choose (a + b) a, ?_⟩
  rw [← hfac2, ← hfac1]
  grind

theorem fact_dvd_fact {m n : Nat} (h : m ≤ n) : fact m ∣ fact n := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; exact Nat.dvd_refl 1
  | succ n ih =>
    by_cases hmn : m = n + 1
    · subst hmn; exact Nat.dvd_refl _
    · exact Nat.dvd_trans (ih (by omega)) ⟨n + 1, by rw [fact, Nat.mul_comm]⟩

theorem fact_le_pow_mul_fact {m n : Nat} (h : m ≤ n) :
    fact n ≤ n ^ (n - m) * fact m := by
  suffices ∀ d, fact (m + d) ≤ (m + d) ^ d * fact m by
    have hmn : m + (n - m) = n := by omega
    simpa [hmn] using this (n - m)
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : m + (d + 1) = (m + d) + 1 := by omega
    rw [hstep, fact, Nat.pow_succ]
    have hpow : (m + d) ^ d ≤ (m + d + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    calc (m + d + 1) * fact (m + d)
        ≤ (m + d + 1) * ((m + d) ^ d * fact m) := Nat.mul_le_mul_left _ ih
      _ ≤ (m + d + 1) * ((m + d + 1) ^ d * fact m) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
      _ = (m + d + 1) ^ d * (m + d + 1) * fact m := by grind

/-- Chebyshev's 6-multinomial `C6(n) = n! / ((n/2)! (n/3)! (n/6)!)`. -/
def C6 (n : Nat) : Nat :=
  fact n / (fact (n / 2) * fact (n / 3) * fact (n / 6))

theorem C6_denom_dvd (n : Nat) :
    fact (n / 2) * fact (n / 3) * fact (n / 6) ∣ fact n := by
  have hsum : n / 2 + n / 3 + n / 6 ≤ n := by omega
  exact Nat.dvd_trans (trinomial_fact_dvd (n / 2) (n / 3) (n / 6)) (fact_dvd_fact hsum)

theorem C6_mul_denom (n : Nat) :
    C6 n * (fact (n / 2) * fact (n / 3) * fact (n / 6)) = fact n :=
  Nat.div_mul_cancel (C6_denom_dvd n)

theorem C6_pos (n : Nat) : 0 < C6 n := by
  have hpos := fact_pos n
  rw [← C6_mul_denom n] at hpos
  exact Nat.pos_of_mul_pos_right hpos

/-- Pure-`Nat` bound `(C6 n)^6 ≤ n^12 * 432^n` for ALL `n ≥ 1`. -/
theorem C6_pow_six_le (n : Nat) (hn : 1 ≤ n) :
    (C6 n) ^ 6 ≤ n ^ 12 * 432 ^ n := by
  let a := n / 2
  let b := n / 3
  let c := n / 6
  let m := a + b + c
  have hmn : m ≤ n := by omega
  have hdiff : n - m ≤ 2 := by omega
  have hfac_n : fact n ≤ n ^ 2 * fact m := by
    have h1 := fact_le_pow_mul_fact hmn
    have h2 : n ^ (n - m) ≤ n ^ 2 := Nat.pow_le_pow_right hn hdiff
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
  have htri := trinomial_fact_bound a b c
  have hC6_mul : C6 n * (fact a * fact b * fact c) ≤
      (n ^ 2 * 2 ^ a * 3 ^ b * 6 ^ c) * (fact a * fact b * fact c) := by
    rw [C6_mul_denom n]
    calc fact n ≤ n ^ 2 * fact m := hfac_n
      _ ≤ n ^ 2 * (fact a * fact b * fact c * 2 ^ a * 3 ^ b * 6 ^ c) :=
            Nat.mul_le_mul_left _ htri
      _ = (n ^ 2 * 2 ^ a * 3 ^ b * 6 ^ c) * (fact a * fact b * fact c) := by grind
  have hden_pos : 0 < fact a * fact b * fact c :=
    Nat.mul_pos (Nat.mul_pos (fact_pos a) (fact_pos b)) (fact_pos c)
  have hC6_le : C6 n ≤ n ^ 2 * 2 ^ a * 3 ^ b * 6 ^ c :=
    Nat.le_of_mul_le_mul_right hC6_mul hden_pos
  have hpow6 : (C6 n) ^ 6 ≤ (n ^ 2 * 2 ^ a * 3 ^ b * 6 ^ c) ^ 6 :=
    Nat.pow_le_pow_left hC6_le 6
  have ha6 : 6 * a ≤ 3 * n := by omega
  have hb6 : 6 * b ≤ 2 * n := by omega
  have hc6 : 6 * c ≤ n := by omega
  have h2 : (2 ^ a) ^ 6 ≤ 8 ^ n := by
    rw [← Nat.pow_mul, Nat.mul_comm a 6]
    calc 2 ^ (6 * a) ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by omega) ha6
      _ = (2 ^ 3) ^ n := Nat.pow_mul 2 3 n
      _ = 8 ^ n := rfl
  have h3 : (3 ^ b) ^ 6 ≤ 9 ^ n := by
    rw [← Nat.pow_mul, Nat.mul_comm b 6]
    calc 3 ^ (6 * b) ≤ 3 ^ (2 * n) := Nat.pow_le_pow_right (by omega) hb6
      _ = (3 ^ 2) ^ n := Nat.pow_mul 3 2 n
      _ = 9 ^ n := rfl
  have h6 : (6 ^ c) ^ 6 ≤ 6 ^ n := by
    rw [← Nat.pow_mul, Nat.mul_comm c 6]
    exact Nat.pow_le_pow_right (by omega) hc6
  have hn12 : (n ^ 2) ^ 6 = n ^ 12 := by rw [← Nat.pow_mul]
  calc (C6 n) ^ 6
      ≤ (n ^ 2 * 2 ^ a * 3 ^ b * 6 ^ c) ^ 6 := hpow6
    _ = (n ^ 2) ^ 6 * (2 ^ a) ^ 6 * (3 ^ b) ^ 6 * (6 ^ c) ^ 6 := by
          rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
    _ ≤ n ^ 12 * 8 ^ n * 9 ^ n * 6 ^ n := by
          rw [hn12]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3) h6
    _ = n ^ 12 * (8 ^ n * 9 ^ n * 6 ^ n) := by grind
    _ = n ^ 12 * (8 * 9 * 6) ^ n := by rw [Nat.mul_pow, Nat.mul_pow]
    _ = n ^ 12 * 432 ^ n := rfl

/-! ### Section 2: Elementary Primes, `p`-adic Valuation, and Legendre's Formula -/

/-- Minimal primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrime_pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

/-- Euclid's Lemma: if `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hgcd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hgcd with h1 | h2
  · right
    have hcop : Nat.Coprime p a := h1
    exact hcop.dvd_of_dvd_mul_left h
  · left
    rw [← h2]
    exact Nat.gcd_dvd_right p a

/-- Every `k ≥ 2` has a prime divisor `p ≤ k`. -/
theorem exists_prime_dvd {k : Nat} (hk : 2 ≤ k) : ∃ p, IsPrime p ∧ p ∣ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hp : IsPrime k
    · exact ⟨k, hp, Nat.dvd_refl k⟩
    · have hnot : ¬ ∀ d, d ∣ k → d = 1 ∨ d = k := fun h => hp ⟨hk, h⟩
      have hex : ∃ d, 2 ≤ d ∧ d < k ∧ d ∣ k :=
        Classical.byContradiction fun hnone => by
          apply hnot
          intro d hd
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
          have hd_le : d ≤ k := Nat.le_of_dvd (by omega) hd
          by_cases h1 : d = 1
          · left; exact h1
          · by_cases h2 : d = k
            · right; exact h2
            · exfalso; exact hnone ⟨d, by omega, by omega, hd⟩
      obtain ⟨d, hd2, hdk, hdk_dvd⟩ := hex
      obtain ⟨p, hp_prime, hpd⟩ := ih d hdk hd2
      exact ⟨p, hp_prime, Nat.dvd_trans hpd hdk_dvd⟩

/-- Exact `p`-adic valuation `v_p(n)` for `p ≥ 2` and `n ≥ 1` (0 if `p < 2` or `n = 0`). -/
def padicVal (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if 2 ≤ p ∧ p ∣ (n + 1) then
      1 + padicVal p ((n + 1) / p)
    else
      0
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (by omega)

theorem padicVal_zero (p : Nat) : padicVal p 0 = 0 := by
  unfold padicVal; rfl

theorem padicVal_eq_zero_of_not_dvd {p n : Nat} (h : ¬ (p ∣ n)) : padicVal p n = 0 := by
  cases n with
  | zero => exact padicVal_zero p
  | succ n =>
    unfold padicVal
    simp [h]

theorem padicVal_mul_self {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    padicVal p (p * n) = 1 + padicVal p n := by
  have hpos : 0 < p * n := Nat.mul_pos (by omega) hn
  cases h : p * n with
  | zero => omega
  | succ m =>
    conv => lhs; unfold padicVal
    have hdvd : p ∣ m + 1 := ⟨n, by omega⟩
    have hdiv : (m + 1) / p = n := by
      rw [← h, Nat.mul_div_cancel_left n (by omega)]
    simp [hp, hdvd, hdiv]

theorem pow_padicVal_dvd (p n : Nat) (hn : 0 < n) : p ^ padicVal p n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ n =>
      unfold padicVal
      split
      · rename_i h
        have hp : 2 ≤ p := h.1
        have hdvd : p ∣ n + 1 := h.2
        have hlt : (n + 1) / p < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
        have hqpos : 0 < (n + 1) / p :=
          Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) (by omega)
        have hrec := ih ((n + 1) / p) hlt hqpos
        rw [Nat.add_comm 1, Nat.pow_succ]
        have hmul : p ^ padicVal p ((n + 1) / p) * p ∣ ((n + 1) / p) * p :=
          Nat.mul_dvd_mul_right hrec p
        rwa [Nat.div_mul_cancel hdvd] at hmul
      · simp

theorem not_pow_succ_padicVal_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    ¬ (p ^ (padicVal p n + 1) ∣ n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ n =>
      unfold padicVal
      split
      · rename_i h
        have hdvd : p ∣ n + 1 := h.2
        have hlt : (n + 1) / p < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
        have hqpos : 0 < (n + 1) / p :=
          Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) (by omega)
        have hrec := ih ((n + 1) / p) hlt hqpos
        intro hbad
        apply hrec
        have hpow : p ^ (1 + padicVal p ((n + 1) / p) + 1) =
            p ^ (padicVal p ((n + 1) / p) + 1) * p := by
          rw [Nat.add_comm 1, Nat.add_assoc, Nat.pow_succ]
        rw [hpow] at hbad
        have hbad2 : p ^ (padicVal p ((n + 1) / p) + 1) * p ∣ ((n + 1) / p) * p := by
          rwa [Nat.div_mul_cancel hdvd]
        exact Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < p) hbad2
      · rename_i h
        simp only [Nat.zero_add, Nat.pow_one]
        intro hdvd
        exact h ⟨hp, hdvd⟩

theorem pow_dvd_iff_le_padicVal {p n r : Nat} (hp : IsPrime p) (hn : 0 < n) :
    p ^ r ∣ n ↔ r ≤ padicVal p n := by
  constructor
  · intro hdvd
    exact Classical.byContradiction fun hgt => by
      have hle : padicVal p n + 1 ≤ r := by omega
      have hpow : p ^ (padicVal p n + 1) ∣ p ^ r := Nat.pow_dvd_pow p hle
      exact not_pow_succ_padicVal_dvd hp.1 hn (Nat.dvd_trans hpow hdvd)
  · intro hle
    exact Nat.dvd_trans (Nat.pow_dvd_pow p hle) (pow_padicVal_dvd p n hn)

/-- Additivity of `padicVal` on products for prime `p`. -/
theorem padicVal_mul {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    padicVal p (a * b) = padicVal p a + padicVal p b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases hpa : p ∣ a
    · obtain ⟨a', rfl⟩ := hpa
      have ha' : 0 < a' := Nat.pos_of_mul_pos_left ha
      have hlt : a' < p * a' := by
        have := hp.1
        calc a' = 1 * a' := (Nat.one_mul a').symm
          _ < p * a' := Nat.mul_lt_mul_of_pos_right (by omega) ha'
      rw [Nat.mul_assoc, padicVal_mul_self hp.1 (Nat.mul_pos ha' hb),
          padicVal_mul_self hp.1 ha', ih a' hlt ha']
      omega
    · rw [padicVal_eq_zero_of_not_dvd hpa, Nat.zero_add]
      clear ih
      induction b using Nat.strongRecOn with
      | ind b ihb =>
        by_cases hpb : p ∣ b
        · obtain ⟨b', rfl⟩ := hpb
          have hb' : 0 < b' := Nat.pos_of_mul_pos_left hb
          have hlt : b' < p * b' := by
            have := hp.1
            calc b' = 1 * b' := (Nat.one_mul b').symm
              _ < p * b' := Nat.mul_lt_mul_of_pos_right (by omega) hb'
          rw [Nat.mul_left_comm, padicVal_mul_self hp.1 (Nat.mul_pos ha hb'),
              padicVal_mul_self hp.1 hb', ihb b' hlt hb']
        · rw [padicVal_eq_zero_of_not_dvd hpb]
          apply padicVal_eq_zero_of_not_dvd
          intro hdvd
          rcases hp.dvd_mul hdvd with h1 | h2
          · exact hpa h1
          · exact hpb h2

/-- Sum of `n / p^j` for `j = 1, ..., B`. -/
def legendreSum (p n : Nat) : Nat → Nat
  | 0 => 0
  | B + 1 => legendreSum p n B + n / p ^ (B + 1)

theorem legendreSum_zero (p B : Nat) : legendreSum p 0 B = 0 := by
  induction B with
  | zero => rfl
  | succ B ih => simp [legendreSum, ih]

theorem legendreSum_succ_n (p n B : Nat) (hp : IsPrime p) (hB : n + 1 < p ^ (B + 1)) :
    legendreSum p (n + 1) B = legendreSum p n B + padicVal p (n + 1) := by
  have hval_le : padicVal p (n + 1) ≤ B :=
    Classical.byContradiction fun hgt => by
      have h1 : B + 1 ≤ padicVal p (n + 1) := by omega
      have hdvd : p ^ (B + 1) ∣ n + 1 :=
        (pow_dvd_iff_le_padicVal hp (Nat.succ_pos n)).mpr h1
      have hle : p ^ (B + 1) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
      omega
  suffices ∀ k, k ≤ B →
      legendreSum p (n + 1) k = legendreSum p n k + min k (padicVal p (n + 1)) by
    have h := this B (Nat.le_refl B)
    have hmin : min B (padicVal p (n + 1)) = padicVal p (n + 1) := by omega
    rwa [hmin] at h
  intro k hk
  induction k with
  | zero => simp [legendreSum]
  | succ k ih =>
    simp only [legendreSum, ih (by omega)]
    have hdiv_step : ∀ d : Nat, 0 < d →
        (n + 1) / d = n / d + if d ∣ (n + 1) then 1 else 0 := by
      intro d hd
      by_cases h : d ∣ n + 1
      · obtain ⟨q, hq⟩ := h
        have hqpos : 0 < q := by
          cases q with | zero => simp at hq | succ _ => exact Nat.succ_pos _
        have h1 : (n + 1) / d = q := by rw [hq, Nat.mul_div_cancel_left q hd]
        have h2 : n = d * (q - 1) + (d - 1) := by
          cases q with
          | zero => omega
          | succ q' =>
            simp only [Nat.add_sub_cancel]
            rw [Nat.mul_succ] at hq
            omega
        have h3 : n / d = q - 1 := by
          rw [h2, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega)]
          omega
        have hite : (if d ∣ n + 1 then 1 else 0) = 1 := by
          have hdvd : d ∣ n + 1 := ⟨q, hq⟩
          simp [hdvd]
        rw [h1, h3, hite]
        omega
      · have hite : (if d ∣ n + 1 then 1 else 0) = 0 := by simp [h]
        rw [hite]
        have hrem : n % d + 1 < d :=
          Classical.byContradiction fun hge => by
            have hlt := Nat.mod_lt n hd
            have heq : n % d = d - 1 := by omega
            apply h
            refine ⟨n / d + 1, ?_⟩
            have hdm := Nat.div_add_mod n d
            rw [heq] at hdm
            rw [Nat.mul_succ]
            omega
        have h1 : n + 1 = d * (n / d) + (n % d + 1) := by
          have hdm := Nat.div_add_mod n d; omega
        rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt hrem, Nat.add_zero]
    have hdp : 0 < p ^ (k + 1) := Nat.pow_pos (isPrime_pos hp)
    rw [hdiv_step (p ^ (k + 1)) hdp]
    by_cases hle : k + 1 ≤ padicVal p (n + 1)
    · have hdvd : p ^ (k + 1) ∣ n + 1 :=
        (pow_dvd_iff_le_padicVal hp (Nat.succ_pos n)).mpr hle
      have hite : (if p ^ (k + 1) ∣ n + 1 then 1 else 0) = 1 := by simp [hdvd]
      rw [hite]
      omega
    · have hndvd : ¬ (p ^ (k + 1) ∣ n + 1) := by
        rw [pow_dvd_iff_le_padicVal hp (Nat.succ_pos n)]; exact hle
      have hite : (if p ^ (k + 1) ∣ n + 1 then 1 else 0) = 0 := by simp [hndvd]
      rw [hite]
      omega

theorem lt_pow_succ_self {p n : Nat} (hp : 2 ≤ p) : n < p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ p ^ n := Nat.pow_pos (by omega)
    calc n + 1 ≤ p ^ n := ih
      _ < p ^ n + p ^ n := by omega
      _ = p ^ n * 2 := by omega
      _ ≤ p ^ n * p := Nat.mul_le_mul_left _ hp

/-- **Legendre's Formula**: for prime `p` and any `B ≥ n`, `padicVal p (fact n) = legendreSum p n B`. -/
theorem legendre_formula {p n B : Nat} (hp : IsPrime p) (hB : n ≤ B) :
    padicVal p (fact n) = legendreSum p n B := by
  induction n with
  | zero =>
    simp only [fact]
    have h0 : padicVal p 1 = 0 := padicVal_eq_zero_of_not_dvd (by
      intro h; have := Nat.le_of_dvd (by omega) h; have := hp.1; omega)
    rw [h0, legendreSum_zero]
  | succ n ih =>
    have hlt : n + 1 < p ^ (B + 1) := by
      have h1 : n + 1 ≤ B + 1 := by omega
      calc n + 1 < p ^ (n + 1) := lt_pow_succ_self hp.1
        _ ≤ p ^ (B + 1) := Nat.pow_le_pow_right (isPrime_pos hp) h1
    rw [fact, padicVal_mul hp (Nat.succ_pos n) (fact_pos n), ih (by omega),
        legendreSum_succ_n p n B hp hlt, Nat.add_comm]

/-! ### Section 3: Chebyshev Divisibility `lcmUpTo n ∣ lcmUpTo (n / 6) * C6 n` -/

theorem dvd_lcmUpTo_iff (n M : Nat) :
    lcmUpTo n ∣ M ↔ ∀ k : Nat, 1 ≤ k → k ≤ n → k ∣ M := by
  constructor
  · intro hM k hk1 hkn
    exact Nat.dvd_trans (dvd_lcmUpTo n k hk1 hkn) hM
  · intro hall
    induction n with
    | zero => exact Nat.one_dvd M
    | succ n ih =>
      simp only [lcmUpTo]
      exact Nat.lcm_dvd (ih (fun k h1 h2 => hall k h1 (by omega)))
        (hall (n + 1) (by omega) (by omega))

/-- Every positive integer `k` divides `M` if every prime power `p^r ∣ k` divides `M`. -/
theorem dvd_of_prime_pow_dvd {k M : Nat} (hk : 0 < k)
    (H : ∀ p r : Nat, IsPrime p → p ^ r ∣ k → p ^ r ∣ M) : k ∣ M := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1; exact Nat.one_dvd M
    · obtain ⟨p, hp, hpk⟩ := exists_prime_dvd (by omega : 2 ≤ k)
      let r := padicVal p k
      have hpr_dvd : p ^ r ∣ k := pow_padicVal_dvd p k hk
      have hr_pos : 0 < r :=
        Classical.byContradiction fun h0 => by
          have hr0 : r = 0 := by omega
          have := not_pow_succ_padicVal_dvd hp.1 hk
          rw [show padicVal p k = 0 from hr0, Nat.zero_add, Nat.pow_one] at this
          exact this hpk
      let q := k / p ^ r
      have hk_eq : p ^ r * q = k := by
        rw [Nat.mul_comm]; exact Nat.div_mul_cancel hpr_dvd
      have hq_pos : 0 < q := by
        cases hq : q with
        | zero => rw [hq, Nat.mul_zero] at hk_eq; omega
        | succ _ => exact Nat.succ_pos _
      have hq_lt : q < k := by
        have hpr_gt1 : 1 < p ^ r := by
          calc 1 < p := by have := hp.1; omega
            _ = p ^ 1 := (Nat.pow_one p).symm
            _ ≤ p ^ r := Nat.pow_le_pow_right (isPrime_pos hp) hr_pos
        calc q = 1 * q := (Nat.one_mul q).symm
          _ < p ^ r * q := Nat.mul_lt_mul_of_pos_right hpr_gt1 hq_pos
          _ = k := hk_eq
      have hq_dvd_M : q ∣ M := ih q hq_lt hq_pos (fun p' r' hp' h' =>
        H p' r' hp' (Nat.dvd_trans h' ⟨p ^ r, by rw [Nat.mul_comm, hk_eq]⟩))
      have hpr_dvd_M : p ^ r ∣ M := H p r hp hpr_dvd
      have hcop : Nat.Coprime (p ^ r) q := by
        apply Nat.Coprime.pow_left
        have hnot_pq : ¬ (p ∣ q) := by
          intro hpq
          apply not_pow_succ_padicVal_dvd hp.1 hk
          obtain ⟨q', hq'⟩ := hpq
          refine ⟨q', ?_⟩
          rw [← hk_eq, hq', Nat.pow_succ]
          grind
        rcases hp.2 (Nat.gcd p q) (Nat.gcd_dvd_left p q) with h1 | h2
        · exact h1
        · exfalso; apply hnot_pq; rw [← h2]; exact Nat.gcd_dvd_right p q
      rw [← hk_eq]
      exact hcop.mul_dvd_of_dvd_of_dvd hpr_dvd_M hq_dvd_M

/-- Key Chebyshev divisibility: `d_n ∣ d_{n/6} * C6(n)` for ALL `n ∈ ℕ`. -/
theorem lcmUpTo_dvd_div6_mul_C6 (n : Nat) :
    lcmUpTo n ∣ lcmUpTo (n / 6) * C6 n := by
  rw [dvd_lcmUpTo_iff]
  intro k hk1 hkn
  apply dvd_of_prime_pow_dvd (by omega : 0 < k)
  intro p r hp hpr_k
  have hpr_le : p ^ r ≤ n := Nat.le_trans (Nat.le_of_dvd (by omega) hpr_k) hkn
  have hr_le_n : r ≤ n :=
    Classical.byContradiction fun hgt => by
      have h1 : n < p ^ r := Nat.lt_of_lt_of_le (lt_pow_succ_self hp.1)
        (Nat.pow_le_pow_right (isPrime_pos hp) (by omega : n ≤ r))
      omega
  by_cases hsmall : p ^ r ≤ n / 6
  · have h1 : p ^ r ∣ lcmUpTo (n / 6) :=
      dvd_lcmUpTo (n / 6) (p ^ r) (Nat.pow_pos (isPrime_pos hp)) hsmall
    exact Nat.dvd_trans h1 (Nat.dvd_mul_right _ _)
  · -- Shared Legendre relation for C6 n
    have hC6_val : padicVal p (C6 n) +
        (legendreSum p (n / 2) n + legendreSum p (n / 3) n + legendreSum p (n / 6) n) =
        legendreSum p n n := by
      have h := congrArg (padicVal p) (C6_mul_denom n)
      rw [padicVal_mul hp (C6_pos n) (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)),
          padicVal_mul hp (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _),
          padicVal_mul hp (fact_pos _) (fact_pos _),
          legendre_formula hp (Nat.le_refl n),
          legendre_formula hp (by omega : n / 2 ≤ n),
          legendre_formula hp (by omega : n / 3 ≤ n),
          legendre_formula hp (by omega : n / 6 ≤ n)] at h
      exact h
    by_cases h0 : n / 6 = 0
    · suffices r ≤ padicVal p (C6 n) by
        have hd := (pow_dvd_iff_le_padicVal hp (C6_pos n)).mpr this
        exact Nat.dvd_trans hd (Nat.dvd_mul_left _ _)
      have hsum_bound : ∀ B,
          legendreSum p (n / 2) B + legendreSum p (n / 3) B + legendreSum p (n / 6) B +
          min r B ≤ legendreSum p n B := by
        intro B
        induction B with
        | zero => simp [legendreSum]
        | succ B ihB =>
          simp only [legendreSum]
          have hd2 : (n / 2) / p ^ (B + 1) = (n / p ^ (B + 1)) / 2 := by
            rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
          have hd3 : (n / 3) / p ^ (B + 1) = (n / p ^ (B + 1)) / 3 := by
            rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
          have hd6 : (n / 6) / p ^ (B + 1) = (n / p ^ (B + 1)) / 6 := by
            rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
          rw [hd2, hd3, hd6]
          let x := n / p ^ (B + 1)
          change legendreSum p (n / 2) B + x / 2 + (legendreSum p (n / 3) B + x / 3) +
              (legendreSum p (n / 6) B + x / 6) + min r (B + 1) ≤ legendreSum p n B + x
          by_cases hBr : B + 1 ≤ r
          · have hx1 : 1 ≤ x :=
              Nat.div_pos (Nat.le_trans (Nat.pow_le_pow_right (isPrime_pos hp) hBr) hpr_le)
                (Nat.pow_pos (isPrime_pos hp))
            have hx6 : x < 6 := Nat.lt_of_le_of_lt (Nat.div_le_self n _) (by omega)
            omega
          · omega
      have hb := hsum_bound n
      have hmin : min r n = r := by omega
      rw [hmin] at hb
      omega
    · have hex_q : ∃ q, q < r ∧ p ^ q ≤ n / 6 ∧ n / 6 < p ^ (q + 1) := by
        suffices ∀ m, p ^ m ≤ n / 6 → n / 6 < p ^ r →
            ∃ q, m ≤ q ∧ q < r ∧ p ^ q ≤ n / 6 ∧ n / 6 < p ^ (q + 1) by
          obtain ⟨q, _, hqr, h1, h2⟩ := this 0 (by simp; omega) (by omega)
          exact ⟨q, hqr, h1, h2⟩
        intro m
        induction hr_m : r - m generalizing m with
        | zero =>
          intro h1 h2
          have : r ≤ m := by omega
          have : p ^ r ≤ p ^ m := Nat.pow_le_pow_right (isPrime_pos hp) this
          omega
        | succ d ih =>
          intro h1 h2
          by_cases hnext : n / 6 < p ^ (m + 1)
          · exact ⟨m, Nat.le_refl m, by omega, h1, hnext⟩
          · obtain ⟨q, hmq, hqr, hq1, hq2⟩ := ih (m + 1) (by omega) (by omega) h2
            exact ⟨q, by omega, hqr, hq1, hq2⟩
      obtain ⟨q, hqr, hq_le, hq_gt⟩ := hex_q
      have hpq_dvd : p ^ q ∣ lcmUpTo (n / 6) :=
        dvd_lcmUpTo (n / 6) (p ^ q) (Nat.pow_pos (isPrime_pos hp)) hq_le
      suffices r - q ≤ padicVal p (C6 n) by
        have hrem_dvd : p ^ (r - q) ∣ C6 n := (pow_dvd_iff_le_padicVal hp (C6_pos n)).mpr this
        have hpow_eq : p ^ r = p ^ q * p ^ (r - q) := by
          rw [← Nat.pow_add, show q + (r - q) = r by omega]
        rw [hpow_eq]
        exact Nat.mul_dvd_mul hpq_dvd hrem_dvd
      have hsum_bound : ∀ B,
          legendreSum p (n / 2) B + legendreSum p (n / 3) B + legendreSum p (n / 6) B +
          (min r B - q) ≤ legendreSum p n B := by
        intro B
        induction B with
        | zero => simp [legendreSum]
        | succ B ihB =>
          simp only [legendreSum]
          have hd2 : (n / 2) / p ^ (B + 1) = (n / p ^ (B + 1)) / 2 := by
            rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
          have hd3 : (n / 3) / p ^ (B + 1) = (n / p ^ (B + 1)) / 3 := by
            rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
          have hd6 : (n / 6) / p ^ (B + 1) = (n / p ^ (B + 1)) / 6 := by
            rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
          rw [hd2, hd3, hd6]
          let x := n / p ^ (B + 1)
          change legendreSum p (n / 2) B + x / 2 + (legendreSum p (n / 3) B + x / 3) +
              (legendreSum p (n / 6) B + x / 6) + (min r (B + 1) - q) ≤ legendreSum p n B + x
          by_cases hwin : q < B + 1 ∧ B + 1 ≤ r
          · have hx1 : 1 ≤ x :=
              Nat.div_pos (Nat.le_trans (Nat.pow_le_pow_right (isPrime_pos hp) hwin.2) hpr_le)
                (Nat.pow_pos (isPrime_pos hp))
            have hpgt : n / 6 < p ^ (B + 1) :=
              Nat.lt_of_lt_of_le hq_gt
                (Nat.pow_le_pow_right (isPrime_pos hp) (by omega : q + 1 ≤ B + 1))
            have hx6 : x < 6 := by
              rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (isPrime_pos hp))]
              omega
            omega
          · omega
      have hb := hsum_bound n
      have hmin : min r n = r := by omega
      rw [hmin] at hb
      omega

theorem lcmUpTo_le_div6_mul_C6 (n : Nat) :
    lcmUpTo n ≤ lcmUpTo (n / 6) * C6 n :=
  Nat.le_of_dvd (Nat.mul_pos (lcmUpTo_pos (n / 6)) (C6_pos n)) (lcmUpTo_dvd_div6_mul_C6 n)

/-! ### Section 4: Strong Induction Yielding `4^n * lcmUpTo n ≤ 15^n` for ALL `n ∈ ℕ` -/

/-- O(N) incremental checker carrying `(k, lcmUpTo k, 4^k, 15^k)` for kernel `decide`. -/
private def checkLcmFast : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, k, d, p4, p15 =>
    (p4 * d ≤ p15) &&
      checkLcmFast fuel (k + 1) (Nat.lcm d (k + 1)) (4 * p4) (15 * p15)

private theorem checkLcmFast_sound (fuel k d p4 p15 : Nat)
    (hd : d = lcmUpTo k) (h4 : p4 = 4 ^ k) (h15 : p15 = 15 ^ k)
    (h : checkLcmFast fuel k d p4 p15 = true) :
    ∀ n, k ≤ n → n < k + fuel → 4 ^ n * lcmUpTo n ≤ 15 ^ n := by
  induction fuel generalizing k d p4 p15 with
  | zero => intro n h1 h2; omega
  | succ fuel ih =>
    simp only [checkLcmFast, Bool.and_eq_true, decide_eq_true_eq] at h
    intro n h1 h2
    by_cases heq : n = k
    · subst heq; rw [← hd, ← h4, ← h15]; exact h.1
    · have hrec := ih (k + 1) (Nat.lcm d (k + 1)) (4 * p4) (15 * p15)
        (by rw [hd]; rfl)
        (by rw [h4, Nat.pow_succ, Nat.mul_comm])
        (by rw [h15, Nat.pow_succ, Nat.mul_comm])
        h.2
      exact hrec n (by omega) (by omega)

private theorem lcmUpTo_bound_lt_103 : ∀ n < 103, 4 ^ n * lcmUpTo n ≤ 15 ^ n := by
  have hcheck : checkLcmFast 103 0 1 1 1 = true := by decide
  intro n hn
  exact checkLcmFast_sound 103 0 1 1 1 rfl rfl rfl hcheck n (Nat.zero_le n) hn

private theorem poly_exp_ge_103 (n : Nat) (hn : 103 ≤ n) :
    n ^ 12 * 6635520 ^ n ≤ 11390625 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h103 : n + 1 = 103
    · rw [h103]; decide
    · have ih' := ih (by omega)
      have hrat : (n + 1) * 103 ≤ n * 104 := by omega
      have hpow12 : (n + 1) ^ 12 * 103 ^ 12 ≤ n ^ 12 * 104 ^ 12 := by
        rw [← Nat.mul_pow, ← Nat.mul_pow]
        exact Nat.pow_le_pow_left hrat 12
      have hconst : 104 ^ 12 * 6635520 ≤ 103 ^ 12 * 11390625 := by decide
      have hstep : (n + 1) ^ 12 * 6635520 ≤ n ^ 12 * 11390625 := by
        have hmul : (n + 1) ^ 12 * 6635520 * 103 ^ 12 ≤
            (n ^ 12 * 11390625) * 103 ^ 12 := by
          calc (n + 1) ^ 12 * 6635520 * 103 ^ 12
              = ((n + 1) ^ 12 * 103 ^ 12) * 6635520 := by grind
            _ ≤ (n ^ 12 * 104 ^ 12) * 6635520 := Nat.mul_le_mul_right _ hpow12
            _ = n ^ 12 * (104 ^ 12 * 6635520) := by grind
            _ ≤ n ^ 12 * (103 ^ 12 * 11390625) := Nat.mul_le_mul_left _ hconst
            _ = (n ^ 12 * 11390625) * 103 ^ 12 := by grind
        exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
      rw [Nat.pow_succ 6635520, Nat.pow_succ 11390625]
      calc (n + 1) ^ 12 * (6635520 ^ n * 6635520)
          = ((n + 1) ^ 12 * 6635520) * 6635520 ^ n := by grind
        _ ≤ (n ^ 12 * 11390625) * 6635520 ^ n := Nat.mul_le_mul_right _ hstep
        _ = (n ^ 12 * 6635520 ^ n) * 11390625 := by grind
        _ ≤ 11390625 ^ n * 11390625 := Nat.mul_le_mul_right _ ih'

private theorem le_of_pow_six_le {a b : Nat} (h : a ^ 6 ≤ b ^ 6) : a ≤ b :=
  Classical.byContradiction fun hgt => by
    have hlt : b < a := by omega
    have h2 : b ^ 2 < a ^ 2 := by
      have : b * b < a * a := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      simpa [Nat.pow_two] using this
    have h4 : b ^ 4 < a ^ 4 := by
      have : b ^ 2 * b ^ 2 < a ^ 2 * a ^ 2 := Nat.mul_lt_mul_of_lt_of_lt h2 h2
      simpa [← Nat.pow_add] using this
    have h6 : b ^ 6 < a ^ 6 := by
      have : b ^ 4 * b ^ 2 < a ^ 4 * a ^ 2 := Nat.mul_lt_mul_of_lt_of_lt h4 h2
      simpa [← Nat.pow_add] using this
    omega

/-- **Chebyshev Exponential LCM Upper Bound (for ALL `n ∈ ℕ`)**:
`4 ^ n * lcmUpTo n ≤ 15 ^ n`, i.e., `d_n ≤ (15/4)^n`. -/
theorem lcmUpTo_bound (n : Nat) : 4 ^ n * lcmUpTo n ≤ 15 ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsmall : n < 103
    · exact lcmUpTo_bound_lt_103 n hsmall
    · have hn : 103 ≤ n := by omega
      let m := n / 6
      have hm_lt : m < n := by omega
      have hih : 4 ^ m * lcmUpTo m ≤ 15 ^ m := ih m hm_lt
      apply le_of_pow_six_le
      have hD_le := lcmUpTo_le_div6_mul_C6 n
      have hC6_6 := C6_pow_six_le n (by omega)
      have hih6 : 4 ^ (6 * m) * (lcmUpTo m) ^ 6 ≤ 15 ^ (6 * m) := by
        have h := Nat.pow_le_pow_left hih 6
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm m 6] at h
        exact h
      have hDm6 : 4 ^ n * (lcmUpTo m) ^ 6 ≤ 15 ^ n := by
        have hsplit : n = 6 * m + (n - 6 * m) := by omega
        have h4split : 4 ^ n = 4 ^ (6 * m) * 4 ^ (n - 6 * m) := by
          rw [← Nat.pow_add, ← hsplit]
        calc 4 ^ n * (lcmUpTo m) ^ 6
            = 4 ^ (n - 6 * m) * (4 ^ (6 * m) * (lcmUpTo m) ^ 6) := by
                rw [h4split]; grind
          _ ≤ 4 ^ (n - 6 * m) * 15 ^ (6 * m) := Nat.mul_le_mul_left _ hih6
          _ ≤ 15 ^ (n - 6 * m) * 15 ^ (6 * m) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
          _ = 15 ^ n := by rw [← Nat.pow_add, Nat.add_comm, ← hsplit]
      have hpow4 : (4 ^ n) ^ 6 = 4 ^ (5 * n) * 4 ^ n := by
        rw [← Nat.pow_mul, ← Nat.pow_add, show n * 6 = 5 * n + n by omega]
      have hbase1 : 4 ^ (5 * n) * 15 ^ n * 432 ^ n = 6635520 ^ n := by
        have h45 : 4 ^ (5 * n) = (4 ^ 5) ^ n := Nat.pow_mul 4 5 n
        rw [h45, ← Nat.mul_pow, ← Nat.mul_pow]
      have hbase2 : (15 ^ n) ^ 6 = 11390625 ^ n := by
        rw [← Nat.pow_mul, Nat.mul_comm n 6, Nat.pow_mul]
      calc (4 ^ n * lcmUpTo n) ^ 6
          = (4 ^ n) ^ 6 * (lcmUpTo n) ^ 6 := Nat.mul_pow _ _ 6
        _ ≤ (4 ^ n) ^ 6 * (lcmUpTo m * C6 n) ^ 6 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD_le 6)
        _ = 4 ^ (5 * n) * (4 ^ n * (lcmUpTo m) ^ 6) * (C6 n) ^ 6 := by
              rw [hpow4, Nat.mul_pow]; grind
        _ ≤ 4 ^ (5 * n) * 15 ^ n * (n ^ 12 * 432 ^ n) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hDm6) hC6_6
        _ = n ^ 12 * (4 ^ (5 * n) * 15 ^ n * 432 ^ n) := by grind
        _ = n ^ 12 * 6635520 ^ n := by rw [hbase1]
        _ ≤ 11390625 ^ n := poly_exp_ge_103 n hn
        _ = (15 ^ n) ^ 6 := hbase2.symm

end EulerGamma
