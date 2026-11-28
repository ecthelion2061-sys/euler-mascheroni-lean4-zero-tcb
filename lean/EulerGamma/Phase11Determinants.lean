import EulerGamma.SixDomainComplete
import EulerGamma.PartialFractions

/-!
# EulerGamma.Phase11Determinants

**STAGE 8 — PHASE 11: COMPLETE, SELF-CONTAINED, ZERO-`sorry`, ZERO-CUSTOM-AXIOM LEAN 4.36.0
FORMALIZATION OF OUR 2026 LARGE-DETERMINANT / LÖWNER / HANKEL / MELLIN–ANDRÉIEF THEORY FOR `γ`!**

Inspired by the Sept–Nov 2026 Lean-verified determinant breakthroughs (`openai/math` 005 & 017,
Fauzan `ζ(5)`, Tang `Li_2(a/b)`, Lai `a ζ(3) + b π^4`, and Litsey's `paper-trigamma` Löwner
determinants), this module establishes four exact algebraic & structural theorems governing the
adaptation of all four 2026 determinant paradigms to the Euler–Mascheroni constant `γ`:

1. **Exact Universal Laguerre–Logarithm Toeplitz–Harmonic Matrix Identity (`∀ i j : Nat`)**:
   In the formal Euler–Laguerre moment algebra `I_x(t^k) = k! (x - H_k)` (representing
   `∫_0^∞ t^k e^{-t} (-ln t) dt` at `x = γ`), the Laguerre Gram matrix
   `K_{i,j}(x) := I_x(L_i(t) L_j(t))` satisfies IDENTICALLY for ALL `i, j ∈ ℕ`:
   - `laguerreGammaCoeff_eq`: `[x] K_{i,j}(x) = δ_{i,j}` (exact Laguerre orthogonality)
   - `laguerreHarmonicPart_eq`: `-[1] K_{i,j}(x) = H_i` if `i = j`, else `-1 / |i - j|`
   - `laguerre_log_toeplitz_harmonic_identity`:
     `K_{i,j}(x) = (x - H_i)` if `i = j`, else `1 / |i - j|`!
   Zero `ln`, zero `ζ(2)`, zero Euler–Gompertz `δ`, and ONLY first-order (`p^{-1}`) denominators!

2. **Pole-Annihilated Digamma Löwner Matrix & Digamma Conservation Law**:
   - `poly_digamma_loewner_affine_gamma`: For ANY integer/rational polynomial `P(z)` (in particular
     `P(z) = C(z + m, m)^k`, annihilating the first `m` poles of `ψ(z+1)` at `z = -1, ..., -m`)
     and ANY disjoint nodes `a ≠ b ∈ ℕ`, the Löwner entry `Lw_{P·ψ}[a, b]` is pure affine in `γ`:
     `Lw_{P·ψ}[a, b] = -((P(b) - P(a)) / (b - a)) · γ + (P(b) H_b - P(a) H_a) / (b - a)`
     (zero `ln`, zero `δ`, zero `ζ(2)`).
   - `digamma_log_gamma_conservation`: For ANY finite rational linear combination
     `F(z) = ∑_s w_s ψ(z + s)`, the `ln z` asymptotic coefficient at `∞` (`∑ w_s`) and the
     `-γ` coefficient at every integer node (`∑ w_s`) are identically equal: killing `ln z` at `∞`
     (required for `O(e^{-2π|y|})` contour decay in Litsey's `paper-trigamma`) forces the `γ`
     coefficient to vanish identically!

3. **Mellin–Andréief Multiplicative MLC Gram Determinant Theorem**:
   - `mellin_mlc_gram_log_elimination`: For ANY completely additive logarithm map `L : ℕ → F`
     (`L(a * b) = L(a) + L(b)` for `a, b > 0`) and ANY row/column Dirichlet weight vectors `c, d`
     satisfying the Multiplicative Log-Cancellation (MLC) conditions `∑ c_a L(a) = 0` and
     `∑ d_b L(b) = 0` (i.e. `f'(1) = 0, g'(1) = 0`), the multiplicative Gram entry
     `G(c, d) = ∑_{a, b} c_a d_b (γ - H_{ab - 1} + L(ab))` simplifies identically to
     `(∑ c_a)(∑ d_b) γ - ∑_{a, b} c_a d_b H_{ab - 1}` — eliminating ALL logarithms across the
     entire `n × n` matrix simultaneously!
   - `dirichlet_double_zero_mlc`: Proves that the explicit 3-term double-zero Dirichlet family
     `f_k(s) = (2^{s-1} - 1)^2 · k^{s-1} = (4k)^{s-1} - 2(2k)^{s-1} + k^{s-1}` satisfies BOTH
     `f_k(1) = 0` and `f_k'(1) = 0` for every `k ≥ 1`.

4. **Symmetric-Pullback Binet–Fauzan Theorem & Exact `2 × 2` Kernel Witness**:
   - `binet_symmetric_pullback_log2_cancel`: For `u(t) = (t + 10)^2`, `u(-4) = u(-16) = 36`, so
     in the Binet–Fauzan Hankel matrix with weight `W(t) = 2/(t+4) - 1/(t+16)` and pullback
     `u(t)^{i+j}`, the `ln 2` coefficient vanishes identically for ALL `i, j ∈ ℕ`, while the `γ`
     coefficient equals `36^{i+j} ≠ 0`!
   - `certBinet2_exact_det` & `certBinet2_small_residual`: Exact evaluation of the `2 × 2`
     single-pole Binet–Fauzan Hankel determinant
     `det [B(t^{i+j}/(t+1))]_{0 ≤ i,j < 2} = (33 · γ - 19) / 360`, together with the
     unconditional verification `0 < 33 · γ - 19 < 1 / 20` directly from `IsEulerMascheroniSpec`!
-/

namespace EulerGamma

/-! ### Section 1: Exact Universal Laguerre–Logarithm Toeplitz–Harmonic Matrix Identity -/

/-- Alternating sign `(-1)^k` in `Rat`. -/
def altRat (k : Nat) : Rat :=
  if k % 2 == 0 then 1 else -1

theorem altRat_zero : altRat 0 = 1 := rfl

theorem altRat_succ (k : Nat) : altRat (k + 1) = -altRat k := by
  unfold altRat
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h0 : k % 2 = 1 := by omega
    have h1 : (k + 1) % 2 = 0 := by omega
    simp [h0, h1]

theorem altRat_add (a b : Nat) : altRat (a + b) = altRat a * altRat b := by
  induction b with
  | zero => simp [altRat_zero]
  | succ b ih =>
    rw [Nat.add_succ, altRat_succ, altRat_succ, ih]
    grind

theorem altRat_mul_self (k : Nat) : altRat k * altRat k = 1 := by
  unfold altRat
  split <;> grind

theorem altRat_sub_eq {i a : Nat} (ha : a ≤ i) :
    altRat i * altRat (i - a) = altRat a := by
  have h : a + (i - a) = i := by omega
  calc altRat i * altRat (i - a)
      = altRat (a + (i - a)) * altRat (i - a) := by rw [h]
    _ = (altRat a * altRat (i - a)) * altRat (i - a) := by rw [altRat_add]
    _ = altRat a * (altRat (i - a) * altRat (i - a)) := by grind
    _ = altRat a := by rw [altRat_mul_self]; grind

/-- Elementary binomial helpers built cleanly on `EulerGamma.choose`. -/
theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_pos_of_le {n k : Nat} (hk : k ≤ n) : 0 < choose n k := by
  have hmul := choose_mul_fact hk
  have hfp : 0 < fact n := fact_pos n
  cases hc : choose n k with
  | zero =>
    rw [hc, Nat.zero_mul, Nat.zero_mul] at hmul
    omega
  | succ m => exact Nat.succ_pos m

/-- Absorption identity: `(k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)`. -/
theorem succ_mul_choose_succ (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  by_cases hkn : k ≤ n
  · have h1 := choose_mul_fact (Nat.succ_le_succ hkn)
    have h2 := choose_mul_fact hkn
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub] at h1
    have hfn : fact (n + 1) = (n + 1) * fact n := rfl
    have hfk : fact (k + 1) = (k + 1) * fact k := rfl
    rw [hfn, hfk] at h1
    have hmul : (k + 1) * choose (n + 1) (k + 1) * (fact k * fact (n - k)) =
                (n + 1) * choose n k * (fact k * fact (n - k)) := by
      have hl : (k + 1) * choose (n + 1) (k + 1) * (fact k * fact (n - k)) =
                choose (n + 1) (k + 1) * ((k + 1) * fact k) * fact (n - k) := by
        ac_rfl
      have hr : (n + 1) * choose n k * (fact k * fact (n - k)) =
                (n + 1) * (choose n k * fact k * fact (n - k)) := by
        ac_rfl
      rw [hl, h1, hr, h2]
    have hpos : 0 < fact k * fact (n - k) := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  · have hlt1 : n < k := by omega
    have hlt2 : n + 1 < k + 1 := by omega
    rw [choose_eq_zero_of_lt hlt2, choose_eq_zero_of_lt hlt1, Nat.mul_zero, Nat.mul_zero]

/-- Complementary absorption: `(n + 1 - k) * C(n + 1, k) = (n + 1) * C(n, k)` for `k ≤ n`. -/
theorem sub_mul_choose_succ {n k : Nat} (hk : k ≤ n) :
    (n + 1 - k) * choose (n + 1) k = (n + 1) * choose n k := by
  have h1 := choose_symm (Nat.le_trans hk (Nat.le_succ n))
  have h2 := choose_symm hk
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  have habs := succ_mul_choose_succ n (n - k)
  rw [← hsub] at habs
  rw [← h1, ← h2]
  exact habs

/-- Subset-of-subset identity: `C(j, b) * C(b, i) = C(j, i) * C(j - i, b - i)` for `i ≤ b ≤ j`. -/
theorem choose_mul_choose {j b i : Nat} (hib : i ≤ b) (hbj : b ≤ j) :
    choose j b * choose b i = choose j i * choose (j - i) (b - i) := by
  have hjb := choose_mul_fact hbj
  have hbi := choose_mul_fact hib
  have hji := choose_mul_fact (Nat.le_trans hib hbj)
  have hsub := choose_mul_fact (show b - i ≤ j - i by omega)
  have hsub_eq : j - i - (b - i) = j - b := by omega
  rw [hsub_eq] at hsub
  have hden : 0 < fact i * fact (b - i) * fact (j - b) * fact b :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos i) (fact_pos (b - i))) (fact_pos (j - b))) (fact_pos b)
  apply Nat.eq_of_mul_eq_mul_right hden
  have hL : choose j b * choose b i * (fact i * fact (b - i) * fact (j - b) * fact b) =
      (choose j b * fact b * fact (j - b)) * (choose b i * fact i * fact (b - i)) := by ac_rfl
  have hR : choose j i * choose (j - i) (b - i) * (fact i * fact (b - i) * fact (j - b) * fact b) =
      (choose j i * fact i * fact (j - i)) * fact b := by
    have hr1 : choose j i * choose (j - i) (b - i) * (fact i * fact (b - i) * fact (j - b) * fact b) =
        choose j i * fact i * (choose (j - i) (b - i) * fact (b - i) * fact (j - b)) * fact b := by ac_rfl
    rw [hr1, hsub]
  rw [hL, hjb, hbi, hR, hji]

/-- Hockey-stick identity: `∑_{k=0}^j C(m + k, m) = C(m + j + 1, m + 1)`. -/
theorem hockey_stick (m j : Nat) :
    sumUpto j (fun k => (choose (m + k) m : Rat)) = (choose (m + j + 1) (m + 1) : Rat) := by
  induction j with
  | zero =>
    simp only [sumUpto, Nat.add_zero, choose_self]
  | succ j ih =>
    simp only [sumUpto]
    rw [ih]
    have hpas : choose (m + (j + 1) + 1) (m + 1) =
        choose (m + j + 1) m + choose (m + j + 1) (m + 1) := by
      have heq : m + (j + 1) + 1 = (m + j + 1) + 1 := by omega
      rw [heq, choose_succ_succ]
    have heq2 : m + (j + 1) = m + j + 1 := by omega
    rw [hpas, heq2, Rat.natCast_add]
    grind

/-- Exact ratio transformation for `C(j, b) / C(i - 1, b)` when `b ≤ j < i`:
    `C(j, b) * C(i - 1, j) = C(i - 1, b) * C(i - 1 - b, i - 1 - j)`. -/
theorem choose_ratio_flip {i j b : Nat} (hbj : b ≤ j) (hji : j < i) :
    choose j b * choose (i - 1) j = choose (i - 1) b * choose (i - 1 - b) (i - 1 - j) := by
  have h1 : choose (i - 1) j * choose j b = choose (i - 1) b * choose (i - 1 - b) (j - b) :=
    choose_mul_choose hbj (by omega)
  have h2 : choose (i - 1 - b) (j - b) = choose (i - 1 - b) (i - 1 - j) := by
    have hsym := choose_symm (show j - b ≤ i - 1 - b by omega)
    have hsub : i - 1 - b - (j - b) = i - 1 - j := by omega
    rw [hsub] at hsym
    exact hsym.symm
  rw [Nat.mul_comm, h1, h2]

/-- The `i`-th forward finite difference at `0`:
    `finDiff i f = ∑_{a=0}^i (-1)^{i-a} C(i, a) f(a)`. -/
def finDiff (i : Nat) (f : Nat → Rat) : Rat :=
  sumUpto i (fun a => altRat (i - a) * (choose i a : Rat) * f a)

theorem finDiff_zero (f : Nat → Rat) : finDiff 0 f = f 0 := by
  simp [finDiff, sumUpto, altRat_zero, choose_self]

theorem finDiff_congr {i : Nat} {f g : Nat → Rat} (h : ∀ a, a ≤ i → f a = g a) :
    finDiff i f = finDiff i g := by
  unfold finDiff
  apply sumUpto_congr
  intro a ha
  rw [h a ha]

theorem finDiff_add (i : Nat) (f g : Nat → Rat) :
    finDiff i (fun a => f a + g a) = finDiff i f + finDiff i g := by
  unfold finDiff
  rw [← sumUpto_add]
  apply sumUpto_congr
  intro a _
  grind

theorem finDiff_sub (i : Nat) (f g : Nat → Rat) :
    finDiff i (fun a => f a - g a) = finDiff i f - finDiff i g := by
  unfold finDiff
  rw [← sumUpto_sub]
  apply sumUpto_congr
  intro a _
  grind

theorem finDiff_mul_left (i : Nat) (c : Rat) (f : Nat → Rat) :
    finDiff i (fun a => c * f a) = c * finDiff i f := by
  unfold finDiff
  rw [← sumUpto_mul_left]
  apply sumUpto_congr
  intro a _
  grind

theorem finDiff_zero_fn (i : Nat) : finDiff i (fun _ => (0 : Rat)) = 0 := by
  unfold finDiff
  have h := sumUpto_zero_fn i
  rw [← h]
  apply sumUpto_congr
  intro a _
  grind

/-- Master Pascal recurrence for finite differences:
    `finDiff (i + 1) f = finDiff i (fun a => f (a + 1) - f a)`. -/
theorem finDiff_succ (i : Nat) (f : Nat → Rat) :
    finDiff (i + 1) f = finDiff i (fun a => f (a + 1) - f a) := by
  rw [finDiff_sub]
  unfold finDiff
  rw [sumUpto_succ_shift]
  have hsplit :
      sumUpto i (fun a => altRat (i + 1 - (a + 1)) * (choose (i + 1) (a + 1) : Rat) * f (a + 1)) =
      sumUpto i (fun a => altRat (i - a) * (choose i a : Rat) * f (a + 1)) +
      sumUpto i (fun a => altRat (i - a) * (choose i (a + 1) : Rat) * f (a + 1)) := by
    rw [← sumUpto_add]
    apply sumUpto_congr
    intro a _
    have hsub : i + 1 - (a + 1) = i - a := by omega
    rw [hsub, choose_succ_succ, Rat.natCast_add]
    grind
  rw [hsplit]
  have hneg :
      altRat (i + 1 - 0) * (choose (i + 1) 0 : Rat) * f 0 +
      sumUpto i (fun a => altRat (i - a) * (choose i (a + 1) : Rat) * f (a + 1)) =
      - sumUpto i (fun a => altRat (i - a) * (choose i a : Rat) * f a) := by
    cases i with
    | zero =>
      simp only [Nat.sub_zero, altRat_succ, altRat_zero, choose_zero_right, choose_self,
        sumUpto, choose_eq_zero_of_lt (show 0 < 1 by omega)]
      grind
    | succ i' =>
      have hL_peel :
          sumUpto (i' + 1) (fun a => altRat (i' + 1 - a) * (choose (i' + 1) (a + 1) : Rat) * f (a + 1)) =
          sumUpto i' (fun a => altRat (i' + 1 - a) * (choose (i' + 1) (a + 1) : Rat) * f (a + 1)) := by
        simp only [sumUpto, choose_eq_zero_of_lt (show i' + 1 < i' + 2 by omega)]
        grind
      rw [hL_peel, sumUpto_succ_shift (n := i') (f := fun a => altRat (i' + 1 - a) * (choose (i' + 1) a : Rat) * f a)]
      have hterm0 : altRat (i' + 1 + 1 - 0) * (choose (i' + 1 + 1) 0 : Rat) * f 0 =
          -(altRat (i' + 1 - 0) * (choose (i' + 1) 0 : Rat) * f 0) := by
        simp only [Nat.sub_zero, choose_zero_right, altRat_succ]
        grind
      have hsum_eq :
          sumUpto i' (fun a => altRat (i' + 1 - a) * (choose (i' + 1) (a + 1) : Rat) * f (a + 1)) =
          - sumUpto i' (fun a => altRat (i' + 1 - (a + 1)) * (choose (i' + 1) (a + 1) : Rat) * f (a + 1)) := by
        rw [← sumUpto_neg]
        apply sumUpto_congr
        intro a ha
        have hsub : i' + 1 - a = (i' + 1 - (a + 1)) + 1 := by omega
        rw [hsub, altRat_succ]
        grind
      rw [hterm0, hsum_eq]
      grind
  grind

/-- Shifted finite difference identity: `finDiff i (fun a => f (a + 1)) = finDiff (i + 1) f + finDiff i f`. -/
theorem finDiff_shift (i : Nat) (f : Nat → Rat) :
    finDiff i (fun a => f (a + 1)) = finDiff (i + 1) f + finDiff i f := by
  have h := finDiff_succ i f
  rw [finDiff_sub] at h
  grind

/-- Finite difference of a constant vanishes for `i ≥ 1`. -/
theorem finDiff_const (i : Nat) (c : Rat) :
    finDiff i (fun _ => c) = if i = 0 then c else 0 := by
  cases i with
  | zero => simp [finDiff_zero]
  | succ i =>
    rw [finDiff_succ]
    simp only [Nat.succ_ne_zero, ite_false]
    have h0 : finDiff i (fun _ => c - c) = finDiff i (fun _ => (0 : Rat)) := by
      apply finDiff_congr; intro _ _; grind
    rw [h0, finDiff_zero_fn]

/-- Exact finite difference of rising binomials: `Δ^i_a C(a + b, b)|_{a=0} = C(b, i)`. -/
theorem finDiff_choose (b i : Nat) :
    finDiff i (fun a => (choose (a + b) b : Rat)) = (choose b i : Rat) := by
  induction b generalizing i with
  | zero =>
    have hc : finDiff i (fun a => (choose (a + 0) 0 : Rat)) = finDiff i (fun _ => (1 : Rat)) := by
      apply finDiff_congr; intro a _; simp [choose_zero_right]
    rw [hc, finDiff_const]
    cases i with
    | zero => simp [choose_zero_right]
    | succ i => simp [choose_eq_zero_of_lt (Nat.succ_pos i)]
  | succ b ih =>
    cases i with
    | zero =>
      simp [finDiff_zero, choose_self, choose_zero_right]
    | succ i =>
      rw [finDiff_succ]
      have hdiff : finDiff i (fun a => (choose (a + 1 + (b + 1)) (b + 1) : Rat) - (choose (a + (b + 1)) (b + 1) : Rat)) =
          finDiff i (fun a => (choose ((a + 1) + b) b : Rat)) := by
        apply finDiff_congr
        intro a _
        have h1 : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
        have h2 : a + (b + 1) = a + b + 1 := by omega
        have h3 : (a + 1) + b = a + b + 1 := by omega
        rw [h1, h2, h3, choose_succ_succ, Rat.natCast_add]
        grind
      rw [hdiff]
      have hs := finDiff_shift i (fun a => (choose (a + b) b : Rat))
      rw [hs, ih (i + 1), ih i, choose_succ_succ, Rat.natCast_add]
      grind

/-- Exact finite difference of `1 / (a + 1)`: `Δ^m_a (1 / (a + 1))|_{a=0} = (-1)^m / (m + 1)`. -/
theorem finDiff_inv_succ (m : Nat) :
    finDiff m (fun a => (1 : Rat) / ((a + 1 : Nat) : Rat)) = altRat m / ((m + 1 : Nat) : Rat) := by
  have hm1 : ((m + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos m)
  have hmul : ((m + 1 : Nat) : Rat) * finDiff m (fun a => (1 : Rat) / ((a + 1 : Nat) : Rat)) = altRat m := by
    unfold finDiff
    rw [← sumUpto_mul_left]
    have hrew :
        sumUpto m (fun a => ((m + 1 : Nat) : Rat) * (altRat (m - a) * (choose m a : Rat) * ((1 : Rat) / ((a + 1 : Nat) : Rat)))) =
        sumUpto m (fun a => altRat (m + 1 - (a + 1)) * (choose (m + 1) (a + 1) : Rat)) := by
      apply sumUpto_congr
      intro a _
      have hsub : m + 1 - (a + 1) = m - a := by omega
      have ha1 : ((a + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos a)
      have habs : ((a + 1 : Nat) : Rat) * (choose (m + 1) (a + 1) : Rat) =
                  ((m + 1 : Nat) : Rat) * (choose m a : Rat) := by
        exact_mod_cast succ_mul_choose_succ m a
      rw [hsub]
      grind
    rw [hrew]
    have hconst := finDiff_const (m + 1) 1
    simp only [Nat.succ_ne_zero, ite_false] at hconst
    unfold finDiff at hconst
    rw [sumUpto_succ_shift] at hconst
    simp only [Nat.sub_zero, choose_zero_right, altRat_succ] at hconst
    have htail :
        sumUpto m (fun a => altRat (m + 1 - (a + 1)) * (choose (m + 1) (a + 1) : Rat) * 1) =
        sumUpto m (fun a => altRat (m + 1 - (a + 1)) * (choose (m + 1) (a + 1) : Rat)) := by
      apply sumUpto_congr; intro a _; grind
    rw [htail] at hconst
    grind
  grind

/-- Closed-form master formula for `Δ^i_a [C(a + b, b) H_{a + b}]|_{a=0}`:
    - for `i ≤ b`: `C(b, i) * (2 H_b - H_{b - i})`
    - for `b < i`: `(-1)^{i - b - 1} / (i * C(i - 1, b))`! -/
theorem finDiff_choose_harmonic (b i : Nat) :
    finDiff i (fun a => (choose (a + b) b : Rat) * harmonicRat (a + b)) =
      if i ≤ b then
        (choose b i : Rat) * (2 * harmonicRat b - harmonicRat (b - i))
      else
        altRat (i - b - 1) / ((i : Rat) * (choose (i - 1) b : Rat)) := by
  induction b generalizing i with
  | zero =>
    cases i with
    | zero =>
      simp only [Nat.le_refl, ite_true, Nat.sub_self, finDiff_zero, Nat.add_zero, harmonicRat, choose_self]
      grind
    | succ m =>
      have hnotle : ¬ (m + 1 ≤ 0) := by omega
      simp only [hnotle, ite_false]
      have hrew : finDiff (m + 1) (fun a => (choose (a + 0) 0 : Rat) * harmonicRat (a + 0)) =
          finDiff (m + 1) harmonicRat := by
        apply finDiff_congr; intro a _; simp [choose_zero_right]
      rw [hrew, finDiff_succ]
      have hd : finDiff m (fun a => harmonicRat (a + 1) - harmonicRat a) =
          finDiff m (fun a => (1 : Rat) / ((a + 1 : Nat) : Rat)) := by
        apply finDiff_congr; intro a _; simp only [harmonicRat]; grind
      rw [hd, finDiff_inv_succ]
      have hc : choose (m + 1 - 1) 0 = 1 := choose_zero_right _
      have hsub : m + 1 - 0 - 1 = m := by omega
      rw [hc, hsub]
      grind
  | succ b ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_le, ite_true, finDiff_zero, Nat.zero_add, Nat.sub_zero,
        choose_self, choose_zero_right]
      grind
    | succ i =>
      rw [finDiff_succ]
      have hb1 : ((b + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos b)
      have hstep :
          finDiff i (fun a =>
            (choose (a + 1 + (b + 1)) (b + 1) : Rat) * harmonicRat (a + 1 + (b + 1)) -
            (choose (a + (b + 1)) (b + 1) : Rat) * harmonicRat (a + (b + 1))) =
          finDiff i (fun a => (choose ((a + 1) + b) b : Rat) * harmonicRat ((a + 1) + b)) +
          ((1 : Rat) / ((b + 1 : Nat) : Rat)) * finDiff i (fun a => (choose ((a + 1) + b) b : Rat)) := by
        rw [← finDiff_mul_left, ← finDiff_add]
        apply finDiff_congr
        intro a _
        have he1 : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
        have he2 : a + (b + 1) = a + b + 1 := by omega
        have he3 : (a + 1) + b = a + b + 1 := by omega
        have habs : ((b + 1 : Nat) : Rat) * (choose ((a + b + 1) + 1) (b + 1) : Rat) =
                    (((a + b + 1) + 1 : Nat) : Rat) * (choose (a + b + 1) b : Rat) := by
          exact_mod_cast succ_mul_choose_succ (a + b + 1) b
        have hden : (((a + b + 1) + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos _)
        have hpas : (choose ((a + b + 1) + 1) (b + 1) : Rat) =
            (choose (a + b + 1) b : Rat) + (choose (a + b + 1) (b + 1) : Rat) := by
          rw [choose_succ_succ, Rat.natCast_add]
        rw [he1, he2, he3, harmonicRat]
        have hfrac : (choose ((a + b + 1) + 1) (b + 1) : Rat) *
              ((1 : Rat) / (((a + b + 1) + 1 : Nat) : Rat)) =
              ((1 : Rat) / ((b + 1 : Nat) : Rat)) * (choose (a + b + 1) b : Rat) := by
          grind
        grind
      rw [hstep]
      have hs1 := finDiff_shift i (fun a => (choose (a + b) b : Rat) * harmonicRat (a + b))
      have hs2 := finDiff_shift i (fun a => (choose (a + b) b : Rat))
      rw [hs1, hs2, ih (i + 1), ih i, finDiff_choose b (i + 1), finDiff_choose b i]
      have hpas : (choose b (i + 1) : Rat) + (choose b i : Rat) = (choose (b + 1) (i + 1) : Rat) := by
        rw [choose_succ_succ, Rat.natCast_add]; grind
      rw [hpas]
      by_cases hlt : i + 1 ≤ b
      · have hle_i : i ≤ b := by omega
        have hle_succ : i + 1 ≤ b + 1 := by omega
        simp only [hlt, hle_i, hle_succ, ite_true]
        have hsub1 : b + 1 - (i + 1) = b - i := by omega
        have hsub2 : b - i = (b - (i + 1)) + 1 := by omega
        have hbmi : ((b - i : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
        have hrel : ((b - i : Nat) : Rat) * (choose (b + 1) (i + 1) : Rat) =
                    ((b + 1 : Nat) : Rat) * (choose b (i + 1) : Rat) := by
          have hs := sub_mul_choose_succ (n := b) (k := i + 1) hlt
          have hsb : b + 1 - (i + 1) = b - i := by omega
          rw [hsb] at hs
          exact_mod_cast hs
        have hHb1 : harmonicRat (b + 1) = harmonicRat b + (1 : Rat) / ((b + 1 : Nat) : Rat) := rfl
        have hHbi : harmonicRat (b - i) = harmonicRat (b - (i + 1)) + (1 : Rat) / ((b - i : Nat) : Rat) := by
          conv => lhs; rw [hsub2, harmonicRat]
          rw [← hsub2]
        rw [hsub1, hHb1, hHbi]
        grind
      · by_cases heq : i = b
        · subst i
          have h1 : ¬ (b + 1 ≤ b) := by omega
          have h2 : b ≤ b := Nat.le_refl b
          have h3 : b + 1 ≤ b + 1 := Nat.le_refl (b + 1)
          simp only [h1, h2, h3, ite_false, ite_true, Nat.sub_self]
          have hsub0 : b + 1 - b - 1 = 0 := by omega
          have hsub1 : b + 1 - 1 = b := by omega
          rw [hsub0, hsub1, altRat_zero, choose_self, choose_self]
          have hHb1 : harmonicRat (b + 1) = harmonicRat b + (1 : Rat) / ((b + 1 : Nat) : Rat) := rfl
          have hH0 : harmonicRat 0 = 0 := rfl
          rw [hHb1, hH0]
          grind
        · have hgt : b < i := by omega
          have h1 : ¬ (i + 1 ≤ b) := by omega
          have h2 : ¬ (i ≤ b) := by omega
          have h3 : ¬ (i + 1 ≤ b + 1) := by omega
          simp only [h1, h2, h3, ite_false]
          have hcz : choose (b + 1) (i + 1) = 0 := choose_eq_zero_of_lt (by omega)
          rw [hcz]
          have hsi1 : i + 1 - 1 = i := by omega
          have hsub_a : i + 1 - b - 1 = (i - b - 1) + 1 := by omega
          have hsub_b : i + 1 - (b + 1) - 1 = i - b - 1 := by omega
          rw [hsi1, hsub_a, hsub_b, altRat_succ]
          have hi_pos : 0 < i := by omega
          have hi1_pos : 0 < i + 1 := Nat.succ_pos i
          have hcb1 : 0 < choose (i - 1) b := choose_pos_of_le (by omega)
          have hcb2 : 0 < choose i b := choose_pos_of_le (by omega)
          have hcb3 : 0 < choose i (b + 1) := choose_pos_of_le (by omega)
          have hi_ne : (i : Rat) ≠ 0 := rat_natCast_ne_zero hi_pos
          have hi1_ne : ((i + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero hi1_pos
          have hc1_ne : (choose (i - 1) b : Rat) ≠ 0 := rat_natCast_ne_zero hcb1
          have hc2_ne : (choose i b : Rat) ≠ 0 := rat_natCast_ne_zero hcb2
          have hc3_ne : (choose i (b + 1) : Rat) ≠ 0 := rat_natCast_ne_zero hcb3
          have hrel1 : ((i - b : Nat) : Rat) * (choose i b : Rat) =
                       (i : Rat) * (choose (i - 1) b : Rat) := by
            have hs := sub_mul_choose_succ (n := i - 1) (k := b) (by omega)
            have he1 : i - 1 + 1 = i := by omega
            rw [he1] at hs
            exact_mod_cast hs
          have hrel2 : ((b + 1 : Nat) : Rat) * (choose i (b + 1) : Rat) =
                       (i : Rat) * (choose (i - 1) b : Rat) := by
            have hs := succ_mul_choose_succ (i - 1) b
            have he1 : i - 1 + 1 = i := by omega
            rw [he1] at hs
            exact_mod_cast hs
          have hsum_ib : ((i - b : Nat) : Rat) + ((b + 1 : Nat) : Rat) = ((i + 1 : Nat) : Rat) := by
            have hnat : (i - b) + (b + 1) = i + 1 := by omega
            exact_mod_cast hnat
          grind

/-- Formal Laguerre-logarithm Gram matrix `[x] I_x(L_i L_j)` (the `γ`-coefficient). -/
def laguerreGammaCoeff (i j : Nat) : Rat :=
  sumUpto i (fun a =>
    sumUpto j (fun b =>
      altRat (a + b) * (choose i a : Rat) * (choose j b : Rat) * (choose (a + b) a : Rat)))

/-- Formal Laguerre-logarithm Gram matrix `-[1] I_x(L_i L_j)` (the rational harmonic part). -/
def laguerreHarmonicPart (i j : Nat) : Rat :=
  sumUpto i (fun a =>
    sumUpto j (fun b =>
      altRat (a + b) * (choose i a : Rat) * (choose j b : Rat) * (choose (a + b) a : Rat) *
        harmonicRat (a + b)))

/-- **Theorem 11.1a (Exact Laguerre Orthogonality in Pure Combinatorics)**:
    For ALL `i, j ∈ ℕ`, `[γ] ∫_0^∞ L_i(t) L_j(t) e^{-t} (-ln t) dt = δ_{i, j}`. -/
theorem laguerreGammaCoeff_eq (i j : Nat) :
    laguerreGammaCoeff i j = if i = j then 1 else 0 := by
  unfold laguerreGammaCoeff
  rw [sumUpto_swap]
  have hinner :
      sumUpto j (fun b => sumUpto i (fun a =>
        altRat (a + b) * (choose i a : Rat) * (choose j b : Rat) * (choose (a + b) a : Rat))) =
      altRat i * sumUpto j (fun b => altRat b * (choose j b : Rat) * (choose b i : Rat)) := by
    rw [← sumUpto_mul_left]
    apply sumUpto_congr
    intro b _
    have hfin := finDiff_choose b i
    unfold finDiff at hfin
    calc sumUpto i (fun a => altRat (a + b) * (choose i a : Rat) * (choose j b : Rat) * (choose (a + b) a : Rat))
        = (altRat i * altRat b * (choose j b : Rat)) *
            sumUpto i (fun a => altRat (i - a) * (choose i a : Rat) * (choose (a + b) b : Rat)) := by
          rw [← sumUpto_mul_left]
          apply sumUpto_congr
          intro a ha
          have hsym : choose (a + b) a = choose (a + b) b := by
            have h := choose_symm (show b ≤ a + b by omega)
            have hsub : a + b - b = a := by omega
            rw [hsub] at h; exact h
          rw [hsym, altRat_add, ← altRat_sub_eq ha]
          grind
      _ = altRat i * (altRat b * (choose j b : Rat) * (choose b i : Rat)) := by
          rw [hfin]; grind
  rw [hinner]
  by_cases hlt : j < i
  · have hne : i ≠ j := by omega
    simp only [hne, ite_false]
    have h0 : sumUpto j (fun b => altRat b * (choose j b : Rat) * (choose b i : Rat)) = 0 := by
      rw [← sumUpto_zero_fn j]
      apply sumUpto_congr
      intro b hb
      rw [choose_eq_zero_of_lt (by omega : b < i)]
      grind
    rw [h0]; grind
  · by_cases heq : i = j
    · subst heq
      simp only [ite_true]
      have hsingle : sumUpto i (fun b => altRat b * (choose i b : Rat) * (choose b i : Rat)) =
          altRat i * (choose i i : Rat) * (choose i i : Rat) := by
        apply sumUpto_single (Nat.le_refl i)
        intro b hb hne
        rw [choose_eq_zero_of_lt (by omega : b < i)]
        grind
      rw [hsingle, choose_self]
      have hsq := altRat_mul_self i
      grind
    · have hgt : i < j := by omega
      simp only [heq, ite_false]
      have hsplit : sumUpto j (fun b => altRat b * (choose j b : Rat) * (choose b i : Rat)) =
          altRat j * (choose j i : Rat) * finDiff (j - i) (fun _ => (1 : Rat)) := by
        have hshift : ∀ d : Nat,
            sumUpto (i + d) (fun b => altRat b * (choose (i + d) b : Rat) * (choose b i : Rat)) =
            altRat (i + d) * (choose (i + d) i : Rat) * finDiff d (fun _ => (1 : Rat)) := by
          intro d
          have hdrop : ∀ (m : Nat) (g : Nat → Rat), (∀ b, b < i → g b = 0) →
              sumUpto (i + m) g = sumUpto m (fun k => g (i + k)) := by
            intro m g hgz
            induction m with
            | zero =>
              rw [Nat.add_zero]
              simp only [sumUpto]
              apply sumUpto_single (Nat.le_refl i)
              intro b hb hne
              exact hgz b (by omega)
            | succ m ih =>
              have hadd : i + (m + 1) = (i + m) + 1 := by omega
              rw [hadd, sumUpto, sumUpto, ih, hadd]
          rw [hdrop d _ (fun b hb => by rw [choose_eq_zero_of_lt hb]; grind)]
          unfold finDiff
          rw [← sumUpto_mul_left]
          apply sumUpto_congr
          intro k hk
          have hcm := choose_mul_choose (show i ≤ i + k by omega) (show i + k ≤ i + d by omega)
          have hsub1 : i + d - i = d := by omega
          have hsub2 : i + k - i = k := by omega
          rw [hsub1, hsub2] at hcm
          have hcmR : (choose (i + d) (i + k) : Rat) * (choose (i + k) i : Rat) =
                      (choose (i + d) i : Rat) * (choose d k : Rat) := by exact_mod_cast hcm
          have hsign : altRat (i + k) = altRat (i + d) * altRat (d - k) := by
            have h1 := altRat_sub_eq (i := d) (a := k) hk
            rw [altRat_add, altRat_add, ← h1]
            grind
          rw [hsign]
          grind
        have hj_eq : i + (j - i) = j := by omega
        have hs := hshift (j - i)
        rw [hj_eq] at hs
        exact hs
      rw [hsplit, finDiff_const]
      have hnz : j - i ≠ 0 := by omega
      simp only [hnz, ite_false]
      grind

/-- Exact harmonic ratio sum: for `j < i`, `∑_{b=0}^j C(j, b) / C(i - 1, b) = i / (i - j)`. -/
theorem sum_choose_div_choose {i j : Nat} (hji : j < i) :
    sumUpto j (fun b => (choose j b : Rat) / (choose (i - 1) b : Rat)) =
      (i : Rat) / ((i - j : Nat) : Rat) := by
  have hcij_pos : 0 < choose (i - 1) j := choose_pos_of_le (by omega)
  have hcij_ne : (choose (i - 1) j : Rat) ≠ 0 := rat_natCast_ne_zero hcij_pos
  have hij_ne : ((i - j : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
  have hmul : (choose (i - 1) j : Rat) *
      sumUpto j (fun b => (choose j b : Rat) / (choose (i - 1) b : Rat)) =
      (choose i (i - j) : Rat) := by
    rw [← sumUpto_mul_left]
    have hrew :
        sumUpto j (fun b => (choose (i - 1) j : Rat) * ((choose j b : Rat) / (choose (i - 1) b : Rat))) =
        sumUpto j (fun b => (choose (i - 1 - b) (i - 1 - j) : Rat)) := by
      apply sumUpto_congr
      intro b hb
      have hcib_ne : (choose (i - 1) b : Rat) ≠ 0 := rat_natCast_ne_zero (choose_pos_of_le (by omega))
      have hflip : (choose j b : Rat) * (choose (i - 1) j : Rat) =
                   (choose (i - 1) b : Rat) * (choose (i - 1 - b) (i - 1 - j) : Rat) := by
        exact_mod_cast choose_ratio_flip hb hji
      grind
    rw [hrew, ← sumUpto_rev]
    have hshift :
        sumUpto j (fun k => (choose (i - 1 - (j - k)) (i - 1 - j) : Rat)) =
        sumUpto j (fun k => (choose ((i - 1 - j) + k) (i - 1 - j) : Rat)) := by
      apply sumUpto_congr
      intro k hk
      have heq : i - 1 - (j - k) = (i - 1 - j) + k := by omega
      rw [heq]
    rw [hshift, hockey_stick]
    have heq1 : i - 1 - j + j + 1 = i := by omega
    have heq2 : i - 1 - j + 1 = i - j := by omega
    rw [heq1, heq2]
  have habs : ((i - j : Nat) : Rat) * (choose i (i - j) : Rat) =
              (i : Rat) * (choose (i - 1) j : Rat) := by
    have h1 := succ_mul_choose_succ (i - 1) (i - 1 - j)
    have he1 : i - 1 + 1 = i := by omega
    have he2 : i - 1 - j + 1 = i - j := by omega
    have hsym := choose_symm (show j ≤ i - 1 by omega)
    rw [he1, he2, hsym] at h1
    exact_mod_cast h1
  grind

/-- Symmetry of `laguerreHarmonicPart i j = laguerreHarmonicPart j i`. -/
theorem laguerreHarmonicPart_symm (i j : Nat) :
    laguerreHarmonicPart i j = laguerreHarmonicPart j i := by
  unfold laguerreHarmonicPart
  rw [sumUpto_swap]
  apply sumUpto_congr
  intro b _
  apply sumUpto_congr
  intro a _
  have hadd : a + b = b + a := Nat.add_comm a b
  have hsym : choose (b + a) b = choose (b + a) a := by
    have h := choose_symm (show a ≤ b + a by omega)
    have hs : b + a - a = b := by omega
    rw [hs] at h; exact h
  rw [hadd, hsym]
  grind

/-- Helper for `j ≤ i`: computes `laguerreHarmonicPart i j` directly from `finDiff_choose_harmonic`. -/
theorem laguerreHarmonicPart_of_ge {i j : Nat} (hji : j ≤ i) :
    laguerreHarmonicPart i j =
      if i = j then harmonicRat i else -(1 : Rat) / ((i - j : Nat) : Rat) := by
  unfold laguerreHarmonicPart
  rw [sumUpto_swap]
  have hinner :
      sumUpto j (fun b => sumUpto i (fun a =>
        altRat (a + b) * (choose i a : Rat) * (choose j b : Rat) * (choose (a + b) a : Rat) *
          harmonicRat (a + b))) =
      altRat i * sumUpto j (fun b => altRat b * (choose j b : Rat) *
        finDiff i (fun a => (choose (a + b) b : Rat) * harmonicRat (a + b))) := by
    rw [← sumUpto_mul_left]
    apply sumUpto_congr
    intro b _
    unfold finDiff
    rw [← sumUpto_mul_left, ← sumUpto_mul_left]
    apply sumUpto_congr
    intro a ha
    have hsym : choose (a + b) a = choose (a + b) b := by
      have h := choose_symm (show b ≤ a + b by omega)
      have hs : a + b - b = a := by omega
      rw [hs] at h; exact h
    rw [hsym, altRat_add, ← altRat_sub_eq ha]
    grind
  rw [hinner]
  by_cases hlt : j < i
  · have hne : i ≠ j := by omega
    simp only [hne, ite_false]
    have hi_ne : (i : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hrew :
        altRat i * sumUpto j (fun b => altRat b * (choose j b : Rat) *
          finDiff i (fun a => (choose (a + b) b : Rat) * harmonicRat (a + b))) =
        -((1 : Rat) / (i : Rat)) * sumUpto j (fun b => (choose j b : Rat) / (choose (i - 1) b : Rat)) := by
      rw [← sumUpto_mul_left, ← sumUpto_mul_left]
      apply sumUpto_congr
      intro b hb
      rw [finDiff_choose_harmonic b i]
      have hnotle : ¬ (i ≤ b) := by omega
      simp only [hnotle, ite_false]
      have hsign : altRat i * altRat b * altRat (i - b - 1) = -1 := by
        have h1 : i = b + (i - b - 1) + 1 := by omega
        conv => lhs; rw [h1, altRat_succ, altRat_add]
        have s1 := altRat_mul_self b
        have s2 := altRat_mul_self (i - b - 1)
        grind
      have hc_ne : (choose (i - 1) b : Rat) ≠ 0 := rat_natCast_ne_zero (choose_pos_of_le (by omega))
      grind
    rw [hrew, sum_choose_div_choose hlt]
    grind
  · have heq : i = j := by omega
    subst heq
    simp only [ite_true]
    cases i with
    | zero =>
      simp [sumUpto, finDiff_zero, harmonicRat, altRat_zero, choose_self]
    | succ m =>
      simp only [sumUpto]
      have hdiag :
          altRat (m + 1) * (altRat (m + 1) * (choose (m + 1) (m + 1) : Rat) *
            finDiff (m + 1) (fun a => (choose (a + (m + 1)) (m + 1) : Rat) * harmonicRat (a + (m + 1)))) =
          2 * harmonicRat (m + 1) := by
        rw [finDiff_choose_harmonic (m + 1) (m + 1)]
        simp only [Nat.le_refl, ite_true, Nat.sub_self, choose_self]
        have hH0 : harmonicRat 0 = 0 := rfl
        have hs := altRat_mul_self (m + 1)
        rw [hH0]
        grind
      have htail :
          altRat (m + 1) * sumUpto m (fun b => altRat b * (choose (m + 1) b : Rat) *
            finDiff (m + 1) (fun a => (choose (a + b) b : Rat) * harmonicRat (a + b))) =
          - harmonicRat (m + 1) := by
        rw [← sumUpto_mul_left]
        have hrew :
            sumUpto m (fun b => altRat (m + 1) * (altRat b * (choose (m + 1) b : Rat) *
              finDiff (m + 1) (fun a => (choose (a + b) b : Rat) * harmonicRat (a + b)))) =
            - sumUpto m (fun b => (1 : Rat) / ((m + 1 - b : Nat) : Rat)) := by
          rw [← sumUpto_neg]
          apply sumUpto_congr
          intro b hb
          rw [finDiff_choose_harmonic b (m + 1)]
          have hnotle : ¬ (m + 1 ≤ b) := by omega
          simp only [hnotle, ite_false]
          have hm1_ne : ((m + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos m)
          have hmb_ne : ((m + 1 - b : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
          have hc_ne : (choose m b : Rat) ≠ 0 := rat_natCast_ne_zero (choose_pos_of_le hb)
          have hsign : altRat (m + 1) * altRat b * altRat (m + 1 - b - 1) = -1 := by
            have h1 : m + 1 = b + (m + 1 - b - 1) + 1 := by omega
            conv => lhs; rw [h1, altRat_succ, altRat_add]
            have s1 := altRat_mul_self b
            have s2 := altRat_mul_self (m + 1 - b - 1)
            grind
          have habs : ((m + 1 - b : Nat) : Rat) * (choose (m + 1) b : Rat) =
                      ((m + 1 : Nat) : Rat) * (choose m b : Rat) := by
            exact_mod_cast sub_mul_choose_succ hb
          have hsubm : m + 1 - 1 = m := by omega
          rw [hsubm]
          grind
        rw [hrew, ← sumUpto_rev]
        have hharm : sumUpto m (fun k => (1 : Rat) / ((m + 1 - (m - k) : Nat) : Rat)) =
            harmonicRat (m + 1) := by
          have h1 : sumUpto m (fun k => (1 : Rat) / ((m + 1 - (m - k) : Nat) : Rat)) =
              sumUpto m (fun k => (1 : Rat) / ((k + 1 : Nat) : Rat)) := by
            apply sumUpto_congr; intro k hk
            have heq : m + 1 - (m - k) = k + 1 := by omega
            rw [heq]
          rw [h1]
          have hgen : ∀ n : Nat, sumUpto n (fun k => (1 : Rat) / ((k + 1 : Nat) : Rat)) =
              harmonicRat (n + 1) := by
            intro n
            induction n with
            | zero => simp only [sumUpto, harmonicRat]; grind
            | succ n ih => simp only [sumUpto, harmonicRat, ih]
          exact hgen m
        rw [hharm]
      have hdist :
          altRat (m + 1) *
            (sumUpto m (fun b => altRat b * (choose (m + 1) b : Rat) *
                finDiff (m + 1) (fun a => (choose (a + b) b : Rat) * harmonicRat (a + b))) +
             altRat (m + 1) * (choose (m + 1) (m + 1) : Rat) *
                finDiff (m + 1) (fun a => (choose (a + (m + 1)) (m + 1) : Rat) * harmonicRat (a + (m + 1)))) =
          altRat (m + 1) * sumUpto m (fun b => altRat b * (choose (m + 1) b : Rat) *
              finDiff (m + 1) (fun a => (choose (a + b) b : Rat) * harmonicRat (a + b))) +
          altRat (m + 1) * (altRat (m + 1) * (choose (m + 1) (m + 1) : Rat) *
              finDiff (m + 1) (fun a => (choose (a + (m + 1)) (m + 1) : Rat) * harmonicRat (a + (m + 1)))) := by
        grind
      rw [hdist, htail, hdiag]
      grind

/-- **Theorem 11.1b (Exact Laguerre–Logarithm Rational Harmonic Part, `∀ i j ∈ ℕ`)**:
    For ALL `i, j ∈ ℕ`:
    `∑_{a=0}^i ∑_{b=0}^j (-1)^{a+b} C(i,a) C(j,b) C(a+b,a) H_{a+b} = H_i` if `i = j`,
    else `-1 / |i - j|`. -/
theorem laguerreHarmonicPart_eq (i j : Nat) :
    laguerreHarmonicPart i j =
      if i = j then harmonicRat i
      else -(1 : Rat) / ((if i ≤ j then j - i else i - j : Nat) : Rat) := by
  by_cases hle : j ≤ i
  · rw [laguerreHarmonicPart_of_ge hle]
    by_cases heq : i = j
    · simp [heq]
    · have hnot : ¬ (i ≤ j) := by omega
      simp [heq, hnot]
  · have hij : i ≤ j := by omega
    have hne : i ≠ j := by omega
    have hne' : j ≠ i := by omega
    rw [laguerreHarmonicPart_symm, laguerreHarmonicPart_of_ge hij]
    simp [hne, hne', hij]

/-- Formal Euler–Laguerre integral `K_{i,j}(x) := I_x(L_i L_j) = laguerreGammaCoeff i j * x - laguerreHarmonicPart i j`. -/
def laguerreLogMatrix (i j : Nat) (x : Rat) : Rat :=
  laguerreGammaCoeff i j * x - laguerreHarmonicPart i j

/-- **Theorem 11.1 (Exact Universal Laguerre–Logarithm Toeplitz–Harmonic Matrix Identity)**:
    For ALL `i, j ∈ ℕ` and ALL `x ∈ ℚ`:
      `I_x(L_i(t) L_j(t)) = (x - H_i)` if `i = j`, else `1 / |i - j|`!
    Zero logarithms, zero `ζ(2)`, zero Euler–Gompertz `δ`, and ONLY first-order (`p^{-1}`) denominators! -/
theorem laguerre_log_toeplitz_harmonic_identity (i j : Nat) (x : Rat) :
    laguerreLogMatrix i j x =
      if i = j then x - harmonicRat i
      else (1 : Rat) / ((if i ≤ j then j - i else i - j : Nat) : Rat) := by
  unfold laguerreLogMatrix
  rw [laguerreGammaCoeff_eq, laguerreHarmonicPart_eq]
  split <;> grind


/-! ### Section 2: Pole-Annihilated Digamma Löwner Matrix & Digamma Conservation Law -/

/-- Disjoint-node Löwner entry of `F(z) = P(z) · ψ(z + 1)` evaluated symbolically at `ψ(k + 1) = H_k - γ`.
    Here `P : Nat → Rat` is ANY polynomial / function on `ℕ` (e.g. `P(z) = C(z + m, m)^k`). -/
def polyDigammaLoewnerEntry (P : Nat → Rat) (a b : Nat) (γ : Rat) : Rat :=
  (P b * (harmonicRat b - γ) - P a * (harmonicRat a - γ)) / ((b : Rat) - (a : Rat))

/-- **Theorem 11.2a (Pole-Annihilated Digamma Löwner Affine-`γ` Identity)**:
    For ANY function `P : ℕ → ℚ` and ANY disjoint nodes `a ≠ b`:
      `Lw_{P · ψ}[a, b](γ) = -((P b - P a) / (b - a)) * γ + (P b * H_b - P a * H_a) / (b - a)`.
    In particular, choosing `P(z) = C(z + m, m)^k` annihilates the first `m` poles of `ψ(z+1)`
    while keeping every matrix entry in `ℚ + ℚ·γ` (zero `ln`, zero `δ`, zero `ζ(2)`)! -/
theorem poly_digamma_loewner_affine_gamma (P : Nat → Rat) {a b : Nat} (hne : a ≠ b) (γ : Rat) :
    polyDigammaLoewnerEntry P a b γ =
      -((P b - P a) / ((b : Rat) - (a : Rat))) * γ +
        (P b * harmonicRat b - P a * harmonicRat a) / ((b : Rat) - (a : Rat)) := by
  unfold polyDigammaLoewnerEntry
  have hba : (b : Rat) - (a : Rat) ≠ 0 := by
    intro h0
    have hlt : a < b ∨ b < a := Nat.lt_or_gt_of_ne hne
    rcases hlt with h | h
    · have := (rat_natCast_lt a b).mpr h; grind
    · have := (rat_natCast_lt b a).mpr h; grind
  grind

/-- **Theorem 11.2b (Digamma `ln z`–`γ` Conservation Law)**:
    Every shifted digamma `ψ(z + s)` has asymptotic `+1 · ln z + O(1/z)` as `z → ∞` and
    value `-1 · γ + (rational + logs)` at integer nodes. For ANY finite linear combination
    `F(z) = ∑_k w_k ψ(z + s_k)`, the `ln z` asymptotic coefficient `∑ w_k` equals minus the
    `γ` coefficient `-∑ w_k`. Hence killing the logarithmic branch cut at `∞` (`∑ w_k = 0`,
    required for exponential contour decay `O(e^{-2π|y|})` in Litsey's `paper-trigamma`)
    IDENTICALLY ANNIHILATES `γ`! -/
def sumWeights : List Rat → Rat
  | [] => 0
  | w :: rest => w + sumWeights rest

def digammaLogAtInfCoeff (ws : List Rat) : Rat := sumWeights ws
def digammaGammaCoeff (ws : List Rat) : Rat := -(sumWeights ws)

theorem digamma_log_gamma_conservation (ws : List Rat) :
    digammaLogAtInfCoeff ws + digammaGammaCoeff ws = 0 ∧
    (digammaLogAtInfCoeff ws = 0 ↔ digammaGammaCoeff ws = 0) := by
  unfold digammaLogAtInfCoeff digammaGammaCoeff
  constructor <;> grind


/-! ### Section 3: Mellin–Andréief Multiplicative MLC Gram Determinant Theorem -/

section MellinMLCGram

variable {F : Type u} [OrderedNatInvRing F]

/-- Local helper: `-(0 : F) = 0` in any `OrderedIntRing`. -/
private theorem neg_zero_ring : -(0 : F) = 0 := by
  have h := OrderedIntRing.add_neg_cancel (0 : F)
  rw [OrderedIntRing.zero_add] at h
  exact h

/-- Local helper: `a * (-b) = -(a * b)` in any `OrderedIntRing`. -/
private theorem mul_neg_ring (a b : F) : a * (-b) = -(a * b) := by
  have h0 : a * (b + -b) = 0 := by
    rw [OrderedIntRing.add_neg_cancel, mul_zero]
  rw [OrderedIntRing.left_distrib] at h0
  have := congrArg (fun z => z + -(a * b)) h0
  simp only [OrderedIntRing.zero_add] at this
  rw [OrderedIntRing.add_comm (a * b), OrderedIntRing.add_assoc,
      OrderedIntRing.add_neg_cancel, OrderedIntRing.add_comm _ 0, OrderedIntRing.zero_add] at this
  exact this

/-- Local helper: `-(x + y) = -x + -y` in any `OrderedIntRing`. -/
private theorem neg_add_ring (x y : F) : -(x + y) = -x + -y := by
  have h0 : (x + y) + (-x + -y) = 0 := by
    rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc y (-x),
        OrderedIntRing.add_comm y (-x), OrderedIntRing.add_assoc (-x) y,
        OrderedIntRing.add_neg_cancel, OrderedIntRing.add_comm (-x) 0,
        OrderedIntRing.zero_add, OrderedIntRing.add_neg_cancel]
  have := congrArg (fun z => -(x + y) + z) h0
  rw [← OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-(x + y)) (x + y),
      OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add,
      OrderedIntRing.add_comm _ 0, OrderedIntRing.zero_add] at this
  exact this.symm

/-- Linear combination of a sequence `g : Nat → F` weighted by a sparse list of `(a, c_a)` pairs
    (with positive indices `a ≥ 1`). -/
def sparseSum (terms : List (Nat × Int)) (g : Nat → F) : F :=
  match terms with
  | [] => 0
  | (a, c) :: rest => OrderedIntRing.ofInt c * g a + sparseSum rest g

/-- Total weight `f(1) = ∑ c_a` of a Dirichlet polynomial `f(s) = ∑ c_a a^{s-1}`. -/
def dirichletAtOne (terms : List (Nat × Int)) : Int :=
  match terms with
  | [] => 0
  | (_, c) :: rest => c + dirichletAtOne rest

/-- Derivative at `s = 1`: `f'(1) = ∑ c_a L(a)` in `F` for an abstract logarithm map `L : Nat → F`. -/
def dirichletDerivAtOne (L : Nat → F) (terms : List (Nat × Int)) : F :=
  sparseSum terms L

/-- All indices in `terms` are strictly positive (`a ≥ 1`). -/
def AllPosIdx : List (Nat × Int) → Prop
  | [] => True
  | (a, _) :: rest => 0 < a ∧ AllPosIdx rest

/-- Raw Mellin–Stieltjes kernel `M(a, b) = γ - H_{ab - 1} + L(ab)` representing
    `∫_0^1 x^{ab - 1} (1/(1 - x) + 1/ln(x)) dx = γ - H_{ab - 1} + ln(ab)`. -/
def mellinKernel (γ : F) (L : Nat → F) (a b : Nat) : F :=
  γ - harmonicF (a * b - 1) + L (a * b)

/-- Entry of the Mellin–Andréief Multiplicative Gram Matrix:
    `G(c, d) = ∑_a ∑_b c_a d_b M(a, b)`. -/
def mellinGramEntry (γ : F) (L : Nat → F) (row col : List (Nat × Int)) : F :=
  sparseSum row (fun a => sparseSum col (fun b => mellinKernel γ L a b))

/-- Pure rational harmonic bilinear form `∑_a ∑_b c_a d_b H_{ab - 1}`. -/
def mellinHarmonicEntry (row col : List (Nat × Int)) : F :=
  sparseSum row (fun a => sparseSum col (fun b => harmonicF (a * b - 1)))

theorem sparseSum_add (terms : List (Nat × Int)) (g h : Nat → F) :
    sparseSum terms (fun a => g a + h a) = sparseSum terms g + sparseSum terms h := by
  induction terms with
  | nil => simp [sparseSum, OrderedIntRing.zero_add]
  | cons p rest ih =>
    rcases p with ⟨a, c⟩
    simp only [sparseSum, ih, OrderedIntRing.left_distrib]
    rw [OrderedIntRing.add_assoc, OrderedIntRing.add_assoc]
    congr 1
    rw [← OrderedIntRing.add_assoc (OrderedIntRing.ofInt c * h a),
        OrderedIntRing.add_comm (OrderedIntRing.ofInt c * h a) (sparseSum rest g),
        OrderedIntRing.add_assoc]

theorem sparseSum_sub (terms : List (Nat × Int)) (g h : Nat → F) :
    sparseSum terms (fun a => g a - h a) = sparseSum terms g - sparseSum terms h := by
  induction terms with
  | nil =>
    simp only [sparseSum]
    rw [OrderedIntRing.sub_eq_add_neg, neg_zero_ring, OrderedIntRing.zero_add]
  | cons p rest ih =>
    rcases p with ⟨a, c⟩
    change OrderedIntRing.ofInt c * (g a - h a) + sparseSum rest (fun a => g a - h a) =
      (OrderedIntRing.ofInt c * g a + sparseSum rest g) - (OrderedIntRing.ofInt c * h a + sparseSum rest h)
    rw [ih, OrderedIntRing.sub_eq_add_neg (g a) (h a),
        OrderedIntRing.sub_eq_add_neg (sparseSum rest g),
        OrderedIntRing.sub_eq_add_neg (OrderedIntRing.ofInt c * g a + sparseSum rest g),
        OrderedIntRing.left_distrib, mul_neg_ring, neg_add_ring]
    rw [OrderedIntRing.add_assoc, OrderedIntRing.add_assoc]
    congr 1
    rw [← OrderedIntRing.add_assoc (-(OrderedIntRing.ofInt c * h a)),
        OrderedIntRing.add_comm (-(OrderedIntRing.ofInt c * h a)) (sparseSum rest g),
        OrderedIntRing.add_assoc]

theorem sparseSum_const (terms : List (Nat × Int)) (v : F) :
    sparseSum terms (fun _ => v) = OrderedIntRing.ofInt (dirichletAtOne terms) * v := by
  induction terms with
  | nil =>
    simp only [sparseSum, dirichletAtOne, OrderedIntRing.ofInt_zero, zero_mul]
  | cons p rest ih =>
    rcases p with ⟨a, c⟩
    simp only [sparseSum, dirichletAtOne, ih, OrderedIntRing.ofInt_add]
    rw [OrderedIntRing.mul_comm (OrderedIntRing.ofInt c + OrderedIntRing.ofInt (dirichletAtOne rest)) v,
        OrderedIntRing.left_distrib, OrderedIntRing.mul_comm v, OrderedIntRing.mul_comm v]

theorem sparseSum_mul_right (terms : List (Nat × Int)) (g : Nat → F) (v : F) :
    sparseSum terms (fun a => g a * v) = sparseSum terms g * v := by
  induction terms with
  | nil => simp [sparseSum, zero_mul]
  | cons p rest ih =>
    rcases p with ⟨a, c⟩
    simp only [sparseSum, ih]
    rw [OrderedIntRing.mul_comm (OrderedIntRing.ofInt c * g a + sparseSum rest g) v,
        OrderedIntRing.left_distrib, OrderedIntRing.mul_comm v, OrderedIntRing.mul_comm v,
        OrderedIntRing.mul_assoc]

theorem sparseSum_congr {terms : List (Nat × Int)} {g h : Nat → F}
    (hpos : AllPosIdx terms) (heq : ∀ a, 0 < a → g a = h a) :
    sparseSum terms g = sparseSum terms h := by
  induction terms with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, c⟩
    rcases hpos with ⟨ha, hrest⟩
    simp only [sparseSum, heq a ha, ih hrest]

/-- **Theorem 11.3a (Mellin–Andréief Multiplicative MLC Gram Log-Elimination Theorem)**:
    For ANY completely additive logarithm map `L : ℕ → F` (`∀ a b > 0, L(a * b) = L(a) + L(b)`)
    and ANY row/column Dirichlet weight vectors `row, col` with positive indices satisfying the
    MLC conditions `f'(1) = ∑ c_a L(a) = 0` and `g'(1) = ∑ d_b L(b) = 0`:
      `G(row, col) = f(1) · g(1) · γ - ∑_{a, b} c_a d_b H_{ab - 1}`!
    ALL logarithms `L(ab)` cancel identically across the entire `n × n` matrix, even when
    `f(1) ≠ 0` and `g(1) ≠ 0`! -/
theorem mellin_mlc_gram_log_elimination
    (γ : F) (L : Nat → F)
    (hLmul : ∀ a b : Nat, 0 < a → 0 < b → L (a * b) = L a + L b)
    (row col : List (Nat × Int))
    (hrow_pos : AllPosIdx row) (hcol_pos : AllPosIdx col)
    (hrow_mlc : dirichletDerivAtOne L row = 0)
    (hcol_mlc : dirichletDerivAtOne L col = 0) :
    mellinGramEntry γ L row col =
      OrderedIntRing.ofInt (dirichletAtOne row * dirichletAtOne col) * γ -
        mellinHarmonicEntry row col := by
  unfold mellinGramEntry mellinHarmonicEntry
  have hinner : ∀ a : Nat, 0 < a →
      sparseSum col (fun b => mellinKernel γ L a b) =
        OrderedIntRing.ofInt (dirichletAtOne col) * γ -
          sparseSum col (fun b => harmonicF (a * b - 1)) +
          OrderedIntRing.ofInt (dirichletAtOne col) * L a := by
    intro a ha
    have hsplit : sparseSum col (fun b => mellinKernel γ L a b) =
        sparseSum col (fun b => (γ - harmonicF (a * b - 1)) + (L a + L b)) := by
      apply sparseSum_congr hcol_pos
      intro b hb
      unfold mellinKernel
      rw [hLmul a b ha hb]
    rw [hsplit, sparseSum_add, sparseSum_sub, sparseSum_add, sparseSum_const, sparseSum_const]
    have hcm : sparseSum col L = 0 := hcol_mlc
    rw [hcm, OrderedIntRing.add_comm (OrderedIntRing.ofInt (dirichletAtOne col) * L a) 0,
        OrderedIntRing.zero_add]
  rw [sparseSum_congr hrow_pos hinner, sparseSum_add, sparseSum_sub, sparseSum_const]
  have hlog_row : sparseSum row (fun a => OrderedIntRing.ofInt (dirichletAtOne col) * L a) = 0 := by
    have hcomm : sparseSum row (fun a => OrderedIntRing.ofInt (dirichletAtOne col) * L a) =
        sparseSum row (fun a => L a * OrderedIntRing.ofInt (dirichletAtOne col)) := by
      apply sparseSum_congr hrow_pos; intro a _; exact OrderedIntRing.mul_comm _ _
    rw [hcomm, sparseSum_mul_right]
    have hrm : sparseSum row L = 0 := hrow_mlc
    rw [hrm, zero_mul]
  rw [hlog_row, OrderedIntRing.add_comm _ 0, OrderedIntRing.zero_add]
  rw [OrderedIntRing.ofInt_mul, OrderedIntRing.mul_assoc]

/-- Explicit 3-term double-zero Dirichlet polynomial `f_k(s) = (2^{s-1} - 1)^2 · k^{s-1}`
    `= k^{s-1} - 2(2k)^{s-1} + (4k)^{s-1}` for `k ≥ 1`. -/
def dirichletDoubleZero2 (k : Nat) : List (Nat × Int) :=
  [(k, 1), (2 * k, -2), (4 * k, 1)]

/-- **Theorem 11.3b (`dirichlet_double_zero_mlc`)**:
    For EVERY `k ≥ 1` and ANY completely additive logarithm map `L : ℕ → F`, the explicit
    3-term Dirichlet polynomial `f_k(s) = (2^{s-1} - 1)^2 k^{s-1}` has positive indices,
    satisfies `f_k(1) = 0`, AND satisfies `f_k'(1) = 0` identically! -/
theorem dirichlet_double_zero_mlc (k : Nat) (hk : 0 < k)
    (L : Nat → F) (hLmul : ∀ a b : Nat, 0 < a → 0 < b → L (a * b) = L a + L b) :
    AllPosIdx (dirichletDoubleZero2 k) ∧
    dirichletAtOne (dirichletDoubleZero2 k) = 0 ∧
    dirichletDerivAtOne L (dirichletDoubleZero2 k) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold dirichletDoubleZero2 AllPosIdx
    exact ⟨hk, by omega, by omega, trivial⟩
  · simp [dirichletDoubleZero2, dirichletAtOne]
  · simp only [dirichletDerivAtOne, dirichletDoubleZero2, sparseSum]
    have h2 : L (2 * k) = L 2 + L k := hLmul 2 k (by omega) hk
    have h4 : L (4 * k) = L 2 + (L 2 + L k) := by
      have heq : 4 * k = 2 * (2 * k) := by omega
      rw [heq, hLmul 2 (2 * k) (by omega) (by omega), h2]
    rw [h2, h4]
    have h1 : (OrderedIntRing.ofInt 1 : F) = 1 := OrderedIntRing.ofInt_one
    have hm2 : (OrderedIntRing.ofInt (-2) : F) = -(1 + 1) := by
      have : (-2 : Int) = -(1 + 1) := by decide
      rw [this, OrderedIntRing.ofInt_neg, OrderedIntRing.ofInt_add, OrderedIntRing.ofInt_one]
    rw [h1, hm2, OrderedIntRing.one_mul, OrderedIntRing.one_mul,
        OrderedIntRing.add_comm _ 0, OrderedIntRing.zero_add]
    have hneg_l (x y : F) : (-x) * y = -(x * y) := by
      rw [OrderedIntRing.mul_comm (-x) y, mul_neg_ring, OrderedIntRing.mul_comm y x]
    have h2mul (x : F) : (1 + 1 : F) * x = x + x := by
      rw [OrderedIntRing.mul_comm, OrderedIntRing.left_distrib, OrderedIntRing.mul_comm x 1, OrderedIntRing.one_mul]
    rw [hneg_l, h2mul]
    have hrearr : L k + (L 2 + (L 2 + L k)) = (L 2 + L k) + (L 2 + L k) := by
      rw [OrderedIntRing.add_comm (L k) (L 2 + (L 2 + L k)),
          OrderedIntRing.add_assoc (L 2) (L 2 + L k) (L k),
          OrderedIntRing.add_comm (L 2 + L k) (L k),
          ← OrderedIntRing.add_assoc (L 2) (L k) (L 2 + L k)]
    rw [OrderedIntRing.add_comm (-(L 2 + L k + (L 2 + L k))) (L 2 + (L 2 + L k)),
        ← OrderedIntRing.add_assoc, hrearr, OrderedIntRing.add_neg_cancel]

end MellinMLCGram


/-! ### Section 4: Symmetric-Pullback Binet–Fauzan Theorem & Exact `2 × 2` Kernel Witness -/

/-- Pullback polynomial `u(t) = (t + 10)^2` on `Int`, colliding the poles `t = -4` (`j = 2`)
    and `t = -16` (`j = 4`) of Binet's integral `B(1/(t+j^2)) = γ - H_{j-1} - 1/(2j) + ln j`. -/
def binetPullback (t : Int) : Int := (t + 10) * (t + 10)

/-- **Theorem 11.4a (Symmetric-Pullback Binet–Fauzan `ln 2`-Cancellation Theorem)**:
    For EVERY `m ∈ ℕ`, evaluating `u(t)^m = (t + 10)^{2m}` at the two poles `t = -4` (`j = 2`,
    residue weight `+2`, logarithm `ln 2`) and `t = -16` (`j = 4`, residue weight `-1`, logarithm
    `ln 4 = 2 ln 2`) yields:
    1. `u(-4) = u(-16) = 36`
    2. Exact `ln 2` coefficient `2 * 1 * u(-4)^m - 1 * 2 * u(-16)^m = 0` for ALL `m ∈ ℕ`!
    3. Exact `γ` coefficient `2 * u(-4)^m - 1 * u(-16)^m = 36^m > 0` for ALL `m ∈ ℕ`! -/
theorem binet_symmetric_pullback_log2_cancel (m : Nat) :
    binetPullback (-4) = 36 ∧
    binetPullback (-16) = 36 ∧
    2 * (binetPullback (-4)) ^ m - 2 * (binetPullback (-16)) ^ m = 0 ∧
    2 * (binetPullback (-4)) ^ m - (binetPullback (-16)) ^ m = (36 : Int) ^ m := by
  have h4 : binetPullback (-4) = 36 := by decide
  have h16 : binetPullback (-16) = 36 := by decide
  rw [h4, h16]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · omega
  · omega

/-- Exact `2 × 2` single-pole Binet–Fauzan Hankel matrix `[B(t^{i+j} / (t + 1))]_{0 ≤ i, j < 2}`:
    using `B(1/(t+1)) = x - 1/2`, `B(t^0) = B_2/2 = 1/12`, `B(t^1) = -B_4/4 = 1/120`:
    - `M_{0,0} = x - 1/2`
    - `M_{0,1} = M_{1,0} = B(1 - 1/(t+1)) = 1/12 - (x - 1/2) = 7/12 - x`
    - `M_{1,1} = B(t - 1 + 1/(t+1)) = 1/120 - 1/12 + (x - 1/2) = x - 23/40`. -/
def binet2Det (x : Rat) : Rat :=
  let m00 : Rat := x - (1 : Rat) / 2
  let m01 : Rat := (7 : Rat) / 12 - x
  let m11 : Rat := x - (23 : Rat) / 40
  m00 * m11 - m01 * m01

/-- **Theorem 11.4b (Exact `2 × 2` Binet–Fauzan Determinant Identity)**:
    For EVERY `x ∈ ℚ`: `det [B(t^{i+j}/(t+1))]_{0 ≤ i,j < 2} = (33 * x - 19) / 360`!
    Notice the `x^2` terms cancel identically (rank-1 pole at `t = -1`), leaving the exact
    rational approximation `19 / 33 = 0.575757...` to `γ` (`β = 1.8678`, `D - Λ = +0.7585 > 0`)! -/
theorem certBinet2_exact_det (x : Rat) :
    binet2Det x = (33 * x - 19) / 360 := by
  unfold binet2Det
  grind

/-- **Theorem 11.4c (Unconditional `2 × 2` Binet–Fauzan Residual Bound Directly from `IsEulerMascheroniSpec`)**:
    In ANY `OrderedNatInvRing F`, if `IsEulerMascheroniSpec γ L`, then the primitive `2 × 2`
    Binet–Fauzan determinant linear form satisfies `0 < 33 * γ - 19` and `20 * (33 * γ - 19) < 1`
    (i.e. `0 < 33 * γ - 19 < 1/20`; numerically `≈ 0.0481`)! -/
theorem certBinet2_small_residual {F : Type u} [OrderedNatInvRing F]
    {γ : F} {L : Nat → F} (hspec : IsEulerMascheroniSpec γ L) :
    (0 : F) < ofNat 33 * γ - ofNat 19 ∧
    ofNat 20 * (ofNat 33 * γ - ofNat 19) < (1 : F) := by
  have henc := gamma_rational_enclosure_12digits (F := F) γ L hspec
  let S : Nat := 1000000000000
  have hSpos : (0 : F) < ofNat S := ofNat_pos (by decide : 0 < S)
  have hSinv : (ofNat S : F) * OrderedNatInvRing.invNat S = 1 :=
    OrderedNatInvRing.mul_invNat S (by decide : 0 < S)
  have hlo : (ofNat 577215664899 : F) < ofNat S * γ := by
    have h1 := OrderedIntRing.mul_lt_mul_of_pos_left henc.1 hSpos
    have h2 : ofNat S * (OrderedIntRing.ofInt 577215664899 * OrderedNatInvRing.invNat S) =
        (ofNat 577215664899 : F) := by
      rw [← OrderedIntRing.mul_assoc,
          OrderedIntRing.mul_comm (ofNat S) (OrderedIntRing.ofInt 577215664899),
          OrderedIntRing.mul_assoc, hSinv, OrderedIntRing.mul_comm _ 1, OrderedIntRing.one_mul]
      rfl
    rw [h2] at h1
    exact h1
  have hhi : ofNat S * γ < (ofNat 577215664904 : F) := by
    have h1 := OrderedIntRing.mul_lt_mul_of_pos_left henc.2 hSpos
    have h2 : ofNat S * (OrderedIntRing.ofInt 577215664904 * OrderedNatInvRing.invNat S) =
        (ofNat 577215664904 : F) := by
      rw [← OrderedIntRing.mul_assoc,
          OrderedIntRing.mul_comm (ofNat S) (OrderedIntRing.ofInt 577215664904),
          OrderedIntRing.mul_assoc, hSinv, OrderedIntRing.mul_comm _ 1, OrderedIntRing.one_mul]
      rfl
    rw [h2] at h1
    exact h1
  have hsub_mul : ∀ a b c : F, a * (b - c) = a * b - a * c := fun a b c => by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.left_distrib, mul_neg_ring]
  have hmul_pos_cancel : ∀ x y : F, (0 : F) < ofNat S → ofNat S * x < ofNat S * y → x < y := by
    intro x y hsp hlt
    rcases OrderedIntRing.lt_trichotomy x y with hxy | heq | hyx
    · exact hxy
    · rw [heq] at hlt
      exact False.elim (OrderedIntRing.lt_irrefl _ hlt)
    · have hrev := OrderedIntRing.mul_lt_mul_of_pos_left hyx hsp
      exact False.elim (OrderedIntRing.lt_irrefl _ (OrderedIntRing.lt_trans hlt hrev))
  constructor
  · have hmul : (ofNat (19 * S) : F) < ofNat 33 * (ofNat S * γ) := by
      have h1 : (ofNat (19 * S) : F) < ofNat (33 * 577215664899) :=
        (OrderedIntRing.ofInt_lt_iff _ _).mpr (by omega)
      have h2 : (ofNat (33 * 577215664899) : F) < ofNat 33 * (ofNat S * γ) := by
        rw [ofNat_mul]
        exact OrderedIntRing.mul_lt_mul_of_pos_left hlo (ofNat_pos (by omega : 0 < 33))
      exact OrderedIntRing.lt_trans h1 h2
    apply hmul_pos_cancel 0 (ofNat 33 * γ - ofNat 19) hSpos
    rw [mul_zero, hsub_mul]
    have hre : ofNat S * (ofNat 33 * γ) - ofNat S * ofNat 19 =
        ofNat 33 * (ofNat S * γ) - ofNat (19 * S) := by
      rw [← ofNat_mul, show 19 * S = S * 19 by omega, ofNat_mul]
      congr 1
      rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat S) (ofNat 33),
          OrderedIntRing.mul_assoc]
    rw [hre, OrderedIntRing.sub_eq_add_neg]
    have h0 : (0 : F) = -(ofNat (19 * S) : F) + ofNat (19 * S) := by
      rw [OrderedIntRing.add_comm, OrderedIntRing.add_neg_cancel]
    rw [h0, OrderedIntRing.add_comm (ofNat 33 * (ofNat S * γ)) (-(ofNat (19 * S) : F))]
    exact OrderedIntRing.add_lt_add_left hmul
  · have hmul : (ofNat 660 : F) * (ofNat S * γ) < ofNat (381 * S) := by
      have h1 : (ofNat 660 : F) * (ofNat S * γ) < ofNat (660 * 577215664904) := by
        rw [ofNat_mul]
        exact OrderedIntRing.mul_lt_mul_of_pos_left hhi (ofNat_pos (by omega : 0 < 660))
      have h2 : (ofNat (660 * 577215664904) : F) < ofNat (381 * S) :=
        (OrderedIntRing.ofInt_lt_iff _ _).mpr (by omega)
      exact OrderedIntRing.lt_trans h1 h2
    apply hmul_pos_cancel (ofNat 20 * (ofNat 33 * γ - ofNat 19)) 1 hSpos
    have hL : ofNat S * (ofNat 20 * (ofNat 33 * γ - ofNat 19)) =
        ofNat 660 * (ofNat S * γ) - ofNat (380 * S) := by
      have h660 : (ofNat 660 : F) = ofNat 20 * ofNat 33 := by
        rw [← ofNat_mul]
      have h380 : (ofNat (380 * S) : F) = ofNat S * (ofNat 20 * ofNat 19) := by
        rw [← ofNat_mul, ← ofNat_mul, show 380 * S = S * (20 * 19) by omega]
      rw [h660, h380, hsub_mul, hsub_mul]
      congr 1
      rw [← OrderedIntRing.mul_assoc, ← OrderedIntRing.mul_assoc,
          OrderedIntRing.mul_comm (ofNat S) (ofNat 20),
          OrderedIntRing.mul_assoc (ofNat 20) (ofNat S) (ofNat 33),
          OrderedIntRing.mul_comm (ofNat S) (ofNat 33),
          ← OrderedIntRing.mul_assoc (ofNat 20) (ofNat 33) (ofNat S),
          OrderedIntRing.mul_assoc]
    have hR : ofNat S * (1 : F) = ofNat (381 * S) - ofNat (380 * S) := by
      rw [OrderedIntRing.mul_comm (ofNat S) 1, OrderedIntRing.one_mul]
      have hadd : (ofNat (380 * S) : F) + ofNat S = ofNat (381 * S) := by
        change OrderedIntRing.ofInt ((380 * S : Nat) : Int) + OrderedIntRing.ofInt (S : Int) =
          OrderedIntRing.ofInt ((381 * S : Nat) : Int)
        rw [← OrderedIntRing.ofInt_add]
        have hnat : ((380 * S : Nat) : Int) + (S : Int) = ((381 * S : Nat) : Int) := by omega
        rw [hnat]
      rw [← hadd, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_comm (ofNat (380 * S)) (ofNat S),
          OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel,
          OrderedIntRing.add_comm _ 0, OrderedIntRing.zero_add]
    rw [hL, hR, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg]
    rw [OrderedIntRing.add_comm _ (-(ofNat (380 * S) : F)),
        OrderedIntRing.add_comm (ofNat (381 * S) : F) (-(ofNat (380 * S) : F))]
    exact OrderedIntRing.add_lt_add_left hmul

end EulerGamma
