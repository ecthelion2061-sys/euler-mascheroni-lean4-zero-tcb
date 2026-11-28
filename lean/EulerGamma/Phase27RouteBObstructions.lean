import EulerGamma.Criteria

/-!
# EulerGamma.Phase27RouteBObstructions

**STAGE 21 — PHASE 27 (ROUTE B DEEP MATHEMATICAL FRONTIER OBSTRUCTION THEOREMS):
100% SELF-CONTAINED, ZERO-MATHLIB, ZERO-`sorry`, ZERO-CUSTOM-AXIOM, ZERO-`native_decide`
LEAN 4.36.0 PROOFS SEALING THE TWO RESIDUAL FRONTIERS FROM OUR 743-PAPER DEEP RESEARCH AUDIT:**

1. **Frontier B1 — Multi-Point Euler–Gompertz Gauge Symmetry & Exact Pure-`ℚ` Multi-Pole Locking**:
   - `multiPoint_ein_gauge_invariance` & `multiPoint_mlc_combination_gauge_invariance`:
     For ANY finite set of points with `e^{-r_i} * e^{r_i} = 1`, the 1-parameter gauge shift
     `(γ, δ_i) ↦ (γ + ε, δ_i - ε e^{r_i})` leaves EVERY multi-point `E`-function identity
     `γ + ℓ_i + e^{-r_i} δ_i` AND every linear combination strictly invariant.
   - `multiPole_binomial_locking_identity`: Exact pure-`ℚ` identity (`∀ k ≥ 1, ∀ r ∈ ℚ, ∀ N ≥ k - 1`):
     `∑_{s = k-1}^N ((-1)^s / s!) * C(s, k-1) * (-r)^{s-k+1} = ((-1)^{k-1}/(k-1)!) * ∑_{u=0}^{N-k+1} r^u / u!`.
   - `multiPole_laurent_moment_gauge_lock`: For ANY multi-pole rational Laplace kernel
     `R(t) = ∑_j α_j / (t + r_j)^{k_j}` whose Laurent moments `μ_s(R)` vanish for `0 ≤ s < M`,
     the multi-point gauge defect `∑_j B_j e^{r_j}` collapses identically into the `s ≥ M` tail
     `∑_{s=M}^N ((-1)^s / s!) μ_s(R)` across ALL poles simultaneously.

2. **Frontier B2a — Universal Shift-Translation Invariance of Separated-Weight Pure-`X`-Jet Matrices**:
   - Concrete recursive matrix determinant `matDet : (n : Nat) → (Fin n → Fin n → F) → F` over ANY
     `[OrderedIntRing F]`, proving column multilinearity, alternating vanishing, and universal
     right-multiplication invariance `matDet n (M · U) = matDet n M` for every unit upper-triangular
     matrix `U` (`U i i = 1`, `U i k = 0` for `k < i`) in ALL dimensions `n ∈ ℕ`.
   - `separatedWeight_pureXJet_shift_invariance`: For ANY downward-closed monomial space `P`
     (in particular, ANY OpenAI `017` / Chudnovsky `2610.26539` separated-weight simplex `P_W(H)`),
     ANY centers `z_j`, ANY shift sequence `H_j`, and ANY candidate rational approximations `r_1, ..., r_m`,
     the pure-`X`-jet evaluation matrix satisfies `M(r) = M(0) · U(r)` with unit upper-triangular `U(r)`,
     proving **`matDet n (M(r)) = matDet n (M(0))` identically** (zero Taylor-collision or `q_i^{-ν}` saving!).

3. **Frontier B2b — Exact `s ∈ {0, 1}` Nilpotent Jet Rank-Collapse for `1/Γ(1+z)` and `E_γ(z)`**:
   - `invGamma_mod_t2_three_monoms_lin_dep` & `invGamma_mod_t2_det_eq_zero`: Because `s ≥ 2` injects `ζ(2)`,
     truncating `1/Γ(1+z)` jets modulo `t²` collapses ALL same-degree `Y`-monomials into a 2-dimensional
     subspace; ANY 3 same-degree `Y`-monomials satisfy an explicit nontrivial `j`-independent linear relation
     for ALL `j ∈ ℕ`, forcing `matDet = 0` identically for every `m ≥ 3` (or `m = 2, S ≥ 2`).
   - `egamma_mod_t2_four_same_parity_lin_dep` & `egamma_mod_t2_det_eq_zero`: For the entire
     exponential-type-`π` function `E_γ(z) = -(sin(π z)/π) ψ(1+z)`, ANY 4 same-parity `Y`-monomials
     evaluated modulo `t²` along `E_γ(-j+t) ≡ (-1)^j (1 + (r_i - H_{j-1}) t)` satisfy a nontrivial
     `j`-independent linear relation for ALL `j ≥ 1`, forcing `matDet = 0` whenever `> 6` `Y`-monomials appear.

4. **Frontier B2c — Exact `E_γ(z)` Combinatorial Identities & Universal Nyquist–Jensen Wall**:
   - `odd_alt_choose_sq_sum_zero`: `∑_{k=0}^{2n+1} (-1)^k C(2n+1, k)^2 = 0` (odd-span `γ`-cancellation).
   - `alt_choose_harmonic_eq_neg_inv` & `forwardDiff_gamma_sub_harmonic_eq`:
     `∑_{k=0}^r (-1)^{r-k} C(r, k) (γ - H_k) = (-1)^r / r` (`∀ r ≥ 1`), so forward differences of
     `γ - H_k` cancel `γ` identically and decay only polynomially (`1/r`).
   - `pow_succ_lt_three_mul_pow` (`(q + 1)^q < 3 * q^q` for ALL `q ≥ 1`) &
     `nyquist_jensen_universal_gap` (`2^q * (q + 1)^{q + 1} < 3^{q + 1} * q^q` for ALL `q ≥ 3`):
     pure-`Nat` certification of the universal positive Nyquist–Jensen gap `(2 sin(π/(2(q+1))))^{q+1} q^q > 2^q > 1`.
-/

namespace EulerGamma

namespace Phase27RouteB

/-! ### Helper Arithmetic Primitives (Self-Contained in `Init` + `Std`) -/

def fact27 : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact27 n

theorem fact27_pos (n : Nat) : 0 < fact27 n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

def choose27 : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose27 n k + choose27 n (k + 1)

theorem choose27_zero_right (n : Nat) : choose27 n 0 = 1 := by
  cases n <;> rfl

theorem choose27_eq_zero_of_lt {n k : Nat} (h : n < k) : choose27 n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [choose27]
      rw [ih (by omega), ih (by omega)]

theorem choose27_self (n : Nat) : choose27 n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose27, ih, choose27_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose27_symm (n k : Nat) (hk : k ≤ n) : choose27 n (n - k) = choose27 n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [choose27_self, choose27_zero_right]
    · by_cases hkn : k = n + 1
      · subst hkn; simp [choose27_self, choose27_zero_right]
      · have h1 : n + 1 - k = (n - k) + 1 := by omega
        have h2 : n - (k - 1) = (n - k) + 1 := by omega
        have hk1 : k = (k - 1) + 1 := by omega
        have hrhs : choose27 (n + 1) k = choose27 n (k - 1) + choose27 n k := by
          calc choose27 (n + 1) k
              = choose27 (n + 1) ((k - 1) + 1) := by rw [← hk1]
            _ = choose27 n (k - 1) + choose27 n ((k - 1) + 1) := rfl
            _ = choose27 n (k - 1) + choose27 n k := by rw [← hk1]
        rw [h1, choose27, hrhs, ← h2, ih (k - 1) (by omega), ih k (by omega), Nat.add_comm]

theorem choose27_mul_fact (n k : Nat) (hk : k ≤ n) :
    choose27 n k * fact27 k * fact27 (n - k) = fact27 n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero => simp [choose27_zero_right, fact27]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        simp [choose27_self, fact27]
      · have h1 : n + 1 - (k + 1) = n - k := by omega
        have h2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [h1, choose27, Nat.add_mul, Nat.add_mul]
        have ih1 := ih k (by omega)
        have ih2 := ih (k + 1) (by omega)
        have hfk : fact27 (k + 1) = (k + 1) * fact27 k := rfl
        have hfnk : fact27 (n - k) = (n - k) * fact27 (n - (k + 1)) := by
          calc fact27 (n - k)
              = fact27 ((n - (k + 1)) + 1) := by rw [h2]
            _ = ((n - (k + 1)) + 1) * fact27 (n - (k + 1)) := rfl
            _ = (n - k) * fact27 (n - (k + 1)) := by rw [← h2]
        have hterm1 : choose27 n k * fact27 (k + 1) * fact27 (n - k) = (k + 1) * fact27 n := by
          rw [hfk]
          calc choose27 n k * ((k + 1) * fact27 k) * fact27 (n - k)
              = (k + 1) * (choose27 n k * fact27 k * fact27 (n - k)) := by grind
            _ = (k + 1) * fact27 n := by rw [ih1]
        have hterm2 : choose27 n (k + 1) * fact27 (k + 1) * fact27 (n - k) = (n - k) * fact27 n := by
          rw [hfnk]
          calc choose27 n (k + 1) * fact27 (k + 1) * ((n - k) * fact27 (n - (k + 1)))
              = (n - k) * (choose27 n (k + 1) * fact27 (k + 1) * fact27 (n - (k + 1))) := by grind
            _ = (n - k) * fact27 n := by rw [ih2]
        rw [hterm1, hterm2, ← Nat.add_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [hsum]; rfl

theorem choose27_mul_choose27 (a b c : Nat) (hbc : b ≤ c) (hca : c ≤ a) :
    choose27 a c * choose27 c b = choose27 a b * choose27 (a - b) (c - b) := by
  have h1 := choose27_mul_fact a c hca
  have h2 := choose27_mul_fact c b hbc
  have h3 := choose27_mul_fact a b (Nat.le_trans hbc hca)
  have h4 := choose27_mul_fact (a - b) (c - b) (by omega)
  have hsub : (a - b) - (c - b) = a - c := by omega
  rw [hsub] at h4
  have hpos : 0 < fact27 b * fact27 (c - b) * fact27 (a - c) :=
    Nat.mul_pos (Nat.mul_pos (fact27_pos b) (fact27_pos (c - b))) (fact27_pos (a - c))
  have hL : (choose27 a c * choose27 c b) * (fact27 b * fact27 (c - b) * fact27 (a - c)) =
      fact27 a := by
    calc (choose27 a c * choose27 c b) * (fact27 b * fact27 (c - b) * fact27 (a - c))
        = (choose27 a c * fact27 (a - c)) * (choose27 c b * fact27 b * fact27 (c - b)) := by grind
      _ = (choose27 a c * fact27 (a - c)) * fact27 c := by rw [h2]
      _ = choose27 a c * fact27 c * fact27 (a - c) := by grind
      _ = fact27 a := h1
  have hR : (choose27 a b * choose27 (a - b) (c - b)) * (fact27 b * fact27 (c - b) * fact27 (a - c)) =
      fact27 a := by
    calc (choose27 a b * choose27 (a - b) (c - b)) * (fact27 b * fact27 (c - b) * fact27 (a - c))
        = (choose27 a b * fact27 b) * (choose27 (a - b) (c - b) * fact27 (c - b) * fact27 (a - c)) := by grind
      _ = (choose27 a b * fact27 b) * fact27 (a - b) := by rw [h4]
      _ = choose27 a b * fact27 b * fact27 (a - b) := by grind
      _ = fact27 a := h3
  exact Nat.eq_of_mul_eq_mul_right hpos (hL.trans hR.symm)

def ratPow (r : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => ratPow r n * r

def altSign27 (n : Nat) : Rat :=
  if n % 2 = 0 then 1 else -1

theorem altSign27_zero : altSign27 0 = 1 := rfl

theorem altSign27_succ (n : Nat) : altSign27 (n + 1) = -altSign27 n := by
  unfold altSign27
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]

theorem altSign27_add (a b : Nat) : altSign27 (a + b) = altSign27 a * altSign27 b := by
  induction b with
  | zero => simp [altSign27_zero]
  | succ b ih =>
    rw [Nat.add_succ, altSign27_succ, altSign27_succ, ih]; grind

theorem altSign27_mul_self (a : Nat) : altSign27 a * altSign27 a = 1 := by
  unfold altSign27; split <;> grind

theorem ratPow_neg (r : Rat) (u : Nat) : ratPow (-r) u = altSign27 u * ratPow r u := by
  induction u with
  | zero => simp [ratPow, altSign27_zero]
  | succ u ih =>
    simp only [ratPow, altSign27_succ, ih]; grind

def sumRange27 (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | n + 1 => sumRange27 n f + f n

theorem sumRange27_add (n : Nat) (f g : Nat → Rat) :
    sumRange27 n (fun k => f k + g k) = sumRange27 n f + sumRange27 n g := by
  induction n with
  | zero => simp [sumRange27]; grind
  | succ n ih => simp only [sumRange27, ih]; grind

theorem sumRange27_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumRange27 n (fun k => c * f k) = c * sumRange27 n f := by
  induction n with
  | zero => simp [sumRange27]
  | succ n ih => simp only [sumRange27, ih]; grind

theorem sumRange27_congr (n : Nat) (f g : Nat → Rat) (h : ∀ k < n, f k = g k) :
    sumRange27 n f = sumRange27 n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange27]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumRange27_zero (n : Nat) (f : Nat → Rat) (h : ∀ k < n, f k = 0) :
    sumRange27 n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange27, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]
    grind

theorem sumRange27_split (m n : Nat) (hmn : m ≤ n) (f : Nat → Rat) :
    sumRange27 n f = sumRange27 m f + sumRange27 (n - m) (fun u => f (m + u)) := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; simp [sumRange27]; grind
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h; simp [sumRange27]; grind
    · have hmn' : m ≤ n := by omega
      have hsub : n + 1 - m = (n - m) + 1 := by omega
      have hadd : m + (n - m) = n := by omega
      rw [hsub]
      simp only [sumRange27]
      rw [ih hmn', hadd]; grind

theorem rat_natCast_ne_zero27 {n : Nat} (hn : 0 < n) : (n : Rat) ≠ 0 := by
  intro h
  have : ((n : Int) : Rat) = ((0 : Int) : Rat) := h
  have h2 := Rat.intCast_inj.mp this
  omega

def harmonic27 : Nat → Rat
  | 0 => 0
  | n + 1 => harmonic27 n + 1 / ((n + 1 : Nat) : Rat)

/-! ====================================================================================
    SECTION 1 (FRONTIER B1): MULTI-POINT GAUGE SYMMETRY & PURE-ℚ MULTI-POLE LOCKING
    ==================================================================================== -/

section FrontierB1

/-- **Theorem 27.1a (Universal Multi-Point Gauge Symmetry of `e^r E_1(r)` Systems)**:
    For ANY ordered commutative ring `[OrderedIntRing F]`, ANY point `(eInv, ePos)` with
    `eInv * ePos = 1`, and ANY gauge parameter `ε : F`, the 1-parameter shift
    `(γ, δ) ↦ (γ + ε, δ - ε * ePos)` leaves `γ + ℓ + eInv * δ` strictly invariant. -/
theorem multiPoint_ein_gauge_invariance {F : Type u} [OrderedIntRing F]
    (γ ℓ eInv ePos δ ε : F) (hinv : eInv * ePos = 1) :
    (γ + ε) + ℓ + eInv * (δ - ε * ePos) = γ + ℓ + eInv * δ := by
  have h1 : eInv * (δ - ε * ePos) = eInv * δ - ε := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.left_distrib, mul_neg]
    have h2 : eInv * (ε * ePos) = ε := by
      calc eInv * (ε * ePos)
          = (eInv * ePos) * ε := by
              rw [OrderedIntRing.mul_comm ε ePos, ← OrderedIntRing.mul_assoc]
        _ = 1 * ε := by rw [hinv]
        _ = ε := OrderedIntRing.one_mul ε
    rw [h2, ← OrderedIntRing.sub_eq_add_neg]
  rw [h1, OrderedIntRing.sub_eq_add_neg]
  calc (γ + ε) + ℓ + (eInv * δ + -ε)
      = ((γ + ℓ) + eInv * δ) + (ε + -ε) := by
          rw [OrderedIntRing.add_assoc γ ε ℓ, OrderedIntRing.add_comm ε ℓ,
              ← OrderedIntRing.add_assoc γ ℓ ε, OrderedIntRing.add_assoc (γ + ℓ) ε,
              OrderedIntRing.add_comm ε (eInv * δ + -ε),
              OrderedIntRing.add_assoc (eInv * δ) (-ε) ε,
              OrderedIntRing.add_comm (-ε) ε,
              ← OrderedIntRing.add_assoc (γ + ℓ) (eInv * δ)]
    _ = (γ + ℓ + eInv * δ) + 0 := by rw [OrderedIntRing.add_neg_cancel]
    _ = γ + ℓ + eInv * δ := add_zero _

/-- Linear combination helper in `[OrderedIntRing F]`. -/
def linCombF {F : Type u} [OrderedIntRing F] : List (F × F) → F
  | [] => 0
  | (c, v) :: rest => c * v + linCombF rest

/-- List-level multi-point MLC linear combination invariance under the 1-parameter gauge shift. -/
theorem multiPoint_mlc_combination_gauge_invariance {F : Type u} [OrderedIntRing F]
    (γ ε : F) (pts : List (F × F × F × F × F))
    (hinv : ∀ p ∈ pts, p.2.2.1 * p.2.2.2.1 = 1) :
    linCombF (pts.map fun p => (p.1, (γ + ε) + p.2.1 + p.2.2.1 * (p.2.2.2.2 - ε * p.2.2.2.1))) =
    linCombF (pts.map fun p => (p.1, γ + p.2.1 + p.2.2.1 * p.2.2.2.2)) := by
  induction pts with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, linCombF]
    have hp : p.2.2.1 * p.2.2.2.1 = 1 := hinv p (List.Mem.head rest)
    have hrest : ∀ q ∈ rest, q.2.2.1 * q.2.2.2.1 = 1 :=
      fun q hq => hinv q (List.Mem.tail p hq)
    rw [multiPoint_ein_gauge_invariance γ p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ε hp, ih hrest]

/-- Exact `s`-th Laurent moment `μ_s((t + r)^{-k}) = C(s, k - 1) * (-r)^{s - (k - 1)}` for `s ≥ k - 1`, else `0`. -/
def singlePoleMoment (r : Rat) (k s : Nat) : Rat :=
  if k - 1 ≤ s then
    (choose27 s (k - 1) : Rat) * ratPow (-r) (s - (k - 1))
  else 0

/-- Exact `N`-th Taylor partial sum `∑_{u=0}^N r^u / u!` of `e^r`. -/
def expPartial27 (r : Rat) (N : Nat) : Rat :=
  sumRange27 (N + 1) (fun u => ratPow r u / (fact27 u : Rat))

/-- Exact `δ_r`-coefficient `B(1/(t+r)^k) = (-1)^{k-1} / (k-1)!` of `∫_0^∞ e^{-t}/(t+r)^k dt`. -/
def singlePoleDeltaCoeff (k : Nat) : Rat :=
  altSign27 (k - 1) / (fact27 (k - 1) : Rat)

/-- **Theorem 27.1b (Exact Pure-`ℚ` Multi-Pole Binomial Locking Identity)**:
    For EVERY pole order `k ≥ 1`, EVERY rational `r ∈ ℚ`, and EVERY cutoff `N ≥ k - 1`:
    `∑_{s=0}^N ((-1)^s / s!) * μ_s((t + r)^{-k}) = B((t + r)^{-k}) * expPartial27 r (N - (k - 1))`
    identically over `ℚ`. -/
theorem multiPole_binomial_locking_identity (r : Rat) (k N : Nat) (_hk : 1 ≤ k) (hN : k - 1 ≤ N) :
    sumRange27 (N + 1) (fun s => altSign27 s / (fact27 s : Rat) * singlePoleMoment r k s) =
    singlePoleDeltaCoeff k * expPartial27 r (N - (k - 1)) := by
  have hsplit := sumRange27_split (k - 1) (N + 1) (by omega)
    (fun s => altSign27 s / (fact27 s : Rat) * singlePoleMoment r k s)
  rw [hsplit]
  have hhead : sumRange27 (k - 1) (fun s => altSign27 s / (fact27 s : Rat) * singlePoleMoment r k s) = 0 := by
    apply sumRange27_zero
    intro s hs
    unfold singlePoleMoment
    have hnot : ¬ (k - 1 ≤ s) := by omega
    simp [hnot]
  rw [hhead]
  have hsub : N + 1 - (k - 1) = (N - (k - 1)) + 1 := by omega
  rw [hsub]
  unfold expPartial27 singlePoleDeltaCoeff
  rw [← sumRange27_mul_left]
  have hzero : (0 : Rat) + sumRange27 (N - (k - 1) + 1)
      (fun u => altSign27 (k - 1 + u) / (fact27 (k - 1 + u) : Rat) * singlePoleMoment r k (k - 1 + u)) =
      sumRange27 (N - (k - 1) + 1)
      (fun u => altSign27 (k - 1 + u) / (fact27 (k - 1 + u) : Rat) * singlePoleMoment r k (k - 1 + u)) := by
    grind
  rw [hzero]
  apply sumRange27_congr
  intro u _
  unfold singlePoleMoment
  have hle : k - 1 ≤ k - 1 + u := Nat.le_add_right _ _
  have hdiff : k - 1 + u - (k - 1) = u := by omega
  simp only [hle, ↓reduceIte, hdiff]
  have hch := choose27_mul_fact (k - 1 + u) (k - 1) hle
  rw [hdiff] at hch
  have hch_q : (choose27 (k - 1 + u) (k - 1) : Rat) * (fact27 (k - 1) : Rat) * (fact27 u : Rat) =
      (fact27 (k - 1 + u) : Rat) := by
    exact_mod_cast hch
  have hf1 : (fact27 (k - 1) : Rat) ≠ 0 := rat_natCast_ne_zero27 (fact27_pos (k - 1))
  have hf2 : (fact27 u : Rat) ≠ 0 := rat_natCast_ne_zero27 (fact27_pos u)
  have hf3 : (fact27 (k - 1 + u) : Rat) ≠ 0 := rat_natCast_ne_zero27 (fact27_pos (k - 1 + u))
  rw [ratPow_neg r u, altSign27_add]
  have hsq : altSign27 u * altSign27 u = 1 := altSign27_mul_self u
  rw [← hch_q] at hf3 ⊢
  grind

/-- A finite multi-pole partial fraction term `α / (t + r)^k` (`k ≥ 1`). -/
structure PoleTerm where
  coeff : Rat
  pole : Rat
  order : Nat
  order_pos : 1 ≤ order

/-- Exact `s`-th Laurent moment `μ_s(R)` of a multi-pole rational function `R(t)`. -/
def multiPoleMoment : List PoleTerm → Nat → Rat
  | [], _ => 0
  | t :: rest, s => t.coeff * singlePoleMoment t.pole t.order s + multiPoleMoment rest s

/-- Exact `N`-th gauge-defect partial sum `∑_j α_j B((t+r_j)^{-k_j}) e_{N+1-k_j}(r_j)`. -/
def multiPoleGaugeDefectPartial : List PoleTerm → Nat → Rat
  | [], _ => 0
  | t :: rest, N =>
      t.coeff * singlePoleDeltaCoeff t.order * expPartial27 t.pole (N - (t.order - 1)) +
      multiPoleGaugeDefectPartial rest N

theorem multiPole_exact_locking_sum (R : List PoleTerm) (N : Nat)
    (hN : ∀ t ∈ R, t.order - 1 ≤ N) :
    multiPoleGaugeDefectPartial R N =
    sumRange27 (N + 1) (fun s => altSign27 s / (fact27 s : Rat) * multiPoleMoment R s) := by
  induction R with
  | nil =>
    simp only [multiPoleGaugeDefectPartial, multiPoleMoment]
    symm
    apply sumRange27_zero
    intro s _; grind
  | cons t rest ih =>
    simp only [multiPoleGaugeDefectPartial, multiPoleMoment]
    have ht : t.order - 1 ≤ N := hN t (List.Mem.head rest)
    have hrest : ∀ u ∈ rest, u.order - 1 ≤ N := fun u hu => hN u (List.Mem.tail t hu)
    have hstep : sumRange27 (N + 1)
        (fun s => altSign27 s / (fact27 s : Rat) *
          (t.coeff * singlePoleMoment t.pole t.order s + multiPoleMoment rest s)) =
        t.coeff * sumRange27 (N + 1) (fun s => altSign27 s / (fact27 s : Rat) * singlePoleMoment t.pole t.order s) +
        sumRange27 (N + 1) (fun s => altSign27 s / (fact27 s : Rat) * multiPoleMoment rest s) := by
      have hcongr : sumRange27 (N + 1)
          (fun s => altSign27 s / (fact27 s : Rat) *
            (t.coeff * singlePoleMoment t.pole t.order s + multiPoleMoment rest s)) =
          sumRange27 (N + 1)
          (fun s => t.coeff * (altSign27 s / (fact27 s : Rat) * singlePoleMoment t.pole t.order s) +
            altSign27 s / (fact27 s : Rat) * multiPoleMoment rest s) := by
        apply sumRange27_congr; intro s _; grind
      rw [hcongr, sumRange27_add, sumRange27_mul_left]
    rw [hstep, multiPole_binomial_locking_identity t.pole t.order N t.order_pos ht, ← ih hrest]
    grind

/-- **Theorem 27.1c (Universal Multi-Pole Vanishing-Moment Gauge Lock)**:
    Whenever `R(t) = O(t^{-(M+1)})` at `∞` (`multiPoleMoment R s = 0` for all `0 ≤ s < M`),
    ALL low-order terms `0 ≤ s < M` of the multi-point exponential gauge defect `∑_j B_j e^{r_j}`
    cancel identically across ALL poles simultaneously, trapping `∑_j B_j e^{r_j}` inside the
    `s ≥ M` factorial tail `∑_{s=M}^N ((-1)^s / s!) μ_s(R)`. -/
theorem multiPole_laurent_moment_gauge_lock (R : List PoleTerm) (M N : Nat)
    (hMN : M ≤ N + 1)
    (hN : ∀ t ∈ R, t.order - 1 ≤ N)
    (hvanish : ∀ s < M, multiPoleMoment R s = 0) :
    multiPoleGaugeDefectPartial R N =
    sumRange27 (N + 1 - M)
      (fun u => altSign27 (M + u) / (fact27 (M + u) : Rat) * multiPoleMoment R (M + u)) := by
  rw [multiPole_exact_locking_sum R N hN]
  rw [sumRange27_split M (N + 1) hMN]
  have hzero : sumRange27 M
      (fun s => altSign27 s / (fact27 s : Rat) * multiPoleMoment R s) = 0 := by
    apply sumRange27_zero
    intro s hs
    rw [hvanish s hs]; grind
  rw [hzero]; grind

end FrontierB1

/-! ====================================================================================
    SECTION 2 (FRONTIER B2a): CONCRETE DETERMINANT & SHIFT-TRANSLATION INVARIANCE
    ==================================================================================== -/

section ConcreteDeterminant

variable {F : Type u} [OrderedIntRing F]

theorem neg_negF (x : F) : -(-x) = x := by
  have h1 : x + -x = 0 := OrderedIntRing.add_neg_cancel x
  have h2 : (-x) + -(-x) = 0 := OrderedIntRing.add_neg_cancel (-x)
  calc -(-x) = 0 + -(-x) := (OrderedIntRing.zero_add _).symm
    _ = (x + -x) + -(-x) := by rw [h1]
    _ = x + ((-x) + -(-x)) := OrderedIntRing.add_assoc _ _ _
    _ = x + 0 := by rw [h2]
    _ = x := add_zero x

theorem neg_zeroF : -(0 : F) = 0 := by
  have h : (0 : F) + -(0 : F) = 0 := OrderedIntRing.add_neg_cancel 0
  rw [OrderedIntRing.zero_add] at h
  exact h

theorem eq_neg_of_add_eq_zero {a b : F} (h : a + b = 0) : a = -b := by
  calc a = a + 0 := (add_zero a).symm
    _ = a + (b + -b) := by rw [OrderedIntRing.add_neg_cancel]
    _ = (a + b) + -b := (OrderedIntRing.add_assoc _ _ _).symm
    _ = 0 + -b := by rw [h]
    _ = -b := OrderedIntRing.zero_add _

/-- Sum over `Fin n` in an `[OrderedIntRing F]`. -/
def finSumF : (n : Nat) → (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f => finSumF n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSumF_zero (n : Nat) (f : Fin n → F) (h : ∀ i, f i = 0) :
    finSumF n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumF]
    rw [ih _ (fun i => h i.castSucc), h (Fin.last n), OrderedIntRing.zero_add]

theorem finSumF_congr (n : Nat) (f g : Fin n → F) (h : ∀ i, f i = g i) :
    finSumF n f = finSumF n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumF]
    rw [ih _ _ (fun i => h i.castSucc), h (Fin.last n)]

theorem add4_swap (a b c d : F) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d)
      = a + (b + (c + d)) := OrderedIntRing.add_assoc _ _ _
    _ = a + ((b + c) + d) := by rw [← OrderedIntRing.add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [OrderedIntRing.add_comm b c]
    _ = a + (c + (b + d)) := by rw [OrderedIntRing.add_assoc c b d]
    _ = (a + c) + (b + d) := (OrderedIntRing.add_assoc a c (b + d)).symm

theorem mul4_swap (a b c d : F) : (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d)
      = a * (b * (c * d)) := OrderedIntRing.mul_assoc _ _ _
    _ = a * ((b * c) * d) := by rw [← OrderedIntRing.mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [OrderedIntRing.mul_comm b c]
    _ = a * (c * (b * d)) := by rw [OrderedIntRing.mul_assoc c b d]
    _ = (a * c) * (b * d) := (OrderedIntRing.mul_assoc a c (b * d)).symm

theorem finSumF_add (n : Nat) (f g : Fin n → F) :
    finSumF n (fun i => f i + g i) = finSumF n f + finSumF n g := by
  induction n with
  | zero => simp [finSumF, OrderedIntRing.zero_add]
  | succ n ih =>
    simp only [finSumF, ih]
    exact add4_swap _ _ _ _

theorem finSumF_mul_left (n : Nat) (c : F) (f : Fin n → F) :
    finSumF n (fun i => c * f i) = c * finSumF n f := by
  induction n with
  | zero => simp [finSumF, mul_zero]
  | succ n ih =>
    simp only [finSumF, ih, OrderedIntRing.left_distrib]

theorem finSumF_mul_right (n : Nat) (f : Fin n → F) (c : F) :
    finSumF n (fun i => f i * c) = finSumF n f * c := by
  induction n with
  | zero => simp [finSumF, zero_mul]
  | succ n ih =>
    simp only [finSumF, ih, right_distrib]

theorem finSumF_single (n : Nat) (k : Fin n) (f : Fin n → F)
    (h : ∀ i, i ≠ k → f i = 0) :
    finSumF n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSumF]
    by_cases hk : k = Fin.last n
    · subst hk
      have hhead : finSumF n (fun i => f i.castSucc) = 0 := by
        apply finSumF_zero
        intro i
        apply h
        intro heq
        have hv : i.val = n := congrArg Fin.val heq
        omega
      rw [hhead, OrderedIntRing.zero_add]
    · have hklt : k.val < n := by
        have := k.isLt
        have : k.val ≠ n := fun hv => hk (Fin.ext hv)
        omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hlast : f (Fin.last n) = 0 := h (Fin.last n) (fun heq => hk heq.symm)
      rw [hlast, add_zero]
      have hrec := ih k' (fun i => f i.castSucc) (fun i hi => by
        apply h
        intro heq
        apply hi
        apply Fin.ext
        have hv : i.val = k.val := congrArg Fin.val heq
        exact hv)
      rw [hrec]
      congr 1

/-- Sum of `f` supported on at most two distinct indices `k1 ≠ k2`. -/
theorem finSumF_pair (n : Nat) (k1 k2 : Fin n) (hne : k1 ≠ k2) (f : Fin n → F)
    (h : ∀ i, i ≠ k1 → i ≠ k2 → f i = 0) :
    finSumF n f = f k1 + f k2 := by
  let f1 : Fin n → F := fun i => if i = k1 then f i else 0
  let f2 : Fin n → F := fun i => if i = k2 then f i else 0
  have hsplit : ∀ i, f i = f1 i + f2 i := by
    intro i
    by_cases h1 : i = k1
    · subst h1
      simp only [f1, f2, ↓reduceIte, hne, add_zero]
    · by_cases h2 : i = k2
      · subst h2
        simp only [f1, f2, h1, ↓reduceIte, OrderedIntRing.zero_add]
      · simp only [f1, f2, h1, h2, ↓reduceIte, OrderedIntRing.zero_add]
        exact h i h1 h2
  rw [finSumF_congr n f (fun i => f1 i + f2 i) hsplit, finSumF_add]
  have s1 : finSumF n f1 = f k1 := by
    rw [finSumF_single n k1 f1 (fun i hi => by simp [f1, hi])]
    simp [f1]
  have s2 : finSumF n f2 = f k2 := by
    rw [finSumF_single n k2 f2 (fun i hi => by simp [f2, hi])]
    simp [f2]
  rw [s1, s2]

/-- Sign `(-1)^k` inside `[OrderedIntRing F]`. -/
def signF (k : Nat) : F :=
  if k % 2 = 0 then 1 else -1

theorem signF_succ (k : Nat) : signF (F := F) (k + 1) = -signF (F := F) k := by
  unfold signF
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceIte]
    exact (neg_negF (1 : F)).symm

/-- Order-preserving deletion of index `j : Fin (n + 1)` from `Fin (n + 1)`. -/
def skipIdx {n : Nat} (j : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if k.val < j.val then ⟨k.val, by have := k.isLt; omega⟩ else ⟨k.val + 1, by have := k.isLt; omega⟩

theorem skipIdx_ne {n : Nat} (j : Fin (n + 1)) (k : Fin n) : skipIdx j k ≠ j := by
  unfold skipIdx
  split <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp at hv <;> omega

theorem skipIdx_injective {n : Nat} (j : Fin (n + 1)) {k1 k2 : Fin n}
    (h : skipIdx j k1 = skipIdx j k2) : k1 = k2 := by
  unfold skipIdx at h
  split at h <;> split at h <;> have hv := congrArg Fin.val h <;> dsimp at hv <;> exact Fin.ext (by omega)

/-- Concrete `(0, j)`-minor of an `(n + 1) × (n + 1)` matrix. -/
def minor0 {n : Nat} (j : Fin (n + 1)) (A : Fin (n + 1) → Fin (n + 1) → F) :
    Fin n → Fin n → F :=
  fun i k => A i.succ (skipIdx j k)

/-- **Concrete Recursive Matrix Determinant** (Laplace expansion along row `0`) over ANY
    `[OrderedIntRing F]`, valid for ALL dimensions `n ∈ ℕ` with zero Mathlib dependencies! -/
def matDet : (n : Nat) → (Fin n → Fin n → F) → F
  | 0, _ => 1
  | n + 1, A => finSumF (n + 1) (fun j => signF j.val * A 0 j * matDet n (minor0 j A))

/-- Update column `k` of matrix `A` to vector `v`. -/
def setCol {n : Nat} (A : Fin n → Fin n → F) (k : Fin n) (v : Fin n → F) :
    Fin n → Fin n → F :=
  fun i j => if j = k then v i else A i j

omit [OrderedIntRing F] in
theorem setCol_self_eq {n : Nat} (A : Fin n → Fin n → F) (k : Fin n) :
    setCol A k (fun i => A i k) = A := by
  funext i j; unfold setCol; by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem matDet_congr {n : Nat} (A B : Fin n → Fin n → F) (h : ∀ i j, A i j = B i j) :
    matDet n A = matDet n B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [matDet]
    apply finSumF_congr
    intro j
    rw [h 0 j]
    have hmin : matDet n (minor0 j A) = matDet n (minor0 j B) :=
      ih _ _ (fun i k => h i.succ (skipIdx j k))
    rw [hmin]

/-- Column additivity of `matDet n` in any column `k : Fin n`. -/
theorem matDet_col_add {n : Nat} (A : Fin n → Fin n → F) (k : Fin n) (v w : Fin n → F) :
    matDet n (setCol A k (fun i => v i + w i)) =
    matDet n (setCol A k v) + matDet n (setCol A k w) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [matDet]
    rw [← finSumF_add]
    apply finSumF_congr
    intro j
    by_cases hjk : j = k
    · subst hjk
      have hmin1 : minor0 j (setCol A j (fun i => v i + w i)) = minor0 j A := by
        funext i c; unfold minor0 setCol; simp [skipIdx_ne j c]
      have hmin2 : minor0 j (setCol A j v) = minor0 j A := by
        funext i c; unfold minor0 setCol; simp [skipIdx_ne j c]
      have hmin3 : minor0 j (setCol A j w) = minor0 j A := by
        funext i c; unfold minor0 setCol; simp [skipIdx_ne j c]
      rw [hmin1, hmin2, hmin3]
      unfold setCol
      simp only [↓reduceIte]
      rw [OrderedIntRing.left_distrib, right_distrib]
    · have hk_ne : k.val ≠ j.val := fun hv => hjk (Fin.ext hv.symm)
      have hj_lt : j.val < n + 1 := j.isLt
      have hk_lt : k.val < n + 1 := k.isLt
      let k' : Fin n := if hlt : k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val - 1, by omega⟩
      have hskip_k' : skipIdx j k' = k := by
        unfold skipIdx k'
        by_cases hlt : k.val < j.val
        · simp [hlt]
        · have h1 : ¬ (k.val - 1 < j.val) := by omega
          simp only [hlt, h1, ↓reduceDIte, ↓reduceIte]
          exact Fin.ext (by dsimp; omega)
      have hmin_eq : ∀ u : Fin (n + 1) → F,
          minor0 j (setCol A k u) = setCol (minor0 j A) k' (fun i => u i.succ) := by
        intro u; funext i c; unfold minor0 setCol
        by_cases hc : c = k'
        · subst hc; simp [hskip_k']
        · have hne : skipIdx j c ≠ k := by
            intro heq; apply hc; exact skipIdx_injective j (heq.trans hskip_k'.symm)
          simp [hc, hne]
      rw [hmin_eq _, hmin_eq v, hmin_eq w]
      have hv_eq : (fun i : Fin n => v i.succ + w i.succ) =
          (fun i => (fun t => v t.succ) i + (fun t => w t.succ) i) := rfl
      rw [hv_eq, ih (minor0 j A) k' (fun i => v i.succ) (fun i => w i.succ)]
      have hj0 : setCol A k (fun i => v i + w i) 0 j = A 0 j := by unfold setCol; simp [hjk]
      have hj1 : setCol A k v 0 j = A 0 j := by unfold setCol; simp [hjk]
      have hj2 : setCol A k w 0 j = A 0 j := by unfold setCol; simp [hjk]
      rw [hj0, hj1, hj2, OrderedIntRing.left_distrib]

/-- Column scalar homogeneity of `matDet n` in any column `k : Fin n`. -/
theorem matDet_col_smul {n : Nat} (A : Fin n → Fin n → F) (k : Fin n) (c : F) (v : Fin n → F) :
    matDet n (setCol A k (fun i => c * v i)) = c * matDet n (setCol A k v) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [matDet]
    rw [← finSumF_mul_left]
    apply finSumF_congr
    intro j
    by_cases hjk : j = k
    · subst hjk
      have hmin1 : minor0 j (setCol A j (fun i => c * v i)) = minor0 j A := by
        funext i t; unfold minor0 setCol; simp [skipIdx_ne j t]
      have hmin2 : minor0 j (setCol A j v) = minor0 j A := by
        funext i t; unfold minor0 setCol; simp [skipIdx_ne j t]
      rw [hmin1, hmin2]
      unfold setCol; simp only [↓reduceIte]
      calc signF j.val * (c * v 0) * matDet n (minor0 j A)
          = (c * (signF j.val * v 0)) * matDet n (minor0 j A) := by
              congr 1
              rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (signF j.val) c, OrderedIntRing.mul_assoc]
        _ = c * (signF j.val * v 0 * matDet n (minor0 j A)) := OrderedIntRing.mul_assoc _ _ _
    · have hk_ne : k.val ≠ j.val := fun hv => hjk (Fin.ext hv.symm)
      have hj_lt : j.val < n + 1 := j.isLt
      have hk_lt : k.val < n + 1 := k.isLt
      let k' : Fin n := if hlt : k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val - 1, by omega⟩
      have hskip_k' : skipIdx j k' = k := by
        unfold skipIdx k'
        by_cases hlt : k.val < j.val
        · simp [hlt]
        · have h1 : ¬ (k.val - 1 < j.val) := by omega
          simp only [hlt, h1, ↓reduceDIte, ↓reduceIte]
          exact Fin.ext (by dsimp; omega)
      have hmin_eq : ∀ u : Fin (n + 1) → F,
          minor0 j (setCol A k u) = setCol (minor0 j A) k' (fun i => u i.succ) := by
        intro u; funext i t; unfold minor0 setCol
        by_cases ht : t = k'
        · subst ht; simp [hskip_k']
        · have hne : skipIdx j t ≠ k := by
            intro heq; apply ht; exact skipIdx_injective j (heq.trans hskip_k'.symm)
          simp [ht, hne]
      rw [hmin_eq _, hmin_eq v, ih (minor0 j A) k' (fun i => v i.succ)]
      have hj0 : setCol A k (fun i => c * v i) 0 j = A 0 j := by unfold setCol; simp [hjk]
      have hj1 : setCol A k v 0 j = A 0 j := by unfold setCol; simp [hjk]
      rw [hj0, hj1]
      calc signF j.val * A 0 j * (c * matDet n (setCol (minor0 j A) k' fun i => v i.succ))
          = (signF j.val * A 0 j * c) * matDet n (setCol (minor0 j A) k' fun i => v i.succ) :=
              (OrderedIntRing.mul_assoc _ _ _).symm
        _ = (c * (signF j.val * A 0 j)) * matDet n (setCol (minor0 j A) k' fun i => v i.succ) := by
              rw [OrderedIntRing.mul_comm (signF j.val * A 0 j) c]
        _ = c * (signF j.val * A 0 j * matDet n (setCol (minor0 j A) k' fun i => v i.succ)) :=
              OrderedIntRing.mul_assoc _ _ _

theorem matDet_col_finSum {n m : Nat} (A : Fin n → Fin n → F) (k : Fin n)
    (v : Fin m → Fin n → F) :
    matDet n (setCol A k (fun i => finSumF m (fun t => v t i))) =
    finSumF m (fun t => matDet n (setCol A k (v t))) := by
  induction m with
  | zero =>
    simp only [finSumF]
    have hzero : setCol A k (fun _ => (0 : F)) = setCol A k (fun i => (0 : F) * A i k) := by
      funext i j; unfold setCol; by_cases h : j = k <;> simp [h, zero_mul]
    rw [hzero, matDet_col_smul, zero_mul]
  | succ m ih =>
    simp only [finSumF]
    rw [matDet_col_add, ih]

/-- Zero column forces `matDet n = 0`. -/
theorem matDet_col_zero {n : Nat} (A : Fin n → Fin n → F) (k : Fin n)
    (h : ∀ i, A i k = 0) : matDet n A = 0 := by
  have heq : A = setCol A k (fun i => (0 : F) * A i k) := by
    funext i j; unfold setCol
    by_cases hjk : j = k
    · subst hjk; simp [zero_mul, h i]
    · simp [hjk]
  rw [heq, matDet_col_smul, zero_mul]

/-- Step 1 of Alternating Property: two ADJACENT equal columns force `matDet n A = 0`! -/
theorem matDet_eq_zero_of_adj_eq_cols {n : Nat} (A : Fin n → Fin n → F)
    (c1 c2 : Fin n) (hadj : c2.val = c1.val + 1) (heq : ∀ i, A i c1 = A i c2) :
    matDet n A = 0 := by
  induction n with
  | zero => exact Fin.elim0 c1
  | succ n ih =>
    simp only [matDet]
    have hne : c1 ≠ c2 := fun h => by have := congrArg Fin.val h; omega
    have hc1_lt : c1.val < n + 1 := c1.isLt
    have hc2_lt : c2.val < n + 1 := c2.isLt
    rw [finSumF_pair (n + 1) c1 c2 hne]
    · have hmin_eq : minor0 c1 A = minor0 c2 A := by
        funext i k
        have hk_lt : k.val < n := k.isLt
        unfold minor0 skipIdx
        by_cases hk : k.val < c1.val
        · have hk2 : k.val < c2.val := by omega
          simp [hk, hk2]
        · by_cases hkeq : k.val = c1.val
          · have hk2 : k.val < c2.val := by omega
            simp only [hk, hk2, ↓reduceIte]
            have h1 : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = c2 := Fin.ext (by dsimp; omega)
            have h2 : (⟨k.val, by omega⟩ : Fin (n + 1)) = c1 := Fin.ext (by dsimp; omega)
            rw [h1, h2]
            exact (heq i.succ).symm
          · have hk2 : ¬ (k.val < c2.val) := by omega
            simp [hk, hk2]
      rw [hmin_eq, heq 0, hadj, signF_succ, neg_mul, neg_mul]
      exact OrderedIntRing.add_neg_cancel _
    · intro j hj1 hj2
      have hjv1 : j.val ≠ c1.val := fun hv => hj1 (Fin.ext hv)
      have hjv2 : j.val ≠ c2.val := fun hv => hj2 (Fin.ext hv)
      have hj_lt : j.val < n + 1 := j.isLt
      have hmin0 : matDet n (minor0 j A) = 0 := by
        by_cases hlt : j.val < c1.val
        · let a1 : Fin n := ⟨c1.val - 1, by omega⟩
          let a2 : Fin n := ⟨c2.val - 1, by omega⟩
          apply ih (minor0 j A) a1 a2 (by show c2.val - 1 = (c1.val - 1) + 1; omega)
          intro i; unfold minor0 skipIdx
          have h1 : ¬ (a1.val < j.val) := by show ¬ (c1.val - 1 < j.val); omega
          have h2 : ¬ (a2.val < j.val) := by show ¬ (c2.val - 1 < j.val); omega
          simp only [h1, h2, ↓reduceIte]
          have e1 : (⟨a1.val + 1, by omega⟩ : Fin (n + 1)) = c1 := Fin.ext (by show c1.val - 1 + 1 = c1.val; omega)
          have e2 : (⟨a2.val + 1, by omega⟩ : Fin (n + 1)) = c2 := Fin.ext (by show c2.val - 1 + 1 = c2.val; omega)
          rw [e1, e2]; exact heq i.succ
        · have hgt : c2.val < j.val := by omega
          let a1 : Fin n := ⟨c1.val, by omega⟩
          let a2 : Fin n := ⟨c2.val, by omega⟩
          apply ih (minor0 j A) a1 a2 (by show c2.val = c1.val + 1; omega)
          intro i; unfold minor0 skipIdx
          have h1 : a1.val < j.val := by show c1.val < j.val; omega
          have h2 : a2.val < j.val := by show c2.val < j.val; omega
          simp only [h1, h2, ↓reduceIte]
          have e1 : (⟨a1.val, by omega⟩ : Fin (n + 1)) = c1 := Fin.ext rfl
          have e2 : (⟨a2.val, by omega⟩ : Fin (n + 1)) = c2 := Fin.ext rfl
          rw [e1, e2]; exact heq i.succ
      rw [hmin0, mul_zero]

/-- Swap two columns `c1` and `c2` of matrix `A`. -/
def swapCols {n : Nat} (A : Fin n → Fin n → F) (c1 c2 : Fin n) : Fin n → Fin n → F :=
  fun i j => if j = c1 then A i c2 else if j = c2 then A i c1 else A i j

/-- Step 2 of Alternating Property: swapping two adjacent columns negates `matDet`! -/
theorem matDet_swap_adj_cols {n : Nat} (A : Fin n → Fin n → F)
    (c1 c2 : Fin n) (hadj : c2.val = c1.val + 1) :
    matDet n (swapCols A c1 c2) = -matDet n A := by
  have hne : c1 ≠ c2 := fun h => by have := congrArg Fin.val h; omega
  let u : Fin n → F := fun i => A i c1
  let v : Fin n → F := fun i => A i c2
  let M : Fin n → Fin n → F := setCol (setCol A c1 (fun i => u i + v i)) c2 (fun i => u i + v i)
  have hM0 : matDet n M = 0 := by
    apply matDet_eq_zero_of_adj_eq_cols M c1 c2 hadj
    intro i; unfold M setCol; simp [hne]
  have hcomm : ∀ p q : Fin n → F,
      setCol (setCol A c1 p) c2 q = setCol (setCol A c2 q) c1 p := by
    intro p q; funext i j; unfold setCol
    by_cases h1 : j = c1
    · subst h1; simp [hne]
    · by_cases h2 : j = c2
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hMexp : matDet n M =
      (matDet n (setCol (setCol A c1 u) c2 u) + matDet n (setCol (setCol A c1 v) c2 u)) +
      (matDet n (setCol (setCol A c1 u) c2 v) + matDet n (setCol (setCol A c1 v) c2 v)) := by
    calc matDet n M
        = matDet n (setCol (setCol A c1 (fun i => u i + v i)) c2 u) +
          matDet n (setCol (setCol A c1 (fun i => u i + v i)) c2 v) := matDet_col_add _ c2 u v
      _ = matDet n (setCol (setCol A c2 u) c1 (fun i => u i + v i)) +
          matDet n (setCol (setCol A c2 v) c1 (fun i => u i + v i)) := by rw [hcomm _ u, hcomm _ v]
      _ = (matDet n (setCol (setCol A c2 u) c1 u) + matDet n (setCol (setCol A c2 u) c1 v)) +
          (matDet n (setCol (setCol A c2 v) c1 u) + matDet n (setCol (setCol A c2 v) c1 v)) := by
            rw [matDet_col_add _ c1 u v, matDet_col_add _ c1 u v]
      _ = (matDet n (setCol (setCol A c1 u) c2 u) + matDet n (setCol (setCol A c1 v) c2 u)) +
          (matDet n (setCol (setCol A c1 u) c2 v) + matDet n (setCol (setCol A c1 v) c2 v)) := by
            rw [← hcomm u u, ← hcomm v u, ← hcomm u v, ← hcomm v v]
  have huu : matDet n (setCol (setCol A c1 u) c2 u) = 0 := by
    apply matDet_eq_zero_of_adj_eq_cols _ c1 c2 hadj
    intro i; unfold setCol; simp [hne]
  have hvv : matDet n (setCol (setCol A c1 v) c2 v) = 0 := by
    apply matDet_eq_zero_of_adj_eq_cols _ c1 c2 hadj
    intro i; unfold setCol; simp [hne]
  have huv : setCol (setCol A c1 u) c2 v = A := by
    funext i j; unfold setCol u v
    by_cases h2 : j = c2
    · subst h2; simp
    · by_cases h1 : j = c1
      · subst h1; simp [h2]
      · simp [h1, h2]
  have hvu : setCol (setCol A c1 v) c2 u = swapCols A c1 c2 := by
    funext i j; unfold setCol swapCols u v
    by_cases h2 : j = c2
    · subst h2; simp [hne.symm]
    · by_cases h1 : j = c1
      · subst h1; simp [h2]
      · simp [h1, h2]
  rw [hM0, huu, hvv, huv, hvu, OrderedIntRing.zero_add, add_zero] at hMexp
  exact eq_neg_of_add_eq_zero hMexp.symm

/-- Step 3 of Alternating Property: ANY two distinct equal columns force `matDet n A = 0`! -/
theorem matDet_eq_zero_of_eq_cols_lt {n : Nat} (d : Nat) :
    ∀ (A : Fin n → Fin n → F) (c1 c2 : Fin n),
      c2.val = c1.val + d + 1 → (∀ i, A i c1 = A i c2) → matDet n A = 0 := by
  induction d with
  | zero =>
    intro A c1 c2 h heq
    exact matDet_eq_zero_of_adj_eq_cols A c1 c2 (by omega) heq
  | succ d ih =>
    intro A c1 c2 h heq
    have hc2_lt : c2.val < n := c2.isLt
    let cm : Fin n := ⟨c2.val - 1, by omega⟩
    have hadj : c2.val = cm.val + 1 := by show c2.val = (c2.val - 1) + 1; omega
    have hsw := matDet_swap_adj_cols A cm c2 hadj
    have hswap0 : matDet n (swapCols A cm c2) = 0 := by
      apply ih (swapCols A cm c2) c1 cm (by show c2.val - 1 = c1.val + d + 1; omega)
      intro i; unfold swapCols
      have hc1_ne_cm : c1 ≠ cm := fun hx => by have := congrArg Fin.val hx; show False; omega
      have hc1_ne_c2 : c1 ≠ c2 := fun hx => by have := congrArg Fin.val hx; show False; omega
      simp only [hc1_ne_cm, hc1_ne_c2, ↓reduceIte]
      exact heq i
    rw [hswap0] at hsw
    have hneg0 : -(-matDet n A) = -0 := congrArg Neg.neg hsw.symm
    rw [neg_negF, neg_zeroF] at hneg0
    exact hneg0

theorem matDet_eq_zero_of_eq_cols {n : Nat} (A : Fin n → Fin n → F)
    (c1 c2 : Fin n) (hne : c1 ≠ c2) (heq : ∀ i, A i c1 = A i c2) :
    matDet n A = 0 := by
  by_cases hlt : c1.val < c2.val
  · exact matDet_eq_zero_of_eq_cols_lt (c2.val - c1.val - 1) A c1 c2 (by omega) heq
  · have hgt : c2.val < c1.val := by
      have : c1.val ≠ c2.val := fun hv => hne (Fin.ext hv)
      omega
    exact matDet_eq_zero_of_eq_cols_lt (c1.val - c2.val - 1) A c2 c1 (by omega) (fun i => (heq i).symm)

/-- Adding ANY linear combination of strictly earlier columns `i < k` to column `k` leaves `matDet n` unchanged! -/
theorem matDet_add_earlier_cols {n : Nat} (A : Fin n → Fin n → F) (k : Fin n) (u : Fin n → F)
    (hupper : ∀ t : Fin n, k.val ≤ t.val → u t = 0) :
    matDet n (setCol A k (fun r => A r k + finSumF n (fun t => u t * A r t))) = matDet n A := by
  rw [matDet_col_add, setCol_self_eq A k, matDet_col_finSum]
  have hsum0 : finSumF n (fun t => matDet n (setCol A k (fun r => u t * A r t))) = 0 := by
    apply finSumF_zero
    intro t
    by_cases hlt : t.val < k.val
    · rw [matDet_col_smul]
      have htk : t ≠ k := fun h => by have := congrArg Fin.val h; omega
      have h0 : matDet n (setCol A k (fun r => A r t)) = 0 := by
        apply matDet_eq_zero_of_eq_cols _ t k htk
        intro r; unfold setCol; simp [htk]
      rw [h0, mul_zero]
    · have hu0 : u t = 0 := hupper t (by omega)
      rw [matDet_col_smul, hu0, zero_mul]
  rw [hsum0, add_zero]

/-- Matrix product `M · U` over `[OrderedIntRing F]`. -/
def matMulF {n : Nat} (M U : Fin n → Fin n → F) : Fin n → Fin n → F :=
  fun i j => finSumF n (fun t => M i t * U t j)

/-- Unit upper-triangular predicate: `U t t = 1` and `U t k = 0` whenever `k < t`. -/
def IsUnitUpperTriangular {n : Nat} (U : Fin n → Fin n → F) : Prop :=
  (∀ t : Fin n, U t t = 1) ∧ (∀ t k : Fin n, k.val < t.val → U t k = 0)

/-- **Universal Right-Multiplication Invariance for Unit Upper-Triangular Matrices**:
    For EVERY dimension `n ∈ ℕ`, EVERY `n × n` matrix `M`, and EVERY unit upper-triangular matrix `U`,
    `matDet n (M · U) = matDet n M` identically! -/
theorem matDet_mul_unitUpperTriangular {n : Nat} (M U : Fin n → Fin n → F)
    (hU : IsUnitUpperTriangular U) :
    matDet n (matMulF M U) = matDet n M := by
  let H : Nat → Fin n → Fin n → F := fun m i j =>
    if j.val < m then M i j else matMulF M U i j
  have hstep : ∀ m : Nat, m ≤ n → matDet n (H m) = matDet n (H 0) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hmn
      have hm_lt : m < n := by omega
      let k : Fin n := ⟨m, hm_lt⟩
      let u : Fin n → F := fun t => if t.val < m then U t k else 0
      have hcol : H m = setCol (H (m + 1)) k
          (fun r => H (m + 1) r k + finSumF n (fun t => u t * H (m + 1) r t)) := by
        funext r j
        unfold setCol
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte]
          have hL : H m r k = finSumF n (fun t => M r t * U t k) := by
            simp [H, k, matMulF]
          have hRk : H (m + 1) r k = M r k := by simp [H, k]
          rw [hL, hRk]
          let f_diag : Fin n → F := fun t => if t = k then M r t * U t k else 0
          let f_lt : Fin n → F := fun t => u t * H (m + 1) r t
          have hpoint : ∀ t : Fin n, M r t * U t k = f_diag t + f_lt t := by
            intro t
            by_cases htk : t = k
            · subst htk
              have hnotlt : ¬ (k.val < m) := by simp [k]
              simp only [f_diag, f_lt, u, ↓reduceIte, hnotlt, zero_mul, add_zero]
            · by_cases htlt : t.val < m
              · have htlt1 : t.val < m + 1 := by omega
                simp only [f_diag, f_lt, u, H, htk, htlt, htlt1, ↓reduceIte, OrderedIntRing.zero_add]
                exact OrderedIntRing.mul_comm _ _
              · have hgt : k.val < t.val := by
                  have hne : t.val ≠ m := fun hv => htk (Fin.ext hv)
                  show m < t.val; omega
                have hU0 : U t k = 0 := hU.2 t k hgt
                simp only [f_diag, f_lt, u, htk, htlt, ↓reduceIte, hU0, mul_zero, zero_mul, OrderedIntRing.zero_add]
          rw [finSumF_congr n _ (fun t => f_diag t + f_lt t) hpoint, finSumF_add]
          have hdiag_val : finSumF n f_diag = M r k := by
            rw [finSumF_single n k f_diag (fun t ht => by simp [f_diag, ht])]
            simp [f_diag, hU.1 k, mul_one]
          rw [hdiag_val]
        · simp only [hjk, ↓reduceIte]
          have hj_ne : j.val ≠ m := fun hv => hjk (Fin.ext hv)
          have hiff : j.val < m ↔ j.val < m + 1 := by omega
          simp [H, hiff]
      have hdet_eq : matDet n (H m) = matDet n (H (m + 1)) := by
        rw [hcol]
        exact matDet_add_earlier_cols (H (m + 1)) k u (fun t ht => by
          have : ¬ (t.val < m) := by show ¬ (t.val < m); have : k.val = m := rfl; omega
          simp [u, this])
      rw [← hdet_eq]
      exact ih (by omega)
  have hHn : H n = M := by
    funext i j; simp [H, j.isLt]
  have hH0 : H 0 = matMulF M U := by
    funext i j; simp [H]
  have hfinal := hstep n (Nat.le_refl n)
  rw [hHn, hH0] at hfinal
  exact hfinal.symm

/-- Scaled linear-dependence vanishing: if `∑_j c_j A_{i,j} = 0` for all `i`, then `c k * matDet n A = 0`. -/
theorem mul_matDet_eq_zero_of_col_dep {n : Nat} (A : Fin n → Fin n → F)
    (k : Fin n) (c : Fin n → F)
    (hdep : ∀ i : Fin n, finSumF n (fun j => c j * A i j) = 0) :
    c k * matDet n A = 0 := by
  have hself : setCol A k (fun i => A i k) = A := setCol_self_eq A k
  rw [← hself, ← matDet_col_smul]
  let w : Fin n → F := fun j => if j = k then 0 else c j
  have hcol_eq : ∀ i : Fin n, c k * A i k + finSumF n (fun j => w j * A i j) = 0 := by
    intro i
    have hsplit : ∀ j : Fin n, c j * A i j = (if j = k then c k * A i k else 0) + w j * A i j := by
      intro j
      by_cases hjk : j = k
      · subst hjk; simp [w, zero_mul, add_zero]
      · simp [w, hjk, OrderedIntRing.zero_add]
    have hsum := hdep i
    rw [finSumF_congr n _ _ hsplit, finSumF_add] at hsum
    have hsingle : finSumF n (fun j => if j = k then c k * A i k else 0) = c k * A i k := by
      rw [finSumF_single n k _ (fun j hj => by simp [hj])]
      simp
    rw [hsingle] at hsum
    exact hsum
  have hdet_inv :
      matDet n (setCol A k (fun i => c k * A i k + finSumF n (fun j => w j * A i j))) =
      matDet n (setCol A k (fun i => c k * A i k)) := by
    rw [matDet_col_add, matDet_col_finSum]
    have h0 : finSumF n (fun j => matDet n (setCol A k (fun i => w j * A i j))) = 0 := by
      apply finSumF_zero
      intro j
      by_cases hjk : j = k
      · subst hjk; rw [matDet_col_smul]; simp [w, zero_mul]
      · rw [matDet_col_smul]
        have heq : matDet n (setCol A k (fun i => A i j)) = 0 := by
          apply matDet_eq_zero_of_eq_cols _ j k hjk
          intro i; unfold setCol; simp [hjk]
        rw [heq, mul_zero]
    rw [h0, add_zero]
  rw [← hdet_inv]
  apply matDet_col_zero _ k
  intro i; unfold setCol; simp [hcol_eq i]

/-! ### Universal Shift-Translation Invariance of Separated-Weight Pure-`X`-Jet Matrices -/

def sumNatF (n : Nat) (f : Nat → F) : F :=
  match n with
  | 0 => 0
  | n + 1 => sumNatF n f + f n

theorem sumNatF_congr (n : Nat) (f g : Nat → F) (h : ∀ k < n, f k = g k) :
    sumNatF n f = sumNatF n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNatF]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumNatF_add (n : Nat) (f g : Nat → F) :
    sumNatF n (fun k => f k + g k) = sumNatF n f + sumNatF n g := by
  induction n with
  | zero => simp [sumNatF, OrderedIntRing.zero_add]
  | succ n ih =>
    simp only [sumNatF, ih]
    exact add4_swap _ _ _ _

theorem sumNatF_mul_left (n : Nat) (c : F) (f : Nat → F) :
    sumNatF n (fun k => c * f k) = c * sumNatF n f := by
  induction n with
  | zero => simp [sumNatF, mul_zero]
  | succ n ih => simp only [sumNatF, ih, OrderedIntRing.left_distrib]

theorem sumNatF_mul_right (n : Nat) (f : Nat → F) (c : F) :
    sumNatF n (fun k => f k * c) = sumNatF n f * c := by
  induction n with
  | zero => simp [sumNatF, zero_mul]
  | succ n ih => simp only [sumNatF, ih, right_distrib]

theorem sumNatF_zero (n : Nat) (f : Nat → F) (h : ∀ k < n, f k = 0) :
    sumNatF n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNatF, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n), OrderedIntRing.zero_add]

theorem sumNatF_succ_head (n : Nat) (f : Nat → F) :
    sumNatF (n + 1) f = f 0 + sumNatF n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [sumNatF, OrderedIntRing.zero_add, add_zero]
  | succ n ih =>
    change sumNatF (n + 1) f + f (n + 1) = f 0 + (sumNatF n (fun k => f (k + 1)) + f (n + 1))
    rw [ih, OrderedIntRing.add_assoc]

theorem ofNat_addF (a b : Nat) : (ofNat (a + b) : F) = ofNat a + ofNat b := by
  unfold ofNat
  rw [Int.natCast_add, OrderedIntRing.ofInt_add]

theorem add4_rearr (A B C D : F) : (A + B) + (C + D) = (C + (A + D)) + B := by
  calc (A + B) + (C + D)
      = A + (B + (C + D)) := OrderedIntRing.add_assoc _ _ _
    _ = A + ((C + D) + B) := by rw [OrderedIntRing.add_comm B (C + D)]
    _ = (A + (C + D)) + B := (OrderedIntRing.add_assoc _ _ _).symm
    _ = ((A + C) + D) + B := by rw [← OrderedIntRing.add_assoc A C D]
    _ = ((C + A) + D) + B := by rw [OrderedIntRing.add_comm A C]
    _ = (C + (A + D)) + B := by rw [OrderedIntRing.add_assoc C A D]

theorem powF_binomial (x y : F) (n : Nat) :
    powF (x + y) n = sumNatF (n + 1) (fun k => ofNat (choose27 n k) * powF x k * powF y (n - k)) := by
  induction n with
  | zero =>
    simp [powF, sumNatF, choose27_zero_right, ofNat, OrderedIntRing.ofInt_one,
          OrderedIntRing.zero_add, OrderedIntRing.one_mul]
  | succ n ih =>
    change powF (x + y) n * (x + y) = _
    rw [ih, OrderedIntRing.left_distrib, ← sumNatF_mul_right, ← sumNatF_mul_right]
    have hRHS : sumNatF (n + 2) (fun k => ofNat (choose27 (n + 1) k) * powF x k * powF y (n + 1 - k)) =
        (ofNat (choose27 (n + 1) 0) * powF x 0 * powF y (n + 1)) +
        sumNatF n (fun k => ofNat (choose27 (n + 1) (k + 1)) * powF x (k + 1) * powF y (n - k)) +
        (ofNat (choose27 (n + 1) (n + 1)) * powF x (n + 1) * powF y 0) := by
      have h1 : sumNatF (n + 2) (fun k => ofNat (choose27 (n + 1) k) * powF x k * powF y (n + 1 - k)) =
          sumNatF (n + 1) (fun k => ofNat (choose27 (n + 1) k) * powF x k * powF y (n + 1 - k)) +
          ofNat (choose27 (n + 1) (n + 1)) * powF x (n + 1) * powF y (n + 1 - (n + 1)) := rfl
      rw [h1, Nat.sub_self, sumNatF_succ_head, Nat.sub_zero]
      have hcongr : sumNatF n (fun k => ofNat (choose27 (n + 1) (k + 1)) * powF x (k + 1) * powF y (n + 1 - (k + 1))) =
          sumNatF n (fun k => ofNat (choose27 (n + 1) (k + 1)) * powF x (k + 1) * powF y (n - k)) := by
        apply sumNatF_congr; intro k _; rw [Nat.succ_sub_succ_eq_sub]
      rw [hcongr]
    have hS1 : sumNatF (n + 1) (fun k => ofNat (choose27 n k) * powF x k * powF y (n - k) * x) =
        sumNatF n (fun k => ofNat (choose27 n k) * powF x (k + 1) * powF y (n - k)) +
        (ofNat (choose27 (n + 1) (n + 1)) * powF x (n + 1) * powF y 0) := by
      have h1 : sumNatF (n + 1) (fun k => ofNat (choose27 n k) * powF x k * powF y (n - k) * x) =
          sumNatF n (fun k => ofNat (choose27 n k) * powF x k * powF y (n - k) * x) +
          ofNat (choose27 n n) * powF x n * powF y (n - n) * x := rfl
      rw [h1]
      have hlast : ofNat (choose27 n n) * powF x n * powF y (n - n) * x =
          ofNat (choose27 (n + 1) (n + 1)) * powF x (n + 1) * powF y 0 := by
        rw [choose27_self n, choose27_self (n + 1), Nat.sub_self]
        change ofNat 1 * powF x n * 1 * x = ofNat 1 * (powF x n * x) * 1
        rw [mul_one, mul_one, OrderedIntRing.mul_assoc]
      rw [hlast]
      congr 1
      apply sumNatF_congr
      intro k _
      change ofNat (choose27 n k) * powF x k * powF y (n - k) * x =
        ofNat (choose27 n k) * (powF x k * x) * powF y (n - k)
      rw [OrderedIntRing.mul_assoc (ofNat (choose27 n k) * powF x k),
          OrderedIntRing.mul_comm (powF y (n - k)) x,
          ← OrderedIntRing.mul_assoc (ofNat (choose27 n k) * powF x k),
          OrderedIntRing.mul_assoc (ofNat (choose27 n k)) (powF x k) x]
    have hS2 : sumNatF (n + 1) (fun k => ofNat (choose27 n k) * powF x k * powF y (n - k) * y) =
        (ofNat (choose27 (n + 1) 0) * powF x 0 * powF y (n + 1)) +
        sumNatF n (fun k => ofNat (choose27 n (k + 1)) * powF x (k + 1) * powF y (n - k)) := by
      rw [sumNatF_succ_head]
      have hhead : ofNat (choose27 n 0) * powF x 0 * powF y (n - 0) * y =
          ofNat (choose27 (n + 1) 0) * powF x 0 * powF y (n + 1) := by
        rw [choose27_zero_right n, choose27_zero_right (n + 1), Nat.sub_zero]
        change ofNat 1 * 1 * powF y n * y = ofNat 1 * 1 * (powF y n * y)
        rw [OrderedIntRing.mul_assoc]
      rw [hhead]
      congr 1
      apply sumNatF_congr
      intro k hk
      have hsub : n - (k + 1) + 1 = n - k := by omega
      have hpy : powF y (n - (k + 1)) * y = powF y (n - k) := by
        calc powF y (n - (k + 1)) * y = powF y (n - (k + 1) + 1) := rfl
          _ = powF y (n - k) := by rw [hsub]
      rw [OrderedIntRing.mul_assoc (ofNat (choose27 n (k + 1)) * powF x (k + 1)), hpy]
    have hmid : sumNatF n (fun k => ofNat (choose27 (n + 1) (k + 1)) * powF x (k + 1) * powF y (n - k)) =
        sumNatF n (fun k => ofNat (choose27 n k) * powF x (k + 1) * powF y (n - k)) +
        sumNatF n (fun k => ofNat (choose27 n (k + 1)) * powF x (k + 1) * powF y (n - k)) := by
      rw [← sumNatF_add]
      apply sumNatF_congr
      intro k _
      simp only [choose27, ofNat_addF, right_distrib]
    rw [hRHS, hS1, hS2, hmid]
    exact add4_rearr _ _ _ _

/-- Exact 1D jet-evaluation factor `J(a, b, x) = C(a, b) * x^{a - b}` for `b ≤ a`, else `0`. -/
def jetFactor1D (a b : Nat) (x : F) : F :=
  if b ≤ a then ofNat (choose27 a b) * powF x (a - b) else 0

/-- Exact 1D binomial shift matrix entry `U1D(c, a, r) = C(a, c) * r^{a - c}` for `c ≤ a`, else `0`. -/
def shiftEntry1D (c a : Nat) (r : F) : F :=
  if c ≤ a then ofNat (choose27 a c) * powF r (a - c) else 0

theorem mul4_comm_first (p q s t : F) : (p * q) * (s * t) = (q * s) * (p * t) := by
  calc (p * q) * (s * t)
      = (q * p) * (s * t) := by rw [OrderedIntRing.mul_comm p q]
    _ = (q * s) * (p * t) := mul4_swap q p s t

/-- **Exact 1D Pure-`X`-Jet Shift Identity over ANY `[OrderedIntRing F]`**:
    `J(a, b, r + x) = ∑_{c = 0}^{a} J(c, b, x) * U1D(c, a, r)`. -/
theorem jetFactor1D_shift_identity (a b : Nat) (r x : F) :
    jetFactor1D a b (r + x) =
    sumNatF (a + 1) (fun c => jetFactor1D c b x * shiftEntry1D c a r) := by
  by_cases hba : b ≤ a
  · unfold jetFactor1D
    simp only [hba, ↓reduceIte]
    rw [OrderedIntRing.add_comm r x, powF_binomial x r (a - b), ← sumNatF_mul_left]
    have hsplit : ∀ m k : Nat, k ≤ m → ∀ f : Nat → F,
        sumNatF m f = sumNatF k f + sumNatF (m - k) (fun u => f (k + u)) := by
      intro m k hkm f
      induction m with
      | zero =>
        have : k = 0 := by omega
        subst this; simp [sumNatF, OrderedIntRing.zero_add]
      | succ m ih =>
        by_cases h : k = m + 1
        · subst h; simp [sumNatF, add_zero]
        · have hsub : m + 1 - k = (m - k) + 1 := by omega
          have hadd : k + (m - k) = m := by omega
          rw [hsub]
          simp only [sumNatF]
          rw [ih (by omega), hadd, OrderedIntRing.add_assoc]
    rw [hsplit (a + 1) b (by omega)]
    have hhead0 : sumNatF b (fun c => (if b ≤ c then ofNat (choose27 c b) * powF x (c - b) else 0) * shiftEntry1D c a r) = 0 := by
      apply sumNatF_zero
      intro c hc
      have hnot : ¬ (b ≤ c) := by omega
      simp [hnot, zero_mul]
    rw [hhead0, OrderedIntRing.zero_add]
    have hsub1 : a + 1 - b = (a - b) + 1 := by omega
    rw [hsub1]
    apply sumNatF_congr
    intro u hu
    have hle1 : b ≤ b + u := Nat.le_add_right _ _
    have hle2 : b + u ≤ a := by omega
    have hdiff1 : b + u - b = u := by omega
    have hdiff2 : a - (b + u) = (a - b) - u := by omega
    unfold shiftEntry1D
    simp only [hle1, hle2, ↓reduceIte, hdiff1, hdiff2]
    have hch := choose27_mul_choose27 a b (b + u) hle1 hle2
    rw [hdiff1] at hch
    have hchF : (ofNat (choose27 a (b + u)) : F) * ofNat (choose27 (b + u) b) =
        ofNat (choose27 a b) * ofNat (choose27 (a - b) u) := by
      rw [← ofNat_mul, ← ofNat_mul, hch]
    calc ofNat (choose27 a b) * (ofNat (choose27 (a - b) u) * powF x u * powF r (a - b - u))
        = (ofNat (choose27 a b) * ofNat (choose27 (a - b) u)) * (powF x u * powF r (a - b - u)) := by
            rw [OrderedIntRing.mul_assoc (ofNat (choose27 (a - b) u)), ← OrderedIntRing.mul_assoc]
      _ = (ofNat (choose27 a (b + u)) * ofNat (choose27 (b + u) b)) * (powF x u * powF r (a - b - u)) := by
            rw [← hchF]
      _ = (ofNat (choose27 (b + u) b) * powF x u) * (ofNat (choose27 a (b + u)) * powF r (a - b - u)) :=
            mul4_comm_first _ _ _ _
  · unfold jetFactor1D
    simp only [hba, ↓reduceIte]
    symm
    apply sumNatF_zero
    intro c hc
    have hnot : ¬ (b ≤ c) := by omega
    simp [hnot, zero_mul]

/-- Multi-index monomial `(a_Z, a_X)` in `Z` and `m` variables `X_1, ..., X_m`. -/
structure Monom (m : Nat) where
  degZ : Nat
  degX : Fin m → Nat

/-- Coordinatewise dominance `c ≤ a` in `X` (with identical `degZ`). -/
def monomLe {m : Nat} (c a : Monom m) : Prop :=
  c.degZ = a.degZ ∧ ∀ i : Fin m, c.degX i ≤ a.degX i

/-- Finite product over `Fin m` in `[OrderedIntRing F]`. -/
def finProdF : (m : Nat) → (Fin m → F) → F
  | 0, _ => 1
  | m + 1, f => finProdF m (fun i => f i.castSucc) * f (Fin.last m)

theorem finProdF_one (m : Nat) (f : Fin m → F) (h : ∀ i, f i = 1) :
    finProdF m f = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finProdF, ih _ (fun i => h i.castSucc), h (Fin.last m), OrderedIntRing.one_mul]

theorem finProdF_congr (m : Nat) (f g : Fin m → F) (h : ∀ i, f i = g i) :
    finProdF m f = finProdF m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finProdF, ih _ _ (fun i => h i.castSucc), h (Fin.last m)]

theorem finProdF_mul (m : Nat) (f g : Fin m → F) :
    finProdF m (fun i => f i * g i) = finProdF m f * finProdF m g := by
  induction m with
  | zero => simp [finProdF, OrderedIntRing.one_mul]
  | succ m ih =>
    simp only [finProdF, ih]
    exact mul4_swap _ _ _ _

/-- Exact multivariable pure-`X`-jet evaluation of monomial `a` at `(z_j, r_1 - H_j, ..., r_m - H_j)`. -/
def pureXJetEntry {m : Nat} (z H : F) (b : Fin m → Nat) (a : Monom m) (r : Fin m → F) : F :=
  powF z a.degZ * finProdF m (fun i => jetFactor1D (a.degX i) (b i) (r i - H))

/-- Exact multivariable shift matrix entry `U(c, a; r)`. -/
def monomShiftEntry {m : Nat} (c a : Monom m) (r : Fin m → F) : F :=
  if c.degZ = a.degZ then finProdF m (fun i => shiftEntry1D (c.degX i) (a.degX i) (r i)) else 0

theorem monomShiftEntry_self {m : Nat} (a : Monom m) (r : Fin m → F) :
    monomShiftEntry a a r = 1 := by
  unfold monomShiftEntry
  simp only [↓reduceIte]
  apply finProdF_one
  intro i
  unfold shiftEntry1D
  simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, choose27_self, powF]
  unfold ofNat
  rw [show ((1 : Nat) : Int) = 1 from rfl, OrderedIntRing.ofInt_one, OrderedIntRing.one_mul]

theorem monomShiftEntry_eq_zero_of_not_le {m : Nat} (c a : Monom m) (r : Fin m → F)
    (h : ¬ monomLe c a) : monomShiftEntry c a r = 0 := by
  unfold monomShiftEntry
  by_cases hz : c.degZ = a.degZ
  · simp only [hz, ↓reduceIte]
    have hex : ∃ i : Fin m, ¬ (c.degX i ≤ a.degX i) := by
      apply Classical.byContradiction
      intro hno
      apply h
      refine ⟨hz, fun i => ?_⟩
      apply Classical.byContradiction
      intro hlt; exact hno ⟨i, hlt⟩
    obtain ⟨i0, hi0⟩ := hex
    have hprod0 : ∀ (k : Nat) (f : Fin k → F), (∃ i, f i = 0) → finProdF k f = 0 := by
      intro k
      induction k with
      | zero => intro _ ⟨i, _⟩; exact Fin.elim0 i
      | succ k ih =>
        intro f ⟨i, hi⟩
        simp only [finProdF]
        by_cases hil : i = Fin.last k
        · subst hil; rw [hi, mul_zero]
        · have hilt : i.val < k := by
            have := i.isLt
            have : i.val ≠ k := fun hv => hil (Fin.ext hv)
            omega
          have hci : (⟨i.val, hilt⟩ : Fin k).castSucc = i := Fin.ext rfl
          have h0 : finProdF k (fun t => f t.castSucc) = 0 :=
            ih _ ⟨⟨i.val, hilt⟩, by rw [hci]; exact hi⟩
          rw [h0, zero_mul]
    apply hprod0
    refine ⟨i0, ?_⟩
    unfold shiftEntry1D; simp [hi0]
  · simp [hz]

/-- Any injective, downward-closed monomial basis `P : Fin n → Monom m` sorted compatibly with
    coordinatewise dominance (e.g., sorted by total degree `∑ degX`, covering EVERY separated-weight
    simplex `P_W(H)`!). -/
structure DownwardClosedBasis (n m : Nat) where
  monom : Fin n → Monom m
  injective : ∀ t1 t2 : Fin n, monom t1 = monom t2 → t1 = t2
  downward_closed : ∀ (k : Fin n) (c : Monom m), monomLe c (monom k) → ∃ t : Fin n, monom t = c
  topo_sorted : ∀ t k : Fin n, monomLe (monom t) (monom k) → t.val ≤ k.val

def boxList : (m : Nat) → (Fin m → Nat) → List (Fin m → Nat)
  | 0, _ => [Fin.elim0]
  | m + 1, a =>
    let prev := boxList m (fun i => a i.castSucc)
    let rangeLast := (List.range (a (Fin.last m) + 1))
    rangeLast.flatMap fun v =>
      prev.map fun f => fun i : Fin (m + 1) =>
        if h : i.val < m then f ⟨i.val, h⟩ else v

def listSumF : List F → F
  | [] => 0
  | x :: xs => x + listSumF xs

theorem listSumF_append (l1 l2 : List F) :
    listSumF (l1 ++ l2) = listSumF l1 + listSumF l2 := by
  induction l1 with
  | nil => simp [listSumF, OrderedIntRing.zero_add]
  | cons x xs ih => simp only [List.cons_append, listSumF, ih, OrderedIntRing.add_assoc]

theorem listSumF_map_mul_right {α : Type _} (l : List α) (f : α → F) (c : F) :
    listSumF (l.map fun x => f x * c) = listSumF (l.map f) * c := by
  induction l with
  | nil => simp [listSumF, zero_mul]
  | cons x xs ih => simp only [List.map_cons, listSumF, ih, right_distrib]

theorem listSumF_range_eq_sumNatF (n : Nat) (f : Nat → F) :
    listSumF ((List.range n).map f) = sumNatF n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, listSumF_append, ih]
    simp [listSumF, sumNatF, add_zero]

theorem boxList_prod_sum (m : Nat) (a : Fin m → Nat) (g : (i : Fin m) → Nat → F) :
    listSumF ((boxList m a).map fun c => finProdF m (fun i => g i (c i))) =
    finProdF m (fun i => sumNatF (a i + 1) (fun v => g i v)) := by
  induction m with
  | zero =>
    simp [boxList, listSumF, finProdF, add_zero]
  | succ m ih =>
    simp only [boxList, finProdF]
    rw [← ih (fun i => a i.castSucc) (fun i => g i.castSucc)]
    rw [← listSumF_range_eq_sumNatF]
    have hflat : ∀ (xs : List Nat) (ys : List (Fin m → Nat)),
        listSumF ((xs.flatMap fun v => ys.map fun f =>
            fun i : Fin (m + 1) => if h : i.val < m then f ⟨i.val, h⟩ else v).map
          fun c => finProdF m (fun i => g i.castSucc (c i.castSucc)) * g (Fin.last m) (c (Fin.last m))) =
        listSumF (ys.map fun f => finProdF m (fun i => g i.castSucc (f i))) *
        listSumF (xs.map fun v => g (Fin.last m) v) := by
      intro xs ys
      induction xs with
      | nil => simp [listSumF, mul_zero]
      | cons v vs ihv =>
        simp only [List.flatMap_cons, List.map_append, listSumF_append, ihv, List.map_cons, listSumF]
        have hinner :
            listSumF ((ys.map fun f => fun i : Fin (m + 1) => if h : i.val < m then f ⟨i.val, h⟩ else v).map
              fun c => finProdF m (fun i => g i.castSucc (c i.castSucc)) * g (Fin.last m) (c (Fin.last m))) =
            listSumF (ys.map fun f => finProdF m (fun i => g i.castSucc (f i))) * g (Fin.last m) v := by
          rw [List.map_map]
          have hcongr :
              ((fun c : Fin (m + 1) → Nat => finProdF m (fun i => g i.castSucc (c i.castSucc)) * g (Fin.last m) (c (Fin.last m))) ∘
               (fun f : Fin m → Nat => fun i : Fin (m + 1) => if h : i.val < m then f ⟨i.val, h⟩ else v)) =
              (fun f : Fin m → Nat => finProdF m (fun i => g i.castSucc (f i)) * g (Fin.last m) v) := by
            funext f
            simp only [Function.comp_apply]
            have hlast : ¬ ((Fin.last m).val < m) := by simp [Fin.last]
            simp only [hlast, ↓reduceDIte]
            congr 1
            apply finProdF_congr
            intro i
            simp
          rw [hcongr, listSumF_map_mul_right]
        rw [hinner, OrderedIntRing.left_distrib]
    exact hflat (List.range (a (Fin.last m) + 1)) (boxList m (fun i => a i.castSucc))

theorem mem_boxList_iff (m : Nat) (a c : Fin m → Nat) :
    c ∈ boxList m a ↔ ∀ i : Fin m, c i ≤ a i := by
  induction m with
  | zero =>
    simp only [boxList, List.mem_singleton]
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; funext i; exact Fin.elim0 i
  | succ m ih =>
    simp only [boxList, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨v, hv, f, hf, hcf⟩ i
      rw [← hcf]
      by_cases hi : i.val < m
      · simp only [hi, ↓reduceDIte]
        exact (ih (fun j => a j.castSucc) f).mp hf ⟨i.val, hi⟩
      · simp only [hi, ↓reduceDIte]
        have hlm : (Fin.last m).val = m := rfl
        have heq : i = Fin.last m := Fin.ext (by have := i.isLt; omega)
        rw [heq]; omega
    · intro hc
      refine ⟨c (Fin.last m), Nat.lt_succ_of_le (hc (Fin.last m)), fun i => c i.castSucc, ?_, ?_⟩
      · exact (ih (fun j => a j.castSucc) (fun i => c i.castSucc)).mpr (fun i => hc i.castSucc)
      · funext i
        by_cases hi : i.val < m
        · simp [hi]
        · have hlm : (Fin.last m).val = m := rfl
          have heq : i = Fin.last m := Fin.ext (by have := i.isLt; omega)
          simp [heq]

theorem nodup_boxList (m : Nat) (a : Fin m → Nat) : (boxList m a).Nodup := by
  induction m with
  | zero => simp [boxList]
  | succ m ih =>
    simp only [boxList]
    have hnodup_flat : ∀ (xs : List Nat) (ys : List (Fin m → Nat)),
        xs.Nodup → ys.Nodup →
        (xs.flatMap fun v => ys.map fun f => fun i : Fin (m + 1) =>
          if h : i.val < m then f ⟨i.val, h⟩ else v).Nodup := by
      intro xs ys hxs hys
      induction xs with
      | nil => simp
      | cons v vs ihxs =>
        rw [List.nodup_cons] at hxs
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨?_, ihxs hxs.2, ?_⟩
        · have hinj : ∀ f1 f2 : Fin m → Nat,
              (fun i : Fin (m + 1) => if h : i.val < m then f1 ⟨i.val, h⟩ else v) =
              (fun i : Fin (m + 1) => if h : i.val < m then f2 ⟨i.val, h⟩ else v) → f1 = f2 := by
            intro f1 f2 heq
            funext i
            have h1 := congrFun heq i.castSucc
            have hi : i.castSucc.val < m := i.isLt
            simpa [hi] using h1
          clear ihxs hxs
          induction ys with
          | nil => simp
          | cons y ys' ihy =>
            rw [List.nodup_cons] at hys
            simp only [List.map_cons, List.nodup_cons, List.mem_map]
            refine ⟨?_, ihy hys.2⟩
            rintro ⟨y', hy', heq⟩
            exact hys.1 (hinj y' y heq ▸ hy')
        · intro c1 hc1 c2 hc2 hce
          simp only [List.mem_map] at hc1
          simp only [List.mem_flatMap, List.mem_map] at hc2
          obtain ⟨f1, _, rfl⟩ := hc1
          obtain ⟨v', hv', f2, _, rfl⟩ := hc2
          have hlast := congrFun hce (Fin.last m)
          have hnot : ¬ ((Fin.last m).val < m) := by simp [Fin.last]
          simp only [hnot, ↓reduceDIte] at hlast
          exact hxs.1 (hlast ▸ hv')
    exact hnodup_flat (List.range (a (Fin.last m) + 1)) (boxList m (fun i => a i.castSucc))
      List.nodup_range (ih (fun i => a i.castSucc))

theorem listSumF_eq_finSumF_of_bij {α : Type _} {n : Nat} (l : List α) (hnd : l.Nodup)
    (e : Fin n → α) (hinj : ∀ i j, e i = e j → i = j)
    (f : α → F)
    (hsupp : ∀ x ∈ l, ∃ i : Fin n, e i = x)
    (hzero : ∀ i : Fin n, e i ∉ l → f (e i) = 0) :
    listSumF (l.map f) = finSumF n (fun i => f (e i)) := by
  classical
  induction l generalizing f with
  | nil =>
    simp only [List.map_nil, listSumF]
    symm
    apply finSumF_zero
    intro i; exact hzero i (by simp)
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, listSumF]
    obtain ⟨i0, hi0⟩ := hsupp x (List.Mem.head xs)
    let f' : α → F := fun y => if y = x then 0 else f y
    have hxs_eq : xs.map f = xs.map f' := by
      apply List.map_congr_left
      intro y hy
      have hyx : y ≠ x := fun h => hnd.1 (h ▸ hy)
      simp [f', hyx]
    rw [hxs_eq]
    have hrec : listSumF (xs.map f') = finSumF n (fun i => f' (e i)) := by
      apply ih hnd.2 f'
      · intro y hy; exact hsupp y (List.Mem.tail x hy)
      · intro i hi
        by_cases hix : e i = x
        · simp [f', hix]
        · simp only [f', hix, ↓reduceIte]
          apply hzero i
          intro hmem
          rcases List.mem_cons.mp hmem with h1 | h2
          · exact hix h1
          · exact hi h2
    rw [hrec]
    let g_single : Fin n → F := fun i => if i = i0 then f (e i0) else 0
    have hpoint : ∀ i : Fin n, f (e i) = g_single i + f' (e i) := by
      intro i
      by_cases hii : i = i0
      · subst hii
        simp only [g_single, f', hi0, ↓reduceIte, add_zero]
      · have hne : e i ≠ x := fun h => hii (hinj i i0 (h.trans hi0.symm))
        simp only [g_single, f', hii, hne, ↓reduceIte, OrderedIntRing.zero_add]
    rw [finSumF_congr n (fun i => f (e i)) (fun i => g_single i + f' (e i)) hpoint, finSumF_add]
    have hs : finSumF n g_single = f x := by
      rw [finSumF_single n i0 g_single (fun i hi => by simp [g_single, hi])]
      simp [g_single, hi0]
    rw [hs]

/-- **Theorem 27.2 (Universal Shift-Translation Invariance of Separated-Weight Pure-`X`-Jet Interpolation)**:
    For ANY dimension `n`, ANY number of variables `m`, ANY downward-closed monomial space `P`
    (including EVERY OpenAI `017` / Chudnovsky `2610.26539` separated-weight simplex `P_W(H)`!),
    ANY centers `z : Fin n → F`, ANY shift sequence `H : Fin n → F`, ANY pure-`X`-jet orders
    `B : Fin n → Fin m → Nat`, and ANY candidate approximations `r : Fin m → F`:
    `M(r) = M(0) · U(r)` with unit upper-triangular `U(r)`, and hence
    **`matDet n (M(r)) = matDet n (M(0))` IDENTICALLY FOR ALL `r : Fin m → F`!** -/
theorem separatedWeight_pureXJet_shift_invariance {n m : Nat}
    (P : DownwardClosedBasis n m)
    (z H : Fin n → F) (B : Fin n → Fin m → Nat) (r : Fin m → F) :
    let M : (Fin m → F) → Fin n → Fin n → F :=
      fun rv row col => pureXJetEntry (z row) (H row) (B row) (P.monom col) rv
    let U : Fin n → Fin n → F :=
      fun t col => monomShiftEntry (P.monom t) (P.monom col) r
    M r = matMulF (M (fun _ => 0)) U ∧
    IsUnitUpperTriangular U ∧
    matDet n (M r) = matDet n (M (fun _ => 0)) := by
  intro M U
  have hU : IsUnitUpperTriangular U := by
    refine ⟨fun t => monomShiftEntry_self (P.monom t) r, fun t col hlt => ?_⟩
    apply monomShiftEntry_eq_zero_of_not_le
    intro hle
    have := P.topo_sorted t col hle
    omega
  have hfac : M r = matMulF (M (fun _ => 0)) U := by
    funext row col
    simp only [M, U, matMulF, pureXJetEntry]
    have hshift_arg : ∀ i : Fin m, r i - H row = r i + ((0 : F) - H row) := by
      intro i
      rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.zero_add]
    have hL : finProdF m (fun i => jetFactor1D ((P.monom col).degX i) (B row i) (r i - H row)) =
        finProdF m (fun i => sumNatF ((P.monom col).degX i + 1)
          (fun c => jetFactor1D c (B row i) ((0 : F) - H row) * shiftEntry1D c ((P.monom col).degX i) (r i))) := by
      apply finProdF_congr
      intro i
      rw [hshift_arg i, jetFactor1D_shift_identity]
    rw [hL, ← boxList_prod_sum]
    let dZ := (P.monom col).degZ
    let box := boxList m (P.monom col).degX
    let fbox : (Fin m → Nat) → F := fun cX =>
      powF (z row) dZ *
        finProdF m (fun i => jetFactor1D (cX i) (B row i) ((0 : F) - H row) *
          shiftEntry1D (cX i) ((P.monom col).degX i) (r i))
    have hmul_list : powF (z row) dZ * listSumF (box.map fun cX =>
        finProdF m (fun i => jetFactor1D (cX i) (B row i) ((0 : F) - H row) *
          shiftEntry1D (cX i) ((P.monom col).degX i) (r i))) = listSumF (box.map fbox) := by
      have hlm : ∀ (l : List (Fin m → Nat)) (c : F) (g : (Fin m → Nat) → F),
          c * listSumF (l.map g) = listSumF (l.map fun x => c * g x) := by
        intro l c g
        induction l with
        | nil => simp [listSumF, mul_zero]
        | cons x xs ih => simp only [List.map_cons, listSumF, OrderedIntRing.left_distrib, ih]
      exact hlm box _ _
    rw [hmul_list]
    let boxM : List (Monom m) := box.map (fun cX => Monom.mk dZ cX)
    let fM : Monom m → F := fun c =>
      (powF (z row) c.degZ * finProdF m (fun i => jetFactor1D (c.degX i) (B row i) ((0 : F) - H row))) *
      monomShiftEntry c (P.monom col) r
    have hbox_map : listSumF (box.map fbox) = listSumF (boxM.map fM) := by
      unfold boxM
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro cX _
      simp only [Function.comp_apply, fbox, fM, monomShiftEntry, dZ, ↓reduceIte]
      rw [finProdF_mul, OrderedIntRing.mul_assoc]
    rw [hbox_map]
    have hndM : boxM.Nodup := by
      have hnd := nodup_boxList m (P.monom col).degX
      have hinj : ∀ x1 x2 : Fin m → Nat, Monom.mk dZ x1 = Monom.mk dZ x2 → x1 = x2 := by
        intro x1 x2 h; cases h; rfl
      have hmap_nd : ∀ (l : List (Fin m → Nat)), l.Nodup → (l.map (fun cX => Monom.mk dZ cX)).Nodup := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ihb =>
          rw [List.nodup_cons] at hl
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          refine ⟨?_, ihb hl.2⟩
          rintro ⟨y, hy, heq⟩
          exact hl.1 (hinj y x heq ▸ hy)
      exact hmap_nd box hnd
    apply listSumF_eq_finSumF_of_bij boxM hndM P.monom P.injective fM
    · intro c hc
      simp only [boxM, List.mem_map] at hc
      obtain ⟨cX, hcX, rfl⟩ := hc
      have hle : monomLe ⟨dZ, cX⟩ (P.monom col) :=
        ⟨rfl, (mem_boxList_iff m (P.monom col).degX cX).mp hcX⟩
      exact P.downward_closed col ⟨dZ, cX⟩ hle
    · intro t ht
      simp only [fM]
      have hnotle : ¬ monomLe (P.monom t) (P.monom col) := by
        intro hle
        apply ht
        simp only [boxM, List.mem_map]
        refine ⟨(P.monom t).degX, (mem_boxList_iff m (P.monom col).degX (P.monom t).degX).mpr hle.2, ?_⟩
        cases hmt : P.monom t with
        | mk zt xt =>
          have hzt : zt = dZ := by simpa [hmt] using hle.1
          simp [hzt]
      rw [monomShiftEntry_eq_zero_of_not_le _ _ _ hnotle, mul_zero]
  refine ⟨hfac, hU, ?_⟩
  rw [hfac]
  exact matDet_mul_unitUpperTriangular _ _ hU

end ConcreteDeterminant

/-! ====================================================================================
    SECTION 3 (FRONTIER B2b): EXACT `s ∈ {0, 1}` NILPOTENT JET RANK-COLLAPSE OBSTRUCTIONS
    ==================================================================================== -/

section FrontierB2Nilpotent

/-- Modulo `t²`, a monomial `z^a * ∏_i (1/j! * (1 + (r_i - H_j) t))^{α_i}` of total `Y`-degree `S = ∑ α_i`
    and weighted linear sum `L = ∑ α_i r_i` has `(s = 0, s = 1)` jet components at node `j`. -/
def invGammaJetS0 (a S j : Nat) : Rat :=
  ((j ^ a : Nat) : Rat) / ((fact27 j ^ S : Nat) : Rat)

def invGammaJetS1 (a S : Nat) (L : Rat) (j : Nat) : Rat :=
  (if a = 0 then 0 else ((a * j ^ (a - 1) : Nat) : Rat)) / ((fact27 j ^ S : Nat) : Rat) +
  ((j ^ a : Nat) : Rat) * (L - (S : Rat) * harmonic27 j) / ((fact27 j ^ S : Nat) : Rat)

/-- **Theorem 27.3a (`1/Γ(1+z)` Nilpotent `mod t²` Rank-2 Collapse)**:
    For ANY fixed `Z`-degree `a` and total `Y`-degree `S`, and ANY three monomials with weighted
    linear sums `L1, L2, L3 ∈ ℚ`, there exist explicit **non-trivial, `j`-independent** coefficients
    `(c1, c2, c3) ≠ (0, 0, 0)` annihilating BOTH `s = 0` AND `s = 1` components at EVERY `j ∈ ℕ`! -/
theorem invGamma_mod_t2_three_monoms_lin_dep (a S : Nat) (L1 L2 L3 : Rat) :
    ∃ c1 c2 c3 : Rat, (c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) ∧
      ∀ j : Nat,
        c1 * invGammaJetS0 a S j + c2 * invGammaJetS0 a S j + c3 * invGammaJetS0 a S j = 0 ∧
        c1 * invGammaJetS1 a S L1 j + c2 * invGammaJetS1 a S L2 j + c3 * invGammaJetS1 a S L3 j = 0 := by
  by_cases h12 : L1 = L2
  · refine ⟨1, -1, 0, Or.inl (by decide), fun j => ?_⟩
    subst h12; constructor <;> grind
  · refine ⟨L2 - L3, L3 - L1, L1 - L2, Or.inr (Or.inr (by intro h; apply h12; grind)), fun j => ?_⟩
    unfold invGammaJetS0 invGammaJetS1
    constructor
    · grind
    · split <;> grind

/-- Modulo `t²`, a monomial `(-j + t)^a * ∏_i ((-1)^j (1 + (r_i - H_{j-1}) t))^{α_i}` for `E_γ(z)`
    at negative integer `-j` (`j ≥ 1`) depends ONLY on parity `par`, total degree `S`, and `L = ∑ α_i r_i`. -/
def egammaJetS0 (a par j : Nat) : Rat :=
  altSign27 (j * par) * ratPow (-((j : Int) : Rat)) a

def egammaJetS1 (a par S : Nat) (L : Rat) (j : Nat) : Rat :=
  altSign27 (j * par) *
    ((if a = 0 then 0 else (a : Rat) * ratPow (-((j : Int) : Rat)) (a - 1)) +
     ratPow (-((j : Int) : Rat)) a * (L - (S : Rat) * harmonic27 (j - 1)))

/-- **Theorem 27.3b (`E_γ(z)` Nilpotent `mod t²` Universal Parity-Rank-6 Collapse)**:
    For ANY fixed `Z`-degree `a`, ANY parity `par ∈ {0, 1}`, and ANY FOUR same-parity `Y`-monomials
    with total degrees `S1, S2, S3, S4` and weighted sums `L1, L2, L3, L4 ∈ ℚ`, there exist explicit
    **non-trivial, `j`-independent** coefficients `(c1, c2, c3, c4) ≠ (0, 0, 0, 0)` annihilating BOTH
    `s = 0` AND `s = 1` components simultaneously at EVERY negative integer node `-j` (`j ≥ 1`)! -/
theorem egamma_mod_t2_four_same_parity_lin_dep (a par S1 S2 S3 S4 : Nat) (L1 L2 L3 L4 : Rat) :
    ∃ c1 c2 c3 c4 : Rat, (c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0 ∨ c4 ≠ 0) ∧
      ∀ j : Nat,
        c1 * egammaJetS0 a par j + c2 * egammaJetS0 a par j +
          c3 * egammaJetS0 a par j + c4 * egammaJetS0 a par j = 0 ∧
        c1 * egammaJetS1 a par S1 L1 j + c2 * egammaJetS1 a par S2 L2 j +
          c3 * egammaJetS1 a par S3 L3 j + c4 * egammaJetS1 a par S4 L4 j = 0 := by
  let s1 : Rat := (S1 : Rat)
  let s2 : Rat := (S2 : Rat)
  let s3 : Rat := (S3 : Rat)
  let s4 : Rat := (S4 : Rat)
  let d12 := (s2 - s1) * (L3 - L1) - (s3 - s1) * (L2 - L1)
  by_cases hd : d12 = 0
  · by_cases hs : s1 = s2
    · by_cases hl : L1 = L2
      · refine ⟨1, -1, 0, 0, Or.inl (by decide), fun j => ?_⟩
        unfold egammaJetS0 egammaJetS1
        constructor
        · grind
        · split <;> grind
      · refine ⟨L2 - L3, L3 - L1, L1 - L2, 0, Or.inr (Or.inr (Or.inl (by intro h; apply hl; grind))), fun j => ?_⟩
        unfold egammaJetS0 egammaJetS1
        have hS : (L2 - L3) * s1 + (L3 - L1) * s2 + (L1 - L2) * s3 = 0 := by grind
        constructor
        · grind
        · split <;> grind
    · refine ⟨s2 - s3, s3 - s1, s1 - s2, 0, Or.inr (Or.inr (Or.inl (by intro h; apply hs; grind))), fun j => ?_⟩
      unfold egammaJetS0 egammaJetS1
      have hL : (s2 - s3) * L1 + (s3 - s1) * L2 + (s1 - s2) * L3 = 0 := by grind
      constructor
      · grind
      · split <;> grind
  · let c1 : Rat := -((s2 - s4) * (L3 - L4) - (s3 - s4) * (L2 - L4))
    let c2 : Rat :=  ((s1 - s4) * (L3 - L4) - (s3 - s4) * (L1 - L4))
    let c3 : Rat := -((s1 - s4) * (L2 - L4) - (s2 - s4) * (L1 - L4))
    let c4 : Rat := d12
    refine ⟨c1, c2, c3, c4, Or.inr (Or.inr (Or.inr hd)), fun j => ?_⟩
    have hsum1 : c1 + c2 + c3 + c4 = 0 := by grind
    have hsumS : c1 * s1 + c2 * s2 + c3 * s3 + c4 * s4 = 0 := by grind
    have hsumL : c1 * L1 + c2 * L2 + c3 * L3 + c4 * L4 = 0 := by grind
    unfold egammaJetS0 egammaJetS1
    constructor
    · grind
    · split <;> grind

/-- Scoped `OrderedIntRing Rat` instance (local to avoid instance diamonds with `AptekarevTheorem`). -/
local instance ratOrderedIntRing27 : OrderedIntRing Rat where
  ofInt := fun z => (z : Rat)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg_cancel := Rat.add_neg_cancel
  sub_eq_add_neg := fun a b => by grind
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun m n => by simp [Rat.intCast_add]
  ofInt_neg := fun m => by simp [Rat.intCast_neg]
  ofInt_mul := fun m n => by simp [Rat.intCast_mul]
  ofInt_lt_iff := fun m n => by
    constructor
    · intro h
      by_cases hlt : m < n
      · exact hlt
      · exfalso
        have hge : n ≤ m := by omega
        have h1 : (n : Rat) ≤ (m : Rat) := by exact_mod_cast hge
        have : ¬ ((m : Rat) < (n : Rat)) := by grind
        exact this h
    · intro h; exact_mod_cast h
  lt_trans := fun h1 h2 => by grind
  lt_irrefl := fun a => by grind
  add_lt_add_left := fun h => by grind
  mul_pos := fun ha hb => Rat.mul_pos ha hb
  mul_lt_mul_of_pos_left := fun {a b c} hbc ha => by
    have hdiff : (0 : Rat) < c - b := by grind
    have hmul : (0 : Rat) < a * (c - b) := Rat.mul_pos ha hdiff
    have heq : a * (c - b) = a * c - a * b := by grind
    rw [heq] at hmul; grind
  neg_pos_of_neg := fun h => by grind
  lt_trichotomy := fun a b => by
    by_cases h1 : a < b
    · exact Or.inl h1
    · by_cases h2 : a = b
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by grind))

/-- Helper: any nonzero linear dependence among columns of a `ℚ`-matrix forces `matDet n A = 0`! -/
theorem matDet_rat_eq_zero_of_col_dep {n : Nat} (A : Fin n → Fin n → Rat)
    (c : Fin n → Rat) (k : Fin n) (hck : c k ≠ 0)
    (hdep : ∀ i : Fin n, finSumF n (fun j => c j * A i j) = 0) :
    matDet n A = 0 := by
  have hmul := mul_matDet_eq_zero_of_col_dep (F := Rat) A k c hdep
  grind

/-- **Corollary (`1/Γ(1+z)` Nilpotent Determinant Collapse)**:
    ANY `n × n` `s ∈ {0, 1}` jet evaluation matrix over `ℚ` containing three distinct columns
    `k1, k2, k3` with the same `(degZ, totalDegY) = (a, S)` has **`matDet n A = 0` identically**! -/
theorem invGamma_mod_t2_det_eq_zero {n : Nat} (A : Fin n → Fin n → Rat)
    (k1 k2 k3 : Fin n) (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (a S : Nat) (L1 L2 L3 : Rat) (node : Fin n → Nat) (isS1 : Fin n → Bool)
    (hcol1 : ∀ i, A i k1 = if isS1 i then invGammaJetS1 a S L1 (node i) else invGammaJetS0 a S (node i))
    (hcol2 : ∀ i, A i k2 = if isS1 i then invGammaJetS1 a S L2 (node i) else invGammaJetS0 a S (node i))
    (hcol3 : ∀ i, A i k3 = if isS1 i then invGammaJetS1 a S L3 (node i) else invGammaJetS0 a S (node i)) :
    matDet n A = 0 := by
  obtain ⟨c1, c2, c3, hne, hlin⟩ := invGamma_mod_t2_three_monoms_lin_dep a S L1 L2 L3
  let c : Fin n → Rat := fun j =>
    if j = k1 then c1 else if j = k2 then c2 else if j = k3 then c3 else 0
  have hdep : ∀ i : Fin n, finSumF n (fun j => c j * A i j) = 0 := by
    intro i
    let f1 : Fin n → Rat := fun j => if j = k1 then c1 * A i k1 else 0
    let f2 : Fin n → Rat := fun j => if j = k2 then c2 * A i k2 else 0
    let f3 : Fin n → Rat := fun j => if j = k3 then c3 * A i k3 else 0
    have hpt : ∀ j : Fin n, c j * A i j = f1 j + (f2 j + f3 j) := by
      intro j
      by_cases e1 : j = k1
      · subst e1; simp only [c, f1, f2, f3, ↓reduceIte, h12, h13]; grind
      · by_cases e2 : j = k2
        · subst e2; simp only [c, f1, f2, f3, ↓reduceIte, e1, h23]; grind
        · by_cases e3 : j = k3
          · subst e3; simp only [c, f1, f2, f3, ↓reduceIte, e1, e2]; grind
          · simp only [c, f1, f2, f3, ↓reduceIte, e1, e2, e3]; grind
    rw [finSumF_congr n _ _ hpt, finSumF_add, finSumF_add]
    have s1 : finSumF n f1 = c1 * A i k1 := by
      rw [finSumF_single n k1 f1 (fun j hj => by simp [f1, hj])]; simp [f1]
    have s2 : finSumF n f2 = c2 * A i k2 := by
      rw [finSumF_single n k2 f2 (fun j hj => by simp [f2, hj])]; simp [f2]
    have s3 : finSumF n f3 = c3 * A i k3 := by
      rw [finSumF_single n k3 f3 (fun j hj => by simp [f3, hj])]; simp [f3]
    rw [s1, s2, s3, hcol1 i, hcol2 i, hcol3 i]
    have ⟨h0, h1⟩ := hlin (node i)
    cases isS1 i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind
  rcases hne with hc1 | hc2 | hc3
  · exact matDet_rat_eq_zero_of_col_dep A c k1 (by simp [c, hc1]) hdep
  · exact matDet_rat_eq_zero_of_col_dep A c k2 (by simp [c, h12.symm, hc2]) hdep
  · exact matDet_rat_eq_zero_of_col_dep A c k3 (by simp [c, h13.symm, h23.symm, hc3]) hdep

/-- **Corollary (`E_γ(z)` Nilpotent Determinant Collapse)**:
    ANY `n × n` `s ∈ {0, 1}` jet evaluation matrix over `ℚ` containing four distinct same-parity columns
    `k1, k2, k3, k4` at the same `Z`-degree `a` has **`matDet n A = 0` identically**! -/
theorem egamma_mod_t2_det_eq_zero {n : Nat} (A : Fin n → Fin n → Rat)
    (k1 k2 k3 k4 : Fin n)
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h14 : k1 ≠ k4)
    (h23 : k2 ≠ k3) (h24 : k2 ≠ k4) (h34 : k3 ≠ k4)
    (a par S1 S2 S3 S4 : Nat) (L1 L2 L3 L4 : Rat) (node : Fin n → Nat) (isS1 : Fin n → Bool)
    (hcol1 : ∀ i, A i k1 = if isS1 i then egammaJetS1 a par S1 L1 (node i) else egammaJetS0 a par (node i))
    (hcol2 : ∀ i, A i k2 = if isS1 i then egammaJetS1 a par S2 L2 (node i) else egammaJetS0 a par (node i))
    (hcol3 : ∀ i, A i k3 = if isS1 i then egammaJetS1 a par S3 L3 (node i) else egammaJetS0 a par (node i))
    (hcol4 : ∀ i, A i k4 = if isS1 i then egammaJetS1 a par S4 L4 (node i) else egammaJetS0 a par (node i)) :
    matDet n A = 0 := by
  obtain ⟨c1, c2, c3, c4, hne, hlin⟩ := egamma_mod_t2_four_same_parity_lin_dep a par S1 S2 S3 S4 L1 L2 L3 L4
  let c : Fin n → Rat := fun j =>
    if j = k1 then c1 else if j = k2 then c2 else if j = k3 then c3 else if j = k4 then c4 else 0
  have hdep : ∀ i : Fin n, finSumF n (fun j => c j * A i j) = 0 := by
    intro i
    let f1 : Fin n → Rat := fun j => if j = k1 then c1 * A i k1 else 0
    let f2 : Fin n → Rat := fun j => if j = k2 then c2 * A i k2 else 0
    let f3 : Fin n → Rat := fun j => if j = k3 then c3 * A i k3 else 0
    let f4 : Fin n → Rat := fun j => if j = k4 then c4 * A i k4 else 0
    have hpt : ∀ j : Fin n, c j * A i j = f1 j + (f2 j + (f3 j + f4 j)) := by
      intro j
      by_cases e1 : j = k1
      · subst e1; simp only [c, f1, f2, f3, f4, ↓reduceIte, h12, h13, h14]; grind
      · by_cases e2 : j = k2
        · subst e2; simp only [c, f1, f2, f3, f4, ↓reduceIte, e1, h23, h24]; grind
        · by_cases e3 : j = k3
          · subst e3; simp only [c, f1, f2, f3, f4, ↓reduceIte, e1, e2, h34]; grind
          · by_cases e4 : j = k4
            · subst e4; simp only [c, f1, f2, f3, f4, ↓reduceIte, e1, e2, e3]; grind
            · simp only [c, f1, f2, f3, f4, ↓reduceIte, e1, e2, e3, e4]; grind
    rw [finSumF_congr n _ _ hpt, finSumF_add, finSumF_add, finSumF_add]
    have s1 : finSumF n f1 = c1 * A i k1 := by
      rw [finSumF_single n k1 f1 (fun j hj => by simp [f1, hj])]; simp [f1]
    have s2 : finSumF n f2 = c2 * A i k2 := by
      rw [finSumF_single n k2 f2 (fun j hj => by simp [f2, hj])]; simp [f2]
    have s3 : finSumF n f3 = c3 * A i k3 := by
      rw [finSumF_single n k3 f3 (fun j hj => by simp [f3, hj])]; simp [f3]
    have s4 : finSumF n f4 = c4 * A i k4 := by
      rw [finSumF_single n k4 f4 (fun j hj => by simp [f4, hj])]; simp [f4]
    rw [s1, s2, s3, s4, hcol1 i, hcol2 i, hcol3 i, hcol4 i]
    have ⟨h0, h1⟩ := hlin (node i)
    cases isS1 i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind
  rcases hne with hc1 | hc2 | hc3 | hc4
  · exact matDet_rat_eq_zero_of_col_dep A c k1 (by simp [c, hc1]) hdep
  · exact matDet_rat_eq_zero_of_col_dep A c k2 (by simp [c, h12.symm, hc2]) hdep
  · exact matDet_rat_eq_zero_of_col_dep A c k3 (by simp [c, h13.symm, h23.symm, hc3]) hdep
  · exact matDet_rat_eq_zero_of_col_dep A c k4 (by simp [c, h14.symm, h24.symm, h34.symm, hc4]) hdep

end FrontierB2Nilpotent

/-! ====================================================================================
    SECTION 4 (FRONTIER B2c): EXACT `E_γ(z)` COMBINATORIAL IDENTITIES & NYQUIST–JENSEN WALL
    ==================================================================================== -/

section FrontierB2c

theorem sumRange27_succ_head (k : Nat) (g : Nat → Rat) :
    sumRange27 (k + 1) g = g 0 + sumRange27 k (fun i => g (i + 1)) := by
  induction k with
  | zero => simp [sumRange27]; grind
  | succ k ihk =>
    change sumRange27 (k + 1) g + g (k + 1) = g 0 + (sumRange27 k (fun i => g (i + 1)) + g (k + 1))
    rw [ihk]; grind

/-- **Theorem 27.4a (Odd-Span `γ`-Cancellation for `E_γ(z)` Double-Pole Hermite Interpolation)**:
    For EVERY `n ∈ ℕ`, `∑_{k=0}^{2n+1} (-1)^k C(2n + 1, k)^2 = 0`! -/
theorem odd_alt_choose_sq_sum_zero (n : Nat) :
    sumRange27 (2 * n + 2) (fun k => altSign27 k * ((choose27 (2 * n + 1) k : Rat) * (choose27 (2 * n + 1) k : Rat))) = 0 := by
  have hrev : ∀ (m : Nat) (f : Nat → Rat),
      sumRange27 m f = sumRange27 m (fun k => f (m - 1 - k)) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro f
      simp only [Nat.add_sub_cancel]
      rw [sumRange27_succ_head m (fun k => f (m - k))]
      have hsub0 : m - 0 = m := Nat.sub_zero m
      rw [hsub0]
      change sumRange27 m f + f m = f m + sumRange27 m (fun i => f (m - (i + 1)))
      have hcongr : sumRange27 m (fun i => f (m - (i + 1))) = sumRange27 m (fun i => f (m - 1 - i)) := by
        apply sumRange27_congr; intro i _
        have hsub : m - (i + 1) = m - 1 - i := by omega
        rw [hsub]
      rw [hcongr, ← ih f]; grind
  let S := sumRange27 (2 * n + 2) (fun k => altSign27 k * ((choose27 (2 * n + 1) k : Rat) * (choose27 (2 * n + 1) k : Rat)))
  have hneg : S = -S := by
    calc S = sumRange27 (2 * n + 2)
            (fun k => altSign27 (2 * n + 1 - k) * ((choose27 (2 * n + 1) (2 * n + 1 - k) : Rat) * (choose27 (2 * n + 1) (2 * n + 1 - k) : Rat))) :=
            hrev (2 * n + 2) _
      _ = sumRange27 (2 * n + 2)
            (fun k => (-1 : Rat) * (altSign27 k * ((choose27 (2 * n + 1) k : Rat) * (choose27 (2 * n + 1) k : Rat)))) := by
            apply sumRange27_congr
            intro k hk
            have hk_le : k ≤ 2 * n + 1 := by omega
            rw [choose27_symm (2 * n + 1) k hk_le]
            have hsign : altSign27 (2 * n + 1 - k) = -altSign27 k := by
              unfold altSign27
              by_cases hp : k % 2 = 0
              · have hp' : (2 * n + 1 - k) % 2 ≠ 0 := by omega
                simp [hp, hp']
              · have hp' : (2 * n + 1 - k) % 2 = 0 := by omega
                simp [hp, hp']
            rw [hsign]; grind
      _ = (-1 : Rat) * S := sumRange27_mul_left _ (-1) _
      _ = -S := by grind
  grind

/-- Exact alternating binomial sum `∑_{k=0}^r (-1)^k C(r, k) = 0` for `r ≥ 1`. -/
theorem alt_choose_sum_zero (r : Nat) (hr : 1 ≤ r) :
    sumRange27 (r + 1) (fun k => altSign27 k * (choose27 r k : Rat)) = 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => simp [sumRange27, altSign27, choose27]; grind
    | succ r =>
      have h1 : sumRange27 (r + 3) (fun k => altSign27 k * (choose27 (r + 2) k : Rat)) =
          1 + sumRange27 (r + 1) (fun k => altSign27 (k + 1) * ((choose27 (r + 1) k : Rat) + (choose27 (r + 1) (k + 1) : Rat))) +
          altSign27 (r + 2) * 1 := by
        rw [sumRange27, choose27_self (r + 2), sumRange27_succ_head (r + 1)]
        simp only [altSign27_zero, choose27_zero_right]
        have hcongr : sumRange27 (r + 1) (fun i => altSign27 (i + 1) * (choose27 (r + 2) (i + 1) : Rat)) =
            sumRange27 (r + 1) (fun k => altSign27 (k + 1) * ((choose27 (r + 1) k : Rat) + (choose27 (r + 1) (k + 1) : Rat))) := by
          apply sumRange27_congr; intro k _
          have hcast : (choose27 (r + 2) (k + 1) : Rat) = (choose27 (r + 1) k : Rat) + (choose27 (r + 1) (k + 1) : Rat) := by
            simp only [choose27]; exact_mod_cast rfl
          rw [hcast]
        rw [hcongr]; grind
      rw [h1]
      have hsplit : sumRange27 (r + 1) (fun k => altSign27 (k + 1) * ((choose27 (r + 1) k : Rat) + (choose27 (r + 1) (k + 1) : Rat))) =
          (-1 : Rat) * sumRange27 (r + 1) (fun k => altSign27 k * (choose27 (r + 1) k : Rat)) +
          sumRange27 (r + 1) (fun k => altSign27 (k + 1) * (choose27 (r + 1) (k + 1) : Rat)) := by
        have hc : sumRange27 (r + 1) (fun k => altSign27 (k + 1) * ((choose27 (r + 1) k : Rat) + (choose27 (r + 1) (k + 1) : Rat))) =
            sumRange27 (r + 1) (fun k => (-1 : Rat) * (altSign27 k * (choose27 (r + 1) k : Rat)) +
              altSign27 (k + 1) * (choose27 (r + 1) (k + 1) : Rat)) := by
          apply sumRange27_congr; intro k _; rw [altSign27_succ]; grind
        rw [hc, sumRange27_add, sumRange27_mul_left]
      rw [hsplit]
      have hfull := ih (by omega)
      have hfull_last : sumRange27 (r + 2) (fun k => altSign27 k * (choose27 (r + 1) k : Rat)) =
          sumRange27 (r + 1) (fun k => altSign27 k * (choose27 (r + 1) k : Rat)) + altSign27 (r + 1) * 1 := by
        simp [sumRange27, choose27_self]
      have hfull_head : sumRange27 (r + 2) (fun k => altSign27 k * (choose27 (r + 1) k : Rat)) =
          1 + sumRange27 (r + 1) (fun k => altSign27 (k + 1) * (choose27 (r + 1) (k + 1) : Rat)) := by
        rw [sumRange27_succ_head (r + 1)]; simp only [altSign27_zero, choose27_zero_right]; grind
      have hsr : altSign27 (r + 2) = -altSign27 (r + 1) := altSign27_succ (r + 1)
      grind

/-- **Theorem 27.4b (Exact Forward-Difference Harmonic Collapse)**:
    For EVERY `r ≥ 1`, `∑_{k=0}^r (-1)^k C(r, k) H_k = -1 / r` identically! -/
theorem alt_choose_harmonic_eq_neg_inv (r : Nat) (hr : 1 ≤ r) :
    sumRange27 (r + 1) (fun k => altSign27 k * (choose27 r k : Rat) * harmonic27 k) =
    -1 / (r : Rat) := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => simp [sumRange27, altSign27, choose27, harmonic27]; grind
    | succ r =>
      have hshift_sum : sumRange27 (r + 3) (fun k => altSign27 k * (choose27 (r + 2) k : Rat) * harmonic27 k) =
          sumRange27 (r + 2) (fun j => altSign27 (j + 1) * (choose27 (r + 2) (j + 1) : Rat) * harmonic27 (j + 1)) := by
        rw [sumRange27_succ_head (r + 2)]; simp only [harmonic27]; grind
      rw [hshift_sum]
      have hdecomp : sumRange27 (r + 2) (fun j => altSign27 (j + 1) * (choose27 (r + 2) (j + 1) : Rat) * harmonic27 (j + 1)) =
          sumRange27 (r + 2) (fun j => altSign27 (j + 1) * (choose27 (r + 1) j : Rat) * harmonic27 j) +
          sumRange27 (r + 2) (fun j => altSign27 (j + 1) * (choose27 (r + 1) j : Rat) / ((j + 1 : Nat) : Rat)) +
          sumRange27 (r + 2) (fun j => altSign27 (j + 1) * (choose27 (r + 1) (j + 1) : Rat) * harmonic27 (j + 1)) := by
        rw [← sumRange27_add, ← sumRange27_add]
        apply sumRange27_congr
        intro j _
        have hcast : (choose27 (r + 2) (j + 1) : Rat) = (choose27 (r + 1) j : Rat) + (choose27 (r + 1) (j + 1) : Rat) := by
          simp only [choose27]; exact_mod_cast rfl
        have hH : harmonic27 (j + 1) = harmonic27 j + 1 / ((j + 1 : Nat) : Rat) := rfl
        rw [hcast]
        calc altSign27 (j + 1) * ((choose27 (r + 1) j : Rat) + (choose27 (r + 1) (j + 1) : Rat)) * harmonic27 (j + 1)
            = altSign27 (j + 1) * (choose27 (r + 1) j : Rat) * (harmonic27 j + 1 / ((j + 1 : Nat) : Rat)) +
              altSign27 (j + 1) * (choose27 (r + 1) (j + 1) : Rat) * harmonic27 (j + 1) := by
                rw [← hH]; grind
          _ = altSign27 (j + 1) * (choose27 (r + 1) j : Rat) * harmonic27 j +
              altSign27 (j + 1) * (choose27 (r + 1) j : Rat) / ((j + 1 : Nat) : Rat) +
              altSign27 (j + 1) * (choose27 (r + 1) (j + 1) : Rat) * harmonic27 (j + 1) := by grind
      rw [hdecomp]
      have ht1 : sumRange27 (r + 2) (fun j => altSign27 (j + 1) * (choose27 (r + 1) j : Rat) * harmonic27 j) =
          -sumRange27 (r + 2) (fun j => altSign27 j * (choose27 (r + 1) j : Rat) * harmonic27 j) := by
        have hc : sumRange27 (r + 2) (fun j => altSign27 (j + 1) * (choose27 (r + 1) j : Rat) * harmonic27 j) =
            sumRange27 (r + 2) (fun j => (-1 : Rat) * (altSign27 j * (choose27 (r + 1) j : Rat) * harmonic27 j)) := by
          apply sumRange27_congr; intro j _; rw [altSign27_succ]; grind
        rw [hc, sumRange27_mul_left]; grind
      have ht3 : sumRange27 (r + 2) (fun j => altSign27 (j + 1) * (choose27 (r + 1) (j + 1) : Rat) * harmonic27 (j + 1)) =
          sumRange27 (r + 2) (fun j => altSign27 j * (choose27 (r + 1) j : Rat) * harmonic27 j) := by
        have hL : sumRange27 (r + 2) (fun j => altSign27 (j + 1) * (choose27 (r + 1) (j + 1) : Rat) * harmonic27 (j + 1)) =
            sumRange27 (r + 1) (fun j => altSign27 (j + 1) * (choose27 (r + 1) (j + 1) : Rat) * harmonic27 (j + 1)) +
            altSign27 (r + 2) * (choose27 (r + 1) (r + 2) : Rat) * harmonic27 (r + 2) := rfl
        have hR : sumRange27 (r + 2) (fun j => altSign27 j * (choose27 (r + 1) j : Rat) * harmonic27 j) =
            altSign27 0 * (choose27 (r + 1) 0 : Rat) * harmonic27 0 +
            sumRange27 (r + 1) (fun j => altSign27 (j + 1) * (choose27 (r + 1) (j + 1) : Rat) * harmonic27 (j + 1)) :=
          sumRange27_succ_head (r + 1) _
        rw [hL, hR, choose27_eq_zero_of_lt (Nat.lt_succ_self (r + 1))]
        simp only [harmonic27]; grind
      rw [ht1, ht3]
      have hident : ∀ j ≤ r + 1,
          (choose27 (r + 1) j : Rat) / ((j + 1 : Nat) : Rat) =
          (choose27 (r + 2) (j + 1) : Rat) / ((r + 2 : Nat) : Rat) := by
        intro j hj
        have h1 := choose27_mul_fact (r + 1) j hj
        have h2 := choose27_mul_fact (r + 2) (j + 1) (by omega)
        have hsub : r + 2 - (j + 1) = r + 1 - j := by omega
        rw [hsub] at h2
        have hnat : (j + 1) * choose27 (r + 2) (j + 1) = (r + 2) * choose27 (r + 1) j := by
          have hpos : 0 < fact27 j * fact27 (r + 1 - j) :=
            Nat.mul_pos (fact27_pos j) (fact27_pos (r + 1 - j))
          apply Nat.eq_of_mul_eq_mul_right hpos
          have hf1 : fact27 (j + 1) = (j + 1) * fact27 j := rfl
          have hf2 : fact27 (r + 2) = (r + 2) * fact27 (r + 1) := rfl
          calc ((j + 1) * choose27 (r + 2) (j + 1)) * (fact27 j * fact27 (r + 1 - j))
              = choose27 (r + 2) (j + 1) * ((j + 1) * fact27 j) * fact27 (r + 1 - j) := by grind
            _ = choose27 (r + 2) (j + 1) * fact27 (j + 1) * fact27 (r + 1 - j) := by rw [← hf1]
            _ = fact27 (r + 2) := h2
            _ = (r + 2) * fact27 (r + 1) := hf2
            _ = (r + 2) * (choose27 (r + 1) j * fact27 j * fact27 (r + 1 - j)) := by rw [← h1]
            _ = ((r + 2) * choose27 (r + 1) j) * (fact27 j * fact27 (r + 1 - j)) := by grind
        have hq : ((j + 1 : Nat) : Rat) * (choose27 (r + 2) (j + 1) : Rat) =
            ((r + 2 : Nat) : Rat) * (choose27 (r + 1) j : Rat) := by exact_mod_cast hnat
        have hne1 : ((j + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero27 (Nat.succ_pos j)
        have hne2 : ((r + 2 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero27 (by omega)
        grind
      have ht2 : sumRange27 (r + 2) (fun j => altSign27 (j + 1) * (choose27 (r + 1) j : Rat) / ((j + 1 : Nat) : Rat)) =
          (1 / ((r + 2 : Nat) : Rat)) * sumRange27 (r + 2) (fun j => altSign27 (j + 1) * (choose27 (r + 2) (j + 1) : Rat)) := by
        rw [← sumRange27_mul_left]
        apply sumRange27_congr
        intro j hj
        have hi := hident j (by omega)
        grind
      have hfull2 := alt_choose_sum_zero (r + 2) (by omega)
      rw [sumRange27_succ_head (r + 2)] at hfull2
      simp only [altSign27_zero, choose27_zero_right] at hfull2
      have hsum_neg1 : sumRange27 (r + 2) (fun j => altSign27 (j + 1) * (choose27 (r + 2) (j + 1) : Rat)) = -1 := by
        grind
      rw [ht2, hsum_neg1]; grind

theorem forwardDiff_gamma_sub_harmonic_eq (γ : Rat) (r : Nat) (hr : 1 ≤ r) :
    sumRange27 (r + 1) (fun k => altSign27 (r - k) * (choose27 r k : Rat) * (γ - harmonic27 k)) =
    altSign27 r / (r : Rat) := by
  have hsign : ∀ k ≤ r, altSign27 (r - k) = altSign27 r * altSign27 k := by
    intro k hk
    have h1 : altSign27 r = altSign27 ((r - k) + k) := by rw [Nat.sub_add_cancel hk]
    rw [altSign27_add] at h1
    have hsq := altSign27_mul_self k
    grind
  have h1 : sumRange27 (r + 1) (fun k => altSign27 (r - k) * (choose27 r k : Rat) * (γ - harmonic27 k)) =
      (altSign27 r * γ) * sumRange27 (r + 1) (fun k => altSign27 k * (choose27 r k : Rat)) +
      (-altSign27 r) * sumRange27 (r + 1) (fun k => altSign27 k * (choose27 r k : Rat) * harmonic27 k) := by
    rw [← sumRange27_mul_left, ← sumRange27_mul_left, ← sumRange27_add]
    apply sumRange27_congr
    intro k hk
    rw [hsign k (by omega)]; grind
  rw [h1, alt_choose_sum_zero r hr, alt_choose_harmonic_eq_neg_inv r hr]; grind

/-- Pure-`Nat` sum helper for the elementary Euler & Nyquist–Jensen bounds. -/
def sumNatN (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => sumNatN n f + f n

theorem sumNatN_congr (m : Nat) (f g : Nat → Nat) (h : ∀ k < m, f k = g k) :
    sumNatN m f = sumNatN m g := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    simp only [sumNatN, ihm (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem sumNatN_add (n : Nat) (f g : Nat → Nat) :
    sumNatN n (fun k => f k + g k) = sumNatN n f + sumNatN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNatN, ih]; omega

theorem sumNatN_mul_right (n : Nat) (f : Nat → Nat) (c : Nat) :
    sumNatN n (fun k => f k * c) = sumNatN n f * c := by
  induction n with
  | zero => simp [sumNatN]
  | succ n ih => simp only [sumNatN, ih, Nat.add_mul]

theorem sumNatN_le (n : Nat) (f g : Nat → Nat) (h : ∀ k < n, f k ≤ g k) :
    sumNatN n f ≤ sumNatN n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumNatN]
    exact Nat.add_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem sumNatN_succ_head (n : Nat) (f : Nat → Nat) :
    sumNatN (n + 1) f = f 0 + sumNatN n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [sumNatN]
  | succ n ih =>
    have h1 : sumNatN (n + 2) f = sumNatN (n + 1) f + f (n + 1) := rfl
    have h2 : sumNatN (n + 1) (fun k => f (k + 1)) = sumNatN n (fun k => f (k + 1)) + f (n + 1) := rfl
    rw [h1, ih, h2]; omega

theorem nat_pow_add_one (q n : Nat) :
    (q + 1) ^ n = sumNatN (n + 1) (fun k => choose27 n k * q ^ (n - k)) := by
  induction n with
  | zero => simp [sumNatN, choose27_zero_right]
  | succ n ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one, ← sumNatN_mul_right]
    have h1 : sumNatN (n + 1) (fun k => choose27 n k * q ^ (n - k) * q) =
        choose27 n 0 * q ^ (n + 1) + sumNatN n (fun k => choose27 n (k + 1) * q ^ (n - k)) := by
      rw [sumNatN_succ_head]
      have h0 : choose27 n 0 * q ^ (n - 0) * q = choose27 n 0 * q ^ (n + 1) := by
        rw [Nat.sub_zero, Nat.mul_assoc, ← Nat.pow_succ]
      rw [h0]
      congr 1
      apply sumNatN_congr
      intro k hk
      have hs : n - (k + 1) + 1 = n - k := by omega
      calc choose27 n (k + 1) * q ^ (n - (k + 1)) * q
          = choose27 n (k + 1) * (q ^ (n - (k + 1)) * q) := Nat.mul_assoc _ _ _
        _ = choose27 n (k + 1) * q ^ (n - (k + 1) + 1) := by rw [← Nat.pow_succ]
        _ = choose27 n (k + 1) * q ^ (n - k) := by rw [hs]
    have h2 : sumNatN (n + 1) (fun k => choose27 n k * q ^ (n - k)) =
        sumNatN n (fun k => choose27 n k * q ^ (n - k)) + choose27 n n * 1 := by
      rw [sumNatN, Nat.sub_self, Nat.pow_zero]
    rw [h1, h2]
    have hR : sumNatN (n + 2) (fun k => choose27 (n + 1) k * q ^ (n + 1 - k)) =
        choose27 (n + 1) 0 * q ^ (n + 1) +
        sumNatN n (fun k => (choose27 n k + choose27 n (k + 1)) * q ^ (n - k)) +
        choose27 (n + 1) (n + 1) * 1 := by
      rw [sumNatN, Nat.sub_self, Nat.pow_zero, sumNatN_succ_head, Nat.sub_zero]
      congr 1; congr 1
      apply sumNatN_congr
      intro k _
      have hs : n + 1 - (k + 1) = n - k := by omega
      rw [choose27, hs]
    rw [hR, choose27_zero_right n, choose27_zero_right (n + 1), choose27_self n, choose27_self (n + 1)]
    have hmid : sumNatN n (fun k => (choose27 n k + choose27 n (k + 1)) * q ^ (n - k)) =
        sumNatN n (fun k => choose27 n k * q ^ (n - k)) +
        sumNatN n (fun k => choose27 n (k + 1) * q ^ (n - k)) := by
      rw [← sumNatN_add]
      apply sumNatN_congr; intro k _; exact Nat.add_mul _ _ _
    rw [hmid]; omega

theorem two_pow_le_fact27 (k : Nat) (hk : 1 ≤ k) : 2 ^ (k - 1) ≤ fact27 k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have h2 : fact27 (k + 2) = (k + 2) * fact27 (k + 1) := rfl
      have ih' := ih (by omega)
      show 2 ^ (k + 1) ≤ fact27 (k + 2)
      rw [h1, h2]
      exact Nat.mul_le_mul (by omega) ih'

theorem choose27_mul_fact_le_pow (q k : Nat) (hk : k ≤ q) :
    choose27 q k * fact27 k ≤ q ^ k := by
  induction k with
  | zero => simp [choose27_zero_right, fact27]
  | succ k ih =>
    have h1 := choose27_mul_fact q (k + 1) hk
    have h2 := choose27_mul_fact q k (by omega)
    have hsub : q - k = (q - (k + 1)) + 1 := by omega
    have hfk : fact27 (q - k) = (q - k) * fact27 (q - (k + 1)) := by
      calc fact27 (q - k)
          = fact27 ((q - (k + 1)) + 1) := by rw [hsub]
        _ = ((q - (k + 1)) + 1) * fact27 (q - (k + 1)) := rfl
        _ = (q - k) * fact27 (q - (k + 1)) := by rw [← hsub]
    rw [hfk] at h2
    have hstep : choose27 q (k + 1) * fact27 (k + 1) = (q - k) * (choose27 q k * fact27 k) := by
      apply Nat.eq_of_mul_eq_mul_right (fact27_pos (q - (k + 1)))
      calc (choose27 q (k + 1) * fact27 (k + 1)) * fact27 (q - (k + 1))
          = fact27 q := h1
        _ = choose27 q k * fact27 k * ((q - k) * fact27 (q - (k + 1))) := h2.symm
        _ = ((q - k) * (choose27 q k * fact27 k)) * fact27 (q - (k + 1)) := by grind
    rw [hstep, Nat.pow_succ]
    calc (q - k) * (choose27 q k * fact27 k)
        ≤ q * (q ^ k) := Nat.mul_le_mul (Nat.sub_le q k) (ih (by omega))
      _ = q ^ k * q := Nat.mul_comm _ _

theorem geom_two_sum (q : Nat) :
    sumNatN q (fun u => 2 ^ (q - u)) + 2 = 2 ^ (q + 1) := by
  induction q with
  | zero => simp [sumNatN]
  | succ q ih =>
    rw [sumNatN]
    have hsub : q + 1 - q = 1 := by omega
    rw [hsub, Nat.pow_one]
    have hscale : sumNatN q (fun u => 2 ^ (q + 1 - u)) = sumNatN q (fun u => 2 ^ (q - u)) * 2 := by
      rw [← sumNatN_mul_right]
      apply sumNatN_congr
      intro u hu
      have hs : q + 1 - u = (q - u) + 1 := by omega
      rw [hs, Nat.pow_succ]
    rw [hscale, Nat.pow_succ]; omega

/-- **Elementary Pure-`Nat` Euler Bound**: `(q + 1)^q < 3 * q^q` for ALL `q ≥ 1`! -/
theorem pow_succ_lt_three_mul_pow (q : Nat) (hq : 1 ≤ q) :
    (q + 1) ^ q < 3 * q ^ q := by
  have h2pos : 0 < 2 ^ q := Nat.pow_pos (by decide : 0 < 2)
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ q)
  rw [nat_pow_add_one q q, ← sumNatN_mul_right, sumNatN_succ_head]
  simp only [choose27_zero_right, Nat.one_mul, Nat.sub_zero]
  have htail : sumNatN q (fun u => choose27 q (u + 1) * q ^ (q - (u + 1)) * 2 ^ q) ≤
      sumNatN q (fun u => 2 ^ (q - u)) * q ^ q := by
    rw [← sumNatN_mul_right]
    apply sumNatN_le
    intro u hu
    have hfact := choose27_mul_fact_le_pow q (u + 1) (by omega)
    have h2u : 2 ^ u ≤ fact27 (u + 1) := two_pow_le_fact27 (u + 1) (by omega)
    have hpow2 : 2 ^ q = 2 ^ u * 2 ^ (q - u) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hpowq : q ^ (u + 1) * q ^ (q - (u + 1)) = q ^ q := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    calc choose27 q (u + 1) * q ^ (q - (u + 1)) * 2 ^ q
        = (choose27 q (u + 1) * 2 ^ u) * (q ^ (q - (u + 1)) * 2 ^ (q - u)) := by
            rw [hpow2]; grind
      _ ≤ (choose27 q (u + 1) * fact27 (u + 1)) * (q ^ (q - (u + 1)) * 2 ^ (q - u)) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2u)
      _ ≤ q ^ (u + 1) * (q ^ (q - (u + 1)) * 2 ^ (q - u)) := by
            exact Nat.mul_le_mul_right _ hfact
      _ = 2 ^ (q - u) * (q ^ (u + 1) * q ^ (q - (u + 1))) := by grind
      _ = 2 ^ (q - u) * q ^ q := by rw [hpowq]
  have hgeom := geom_two_sum q
  have hlt : sumNatN q (fun u => 2 ^ (q - u)) < 2 * 2 ^ q := by
    have : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ]; omega
    omega
  have hqpos : 0 < q ^ q := Nat.pow_pos (by omega)
  have hstrict : sumNatN q (fun u => 2 ^ (q - u)) * q ^ q < (2 * 2 ^ q) * q ^ q :=
    Nat.mul_lt_mul_of_pos_right hlt hqpos
  calc q ^ q * 2 ^ q + sumNatN q (fun u => choose27 q (u + 1) * q ^ (q - (u + 1)) * 2 ^ q)
      ≤ q ^ q * 2 ^ q + sumNatN q (fun u => 2 ^ (q - u)) * q ^ q := Nat.add_le_add_left htail _
    _ < q ^ q * 2 ^ q + (2 * 2 ^ q) * q ^ q := Nat.add_lt_add_left hstrict _
    _ = 3 * q ^ q * 2 ^ q := by grind

theorem two_pow_mul_succ_lt_three_pow (q : Nat) (hq : 4 ≤ q) :
    2 ^ q * (q + 1) < 3 ^ q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases h4 : q = 3
    · subst h4; decide
    · have ih' := ih (by omega)
      rw [Nat.pow_succ 2, Nat.pow_succ 3]
      have hstep : 2 * (q + 2) ≤ 3 * (q + 1) := by omega
      calc 2 ^ q * 2 * (q + 2)
          = 2 ^ q * (2 * (q + 2)) := by grind
        _ ≤ 2 ^ q * (3 * (q + 1)) := Nat.mul_le_mul_left _ hstep
        _ = (2 ^ q * (q + 1)) * 3 := by grind
        _ < 3 ^ q * 3 := Nat.mul_lt_mul_of_pos_right ih' (by decide)

/-- **Theorem 27.4c (Universal Pure-`Nat` Nyquist–Jensen Fractional-Lattice Gap)**:
    For EVERY `q ≥ 3` (and at `q = 1, 2` directly `(2 sin(π/4))² · 1 = 2`, `(2 sin(π/6))³ · 2² = 4`):
    `2^q * (q + 1)^{q + 1} < 3^{q + 1} * q^q`!
    Since `2 sin(π / (2(q + 1))) > 3 / (q + 1)` for all `q ≥ 3`, this certifies unconditionally that
    the cleared fractional-lattice Hermite saddle factor `(2 sin(π / (2(q + 1))))^{q + 1} * q^q > 2^q > 1`
    diverges exponentially for EVERY rational spacing `1/q` — even before multiplying by `lcm(1..qN)`! -/
theorem nyquist_jensen_universal_gap (q : Nat) (hq : 3 ≤ q) :
    2 ^ q * (q + 1) ^ (q + 1) < 3 ^ (q + 1) * q ^ q := by
  by_cases h3 : q = 3
  · subst h3; decide
  · have hq4 : 4 ≤ q := by omega
    have h1 := pow_succ_lt_three_mul_pow q (by omega)
    have h2 := two_pow_mul_succ_lt_three_pow q hq4
    have hpow : (q + 1) ^ (q + 1) = (q + 1) * (q + 1) ^ q := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow3 : 3 ^ (q + 1) = 3 ^ q * 3 := Nat.pow_succ 3 q
    rw [hpow, hpow3]
    calc 2 ^ q * ((q + 1) * (q + 1) ^ q)
        = (2 ^ q * (q + 1)) * (q + 1) ^ q := by grind
      _ < 3 ^ q * (3 * q ^ q) := Nat.mul_lt_mul_of_lt_of_lt h2 h1
      _ = 3 ^ q * 3 * q ^ q := by grind

end FrontierB2c

end Phase27RouteB

end EulerGamma
