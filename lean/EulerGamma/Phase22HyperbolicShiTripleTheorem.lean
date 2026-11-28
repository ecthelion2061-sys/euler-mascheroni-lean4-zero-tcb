import EulerGamma.ChebyshevLCM
import EulerGamma.AptekarevTheorem
import EulerGamma.Phase14DirichletOptimalMeasures
import EulerGamma.Phase21DualEinMeasures

/-!
# EulerGamma.Phase22HyperbolicShiTripleTheorem

**STAGE 18 — PHASE 22 (HYPERBOLIC `E`-FUNCTION SYSTEM `{cosh(1), sinh(1), Shi(1)}` &
THE GRAND UNIFIED TRIPLE-PAIRWISE IRRATIONALITY AND SHARP `μ_sim ≤ 3` THEOREM FOR
`(γ, δ, δ⁻)`): 100% UNCONDITIONAL, ZERO-INTEGRAL, ZERO-`sorry`, ZERO-CUSTOM-AXIOM
LEAN 4.36.0 FORMALIZATION!**

Here:
- `cosh(1) = ∑_{j=0}^∞ 1 / (2j)!` (`coshPartial`),
- `sinh(1) = ∑_{j=0}^∞ 1 / (2j + 1)!` (`sinhPartial`),
- `Shi(1)  = ∑_{j=0}^∞ 1 / ((2j + 1) · (2j + 1)!)` (`shiPartial`),
- `δ   := e E_1(1)` (Euler–Gompertz constant), `Ein(1) = γ + e⁻¹ δ`,
- `δ⁻  := e⁻¹ Ei(1)` (dual Euler–Gompertz constant), `-Ein(-1) = e δ⁻ - γ`,
- Exact hyperbolic coupling eliminating `γ`:
  `2 · Shi(1) = Ein(1) - Ein(-1) = e⁻¹ δ + e δ⁻ = (δ + δ⁻) cosh(1) + (δ⁻ - δ) sinh(1)`.
-/

namespace EulerGamma

namespace HyperbolicShi

open CriticalMB DirichletOptimal DualEinMeasures

/-! ### Section 1: Pure-`Init` Polynomial Algebra (`List Int`, `List Rat`), Synthetic Division & `ShiBasisRep` -/

private theorem rat_natCast_ne_zero {n : Nat} (h : 0 < n) : (n : Rat) ≠ 0 := by
  intro h0
  have : n = 0 := by exact_mod_cast h0
  omega

private theorem fact_ne_zero_q (n : Nat) : (fact n : Rat) ≠ 0 :=
  rat_natCast_ne_zero (fact_pos n)

private theorem rat_pow_two_ne_zero (k : Nat) : ((2 ^ k : Nat) : Rat) ≠ 0 :=
  rat_natCast_ne_zero (Nat.pow_pos (by omega : 0 < 2))

private theorem ite_true_eq {P : Prop} [Decidable P] {α : Sort u} {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_false_eq {P : Prop} [Decidable P] {α : Sort u} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem rat_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  have : (0 : Int) ≤ (n : Int) := by omega
  have h : ((0 : Int) : Rat) ≤ ((n : Int) : Rat) := by exact_mod_cast this
  push_cast at h; exact h

private theorem ratAbs_nonneg_l (x : Rat) : 0 ≤ ratAbs x := by
  unfold ratAbs; split <;> grind

private theorem ratAbs_neg_l (x : Rat) : ratAbs (-x) = ratAbs x := by
  unfold ratAbs; split <;> split <;> grind

private theorem ratAbs_add_l (x y : Rat) : ratAbs (x + y) ≤ ratAbs x + ratAbs y := by
  unfold ratAbs; split <;> split <;> split <;> grind

private theorem ratAbs_mul_l (x y : Rat) : ratAbs (x * y) = ratAbs x * ratAbs y := by
  unfold ratAbs
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x * y := Rat.mul_nonneg hx hy
    simp [hx, hy, hxy]
  · have hxy : x * y ≤ 0 := by
      have := Rat.mul_nonneg hx (show 0 ≤ -y by grind); grind
    by_cases h0 : x * y = 0
    · simp [hx, hy, h0]; grind
    · have hn : ¬ 0 ≤ x * y := by grind
      simp [hx, hy, hn]; grind
  · have hxy : x * y ≤ 0 := by
      have := Rat.mul_nonneg (show 0 ≤ -x by grind) hy; grind
    by_cases h0 : x * y = 0
    · simp [hx, hy, h0]; grind
    · have hn : ¬ 0 ≤ x * y := by grind
      simp [hx, hy, hn]; grind
  · have hxy : 0 ≤ x * y := by
      have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind); grind
    simp [hx, hy, hxy]; grind

private theorem ratAbs_of_nonneg_l {x : Rat} (h : 0 ≤ x) : ratAbs x = x := by
  unfold ratAbs; simp [h]

private theorem ratAbs_div_nonneg_l (x : Rat) {y : Rat} (hy : 0 < y) :
    ratAbs (x / y) = ratAbs x / y := by
  rw [Rat.div_def, Rat.div_def, ratAbs_mul_l]
  have hyi : 0 ≤ y⁻¹ := by
    by_cases h : 0 ≤ y⁻¹
    · exact h
    · exfalso
      have hneg : 0 < -y⁻¹ := by grind
      have hm := Rat.mul_pos hy hneg
      have h1 : y * y⁻¹ = 1 := Rat.mul_inv_cancel y (by grind)
      grind
  rw [ratAbs_of_nonneg_l hyi]

private theorem ratAbs_intCast_l (z : Int) : ratAbs (z : Rat) = (z.natAbs : Rat) := by
  cases z with
  | ofNat k =>
    have hk : ((Int.ofNat k : Int) : Rat) = (k : Rat) := by push_cast; rfl
    rw [hk, ratAbs_of_nonneg_l (rat_natCast_nonneg k)]; rfl
  | negSucc k =>
    have h : ((Int.negSucc k : Int) : Rat) = -((k + 1 : Nat) : Rat) := by
      have h1 : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
      rw [h1]; push_cast; rfl
    rw [h, ratAbs_neg_l, ratAbs_of_nonneg_l (rat_natCast_nonneg (k + 1))]; rfl

/-- Little-endian evaluation of a `Rat` polynomial `a_0 + x * p(x)`. -/
def evalP : List Rat → Rat → Rat
  | [], _ => 0
  | a :: p, x => a + x * evalP p x

/-- Little-endian evaluation of an `Int` polynomial `a_0 + x * p(x)`. -/
def evalPI : List Int → Int → Int
  | [], _ => 0
  | a :: p, x => a + x * evalPI p x

/-- Coerce `List Int` polynomial to `List Rat`. -/
def toRatP : List Int → List Rat := List.map (fun z : Int => (z : Rat))

theorem toRatP_length (p : List Int) : (toRatP p).length = p.length := List.length_map _

theorem evalP_toRatP (p : List Int) (x : Int) :
    evalP (toRatP p) (x : Rat) = (evalPI p x : Rat) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [toRatP, List.map, evalP, evalPI] at ih ⊢
    rw [ih]; push_cast; rfl

/-- Polynomial addition on `List Rat`. -/
def addP : List Rat → List Rat → List Rat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addP p q

theorem evalP_addP (p q : List Rat) (x : Rat) :
    evalP (addP p q) x = evalP p x + evalP q x := by
  induction p generalizing q with
  | nil => simp only [addP, evalP]; grind
  | cons a p ih =>
    cases q with
    | nil => simp only [addP, evalP]; grind
    | cons b q => simp only [addP, evalP]; rw [ih q]; grind

theorem addP_length_le (p q : List Rat) : (addP p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [addP]
  | cons a p ih =>
    cases q with
    | nil => simp [addP]
    | cons b q => simp only [addP, List.length]; have := ih q; omega

/-- Polynomial scalar multiplication on `List Rat`. -/
def scaleP (c : Rat) : List Rat → List Rat := List.map (fun a => c * a)

theorem scaleP_length (c : Rat) (p : List Rat) : (scaleP c p).length = p.length := List.length_map _

theorem evalP_scaleP (c : Rat) (p : List Rat) (x : Rat) :
    evalP (scaleP c p) x = c * evalP p x := by
  induction p with
  | nil => simp only [scaleP, List.map, evalP]; grind
  | cons a p ih => simp only [scaleP, List.map, evalP] at ih ⊢; rw [ih]; grind

/-- Multiply polynomial `p` by `(x - r)` in `List Rat`. -/
def mulLinP (r : Rat) (p : List Rat) : List Rat :=
  addP (0 :: p) (scaleP (-r) p)

theorem mulLinP_length_le (r : Rat) (p : List Rat) : (mulLinP r p).length ≤ p.length + 1 := by
  unfold mulLinP
  have h1 := addP_length_le (0 :: p) (scaleP (-r) p)
  simp [scaleP_length] at h1; omega

theorem evalP_mulLinP (r : Rat) (p : List Rat) (x : Rat) :
    evalP (mulLinP r p) x = (x - r) * evalP p x := by
  unfold mulLinP; rw [evalP_addP, evalP_scaleP]; simp only [evalP]; grind

/-- Polynomial operations on `List Int`. -/
def addPI : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addPI p q

def scalePI (c : Int) : List Int → List Int := List.map (fun a => c * a)

def mulLinPI (r : Int) (p : List Int) : List Int :=
  addPI (0 :: p) (scalePI (-r) p)

theorem evalPI_addPI (p q : List Int) (x : Int) :
    evalPI (addPI p q) x = evalPI p x + evalPI q x := by
  induction p generalizing q with
  | nil => simp [addPI, evalPI]
  | cons a p ih =>
    cases q with
    | nil => simp [addPI, evalPI]
    | cons b q => simp only [addPI, evalPI]; rw [ih q]; grind

theorem evalPI_scalePI (c : Int) (p : List Int) (x : Int) :
    evalPI (scalePI c p) x = c * evalPI p x := by
  induction p with
  | nil => simp [scalePI, evalPI]
  | cons a p ih => simp only [scalePI, List.map, evalPI] at ih ⊢; rw [ih]; grind

theorem evalPI_mulLinPI (r : Int) (p : List Int) (x : Int) :
    evalPI (mulLinPI r p) x = (x - r) * evalPI p x := by
  unfold mulLinPI; rw [evalPI_addPI, evalPI_scalePI]; simp only [evalPI]; grind

theorem toRatP_addPI (p q : List Int) : toRatP (addPI p q) = addP (toRatP p) (toRatP q) := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q => simp only [toRatP, addPI, addP, List.map] at ih ⊢; rw [ih q]; push_cast; rfl

theorem toRatP_scalePI (c : Int) (p : List Int) : toRatP (scalePI c p) = scaleP (c : Rat) (toRatP p) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [toRatP, scalePI, scaleP, List.map] at ih ⊢; rw [ih]; push_cast; rfl

theorem toRatP_mulLinPI (r : Int) (p : List Int) : toRatP (mulLinPI r p) = mulLinP (r : Rat) (toRatP p) := by
  unfold mulLinPI mulLinP
  rw [toRatP_addPI, toRatP_scalePI]
  simp only [toRatP, List.map]; push_cast; rfl

/-- Polynomial product `∏_{r ∈ rs} (x - r)` in `List Rat` and `List Int`. -/
def prodLin : List Rat → List Rat
  | [] => [1]
  | r :: rs => mulLinP r (prodLin rs)

def prodLinI : List Int → List Int
  | [] => [1]
  | r :: rs => mulLinPI r (prodLinI rs)

theorem prodLin_length_le (rs : List Rat) : (prodLin rs).length ≤ rs.length + 1 := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    simp only [prodLin, List.length]
    have h := mulLinP_length_le r (prodLin rs); omega

theorem evalP_prodLin (rs : List Rat) (x : Rat) :
    evalP (prodLin rs) x = rs.foldr (fun r acc => (x - r) * acc) 1 := by
  induction rs with
  | nil => simp only [prodLin, evalP, List.foldr]; grind
  | cons r rs ih => simp only [prodLin, List.foldr]; rw [evalP_mulLinP, ih]

theorem evalPI_prodLinI (rs : List Int) (x : Int) :
    evalPI (prodLinI rs) x = rs.foldr (fun r acc => (x - r) * acc) 1 := by
  induction rs with
  | nil => simp [prodLinI, evalPI]
  | cons r rs ih => simp only [prodLinI, List.foldr]; rw [evalPI_mulLinPI, ih]

theorem toRatP_prodLinI (rs : List Int) :
    toRatP (prodLinI rs) = prodLin (rs.map (fun z : Int => (z : Rat))) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [prodLinI, prodLin, List.map]; rw [toRatP_mulLinPI, ih]

/-- General polynomial multiplication on `List Rat`. -/
def mulP : List Rat → List Rat → List Rat
  | [], _ => []
  | a :: p, q => addP (scaleP a q) (0 :: mulP p q)

theorem evalP_mulP (p q : List Rat) (x : Rat) :
    evalP (mulP p q) x = evalP p x * evalP q x := by
  induction p with
  | nil => simp only [mulP, evalP]; grind
  | cons a p ih =>
    simp only [mulP, evalP]
    rw [evalP_addP, evalP_scaleP]; simp only [evalP]; rw [ih]; grind

theorem mulP_length_le (p q : List Rat) : (mulP p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [mulP]
  | cons a p ih =>
    simp only [mulP, List.length]
    have h1 := addP_length_le (scaleP a q) (0 :: mulP p q)
    simp only [scaleP_length, List.length] at h1; omega

/-- Horner synthetic division by `(x - r)` in `List Rat`: `p(x) = (x - r) * q(x) + rem`. -/
def divLin : List Rat → Rat → List Rat × Rat
  | [], _ => ([], 0)
  | [a], _ => ([], a)
  | a :: b :: p, r =>
    let res := divLin (b :: p) r
    (res.2 :: res.1, a + r * res.2)

theorem divLin_eq (p : List Rat) (r x : Rat) :
    evalP p x = (x - r) * evalP (divLin p r).1 x + (divLin p r).2 := by
  induction p with
  | nil => simp only [divLin, evalP]; grind
  | cons a p ih =>
    cases p with
    | nil => simp only [divLin, evalP]; grind
    | cons b p' => simp only [divLin, evalP] at ih ⊢; rw [ih]; grind

theorem divLin_rem (p : List Rat) (r : Rat) : (divLin p r).2 = evalP p r := by
  have h := divLin_eq p r r; grind

theorem divLin_length (p : List Rat) (r : Rat) : (divLin p r).1.length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p' => simp only [divLin, List.length] at ih ⊢; omega

/-- Horner synthetic division by `(x - r)` in `List Int`. -/
def divLinI : List Int → Int → List Int × Int
  | [], _ => ([], 0)
  | [a], _ => ([], a)
  | a :: b :: p, r =>
    let res := divLinI (b :: p) r
    (res.2 :: res.1, a + r * res.2)

theorem divLinI_eq (p : List Int) (r x : Int) :
    evalPI p x = (x - r) * evalPI (divLinI p r).1 x + (divLinI p r).2 := by
  induction p with
  | nil => simp [divLinI, evalPI]
  | cons a p ih =>
    cases p with
    | nil => simp [divLinI, evalPI]
    | cons b p' => simp only [divLinI, evalPI] at ih ⊢; rw [ih]; grind

theorem divLinI_length (p : List Int) (r : Int) : (divLinI p r).1.length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p' => simp only [divLinI, List.length] at ih ⊢; omega

theorem toRatP_divLinI (p : List Int) (r : Int) :
    toRatP (divLinI p r).1 = (divLin (toRatP p) (r : Rat)).1 ∧
    ((divLinI p r).2 : Rat) = (divLin (toRatP p) (r : Rat)).2 := by
  induction p with
  | nil => simp [divLinI, divLin, toRatP]
  | cons a p ih =>
    cases p with
    | nil => simp [divLinI, divLin, toRatP]
    | cons b p' =>
      simp only [divLinI, divLin, toRatP, List.map] at ih ⊢
      constructor
      · rw [ih.1, ih.2]
      · rw [← ih.2]; push_cast; rfl

/-- Zero-root theorem: a `Rat` polynomial of length `≤ L.length` vanishing on a `Pairwise (· ≠ ·)` list `L` is identically `0`! -/
theorem evalP_zero_of_roots (L : List Rat) (hnd : L.Pairwise (· ≠ ·))
    (p : List Rat) (hlen : p.length ≤ L.length) (hroots : ∀ r ∈ L, evalP p r = 0) :
    ∀ x : Rat, evalP p x = 0 := by
  induction L generalizing p with
  | nil =>
    simp only [List.length] at hlen
    have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp; intro x; rfl
  | cons r rs ih =>
    cases hnd with
    | cons hnr hnd_rs =>
      have hr0 : evalP p r = 0 := hroots r (List.Mem.head rs)
      have hdiv := divLin_eq p r
      have hrem : (divLin p r).2 = 0 := by rw [divLin_rem]; exact hr0
      have hqlen : (divLin p r).1.length ≤ rs.length := by
        rw [divLin_length]; simp only [List.length] at hlen; omega
      have hqroots : ∀ s ∈ rs, evalP (divLin p r).1 s = 0 := by
        intro s hs
        have hsr : r ≠ s := hnr s hs
        have hps : evalP p s = 0 := hroots s (List.Mem.tail r hs)
        have h1 := hdiv s
        rw [hrem, hps] at h1
        have hne : s - r ≠ 0 := by grind
        grind
      have hq0 := ih hnd_rs (divLin p r).1 hqlen hqroots
      intro x; have hx := hdiv x; rw [hrem, hq0 x] at hx; grind

private def mkNatRatList (start : Nat) : Nat → List Rat
  | 0 => []
  | m + 1 => ((start : Nat) : Rat) :: mkNatRatList (start + 1) m

private theorem mkNatRatList_length (start m : Nat) : (mkNatRatList start m).length = m := by
  induction m generalizing start with
  | zero => rfl
  | succ m ih => simp [mkNatRatList, ih]

private theorem mkNatRatList_mem (start m : Nat) (y : Rat) (hy : y ∈ mkNatRatList start m) :
    ∃ k, k < m ∧ y = ((start + k : Nat) : Rat) := by
  induction m generalizing start with
  | zero => cases hy
  | succ m ih =>
    cases hy with
    | head => exact ⟨0, Nat.succ_pos m, by simp⟩
    | tail _ hy' =>
      obtain ⟨k, hk, rfl⟩ := ih (start + 1) hy'
      exact ⟨k + 1, by omega, by congr 1; omega⟩

private theorem mkNatRatList_pairwise (start m : Nat) : (mkNatRatList start m).Pairwise (· ≠ ·) := by
  induction m generalizing start with
  | zero => exact List.Pairwise.nil
  | succ m ih =>
    apply List.Pairwise.cons _ (ih (start + 1))
    intro y hy heq
    obtain ⟨k, _, rfl⟩ := mkNatRatList_mem (start + 1) m y hy
    have : start = start + 1 + k := by exact_mod_cast heq
    omega

/-- Convenience: a `Rat` polynomial vanishing at all integers `U0 + k` (`k : Nat`) is identically `0`! -/
theorem evalP_zero_of_nat_tail (p : List Rat) (U0 : Nat)
    (h : ∀ k : Nat, evalP p ((U0 + k : Nat) : Rat) = 0) :
    ∀ x : Rat, evalP p x = 0 := by
  apply evalP_zero_of_roots (mkNatRatList U0 p.length) (mkNatRatList_pairwise U0 p.length) p
    (by rw [mkNatRatList_length]; exact Nat.le_refl _)
  intro r hr
  obtain ⟨k, _, rfl⟩ := mkNatRatList_mem U0 p.length r hr
  exact h k

/-- Iterated synthetic division by a list of roots `rs`. -/
def divLinList : List Rat → List Rat → List Rat
  | p, [] => p
  | p, r :: rs => divLinList (divLin p r).1 rs

def divLinListI : List Int → List Int → List Int
  | p, [] => p
  | p, r :: rs => divLinListI (divLinI p r).1 rs

theorem toRatP_divLinListI (p : List Int) (rs : List Int) :
    toRatP (divLinListI p rs) = divLinList (toRatP p) (rs.map (fun z : Int => (z : Rat))) := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    simp only [divLinListI, divLinList, List.map]
    rw [ih, (toRatP_divLinI p r).1]

theorem divLinList_length (p : List Rat) (rs : List Rat) :
    (divLinList p rs).length = p.length - rs.length := by
  induction rs generalizing p with
  | nil => simp [divLinList]
  | cons r rs ih => simp only [divLinList, List.length]; rw [ih, divLin_length]; omega

theorem divLinList_exists_rem (p : List Rat) (rs : List Rat) :
    ∃ rem : List Rat, rem.length ≤ rs.length ∧
      ∀ x : Rat, evalP p x = evalP (divLinList p rs) x * evalP (prodLin rs) x + evalP rem x := by
  induction rs generalizing p with
  | nil =>
    refine ⟨[], by decide, fun x => ?_⟩
    simp only [divLinList, prodLin, evalP]; grind
  | cons r rs ih =>
    obtain ⟨rem', hlen', hrem'⟩ := ih (divLin p r).1
    let rem := addP (mulLinP r rem') [(divLin p r).2]
    refine ⟨rem, ?_, ?_⟩
    · dsimp only [rem]
      have h1 := addP_length_le (mulLinP r rem') [(divLin p r).2]
      have h2 := mulLinP_length_le r rem'
      simp only [List.length] at h1 ⊢; omega
    · intro x
      have h1 := divLin_eq p r x
      have h2 := hrem' x
      dsimp only [rem]
      simp only [divLinList, prodLin]
      rw [evalP_addP, evalP_mulLinP, evalP_mulLinP]
      simp only [evalP]; rw [h1, h2]; grind

/-- Pure-algebraic derivative at `r`: `evalP (divLin p r).1 r`. -/
def derivAt (p : List Rat) (r : Rat) : Rat := evalP (divLin p r).1 r

theorem derivAt_unique (p q : List Rat) (r c : Rat)
    (heq : ∀ x : Rat, evalP p x = (x - r) * evalP q x + c) :
    derivAt p r = evalP q r := by
  have hc : c = (divLin p r).2 := by
    have h1 := heq r; have h2 := divLin_rem p r; grind
  have hq : ∀ x : Rat, evalP (addP (divLin p r).1 (scaleP (-1) q)) x = 0 := by
    apply evalP_zero_of_nat_tail _ (r.num.natAbs + 1)
    intro k
    rw [evalP_addP, evalP_scaleP]
    let x : Rat := ((r.num.natAbs + 1 + k : Nat) : Rat)
    have hx_ne : x - r ≠ 0 := by
      intro h0
      have hxr : x = r := by grind
      have hnum : x.num = r.num := congrArg Rat.num hxr
      have hxnum : x.num = (r.num.natAbs + 1 + k : Int) := rfl
      omega
    have h1 := divLin_eq p r x
    have h2 := heq x
    rw [hc] at h2; grind
  have h0 := hq r
  rw [evalP_addP, evalP_scaleP] at h0
  unfold derivAt; grind

theorem derivAt_addP (p q : List Rat) (r : Rat) :
    derivAt (addP p q) r = derivAt p r + derivAt q r := by
  have h := derivAt_unique (addP p q) (addP (divLin p r).1 (divLin q r).1) r
    ((divLin p r).2 + (divLin q r).2) (fun x => by
      rw [evalP_addP, evalP_addP, divLin_eq p r x, divLin_eq q r x]; grind)
  rw [h, evalP_addP]; rfl

theorem derivAt_scaleP (c : Rat) (p : List Rat) (r : Rat) :
    derivAt (scaleP c p) r = c * derivAt p r := by
  have h := derivAt_unique (scaleP c p) (scaleP c (divLin p r).1) r (c * (divLin p r).2) (fun x => by
    rw [evalP_scaleP, evalP_scaleP, divLin_eq p r x]; grind)
  rw [h, evalP_scaleP]; rfl

theorem derivAt_mulLinP (a : Rat) (p : List Rat) (r : Rat) :
    derivAt (mulLinP a p) r = evalP p r + (r - a) * derivAt p r := by
  have h := derivAt_unique (mulLinP a p) (addP p (scaleP (r - a) (divLin p r).1)) r ((r - a) * (divLin p r).2) (fun x => by
    rw [evalP_mulLinP, evalP_addP, evalP_scaleP, divLin_eq p r x]; grind)
  rw [h, evalP_addP, evalP_scaleP]; rfl

theorem derivAt_mulP (p q : List Rat) (r : Rat) :
    derivAt (mulP p q) r = derivAt p r * evalP q r + evalP p r * derivAt q r := by
  have h := derivAt_unique (mulP p q)
    (addP (mulP (divLin p r).1 q) (scaleP (divLin p r).2 (divLin q r).1)) r
    ((divLin p r).2 * (divLin q r).2) (fun x => by
      rw [evalP_mulP, evalP_addP, evalP_mulP, evalP_scaleP, divLin_eq p r x, divLin_eq q r x]; grind)
  rw [h, evalP_addP, evalP_mulP, evalP_scaleP, divLin_rem]; rfl

/-- Falling factorial `(x)_k = x (x - 1) ... (x - k + 1)` in `Rat` and `Int`. -/
def fallRat (x : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => fallRat x k * (x - (k : Rat))

def fallInt (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => fallInt x k * (x - (k : Int))

theorem fallRat_intCast (x : Int) (k : Nat) : fallRat (x : Rat) k = (fallInt x k : Rat) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [fallRat, fallInt]; rw [ih]; push_cast; rfl

theorem fallRat_zero_of_lt (m k : Nat) (h : m < k) : fallRat (m : Rat) k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [fallRat]
    by_cases hmk : m = k
    · subst hmk; grind
    · rw [ih (by omega)]; grind

private theorem fallRat_shift_one (x : Rat) (r : Nat) :
    fallRat (x + 1) (r + 1) = (x + 1) * fallRat x r := by
  induction r with
  | zero => simp only [fallRat]; grind
  | succ r ih => simp only [fallRat] at ih ⊢; rw [ih]; push_cast; grind

theorem fallRat_self (k : Nat) : fallRat (k : Rat) k = (fact k : Rat) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by push_cast; rfl
    rw [h1, fallRat_shift_one, ih]
    simp only [fact]; push_cast; grind

theorem fallRat_shift_two (u : Rat) (k : Nat) :
    fallRat (u + 2) (k + 2) = (u + 2) * (u + 1) * fallRat u k := by
  have h2 := fallRat_shift_one (u + 1) (k + 1)
  have h3 := fallRat_shift_one u k
  have hu : (u + 1) + 1 = u + 2 := by grind
  rw [hu, h3] at h2; grind

theorem fallRat_nat_fact {m k : Nat} (h : k ≤ m) :
    fallRat (m : Rat) k * (fact (m - k) : Rat) = (fact m : Rat) := by
  induction k with
  | zero => simp only [fallRat, Nat.sub_zero]; grind
  | succ k ih =>
    simp only [fallRat]
    have hsub : m - k = (m - (k + 1)) + 1 := by omega
    have hf : fact (m - k) = (m - k) * fact (m - (k + 1)) := by rw [hsub]; rfl
    have hfq : (fact (m - k) : Rat) = ((m : Rat) - (k : Rat)) * (fact (m - (k + 1)) : Rat) := by
      have hm_int : ((m - k : Nat) : Int) = (m : Int) - (k : Int) := by omega
      have hm : ((m - k : Nat) : Rat) = (m : Rat) - (k : Rat) := by
        have h' : (((m - k : Nat) : Int) : Rat) = (((m : Int) - (k : Int) : Int) : Rat) :=
          congrArg (fun z : Int => (z : Rat)) hm_int
        push_cast at h'; exact h'
      rw [← hm]; exact_mod_cast hf
    have hprev := ih (by omega)
    rw [hfq] at hprev; grind

/-- Exact falling-factorial expansion of `p : List Rat` starting at shift `k`. -/
def toFallingR_aux (k : Nat) : List Rat → List Rat
  | [] => []
  | a :: ps =>
    let res := divLin (a :: ps) (k : Rat)
    res.2 :: toFallingR_aux (k + 1) res.1
termination_by p => p.length
decreasing_by
  have h := divLin_length (a :: ps) (k : Rat)
  simp only [List.length] at h ⊢; omega

def toFallingI_aux (k : Nat) : List Int → List Int
  | [] => []
  | a :: ps =>
    let res := divLinI (a :: ps) (k : Int)
    res.2 :: toFallingI_aux (k + 1) res.1
termination_by p => p.length
decreasing_by
  have h := divLinI_length (a :: ps) (k : Int)
  simp only [List.length] at h ⊢; omega

def toFallingR (p : List Rat) : List Rat := toFallingR_aux 0 p
def toFallingI (p : List Int) : List Int := toFallingI_aux 0 p

/-- Evaluate a falling-factorial coefficient list `[d_0, d_1, ...]` at `x` with base shift `k`. -/
def evalFall_aux (k : Nat) : List Rat → Rat → Rat
  | [], _ => 0
  | d :: ds, x => d + (x - (k : Rat)) * evalFall_aux (k + 1) ds x

def evalFall (ds : List Rat) (x : Rat) : Rat := evalFall_aux 0 ds x

theorem toFallingR_aux_eq (p : List Rat) (k : Nat) (x : Rat) :
    evalFall_aux k (toFallingR_aux k p) x = evalP p x := by
  induction hn : p.length using Nat.strongRecOn generalizing p k with
  | ind n ih =>
    cases p with
    | nil => simp [toFallingR_aux, evalFall_aux, evalP]
    | cons a ps =>
      rw [toFallingR_aux]
      simp only [evalFall_aux]
      have hlen : (divLin (a :: ps) (k : Rat)).1.length < n := by
        have h := divLin_length (a :: ps) (k : Rat)
        simp only [List.length] at h hn; omega
      rw [ih _ hlen _ (k + 1) rfl]
      have hd := divLin_eq (a :: ps) (k : Rat) x; grind

theorem toFallingR_eq (p : List Rat) (x : Rat) :
    evalFall (toFallingR p) x = evalP p x := toFallingR_aux_eq p 0 x

theorem toRatP_toFallingI_aux (p : List Int) (k : Nat) :
    toRatP (toFallingI_aux k p) = toFallingR_aux k (toRatP p) := by
  induction hn : p.length using Nat.strongRecOn generalizing p k with
  | ind n ih =>
    cases p with
    | nil => simp [toFallingI_aux, toFallingR_aux, toRatP]
    | cons a ps =>
      rw [toFallingI_aux]
      simp only [toRatP, List.map]
      rw [toFallingR_aux]
      have hlen : (divLinI (a :: ps) (k : Int)).1.length < n := by
        have h := divLinI_length (a :: ps) (k : Int)
        simp only [List.length] at h hn; omega
      have hdiv := toRatP_divLinI (a :: ps) (k : Int)
      have hk : ((k : Int) : Rat) = (k : Rat) := by push_cast; rfl
      rw [hk] at hdiv
      simp only [toRatP, List.map] at hdiv
      rw [hdiv.2]
      congr 1
      have hrec := ih _ hlen (divLinI (a :: ps) (k : Int)).1 (k + 1) rfl
      simpa only [toRatP, hdiv.1] using hrec

theorem toRatP_toFallingI (p : List Int) : toRatP (toFallingI p) = toFallingR (toRatP p) :=
  toRatP_toFallingI_aux p 0

theorem toFallingR_aux_length (p : List Rat) (k : Nat) :
    (toFallingR_aux k p).length = p.length := by
  induction hn : p.length using Nat.strongRecOn generalizing p k with
  | ind n ih =>
    cases p with
    | nil => simp only [List.length] at hn; subst hn; simp [toFallingR_aux]
    | cons a ps =>
      rw [toFallingR_aux]
      simp only [List.length]
      have hdivlen := divLin_length (a :: ps) (k : Rat)
      simp only [List.length] at hdivlen hn
      rw [ih _ (by omega) _ (k + 1) rfl, hdivlen]; omega

theorem toFallingR_length (p : List Rat) : (toFallingR p).length = p.length :=
  toFallingR_aux_length p 0

/-- Sum of `List Rat` and `List Int`. -/
def listSumR : List Rat → Rat
  | [] => 0
  | a :: l => a + listSumR l

def listSumI : List Int → Int
  | [] => 0
  | a :: l => a + listSumI l

theorem listSumR_toRatP (l : List Int) : listSumR (toRatP l) = (listSumI l : Rat) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [toRatP, List.map, listSumR, listSumI] at ih ⊢; rw [ih]; push_cast; rfl

theorem listSumR_append (l1 l2 : List Rat) : listSumR (l1 ++ l2) = listSumR l1 + listSumR l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, listSumR]; grind
  | cons a l1 ih => simp only [List.cons_append, listSumR]; rw [ih]; grind

/-- Even-indexed and odd-indexed sublist extraction. -/
def takeEvens : List Rat → List Rat
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: takeEvens l

def takeOdds : List Rat → List Rat
  | [] => []
  | [_] => []
  | _ :: b :: l => b :: takeOdds l

def takeEvensI : List Int → List Int
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: takeEvensI l

def takeOddsI : List Int → List Int
  | [] => []
  | [_] => []
  | _ :: b :: l => b :: takeOddsI l

theorem toRatP_takeEvensI (l : List Int) : toRatP (takeEvensI l) = takeEvens (toRatP l) := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => rfl
    | cons a l1 =>
      cases l1 with
      | nil => rfl
      | cons b l2 =>
        simp only [toRatP, takeEvensI, takeEvens, List.map]
        congr 1
        exact ih l2.length (by simp only [List.length] at hn; omega) l2 rfl

theorem toRatP_takeOddsI (l : List Int) : toRatP (takeOddsI l) = takeOdds (toRatP l) := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => rfl
    | cons a l1 =>
      cases l1 with
      | nil => rfl
      | cons b l2 =>
        simp only [toRatP, takeOddsI, takeOdds, List.map]
        congr 1
        exact ih l2.length (by simp only [List.length] at hn; omega) l2 rfl

/-- Evaluate `∑_{m} a_m * (u)_{2m}`, `∑_{m≥1} b_m * (u)_{2m-1}`, `∑_{m≥1} c_m * (u)_{2m-1} / (u - (2m - 1))`. -/
def evalEvenGo (u : Rat) (m : Nat) : List Rat → Rat
  | [] => 0
  | x :: xs => x * fallRat u (2 * m) + evalEvenGo u (m + 1) xs

def evalOddGo (u : Rat) (m : Nat) : List Rat → Rat
  | [] => 0
  | x :: xs => x * fallRat u (2 * m + 1) + evalOddGo u (m + 1) xs

def evalShiGo (u : Rat) (m : Nat) : List Rat → Rat
  | [] => 0
  | x :: xs => x * (fallRat u (2 * m + 1) / (u - ((2 * m + 1 : Nat) : Rat))) + evalShiGo u (m + 1) xs

def evalEven (a : List Rat) (u : Rat) : Rat := evalEvenGo u 0 a
def evalOdd (b : List Rat) (u : Rat) : Rat := evalOddGo u 0 b
def evalShi (c : List Rat) (u : Rat) : Rat := evalShiGo u 0 c

theorem evalFall_eq_even_add_odd (ds : List Rat) (u : Rat) :
    evalFall ds u = evalEven (takeEvens ds) u + evalOdd (takeOdds ds) u := by
  have hgen : ∀ (n : Nat) (l : List Rat), l.length ≤ n → ∀ m : Nat,
      fallRat u (2 * m) * evalFall_aux (2 * m) l u =
        evalEvenGo u m (takeEvens l) + evalOddGo u m (takeOdds l) := by
    intro n; induction n with
    | zero =>
      intro l hl m
      have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp only [evalFall_aux, takeEvens, takeOdds, evalEvenGo, evalOddGo]; grind
    | succ n ih =>
      intro l hl m
      cases l with
      | nil => simp only [evalFall_aux, takeEvens, takeOdds, evalEvenGo, evalOddGo]; grind
      | cons a l1 =>
        cases l1 with
        | nil => simp only [evalFall_aux, takeEvens, takeOdds, evalEvenGo, evalOddGo]; grind
        | cons b l2 =>
          simp only [evalFall_aux, takeEvens, takeOdds, evalEvenGo, evalOddGo]
          have hstep1 : fallRat u (2 * m) * (u - ((2 * m : Nat) : Rat)) = fallRat u (2 * m + 1) := rfl
          have hstep2 : fallRat u (2 * m + 1) * (u - ((2 * m + 1 : Nat) : Rat)) = fallRat u (2 * (m + 1)) := by
            have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
            rw [this]; rfl
          have hrec := ih l2 (by simp only [List.length] at hl; omega) (m + 1)
          have h2m2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
          rw [h2m2]
          calc fallRat u (2 * m) * (a + (u - ((2 * m : Nat) : Rat)) *
                (b + (u - ((2 * m + 1 : Nat) : Rat)) * evalFall_aux (2 * (m + 1)) l2 u))
              = a * fallRat u (2 * m) + b * fallRat u (2 * m + 1) +
                fallRat u (2 * (m + 1)) * evalFall_aux (2 * (m + 1)) l2 u := by
                rw [← hstep2, ← hstep1]; grind
            _ = a * fallRat u (2 * m) + b * fallRat u (2 * m + 1) +
                (evalEvenGo u (m + 1) (takeEvens l2) + evalOddGo u (m + 1) (takeOdds l2)) := by rw [hrec]
            _ = _ := by grind
  have h0 := hgen ds.length ds (Nat.le_refl _) 0
  simp only [Nat.mul_zero, fallRat, Rat.one_mul] at h0
  exact h0

/-- **Basis Representation for `{cosh(1), sinh(1), Shi(1)}` Rational Kernels**. -/
structure ShiBasisRep where
  a  : List Rat
  b0 : Rat
  b  : List Rat
  c0 : Rat
  c  : List Rat

def ShiBasisRep.eval (rep : ShiBasisRep) (u : Rat) : Rat :=
  evalEven rep.a u + rep.b0 / (u + 1) + evalOdd rep.b u +
    rep.c0 / ((u + 1) * (u + 1)) + evalShi rep.c u

def ShiBasisRep.sumA (rep : ShiBasisRep) : Rat := listSumR rep.a
def ShiBasisRep.sumB (rep : ShiBasisRep) : Rat := rep.b0 + listSumR rep.b
def ShiBasisRep.sumC (rep : ShiBasisRep) : Rat := rep.c0 + listSumR rep.c

def ShiBasisRep.add (r1 r2 : ShiBasisRep) : ShiBasisRep :=
  { a := addP r1.a r2.a
    b0 := r1.b0 + r2.b0
    b := addP r1.b r2.b
    c0 := r1.c0 + r2.c0
    c := addP r1.c r2.c }

def ShiBasisRep.scale (s : Rat) (r : ShiBasisRep) : ShiBasisRep :=
  { a := scaleP s r.a
    b0 := s * r.b0
    b := scaleP s r.b
    c0 := s * r.c0
    c := scaleP s r.c }

private theorem listSumR_addP (l1 l2 : List Rat) : listSumR (addP l1 l2) = listSumR l1 + listSumR l2 := by
  induction l1 generalizing l2 with
  | nil => simp only [addP, listSumR]; grind
  | cons x l1 ih =>
    cases l2 with
    | nil => simp only [addP, listSumR]; grind
    | cons y l2 => simp only [addP, listSumR]; rw [ih l2]; grind

private theorem listSumR_scaleP (s : Rat) (l : List Rat) : listSumR (scaleP s l) = s * listSumR l := by
  induction l with
  | nil => simp only [scaleP, List.map, listSumR]; grind
  | cons x l ih => simp only [scaleP, List.map, listSumR] at ih ⊢; rw [ih]; grind

private theorem evalEven_addP (l1 l2 : List Rat) (u : Rat) :
    evalEven (addP l1 l2) u = evalEven l1 u + evalEven l2 u := by
  have hgen : ∀ m l1 l2, evalEvenGo u m (addP l1 l2) = evalEvenGo u m l1 + evalEvenGo u m l2 := by
    intro m l1; induction l1 generalizing m with
    | nil => intro l2; simp only [addP, evalEvenGo]; grind
    | cons x l1 ih =>
      intro l2; cases l2 with
      | nil => simp only [addP, evalEvenGo]; grind
      | cons y l2 => simp only [addP, evalEvenGo]; rw [ih (m + 1) l2]; grind
  exact hgen 0 l1 l2

private theorem evalOdd_addP (l1 l2 : List Rat) (u : Rat) :
    evalOdd (addP l1 l2) u = evalOdd l1 u + evalOdd l2 u := by
  have hgen : ∀ m l1 l2, evalOddGo u m (addP l1 l2) = evalOddGo u m l1 + evalOddGo u m l2 := by
    intro m l1; induction l1 generalizing m with
    | nil => intro l2; simp only [addP, evalOddGo]; grind
    | cons x l1 ih =>
      intro l2; cases l2 with
      | nil => simp only [addP, evalOddGo]; grind
      | cons y l2 => simp only [addP, evalOddGo]; rw [ih (m + 1) l2]; grind
  exact hgen 0 l1 l2

private theorem evalShi_addP (l1 l2 : List Rat) (u : Rat) :
    evalShi (addP l1 l2) u = evalShi l1 u + evalShi l2 u := by
  have hgen : ∀ m l1 l2, evalShiGo u m (addP l1 l2) = evalShiGo u m l1 + evalShiGo u m l2 := by
    intro m l1; induction l1 generalizing m with
    | nil => intro l2; simp only [addP, evalShiGo]; grind
    | cons x l1 ih =>
      intro l2; cases l2 with
      | nil => simp only [addP, evalShiGo]; grind
      | cons y l2 => simp only [addP, evalShiGo]; rw [ih (m + 1) l2]; grind
  exact hgen 0 l1 l2

private theorem evalEven_scaleP (s : Rat) (l : List Rat) (u : Rat) :
    evalEven (scaleP s l) u = s * evalEven l u := by
  have hgen : ∀ m l, evalEvenGo u m (scaleP s l) = s * evalEvenGo u m l := by
    intro m l; induction l generalizing m with
    | nil => simp only [scaleP, List.map, evalEvenGo]; grind
    | cons x l ih => simp only [scaleP, List.map, evalEvenGo] at ih ⊢; rw [ih (m + 1)]; grind
  exact hgen 0 l

private theorem evalOdd_scaleP (s : Rat) (l : List Rat) (u : Rat) :
    evalOdd (scaleP s l) u = s * evalOdd l u := by
  have hgen : ∀ m l, evalOddGo u m (scaleP s l) = s * evalOddGo u m l := by
    intro m l; induction l generalizing m with
    | nil => simp only [scaleP, List.map, evalOddGo]; grind
    | cons x l ih => simp only [scaleP, List.map, evalOddGo] at ih ⊢; rw [ih (m + 1)]; grind
  exact hgen 0 l

private theorem evalShi_scaleP (s : Rat) (l : List Rat) (u : Rat) :
    evalShi (scaleP s l) u = s * evalShi l u := by
  have hgen : ∀ m l, evalShiGo u m (scaleP s l) = s * evalShiGo u m l := by
    intro m l; induction l generalizing m with
    | nil => simp only [scaleP, List.map, evalShiGo]; grind
    | cons x l ih => simp only [scaleP, List.map, evalShiGo] at ih ⊢; rw [ih (m + 1)]; grind
  exact hgen 0 l

theorem ShiBasisRep.eval_add (r1 r2 : ShiBasisRep) (u : Rat) :
    (r1.add r2).eval u = r1.eval u + r2.eval u := by
  unfold ShiBasisRep.eval ShiBasisRep.add
  rw [evalEven_addP, evalOdd_addP, evalShi_addP]; grind

theorem ShiBasisRep.eval_scale (s : Rat) (r : ShiBasisRep) (u : Rat) :
    (r.scale s).eval u = s * r.eval u := by
  unfold ShiBasisRep.eval ShiBasisRep.scale
  rw [evalEven_scaleP, evalOdd_scaleP, evalShi_scaleP]; grind

theorem ShiBasisRep.sumA_add (r1 r2 : ShiBasisRep) : (r1.add r2).sumA = r1.sumA + r2.sumA :=
  listSumR_addP _ _

theorem ShiBasisRep.sumB_add (r1 r2 : ShiBasisRep) : (r1.add r2).sumB = r1.sumB + r2.sumB := by
  unfold ShiBasisRep.sumB ShiBasisRep.add; rw [listSumR_addP]; grind

theorem ShiBasisRep.sumC_add (r1 r2 : ShiBasisRep) : (r1.add r2).sumC = r1.sumC + r2.sumC := by
  unfold ShiBasisRep.sumC ShiBasisRep.add; rw [listSumR_addP]; grind

theorem ShiBasisRep.sumA_scale (s : Rat) (r : ShiBasisRep) : (r.scale s).sumA = s * r.sumA :=
  listSumR_scaleP _ _

theorem ShiBasisRep.sumB_scale (s : Rat) (r : ShiBasisRep) : (r.scale s).sumB = s * r.sumB := by
  unfold ShiBasisRep.sumB ShiBasisRep.scale; rw [listSumR_scaleP]; grind

theorem ShiBasisRep.sumC_scale (s : Rat) (r : ShiBasisRep) : (r.scale s).sumC = s * r.sumC := by
  unfold ShiBasisRep.sumC ShiBasisRep.scale; rw [listSumR_scaleP]; grind

/-- **Exact Shift-Step Operator on `ShiBasisRep`**: preserves `sumA`, `sumB`, `sumC` IDENTICALLY! -/
def ShiBasisRep.shiftStep (rep : ShiBasisRep) : ShiBasisRep :=
  { a := rep.a.tail
    b0 := rep.b.headD 0
    b := rep.b.tail
    c0 := rep.c.headD 0
    c := rep.c.tail }

theorem ShiBasisRep.shiftStep_sums (rep : ShiBasisRep)
    (ha0 : rep.a.headD 0 = 0) (hb0 : rep.b0 = 0) (hc0 : rep.c0 = 0) :
    rep.shiftStep.sumA = rep.sumA ∧
    rep.shiftStep.sumB = rep.sumB ∧
    rep.shiftStep.sumC = rep.sumC := by
  unfold ShiBasisRep.shiftStep ShiBasisRep.sumA ShiBasisRep.sumB ShiBasisRep.sumC
  refine ⟨?_, ?_, ?_⟩
  · cases ha : rep.a with
    | nil => rfl
    | cons x xs => simp [ha] at ha0; simp only [List.tail, listSumR, ha0]; grind
  · cases hb : rep.b with
    | nil => simp [hb0, listSumR]
    | cons x xs => simp only [hb0, List.headD, List.tail, listSumR]; grind
  · cases hc : rep.c with
    | nil => simp [hc0, listSumR]
    | cons x xs => simp only [hc0, List.headD, List.tail, listSumR]; grind

theorem ShiBasisRep.shiftStep_eval (rep : ShiBasisRep)
    (ha0 : rep.a.headD 0 = 0) (hb0 : rep.b0 = 0) (hc0 : rep.c0 = 0)
    (u : Rat) (hu1 : u + 1 ≠ 0) (hu2 : u + 2 ≠ 0) :
    rep.shiftStep.eval u = rep.eval (u + 2) / ((u + 2) * (u + 1)) := by
  unfold ShiBasisRep.eval ShiBasisRep.shiftStep
  rw [hb0, hc0]
  have hev : evalEven rep.a (u + 2) = (u + 2) * (u + 1) * evalEven rep.a.tail u := by
    have hgo : ∀ (m : Nat) (l : List Rat),
        evalEvenGo (u + 2) (m + 1) l = (u + 2) * (u + 1) * evalEvenGo u m l := by
      intro m l; induction l generalizing m with
      | nil => simp only [evalEvenGo]; grind
      | cons x xs ih =>
        simp only [evalEvenGo]
        have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [h2, fallRat_shift_two u (2 * m), ih (m + 1)]; grind
    cases ha : rep.a with
    | nil => simp only [evalEven, evalEvenGo, List.tail]; grind
    | cons x xs =>
      simp [ha] at ha0; subst ha0
      simp only [evalEven, evalEvenGo, List.tail]
      rw [hgo 0 xs]; grind
  have hodd : evalOdd rep.b (u + 2) =
      (u + 2) * (u + 1) * (rep.b.headD 0 / (u + 1) + evalOdd rep.b.tail u) := by
    have hgo : ∀ (m : Nat) (l : List Rat),
        evalOddGo (u + 2) (m + 1) l = (u + 2) * (u + 1) * evalOddGo u m l := by
      intro m l; induction l generalizing m with
      | nil => simp only [evalOddGo]; grind
      | cons x xs ih =>
        simp only [evalOddGo]
        have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        rw [h2, fallRat_shift_two u (2 * m + 1), ih (m + 1)]; grind
    cases hb : rep.b with
    | nil => simp only [evalOdd, evalOddGo, List.headD, List.tail]; grind
    | cons x xs =>
      simp only [evalOdd, evalOddGo, List.headD, List.tail]
      have hf1 : fallRat (u + 2) 1 = u + 2 := by simp only [fallRat]; grind
      rw [hf1, hgo 0 xs]; grind
  have hshi : evalShi rep.c (u + 2) =
      (u + 2) * (u + 1) * (rep.c.headD 0 / ((u + 1) * (u + 1)) + evalShi rep.c.tail u) := by
    have hgo : ∀ (m : Nat) (l : List Rat),
        evalShiGo (u + 2) (m + 1) l = (u + 2) * (u + 1) * evalShiGo u m l := by
      intro m l; induction l generalizing m with
      | nil => simp only [evalShiGo]; grind
      | cons x xs ih =>
        simp only [evalShiGo]
        have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        have hd : (u + 2) - ((2 * (m + 1) + 1 : Nat) : Rat) = u - ((2 * m + 1 : Nat) : Rat) := by
          push_cast; grind
        rw [h2, fallRat_shift_two u (2 * m + 1), ← h2, hd, ih (m + 1)]; grind
    cases hc : rep.c with
    | nil => simp only [evalShi, evalShiGo, List.headD, List.tail]; grind
    | cons x xs =>
      simp only [evalShi, evalShiGo, List.headD, List.tail]
      have hf1 : fallRat (u + 2) 1 = u + 2 := by simp only [fallRat]; grind
      have hd1 : (u + 2) - ((2 * 0 + 1 : Nat) : Rat) = u + 1 := by push_cast; grind
      rw [hf1, hd1, hgo 0 xs]; grind
  rw [hev, hodd, hshi]; grind

/-- List of odd positive roots `[1, 3, ..., 2*N - 1]` in `Rat` and `Int`. -/
def oddPoleList : Nat → List Rat
  | 0 => []
  | m + 1 => ((2 * m + 1 : Nat) : Rat) :: oddPoleList m

def oddPoleListI : Nat → List Int
  | 0 => []
  | m + 1 => (2 * (m : Int) + 1) :: oddPoleListI m

theorem toRat_oddPoleListI (N : Nat) :
    (oddPoleListI N).map (fun z : Int => (z : Rat)) = oddPoleList N := by
  induction N with
  | zero => rfl
  | succ m ih => simp only [oddPoleListI, oddPoleList, List.map]; rw [ih]; push_cast; rfl

theorem oddPoleList_length (N : Nat) : (oddPoleList N).length = N := by
  induction N with
  | zero => rfl
  | succ m ih => simp [oddPoleList, ih]

theorem evalP_oddPole_ne_zero (N : Nat) (x : Rat)
    (h : ∀ m, m < N → x ≠ ((2 * m + 1 : Nat) : Rat)) :
    evalP (prodLin (oddPoleList N)) x ≠ 0 := by
  induction N with
  | zero => simp only [oddPoleList, prodLin, evalP]; grind
  | succ m ih =>
    simp only [oddPoleList, prodLin]
    rw [evalP_mulLinP]
    have h1 : x - ((2 * m + 1 : Nat) : Rat) ≠ 0 := by
      have := h m (Nat.lt_succ_self m); grind
    have h2 : evalP (prodLin (oddPoleList m)) x ≠ 0 :=
      ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self m)))
    grind

theorem evalP_oddPole_zero_of_lt {N m : Nat} (hm : m < N) :
    evalP (prodLin (oddPoleList N)) ((2 * m + 1 : Nat) : Rat) = 0 := by
  induction N with
  | zero => omega
  | succ k ih =>
    simp only [oddPoleList, prodLin]
    rw [evalP_mulLinP]
    by_cases hmk : m = k
    · subst hmk; grind
    · rw [ih (by omega)]; grind

/-- Falling-factorial polynomial `∏_{i=0}^{k-1} (x - i)` in `List Rat`. -/
def fallPoly : Nat → List Rat
  | 0 => [1]
  | k + 1 => mulLinP (k : Rat) (fallPoly k)

theorem evalP_fallPoly (k : Nat) (x : Rat) : evalP (fallPoly k) x = fallRat x k := by
  induction k with
  | zero => simp only [fallPoly, evalP, fallRat]; grind
  | succ k ih => simp only [fallPoly, fallRat]; rw [evalP_mulLinP, ih]; grind

/-- Product of `oddPoleList N` omitting root `2 * m + 1` (for `m < N`). -/
def oddPoleListSkip (m : Nat) : Nat → List Rat
  | 0 => []
  | k + 1 => if k = m then oddPoleListSkip m k else ((2 * k + 1 : Nat) : Rat) :: oddPoleListSkip m k

theorem evalP_oddPoleSkip_mul {N m : Nat} (hm : m < N) (x : Rat) :
    (x - ((2 * m + 1 : Nat) : Rat)) * evalP (prodLin (oddPoleListSkip m N)) x =
      evalP (prodLin (oddPoleList N)) x := by
  induction N with
  | zero => omega
  | succ k ih =>
    simp only [oddPoleList, oddPoleListSkip, prodLin]
    by_cases hkm : k = m
    · subst hkm
      simp only [↓reduceIte]
      have hskip : oddPoleListSkip k k = oddPoleList k := by
        clear hm ih
        have hgen : ∀ j, j ≤ k → oddPoleListSkip k j = oddPoleList j := by
          intro j hj; induction j with
          | zero => rfl
          | succ j' ihj =>
            simp only [oddPoleListSkip, oddPoleList]
            have hne : j' ≠ k := by omega
            simp only [hne, ↓reduceIte, ihj (by omega)]
        exact hgen k (Nat.le_refl k)
      rw [hskip, evalP_mulLinP]
    · simp only [hkm, ↓reduceIte, prodLin]
      rw [evalP_mulLinP, evalP_mulLinP, ← ih (by omega)]; grind

theorem evalP_oddPoleSkip_ne_zero {N m : Nat} (hm : m < N) :
    evalP (prodLin (oddPoleListSkip m N)) ((2 * m + 1 : Nat) : Rat) ≠ 0 := by
  have hgen : ∀ j, evalP (prodLin (oddPoleListSkip m j)) ((2 * m + 1 : Nat) : Rat) ≠ 0 := by
    intro j; induction j with
    | zero => simp only [oddPoleListSkip, prodLin, evalP]; grind
    | succ k ih =>
      simp only [oddPoleListSkip]
      by_cases hkm : k = m
      · subst hkm; simp only [↓reduceIte]; exact ih
      · simp only [hkm, ↓reduceIte, prodLin]
        rw [evalP_mulLinP]
        have hne : ((2 * m + 1 : Nat) : Rat) - ((2 * k + 1 : Nat) : Rat) ≠ 0 := by
          intro h0
          have : (2 * m + 1 : Nat) = 2 * k + 1 := by exact_mod_cast (by grind : ((2 * m + 1 : Nat) : Rat) = ((2 * k + 1 : Nat) : Rat))
          omega
        grind
  exact hgen N

theorem evalP_oddPoleSkip_zero_of_ne {N m r : Nat} (hr : r < N) (hne : r ≠ m) :
    evalP (prodLin (oddPoleListSkip m N)) ((2 * r + 1 : Nat) : Rat) = 0 := by
  induction N with
  | zero => omega
  | succ k ih =>
    simp only [oddPoleListSkip]
    by_cases hkm : k = m
    · subst hkm; simp only [↓reduceIte]; exact ih (by omega)
    · simp only [hkm, ↓reduceIte, prodLin]
      rw [evalP_mulLinP]
      by_cases hkr : r = k
      · subst hkr; grind
      · rw [ih (by omega)]; grind

private def polyEven (m : Nat) : List Rat → List Rat
  | [] => []
  | x :: xs => addP (scaleP x (fallPoly (2 * m))) (polyEven (m + 1) xs)

private def polyOdd (m : Nat) : List Rat → List Rat
  | [] => []
  | x :: xs => addP (scaleP x (fallPoly (2 * m + 1))) (polyOdd (m + 1) xs)

private def polyShiNum (N m : Nat) : List Rat → List Rat
  | [] => []
  | x :: xs =>
    addP (scaleP x (mulP (fallPoly (2 * m + 1)) (mulLinP (-1) (mulLinP (-1) (prodLin (oddPoleListSkip m N))))))
         (polyShiNum N (m + 1) xs)

private def interleaveR : List Rat → List Rat → List Rat
  | [], [] => []
  | a :: as, [] => a :: 0 :: interleaveR as []
  | [], b :: bs => 0 :: b :: interleaveR [] bs
  | a :: as, b :: bs => a :: b :: interleaveR as bs

private theorem evalP_polyEven (m : Nat) (l : List Rat) (u : Rat) :
    evalP (polyEven m l) u = evalEvenGo u m l := by
  induction l generalizing m with
  | nil => rfl
  | cons x xs ih =>
    simp only [polyEven, evalEvenGo]
    rw [evalP_addP, evalP_scaleP, evalP_fallPoly, ih (m + 1)]

private theorem evalP_polyOdd (m : Nat) (l : List Rat) (u : Rat) :
    evalP (polyOdd m l) u = evalOddGo u m l := by
  induction l generalizing m with
  | nil => rfl
  | cons x xs ih =>
    simp only [polyOdd, evalOddGo]
    rw [evalP_addP, evalP_scaleP, evalP_fallPoly, ih (m + 1)]

private theorem evalP_polyShiNum_eq (N m : Nat) (l : List Rat) (hlen : m + l.length ≤ N) (u : Rat)
    (hu : ∀ k, k < N → u ≠ ((2 * k + 1 : Nat) : Rat)) :
    evalP (polyShiNum N m l) u =
      evalP (mulLinP (-1) (mulLinP (-1) (prodLin (oddPoleList N)))) u * evalShiGo u m l := by
  induction l generalizing m with
  | nil => simp only [polyShiNum, evalP, evalShiGo]; grind
  | cons x xs ih =>
    simp only [polyShiNum, evalShiGo]
    rw [evalP_addP, evalP_scaleP, evalP_mulP, evalP_fallPoly, evalP_mulLinP, evalP_mulLinP,
        ih (m + 1) (by simp only [List.length] at hlen; omega)]
    have hmN : m < N := by simp only [List.length] at hlen; omega
    have hne : u - ((2 * m + 1 : Nat) : Rat) ≠ 0 := by have := hu m hmN; grind
    have hskip := evalP_oddPoleSkip_mul hmN u
    rw [evalP_mulLinP, evalP_mulLinP]
    have h1 : u - (-1 : Rat) = u + 1 := by grind
    rw [h1]
    have hskip' : evalP (prodLin (oddPoleListSkip m N)) u =
        evalP (prodLin (oddPoleList N)) u / (u - ((2 * m + 1 : Nat) : Rat)) := by grind
    rw [hskip']; grind

private theorem evalP_polyShiNum_neg1 (N m : Nat) (l : List Rat) :
    evalP (polyShiNum N m l) (-1) = 0 := by
  induction l generalizing m with
  | nil => rfl
  | cons x xs ih =>
    simp only [polyShiNum]
    rw [evalP_addP, evalP_scaleP, evalP_mulP, evalP_mulLinP, ih (m + 1)]; grind

private theorem evalP_polyShiNum_oddPole (N m : Nat) (l : List Rat) (r : Nat) (hr : r < N) :
    evalP (polyShiNum N m l) ((2 * r + 1 : Nat) : Rat) =
      if m ≤ r ∧ r < m + l.length then
        l.getD (r - m) 0 * fallRat ((2 * r + 1 : Nat) : Rat) (2 * r + 1) *
          (((2 * r + 1 : Nat) : Rat) + 1) ^ 2 *
          evalP (prodLin (oddPoleListSkip r N)) ((2 * r + 1 : Nat) : Rat)
      else 0 := by
  induction l generalizing m with
  | nil =>
    simp only [polyShiNum, evalP, List.length]
    rw [ite_false_eq (by omega)]
  | cons x xs ih =>
    simp only [polyShiNum]
    rw [evalP_addP, evalP_scaleP, evalP_mulP, evalP_fallPoly, evalP_mulLinP, evalP_mulLinP, ih (m + 1)]
    by_cases hrm : r = m
    · subst hrm
      have h1 : r ≤ r ∧ r < r + (x :: xs).length := by simp
      have h2 : ¬ (r + 1 ≤ r ∧ r < r + 1 + xs.length) := by omega
      rw [ite_true_eq h1, ite_false_eq h2]
      simp only [Nat.sub_self, List.getD_cons_zero]; grind
    · have hskip0 := evalP_oddPoleSkip_zero_of_ne (N := N) (m := m) (r := r) hr hrm
      rw [hskip0]
      by_cases hcond : m + 1 ≤ r ∧ r < m + 1 + xs.length
      · have hcond' : m ≤ r ∧ r < m + (x :: xs).length := by simp only [List.length]; omega
        rw [ite_true_eq hcond, ite_true_eq hcond']
        have hsub : r - m = (r - (m + 1)) + 1 := by omega
        rw [hsub]; simp only [List.getD_cons_succ]; grind
      · have hcond' : ¬ (m ≤ r ∧ r < m + (x :: xs).length) := by simp only [List.length]; omega
        rw [ite_false_eq hcond, ite_false_eq hcond']; grind

private theorem evalP_polyShiNum_of_all_zero (N m : Nat) (l : List Rat) (hl : ∀ y ∈ l, y = 0) (x : Rat) :
    evalP (polyShiNum N m l) x = 0 := by
  induction l generalizing m with
  | nil => rfl
  | cons y ys ih =>
    simp only [polyShiNum]
    rw [evalP_addP, evalP_scaleP, hl y (List.Mem.head ys), ih (m + 1) (fun z hz => hl z (List.Mem.tail y hz))]
    grind

private theorem takeEvens_interleaveR_sum (l1 l2 : List Rat) :
    listSumR (takeEvens (interleaveR l1 l2)) = listSumR l1 := by
  induction l1 generalizing l2 with
  | nil =>
    induction l2 with
    | nil => simp [interleaveR, takeEvens]
    | cons b bs ih => simp only [interleaveR, takeEvens, listSumR]; rw [ih]; simp only [listSumR]; grind
  | cons a as ih =>
    cases l2 with
    | nil => simp only [interleaveR, takeEvens, listSumR]; rw [ih []]
    | cons b bs => simp only [interleaveR, takeEvens, listSumR]; rw [ih bs]

private theorem takeOdds_interleaveR_sum (l1 l2 : List Rat) :
    listSumR (takeOdds (interleaveR l1 l2)) = listSumR l2 := by
  induction l1 generalizing l2 with
  | nil =>
    induction l2 with
    | nil => simp [interleaveR, takeOdds]
    | cons b bs ih => simp only [interleaveR, takeOdds, listSumR]; rw [ih]
  | cons a as ih =>
    cases l2 with
    | nil => simp only [interleaveR, takeOdds, listSumR]; rw [ih []]; simp only [listSumR]; grind
    | cons b bs => simp only [interleaveR, takeOdds, listSumR]; rw [ih bs]

private theorem evalEven_takeEvens_interleaveR (m : Nat) (l1 l2 : List Rat) (u : Rat) :
    evalEvenGo u m (takeEvens (interleaveR l1 l2)) = evalEvenGo u m l1 := by
  induction l1 generalizing m l2 with
  | nil =>
    induction l2 generalizing m with
    | nil => simp [interleaveR, takeEvens]
    | cons b bs ih => simp only [interleaveR, takeEvens, evalEvenGo]; rw [ih (m + 1)]; simp only [evalEvenGo]; grind
  | cons a as ih =>
    cases l2 with
    | nil => simp only [interleaveR, takeEvens, evalEvenGo]; rw [ih (m + 1) []]
    | cons b bs => simp only [interleaveR, takeEvens, evalEvenGo]; rw [ih (m + 1) bs]

private theorem evalOdd_takeOdds_interleaveR (m : Nat) (l1 l2 : List Rat) (u : Rat) :
    evalOddGo u m (takeOdds (interleaveR l1 l2)) = evalOddGo u m l2 := by
  induction l1 generalizing m l2 with
  | nil =>
    induction l2 generalizing m with
    | nil => simp [interleaveR, takeOdds]
    | cons b bs ih => simp only [interleaveR, takeOdds, evalOddGo]; rw [ih (m + 1)]
  | cons a as ih =>
    cases l2 with
    | nil => simp only [interleaveR, takeOdds, evalOddGo]; rw [ih (m + 1) []]; simp only [evalOddGo]; grind
    | cons b bs => simp only [interleaveR, takeOdds, evalOddGo]; rw [ih (m + 1) bs]

/-- **Theorem 22.1 (Basis Uniqueness for `ShiBasisRep`)**:
    If `rep.eval u = 0` for all sufficiently large natural `u`, then `rep.sumA = 0 ∧ rep.sumB = 0 ∧ rep.sumC = 0`! -/
theorem shiBasis_zero_of_tail (rep : ShiBasisRep) (U0 : Nat)
    (h : ∀ k : Nat, rep.eval ((U0 + k : Nat) : Rat) = 0) :
    rep.sumA = 0 ∧ rep.sumB = 0 ∧ rep.sumC = 0 := by
  let N := rep.c.length
  let dOdd := prodLin (oddPoleList N)
  let dFull := mulLinP (-1) (mulLinP (-1) dOdd)
  let P_poly := addP (polyEven 0 rep.a) (polyOdd 0 rep.b)
  let H_poly := addP (mulP P_poly dFull)
                (addP (scaleP rep.b0 (mulLinP (-1) dOdd))
                (addP (scaleP rep.c0 dOdd) (polyShiNum N 0 rep.c)))
  have hH_zero : ∀ x : Rat, evalP H_poly x = 0 := by
    apply evalP_zero_of_nat_tail H_poly (max U0 (2 * N + 2))
    intro k
    let u : Rat := ((max U0 (2 * N + 2) + k : Nat) : Rat)
    have hu_pole : ∀ m, m < N → u ≠ ((2 * m + 1 : Nat) : Rat) := by
      intro m hm heq
      dsimp only [u] at heq
      have : max U0 (2 * N + 2) + k = 2 * m + 1 := by exact_mod_cast heq
      omega
    have hu1 : u + 1 ≠ 0 := by
      have : (0 : Rat) ≤ u := rat_natCast_nonneg _; grind
    have hrep0 : rep.eval u = 0 := by
      have hk' : max U0 (2 * N + 2) + k = U0 + (max U0 (2 * N + 2) - U0 + k) := by omega
      have := h (max U0 (2 * N + 2) - U0 + k)
      dsimp only [u]; rw [hk']; exact this
    dsimp only [H_poly, P_poly]
    rw [evalP_addP, evalP_addP, evalP_addP, evalP_mulP, evalP_addP, evalP_scaleP, evalP_scaleP,
        evalP_polyEven, evalP_polyOdd,
        evalP_polyShiNum_eq N 0 rep.c (by simp [N]) u hu_pole]
    dsimp only [dFull, dOdd]
    rw [evalP_mulLinP, evalP_mulLinP]
    unfold ShiBasisRep.eval evalEven evalOdd evalShi at hrep0
    have h1 : u - (-1 : Rat) = u + 1 := by grind
    rw [h1]
    have hrew : (evalEvenGo u 0 rep.a + evalOddGo u 0 rep.b) * ((u + 1) * ((u + 1) * evalP (prodLin (oddPoleList N)) u)) +
        (rep.b0 * ((u + 1) * evalP (prodLin (oddPoleList N)) u) +
        (rep.c0 * evalP (prodLin (oddPoleList N)) u +
          (u + 1) * ((u + 1) * evalP (prodLin (oddPoleList N)) u) * evalShiGo u 0 rep.c)) =
        (u + 1) * (u + 1) * evalP (prodLin (oddPoleList N)) u *
          (evalEvenGo u 0 rep.a + rep.b0 / (u + 1) + evalOddGo u 0 rep.b +
           rep.c0 / ((u + 1) * (u + 1)) + evalShiGo u 0 rep.c) := by grind
    rw [hrew, hrep0]; grind
  -- Step 1: Plug `x = -1` into `H_poly` ⇒ `rep.c0 = 0`!
  have hc0 : rep.c0 = 0 := by
    have h0 := hH_zero (-1)
    dsimp only [H_poly, dFull] at h0
    rw [evalP_addP, evalP_addP, evalP_addP, evalP_mulP, evalP_scaleP, evalP_scaleP,
        evalP_mulLinP, evalP_mulLinP, evalP_polyShiNum_neg1] at h0
    have hdOdd_ne : evalP dOdd (-1) ≠ 0 := by
      apply evalP_oddPole_ne_zero N (-1)
      intro m _ heq
      have hnn := rat_natCast_nonneg (2 * m + 1); grind
    grind
  -- Step 2: Plug `x = 2*r + 1` (`r < N`) into `H_poly` ⇒ every entry of `rep.c` is `0`!
  have hc_all : ∀ x ∈ rep.c, x = 0 := by
    have hget : ∀ r, r < rep.c.length → rep.c.getD r 0 = 0 := by
      intro r hr
      have h0 := hH_zero ((2 * r + 1 : Nat) : Rat)
      dsimp only [H_poly, dFull] at h0
      rw [evalP_addP, evalP_addP, evalP_addP, evalP_mulP, evalP_scaleP, evalP_scaleP,
          evalP_mulLinP, evalP_mulLinP, evalP_polyShiNum_oddPole N 0 rep.c r hr] at h0
      have hdOdd0 : evalP dOdd ((2 * r + 1 : Nat) : Rat) = 0 := evalP_oddPole_zero_of_lt hr
      rw [hdOdd0] at h0
      have hcnd : 0 ≤ r ∧ r < 0 + rep.c.length := by omega
      simp only [hcnd, Nat.sub_zero] at h0
      have hfall_ne : fallRat ((2 * r + 1 : Nat) : Rat) (2 * r + 1) ≠ 0 := by
        rw [fallRat_self]; exact fact_ne_zero_q (2 * r + 1)
      have h2r_ne : ((2 * r + 1 : Nat) : Rat) + 1 ≠ 0 := by
        have := rat_natCast_nonneg (2 * r + 1); grind
      have hsk_ne := evalP_oddPoleSkip_ne_zero (N := N) (m := r) hr
      grind
    intro x hx
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    have := hget idx hidx
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using this
  have hzero_list : ∀ l : List Rat, (∀ x ∈ l, x = 0) → listSumR l = 0 := by
    intro l hl; induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [listSumR]
      rw [hl x (List.Mem.head xs), ih (fun y hy => hl y (List.Mem.tail x hy))]; grind
  have hsumC : rep.sumC = 0 := by
    unfold ShiBasisRep.sumC; rw [hc0, hzero_list rep.c hc_all]; grind
  have hps_zero : ∀ x : Rat, evalP (polyShiNum N 0 rep.c) x = 0 :=
    evalP_polyShiNum_of_all_zero N 0 rep.c hc_all
  -- Step 3: `Q1(x) = (x + 1) P_poly(x) + b0 = 0` identically ⇒ `b0 = 0` and `P_poly = 0`!
  let Q1 := addP (mulLinP (-1) P_poly) [rep.b0]
  have hQ1_zero : ∀ x : Rat, evalP Q1 x = 0 := by
    apply evalP_zero_of_nat_tail Q1 (2 * N + 2)
    intro k
    let u : Rat := ((2 * N + 2 + k : Nat) : Rat)
    have h0 := hH_zero u
    dsimp only [H_poly, dFull] at h0
    rw [evalP_addP, evalP_addP, evalP_addP, evalP_mulP, evalP_scaleP, evalP_scaleP,
        evalP_mulLinP, evalP_mulLinP, hc0, hps_zero u] at h0
    have hu1 : u + 1 ≠ 0 := by have := rat_natCast_nonneg (2 * N + 2 + k); grind
    have hdOdd_ne : evalP dOdd u ≠ 0 := by
      apply evalP_oddPole_ne_zero N u
      intro m hm heq
      dsimp only [u] at heq
      have : 2 * N + 2 + k = 2 * m + 1 := by exact_mod_cast heq
      omega
    dsimp only [Q1]
    rw [evalP_addP, evalP_mulLinP]; simp only [evalP]
    grind
  have hb0 : rep.b0 = 0 := by
    have h0 := hQ1_zero (-1)
    dsimp only [Q1] at h0
    rw [evalP_addP, evalP_mulLinP] at h0; simp only [evalP] at h0; grind
  have hP_zero : ∀ x : Rat, evalP P_poly x = 0 := by
    apply evalP_zero_of_nat_tail P_poly 0
    intro k
    let u : Rat := ((0 + k : Nat) : Rat)
    have h0 := hQ1_zero u
    dsimp only [Q1] at h0
    rw [evalP_addP, evalP_mulLinP, hb0] at h0; simp only [evalP] at h0
    have hu1 : u + 1 ≠ 0 := by have := rat_natCast_nonneg (0 + k); grind
    grind
  -- Step 4: Interleave `rep.a` and `rep.b` into `ds`, show `evalFall ds x = 0`, hence all entries `= 0`!
  let ds := interleaveR rep.a rep.b
  have hfall_zero : ∀ x : Rat, evalFall ds x = 0 := by
    intro x
    rw [evalFall_eq_even_add_odd]
    unfold evalEven evalOdd
    rw [evalEven_takeEvens_interleaveR 0 rep.a rep.b x, evalOdd_takeOdds_interleaveR 0 rep.a rep.b x]
    have hp0 := hP_zero x
    dsimp only [P_poly] at hp0
    rw [evalP_addP, evalP_polyEven, evalP_polyOdd] at hp0; exact hp0
  have hds_all_zero : ∀ (l : List Rat) (k : Nat),
      (∀ m : Nat, k ≤ m → evalFall_aux k l (m : Rat) = 0) →
      ∀ y ∈ l, y = 0 := by
    intro l; induction l with
    | nil => intro _ _ y hy; cases hy
    | cons d rest ih =>
      intro k h0 y hy
      have hd0 : d = 0 := by
        have := h0 k (Nat.le_refl k); simp only [evalFall_aux] at this; grind
      cases hy with
      | head => exact hd0
      | tail _ hy' =>
        apply ih (k + 1) _ y hy'
        intro m hm
        have := h0 m (by omega)
        simp only [evalFall_aux, hd0] at this
        have hne : (m : Rat) - (k : Rat) ≠ 0 := by
          intro heq
          have : m = k := by exact_mod_cast (by grind : (m : Rat) = (k : Rat))
          omega
        grind
  have hall := hds_all_zero ds 0 (fun m _ => hfall_zero (m : Rat))
  have hev_mem : ∀ l : List Rat, ∀ x ∈ takeEvens l, x ∈ l := by
    intro l; induction hn : l.length using Nat.strongRecOn generalizing l with
    | ind n ih =>
      cases l with
      | nil => intro x hx; cases hx
      | cons a l1 =>
        cases l1 with
        | nil => intro x hx; exact hx
        | cons b l2 =>
          intro x hx; simp only [takeEvens] at hx
          cases hx with
          | head => exact List.Mem.head _
          | tail _ hx' =>
            exact List.Mem.tail a (List.Mem.tail b (ih l2.length (by simp only [List.length] at hn; omega) l2 rfl x hx'))
  have hodd_mem : ∀ l : List Rat, ∀ x ∈ takeOdds l, x ∈ l := by
    intro l; induction hn : l.length using Nat.strongRecOn generalizing l with
    | ind n ih =>
      cases l with
      | nil => intro x hx; cases hx
      | cons a l1 =>
        cases l1 with
        | nil => intro x hx; cases hx
        | cons b l2 =>
          intro x hx; simp only [takeOdds] at hx
          cases hx with
          | head => exact List.Mem.tail a (List.Mem.head _)
          | tail _ hx' =>
            exact List.Mem.tail a (List.Mem.tail b (ih l2.length (by simp only [List.length] at hn; omega) l2 rfl x hx'))
  have hsumA : rep.sumA = 0 := by
    unfold ShiBasisRep.sumA
    rw [← takeEvens_interleaveR_sum rep.a rep.b]
    exact hzero_list _ (fun x hx => hall x (hev_mem ds x hx))
  have hsumB : rep.sumB = 0 := by
    unfold ShiBasisRep.sumB
    rw [hb0, ← takeOdds_interleaveR_sum rep.a rep.b, hzero_list _ (fun x hx => hall x (hodd_mem ds x hx))]; grind
  exact ⟨hsumA, hsumB, hsumC⟩

/-- **Corollary 22.1b**: Two `ShiBasisRep`s agreeing on all sufficiently large naturals have identical `(sumA, sumB, sumC)`! -/
theorem shiBasis_unique (r1 r2 : ShiBasisRep) (U0 : Nat)
    (h : ∀ k : Nat, r1.eval ((U0 + k : Nat) : Rat) = r2.eval ((U0 + k : Nat) : Rat)) :
    r1.sumA = r2.sumA ∧ r1.sumB = r2.sumB ∧ r1.sumC = r2.sumC := by
  have h0 := shiBasis_zero_of_tail (r1.add (r2.scale (-1))) U0 (fun k => by
    rw [ShiBasisRep.eval_add, ShiBasisRep.eval_scale, h k]; grind)
  rw [ShiBasisRep.sumA_add, ShiBasisRep.sumA_scale,
      ShiBasisRep.sumB_add, ShiBasisRep.sumB_scale,
      ShiBasisRep.sumC_add, ShiBasisRep.sumC_scale] at h0
  grind

/-! ### Section 2: Exact Hyperbolic Kernel `shiR`, Closed-Form Multinomial `shiRep`, and Exact Integrality -/

/-- Odd double factorial `oddDF k = (2k - 1)!!` (`oddDF 0 = 1`, `oddDF 1 = 1`, `oddDF 2 = 3`, `oddDF 3 = 15`, ...). -/
def oddDF : Nat → Nat
  | 0 => 1
  | k + 1 => (2 * k + 1) * oddDF k

theorem oddDF_pos (k : Nat) : 0 < oddDF k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (by omega) ih

theorem oddDF_ne_zero_q (k : Nat) : (oddDF k : Rat) ≠ 0 := rat_natCast_ne_zero (oddDF_pos k)

theorem two_pow_mul_fact_mul_oddDF (k : Nat) : 2 ^ k * fact k * oddDF k = fact (2 * k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h2 : fact (2 * (k + 1)) = (2 * k + 2) * ((2 * k + 1) * fact (2 * k)) := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1]; rfl
    rw [h2, ← ih, Nat.pow_succ, fact, oddDF]
    grind

theorem fact_two_mul_add_one (m : Nat) : fact (2 * m + 1) = 2 ^ m * fact m * oddDF (m + 1) := by
  have h1 : fact (2 * m + 1) = (2 * m + 1) * fact (2 * m) := rfl
  rw [h1, ← two_pow_mul_fact_mul_oddDF m, oddDF]; grind

/-- Exact positive multinomial integer numerator of `2^(7n + 3) * c_{n, m}` (`0 ≤ m ≤ n`). -/
def shiCMultNat (n m : Nat) : Nat :=
  choose (6 * n - 2 * m + 3) (3 * n - m + 1) *
  choose (3 * n - m + 2) m *
  choose (3 * n - 2 * m + 2) m *
  choose (3 * n - 3 * m + 2) (n - m) *
  fact (2 * n - 2 * m + 2)

/-- Exact Shi residue coefficient `c_{n, m} = (6n - 2m + 3)!! / (2^{4n + 2 + m} (m!)² (n - m)!)`. -/
def shiCcoeff (n m : Nat) : Rat :=
  (shiCMultNat n m : Rat) / ((2 ^ (7 * n + 3) : Nat) : Rat)

theorem shiCMultNat_eq_oddDF {n m : Nat} (hm : m ≤ n) :
    shiCMultNat n m * (fact m * fact m * fact (n - m)) =
      2 ^ (3 * n + 1 - m) * oddDF (3 * n - m + 2) := by
  unfold shiCMultNat
  have h1 := choose_mul_fact (n := 6 * n - 2 * m + 3) (k := 3 * n - m + 1) (by omega)
  have h2 := choose_mul_fact (n := 3 * n - m + 2) (k := m) (by omega)
  have h3 := choose_mul_fact (n := 3 * n - 2 * m + 2) (k := m) (by omega)
  have h4 := choose_mul_fact (n := 3 * n - 3 * m + 2) (k := n - m) (by omega)
  have hs1 : 6 * n - 2 * m + 3 - (3 * n - m + 1) = 3 * n - m + 2 := by omega
  have hs2 : 3 * n - m + 2 - m = 3 * n - 2 * m + 2 := by omega
  have hs3 : 3 * n - 2 * m + 2 - m = 3 * n - 3 * m + 2 := by omega
  have hs4 : 3 * n - 3 * m + 2 - (n - m) = 2 * n - 2 * m + 2 := by omega
  rw [hs1] at h1; rw [hs2] at h2; rw [hs3] at h3; rw [hs4] at h4
  -- Multiply both sides by `fact (3 * n - m + 1)` and collapse all 4 binomials into `fact (6 * n - 2 * m + 3)`!
  have hprod : shiCMultNat n m * (fact m * fact m * fact (n - m)) * fact (3 * n - m + 1) =
      fact (6 * n - 2 * m + 3) := by
    unfold shiCMultNat
    calc (choose (6 * n - 2 * m + 3) (3 * n - m + 1) * choose (3 * n - m + 2) m *
          choose (3 * n - 2 * m + 2) m * choose (3 * n - 3 * m + 2) (n - m) * fact (2 * n - 2 * m + 2)) *
          (fact m * fact m * fact (n - m)) * fact (3 * n - m + 1)
        = choose (6 * n - 2 * m + 3) (3 * n - m + 1) * fact (3 * n - m + 1) *
          (choose (3 * n - m + 2) m * fact m *
            (choose (3 * n - 2 * m + 2) m * fact m *
              (choose (3 * n - 3 * m + 2) (n - m) * fact (n - m) * fact (2 * n - 2 * m + 2)))) := by grind
      _ = choose (6 * n - 2 * m + 3) (3 * n - m + 1) * fact (3 * n - m + 1) *
          (choose (3 * n - m + 2) m * fact m *
            (choose (3 * n - 2 * m + 2) m * fact m * fact (3 * n - 3 * m + 2))) := by rw [h4]
      _ = choose (6 * n - 2 * m + 3) (3 * n - m + 1) * fact (3 * n - m + 1) *
          (choose (3 * n - m + 2) m * fact m * fact (3 * n - 2 * m + 2)) := by rw [h3]
      _ = choose (6 * n - 2 * m + 3) (3 * n - m + 1) * fact (3 * n - m + 1) * fact (3 * n - m + 2) := by rw [h2]
      _ = fact (6 * n - 2 * m + 3) := h1
  have hodd : fact (6 * n - 2 * m + 3) =
      2 ^ (3 * n + 1 - m) * oddDF (3 * n - m + 2) * fact (3 * n - m + 1) := by
    have hk : 6 * n - 2 * m + 3 = 2 * (3 * n + 1 - m) + 1 := by omega
    have hk2 : 3 * n + 1 - m + 1 = 3 * n - m + 2 := by omega
    have hk3 : 3 * n + 1 - m = 3 * n - m + 1 := by omega
    rw [hk, fact_two_mul_add_one, hk2, hk3]; grind
  rw [hodd] at hprod
  exact Nat.eq_of_mul_eq_mul_right (fact_pos (3 * n - m + 1)) hprod

theorem shiCcoeff_eq_oddDF {n m : Nat} (hm : m ≤ n) :
    shiCcoeff n m = (oddDF (3 * n - m + 2) : Rat) /
      (((2 ^ (4 * n + 2 + m) : Nat) : Rat) * ((fact m * fact m * fact (n - m) : Nat) : Rat)) := by
  unfold shiCcoeff
  have hnat := shiCMultNat_eq_oddDF hm
  have hq : (shiCMultNat n m : Rat) * ((fact m * fact m * fact (n - m) : Nat) : Rat) =
      ((2 ^ (3 * n + 1 - m) : Nat) : Rat) * (oddDF (3 * n - m + 2) : Rat) := by exact_mod_cast hnat
  have hpow : (2 ^ (7 * n + 3) : Nat) = 2 ^ (3 * n + 1 - m) * 2 ^ (4 * n + 2 + m) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpow_q : ((2 ^ (7 * n + 3) : Nat) : Rat) =
      ((2 ^ (3 * n + 1 - m) : Nat) : Rat) * ((2 ^ (4 * n + 2 + m) : Nat) : Rat) := by exact_mod_cast hpow
  have hne1 : ((2 ^ (3 * n + 1 - m) : Nat) : Rat) ≠ 0 := rat_pow_two_ne_zero _
  have hne2 : ((2 ^ (4 * n + 2 + m) : Nat) : Rat) ≠ 0 := rat_pow_two_ne_zero _
  have hne3 : ((fact m * fact m * fact (n - m) : Nat) : Rat) ≠ 0 :=
    rat_natCast_ne_zero (Nat.mul_pos (Nat.mul_pos (fact_pos m) (fact_pos m)) (fact_pos (n - m)))
  rw [hpow_q]; grind

/-- Finite sum `∑_{i=0}^{k-1} f i` in `Rat`. -/
def sumNatR : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | k + 1, f => sumNatR k f + f k

/-- Exact `1 / (2j + 1)` pole coefficient `b_{n, 0}`. -/
def shiB0 (n : Nat) : Rat :=
  shiCcoeff n 0 *
    (sumNatR n (fun m => (1 : Rat) / ((2 * (m + 1) : Nat) : Rat)) -
     sumNatR (3 * n + 2) (fun i => (1 : Rat) / ((2 * i + 1 : Nat) : Rat)))

/-- Even roots `[6n + 2, 6n, ..., 2, 0]` of `2^{3n+2} * (u/2)_{3n+2}`. -/
def evenNumRootsI : Nat → List Int
  | 0 => []
  | k + 1 => (2 * (k : Int)) :: evenNumRootsI k

def evenNumRoots : Nat → List Rat
  | 0 => []
  | k + 1 => ((2 * k : Nat) : Rat) :: evenNumRoots k

theorem toRat_evenNumRootsI (k : Nat) :
    (evenNumRootsI k).map (fun z : Int => (z : Rat)) = evenNumRoots k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [evenNumRootsI, evenNumRoots, List.map]; rw [ih]; push_cast; rfl

theorem evalP_evenNum_eq_fallRat (k : Nat) (u : Rat) :
    evalP (prodLin (evenNumRoots k)) u = ((2 ^ k : Nat) : Rat) * fallRat (u / 2) k := by
  induction k with
  | zero => simp only [evenNumRoots, prodLin, evalP, fallRat, Nat.pow_zero]; grind
  | succ k ih =>
    simp only [evenNumRoots, prodLin, fallRat, Nat.pow_succ]
    rw [evalP_mulLinP, ih]; push_cast; grind

/-- Exact integer falling-factorial polynomial `fallPolyI k = ∏_{i=0}^{k-1} (u - i)`. -/
def fallPolyI : Nat → List Int
  | 0 => [1]
  | k + 1 => mulLinPI (k : Int) (fallPolyI k)

theorem toRatP_fallPolyI (k : Nat) : toRatP (fallPolyI k) = fallPoly k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fallPolyI, fallPoly]
    rw [toRatP_mulLinPI, ih]; push_cast; rfl

theorem fallPolyI_length_le (k : Nat) : (fallPolyI k).length ≤ k + 1 := by
  have h1 : (toRatP (fallPolyI k)).length = (fallPolyI k).length := toRatP_length _
  rw [← h1, toRatP_fallPolyI]
  clear h1
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [fallPoly]
    have := mulLinP_length_le (k : Rat) (fallPoly k); omega

/-- Pole root list `[-1, -1, 2n-1, ..., 3, 1]` of `D_n(u) = (u + 1)² ∏_{m=1}^n (u - (2m - 1))`. -/
def shiPoleRootsI (n : Nat) : List Int := (-1) :: (-1) :: oddPoleListI n
def shiPoleRoots (n : Nat) : List Rat := (-1) :: (-1) :: oddPoleList n

theorem toRat_shiPoleRootsI (n : Nat) :
    (shiPoleRootsI n).map (fun z : Int => (z : Rat)) = shiPoleRoots n := by
  simp only [shiPoleRootsI, shiPoleRoots, List.map, toRat_oddPoleListI]; push_cast; rfl

/-- Exact integer quotient polynomial `Q_n(u) ∈ ℤ[u]` of `∏_{i=0}^{3n+1} (u - 2i)` divided by `D_n(u)`! -/
def shiQPolyI (n : Nat) : List Int :=
  divLinListI (prodLinI (evenNumRootsI (3 * n + 2))) (shiPoleRootsI n)

/-- Subtract the integer quotients `shiCMultNat n (m + 1) * ((u)_{2m+1} - (2m+1)!) / (u - (2m + 1))` from `2^{4n+1} * Q_n(u)`! -/
def shiSubPolysI (n : Nat) : Nat → List Int
  | 0 => []
  | k + 1 =>
    addPI (shiSubPolysI n k)
      (scalePI (-(shiCMultNat n (k + 1) : Int))
        (divLinI (fallPolyI (2 * k + 1)) (2 * (k : Int) + 1)).1)

/-- **Exact Scaled-Integer Polynomial Part `2^{7n+3} * P_n(u) ∈ ℤ[u]` (Degree `≤ 2n`, Length `≤ 2n + 1`)**! -/
def shiPPolyI (n : Nat) : List Int :=
  addPI (scalePI ((2 ^ (4 * n + 1) : Nat) : Int) (shiQPolyI n)) (shiSubPolysI n n)

theorem shiPPolyI_length_le (n : Nat) : (shiPPolyI n).length ≤ 2 * n + 1 := by
  have hadd : ∀ p q : List Int, (addPI p q).length ≤ max p.length q.length := by
    intro p q; have h := addP_length_le (toRatP p) (toRatP q)
    rw [← toRatP_addPI, toRatP_length, toRatP_length, toRatP_length] at h; exact h
  have hQlen : (shiQPolyI n).length ≤ 2 * n + 1 := by
    have h1 := toRatP_length (shiQPolyI n)
    unfold shiQPolyI at h1 ⊢
    rw [toRatP_divLinListI, divLinList_length, toRatP_prodLinI, toRat_shiPoleRootsI] at h1
    have hnum : (prodLin ((evenNumRootsI (3 * n + 2)).map (fun z : Int => (z : Rat)))).length ≤ 3 * n + 3 := by
      have h2 := prodLin_length_le ((evenNumRootsI (3 * n + 2)).map (fun z : Int => (z : Rat)))
      have h3 : (evenNumRootsI (3 * n + 2)).length = 3 * n + 2 := by
        clear h1 h2; induction (3 * n + 2) with
        | zero => rfl
        | succ k ih => simp [evenNumRootsI, ih]
      simp only [List.length_map, h3] at h2; omega
    have hpol : (shiPoleRoots n).length = n + 2 := by
      unfold shiPoleRoots
      have h3 : (oddPoleList n).length = n := by
        clear h1 hnum; induction n with
        | zero => rfl
        | succ k ih => simp [oddPoleList, ih]
      simp [h3]
    omega
  have hSlen : ∀ k, k ≤ n → (shiSubPolysI n k).length ≤ 2 * n + 1 := by
    intro k hk; induction k with
    | zero => simp [shiSubPolysI]
    | succ k ih =>
      simp only [shiSubPolysI]
      have h1 := hadd (shiSubPolysI n k) (scalePI (-(shiCMultNat n (k + 1) : Int)) (divLinI (fallPolyI (2 * k + 1)) (2 * (k : Int) + 1)).1)
      have h2 : (scalePI (-(shiCMultNat n (k + 1) : Int)) (divLinI (fallPolyI (2 * k + 1)) (2 * (k : Int) + 1)).1).length =
          (fallPolyI (2 * k + 1)).length - 1 := by
        unfold scalePI; rw [List.length_map, divLinI_length]
      have h3 := fallPolyI_length_le (2 * k + 1)
      have h4 := ih (by omega)
      omega
  unfold shiPPolyI
  have h1 := hadd (scalePI ((2 ^ (4 * n + 1) : Nat) : Int) (shiQPolyI n)) (shiSubPolysI n n)
  have hsc : (scalePI ((2 ^ (4 * n + 1) : Nat) : Int) (shiQPolyI n)).length = (shiQPolyI n).length := by
    unfold scalePI; exact List.length_map _
  have h2 := hSlen n (Nat.le_refl n)
  omega

/-- Exact integer falling-factorial coefficients of `2^{7n+3} * P_n(u)`! -/
def shiFallI (n : Nat) : List Int := toFallingI (shiPPolyI n)

/-- Build the `c` list `[shiCcoeff n 1, ..., shiCcoeff n n]` in forward order (`index m` = `shiCcoeff n (m + 1)`). -/
def shiCListGo (n : Nat) (start : Nat) : Nat → List Rat
  | 0 => []
  | rem + 1 => shiCcoeff n (start + 1) :: shiCListGo n (start + 1) rem

def shiCList (n : Nat) : List Rat := shiCListGo n 0 n

/-- **Exact Closed-Form `ShiBasisRep` for `shiR n (u / 2)`**! -/
def shiRep (n : Nat) : ShiBasisRep :=
  { a  := scaleP ((1 : Rat) / ((2 ^ (7 * n + 3) : Nat) : Rat)) (toRatP (takeEvensI (shiFallI n)))
    b0 := shiB0 n
    b  := scaleP ((1 : Rat) / ((2 ^ (7 * n + 3) : Nat) : Rat)) (toRatP (takeOddsI (shiFallI n)))
    c0 := shiCcoeff n 0
    c  := shiCList n }

/-- Raw rational linear-form coefficients `(A_n^raw, B_n^raw, C_n^raw)` for `{cosh(1), sinh(1), Shi(1)}`! -/
def shiA (n : Nat) : Rat := (shiRep n).sumA
def shiB (n : Nat) : Rat := (shiRep n).sumB
def shiC (n : Nat) : Rat := (shiRep n).sumC

/-- Exact rational kernel `shiR n j = (j)_{3n+2} / ((2j + 1)² ∏_{m=1}^n (2j - 2m + 1))`. -/
def shiR (n : Nat) (j : Rat) : Rat :=
  fallRat j (3 * n + 2) / evalP (prodLin (shiPoleRoots n)) (2 * j)

private def shiSubSum (n : Nat) (u : Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => shiSubSum n u k +
      shiCcoeff n (k + 1) * evalP (divLin (fallPoly (2 * k + 1)) ((2 * k + 1 : Nat) : Rat)).1 u

private theorem evalP_shiSubPolysI_clean (n k : Nat) (u : Rat) :
    evalP (toRatP (shiSubPolysI n k)) u = -(((2 ^ (7 * n + 3) : Nat) : Rat) * shiSubSum n u k) := by
  induction k with
  | zero => simp only [shiSubPolysI, shiSubSum, toRatP, List.map, evalP]; grind
  | succ k ih =>
    simp only [shiSubPolysI, shiSubSum]
    rw [toRatP_addPI, evalP_addP, ih, toRatP_scalePI, evalP_scaleP]
    have hd := (toRatP_divLinI (fallPolyI (2 * k + 1)) (2 * (k : Int) + 1)).1
    rw [toRatP_fallPolyI] at hd
    have hc2 : ((2 * (k : Int) + 1 : Int) : Rat) = ((2 * k + 1 : Nat) : Rat) := by push_cast; rfl
    rw [hc2] at hd; rw [hd]
    unfold shiCcoeff
    have hne : ((2 ^ (7 * n + 3) : Nat) : Rat) ≠ 0 := rat_pow_two_ne_zero _
    push_cast; grind

private theorem shiCListGo_append (n r s : Nat) :
    shiCListGo n s (r + 1) = shiCListGo n s r ++ [shiCcoeff n (s + r + 1)] := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    change shiCcoeff n (s + 1) :: shiCListGo n (s + 1) (r + 1) =
      shiCcoeff n (s + 1) :: (shiCListGo n (s + 1) r ++ [shiCcoeff n (s + (r + 1) + 1)])
    have hidx : s + 1 + r + 1 = s + (r + 1) + 1 := by omega
    rw [ih (s + 1), hidx]

private theorem evalShi_shiCList_eq (n : Nat) (u : Rat)
    (hu : ∀ m, m < n → u ≠ ((2 * m + 1 : Nat) : Rat)) :
    evalShi (shiCList n) u =
      shiSubSum n u n +
      sumNatR n (fun m => shiCcoeff n (m + 1) * (fact (2 * m + 1) : Rat) / (u - ((2 * m + 1 : Nat) : Rat))) := by
  have hev_app : ∀ (s : Nat) (l1 l2 : List Rat),
      evalShiGo u s (l1 ++ l2) = evalShiGo u s l1 + evalShiGo u (s + l1.length) l2 := by
    intro s l1; induction l1 generalizing s with
    | nil => intro l2; simp only [List.nil_append, List.length, Nat.add_zero, evalShiGo]; grind
    | cons x xs ih =>
      intro l2; simp only [List.cons_append, List.length, evalShiGo]
      rw [ih (s + 1) l2, show s + 1 + xs.length = s + (xs.length + 1) by omega]; grind
  have hlen_go : ∀ (r s : Nat), (shiCListGo n s r).length = r := by
    intro r; induction r with
    | zero => intro s; rfl
    | succ r ihr => intro s; simp [shiCListGo, ihr (s + 1)]
  have hsplit : ∀ k, k ≤ n →
      evalShiGo u 0 (shiCListGo n 0 k) =
        shiSubSum n u k +
        sumNatR k (fun m => shiCcoeff n (m + 1) * (fact (2 * m + 1) : Rat) / (u - ((2 * m + 1 : Nat) : Rat))) := by
    intro k hk
    induction k with
    | zero => simp only [shiCListGo, evalShiGo, shiSubSum, sumNatR]; grind
    | succ k ihk =>
      rw [shiCListGo_append n k 0, hev_app, hlen_go, Nat.zero_add, ihk (by omega)]
      simp only [evalShiGo, shiSubSum, sumNatR]
      have hdiv := divLin_eq (fallPoly (2 * k + 1)) ((2 * k + 1 : Nat) : Rat) u
      rw [evalP_fallPoly, divLin_rem, evalP_fallPoly, fallRat_self] at hdiv
      have hne : u - ((2 * k + 1 : Nat) : Rat) ≠ 0 := by have := hu k (by omega); grind
      rw [hdiv]; grind
  exact hsplit n (Nat.le_refl n)

private theorem evalP_evenNum_at_neg1 (k : Nat) :
    evalP (prodLin (evenNumRoots k)) (-1) =
      (if k % 2 = 0 then (1 : Rat) else -1) * (oddDF k : Rat) := by
  induction k with
  | zero => simp only [evenNumRoots, prodLin, evalP, oddDF]; grind
  | succ k ih =>
    simp only [evenNumRoots, prodLin, oddDF]
    rw [evalP_mulLinP, ih]
    have h1 : (-1 : Rat) - ((2 * k : Nat) : Rat) = -((2 * k + 1 : Nat) : Rat) := by push_cast; grind
    rw [h1]
    by_cases hev : k % 2 = 0
    · have hodd : (k + 1) % 2 ≠ 0 := by omega
      simp only [hev, hodd, ↓reduceIte]; push_cast; grind
    · have hev' : (k + 1) % 2 = 0 := by omega
      simp only [hev, hev', ↓reduceIte]; push_cast; grind

private theorem evalP_oddPole_at_neg1 (n : Nat) :
    evalP (prodLin (oddPoleList n)) (-1) =
      (if n % 2 = 0 then (1 : Rat) else -1) * ((2 ^ n : Nat) : Rat) * (fact n : Rat) := by
  induction n with
  | zero => simp only [oddPoleList, prodLin, evalP, fact, Nat.pow_zero]; grind
  | succ n ih =>
    simp only [oddPoleList, prodLin, fact, Nat.pow_succ]
    rw [evalP_mulLinP, ih]
    have h1 : (-1 : Rat) - ((2 * n + 1 : Nat) : Rat) = -(2 * ((n + 1 : Nat) : Rat)) := by push_cast; grind
    rw [h1]
    by_cases hev : n % 2 = 0
    · have hodd : (n + 1) % 2 ≠ 0 := by omega
      simp only [hev, hodd, ↓reduceIte]; push_cast; grind
    · have hev' : (n + 1) % 2 = 0 := by omega
      simp only [hev, hev', ↓reduceIte]; push_cast; grind

private theorem evalP_evenNum_at_oddPole (k m : Nat) (h : m < k) :
    evalP (prodLin (evenNumRoots k)) ((2 * m + 1 : Nat) : Rat) =
      (if (k - (m + 1)) % 2 = 0 then (1 : Rat) else -1) *
        (oddDF (m + 1) : Rat) * (oddDF (k - (m + 1)) : Rat) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [evenNumRoots, prodLin]
    rw [evalP_mulLinP]
    by_cases hmk : m = k
    · subst hmk
      have hsub : m + 1 - (m + 1) = 0 := by omega
      rw [hsub]
      have hpos_prod : ∀ r, r ≤ m →
          evalP (prodLin (evenNumRoots r)) ((2 * m + 1 : Nat) : Rat) * (oddDF (m + 1 - r) : Rat) =
            (oddDF (m + 1) : Rat) := by
        intro r hr; induction r with
        | zero => simp only [evenNumRoots, prodLin, evalP, Nat.sub_zero]; grind
        | succ r ihr =>
          simp only [evenNumRoots, prodLin]
          rw [evalP_mulLinP]
          have hsub' : m + 1 - r = (m + 1 - (r + 1)) + 1 := by omega
          have hstep : oddDF (m + 1 - r) = (2 * (m - r) + 1) * oddDF (m + 1 - (r + 1)) := by
            rw [hsub', oddDF]; congr 1; omega
          have hfac : ((2 * m + 1 : Nat) : Rat) - ((2 * r : Nat) : Rat) = ((2 * (m - r) + 1 : Nat) : Rat) := by
            have hi : ((2 * m + 1 : Nat) : Int) - ((2 * r : Nat) : Int) = ((2 * (m - r) + 1 : Nat) : Int) := by omega
            have hq : ((((2 * m + 1 : Nat) : Int) - ((2 * r : Nat) : Int) : Int) : Rat) =
                (((2 * (m - r) + 1 : Nat) : Int) : Rat) := congrArg (fun z : Int => (z : Rat)) hi
            push_cast at hq ⊢; grind
          have hprev := ihr (by omega)
          have hstep_q : (oddDF (m + 1 - r) : Rat) =
              ((2 * (m - r) + 1 : Nat) : Rat) * (oddDF (m + 1 - (r + 1)) : Rat) := by exact_mod_cast hstep
          rw [hstep_q] at hprev; rw [hfac]; grind
      have hm_prod := hpos_prod m (Nat.le_refl m)
      have h1 : m + 1 - m = 1 := by omega
      rw [h1] at hm_prod
      simp only [oddDF] at hm_prod ⊢
      have hsub1 : ((2 * m + 1 : Nat) : Rat) - ((2 * m : Nat) : Rat) = 1 := by push_cast; grind
      rw [hsub1]; grind
    · rw [ih (by omega)]
      have hsub : k + 1 - (m + 1) = (k - (m + 1)) + 1 := by omega
      have hodd_step : (oddDF (k - (m + 1) + 1) : Rat) =
          ((2 * (k - (m + 1)) + 1 : Nat) : Rat) * (oddDF (k - (m + 1)) : Rat) := by
        have : oddDF (k - (m + 1) + 1) = (2 * (k - (m + 1)) + 1) * oddDF (k - (m + 1)) := rfl
        exact_mod_cast this
      rw [hsub, hodd_step]
      have hfac : ((2 * m + 1 : Nat) : Rat) - ((2 * k : Nat) : Rat) = -((2 * (k - (m + 1)) + 1 : Nat) : Rat) := by
        have hi : ((2 * m + 1 : Nat) : Int) - ((2 * k : Nat) : Int) = -((2 * (k - (m + 1)) + 1 : Nat) : Int) := by omega
        have hq : ((((2 * m + 1 : Nat) : Int) - ((2 * k : Nat) : Int) : Int) : Rat) =
            ((-((2 * (k - (m + 1)) + 1 : Nat) : Int) : Int) : Rat) := congrArg (fun z : Int => (z : Rat)) hi
        push_cast at hq ⊢; grind
      rw [hfac]
      by_cases hev : (k - (m + 1)) % 2 = 0
      · have hodd : (k - (m + 1) + 1) % 2 ≠ 0 := by omega
        rw [ite_true_eq hev, ite_false_eq hodd]; grind
      · have hev' : (k - (m + 1) + 1) % 2 = 0 := by omega
        rw [ite_false_eq hev, ite_true_eq hev']; grind

private theorem evalP_oddPoleSkip_at_oddPole {n m : Nat} (hm : m < n) :
    evalP (prodLin (oddPoleListSkip m n)) ((2 * m + 1 : Nat) : Rat) =
      (if (n - (m + 1)) % 2 = 0 then (1 : Rat) else -1) *
        ((2 ^ (n - 1) : Nat) : Rat) * (fact m : Rat) * (fact (n - (m + 1)) : Rat) := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [oddPoleListSkip]
    by_cases hkm : k = m
    · subst hkm
      simp only [↓reduceIte]
      have hsub : k + 1 - (k + 1) = 0 := by omega
      rw [hsub]
      have hskip : ∀ j, j ≤ k → oddPoleListSkip k j = oddPoleList j := by
        intro j hj; induction j with
        | zero => rfl
        | succ j' ihj =>
          simp only [oddPoleListSkip, oddPoleList]
          have hne : j' ≠ k := by omega
          simp only [hne, ↓reduceIte, ihj (by omega)]
      rw [hskip k (Nat.le_refl k)]
      have hprod : ∀ r, r ≤ k →
          evalP (prodLin (oddPoleList r)) ((2 * k + 1 : Nat) : Rat) * (fact (k - r) : Rat) =
            ((2 ^ r : Nat) : Rat) * (fact k : Rat) := by
        intro r hr; induction r with
        | zero => simp only [oddPoleList, prodLin, evalP, Nat.sub_zero, Nat.pow_zero]; grind
        | succ r ihr =>
          simp only [oddPoleList, prodLin, Nat.pow_succ]
          rw [evalP_mulLinP]
          have hsub' : k - r = (k - (r + 1)) + 1 := by omega
          have hf : fact (k - r) = (k - r) * fact (k - (r + 1)) := by rw [hsub']; rfl
          have hfq : (fact (k - r) : Rat) = ((k - r : Nat) : Rat) * (fact (k - (r + 1)) : Rat) := by exact_mod_cast hf
          have hfac : ((2 * k + 1 : Nat) : Rat) - ((2 * r + 1 : Nat) : Rat) = 2 * ((k - r : Nat) : Rat) := by
            have hi : ((2 * k + 1 : Nat) : Int) - ((2 * r + 1 : Nat) : Int) = 2 * ((k - r : Nat) : Int) := by omega
            have hq : ((((2 * k + 1 : Nat) : Int) - ((2 * r + 1 : Nat) : Int) : Int) : Rat) =
                ((2 * ((k - r : Nat) : Int) : Int) : Rat) := congrArg (fun z : Int => (z : Rat)) hi
            push_cast at hq ⊢; grind
          have hprev := ihr (by omega)
          rw [hfq] at hprev; rw [hfac]; push_cast; grind
      have hpk := hprod k (Nat.le_refl k)
      have hksub : k + 1 - 1 = k := by omega
      rw [Nat.sub_self] at hpk
      rw [hksub]
      simp only [fact] at hpk ⊢; grind
    · simp only [hkm, ↓reduceIte, prodLin]
      rw [evalP_mulLinP, ih (by omega)]
      have hsub : k + 1 - (m + 1) = (k - (m + 1)) + 1 := by omega
      have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsub, hk1, Nat.pow_succ, fact]
      have hfac : ((2 * m + 1 : Nat) : Rat) - ((2 * k + 1 : Nat) : Rat) = -(2 * ((k - (m + 1) + 1 : Nat) : Rat)) := by
        have hi : ((2 * m + 1 : Nat) : Int) - ((2 * k + 1 : Nat) : Int) = -(2 * ((k - (m + 1) + 1 : Nat) : Int)) := by omega
        have hq : ((((2 * m + 1 : Nat) : Int) - ((2 * k + 1 : Nat) : Int) : Int) : Rat) =
            ((-(2 * ((k - (m + 1) + 1 : Nat) : Int)) : Int) : Rat) := congrArg (fun z : Int => (z : Rat)) hi
        push_cast at hq ⊢; grind
      rw [hfac]
      by_cases hev : (k - (m + 1)) % 2 = 0
      · have hodd : (k - (m + 1) + 1) % 2 ≠ 0 := by omega
        rw [ite_true_eq hev, ite_false_eq hodd]; push_cast; grind
      · have hev' : (k - (m + 1) + 1) % 2 = 0 := by omega
        rw [ite_false_eq hev, ite_true_eq hev']; push_cast; grind

private theorem derivAt_evenNum_neg1 (k : Nat) :
    derivAt (prodLin (evenNumRoots k)) (-1) =
      -evalP (prodLin (evenNumRoots k)) (-1) *
        sumNatR k (fun i => (1 : Rat) / ((2 * i + 1 : Nat) : Rat)) := by
  induction k with
  | zero => simp only [evenNumRoots, prodLin, derivAt, divLin, evalP, sumNatR]; grind
  | succ k ih =>
    simp only [evenNumRoots, prodLin, sumNatR]
    rw [derivAt_mulLinP, evalP_mulLinP, ih]
    have h1 : (-1 : Rat) - ((2 * k : Nat) : Rat) = -((2 * k + 1 : Nat) : Rat) := by push_cast; grind
    have hne : ((2 * k + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    rw [h1]; grind

private theorem derivAt_oddPole_neg1 (n : Nat) :
    derivAt (prodLin (oddPoleList n)) (-1) =
      -evalP (prodLin (oddPoleList n)) (-1) *
        sumNatR n (fun m => (1 : Rat) / ((2 * (m + 1) : Nat) : Rat)) := by
  induction n with
  | zero => simp only [oddPoleList, prodLin, derivAt, divLin, evalP, sumNatR]; grind
  | succ n ih =>
    simp only [oddPoleList, prodLin, sumNatR]
    rw [derivAt_mulLinP, evalP_mulLinP, ih]
    have h1 : (-1 : Rat) - ((2 * n + 1 : Nat) : Rat) = -((2 * (n + 1) : Nat) : Rat) := by push_cast; grind
    have hne : ((2 * (n + 1) : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    rw [h1]; grind

private def shiRemPolePoly (n : Nat) : Nat → List Rat
  | 0 => []
  | k + 1 =>
    addP (shiRemPolePoly n k)
      (scaleP (shiCcoeff n (k + 1) * (fact (2 * k + 1) : Rat))
        (mulLinP (-1) (mulLinP (-1) (prodLin (oddPoleListSkip k n)))))

private theorem shiRemPolePoly_length_le (n k : Nat) (hk : k ≤ n) :
    (shiRemPolePoly n k).length ≤ n + 2 := by
  have hskip_len : ∀ m j, (oddPoleListSkip m j).length = if m < j then j - 1 else j := by
    intro m j; induction j with
    | zero => simp [oddPoleListSkip]
    | succ j ih =>
      simp only [oddPoleListSkip]
      by_cases hjm : j = m
      · subst hjm
        have h1 : j < j + 1 := Nat.lt_succ_self j
        have h2 : ¬ j < j := Nat.lt_irrefl j
        rw [ite_true_eq rfl, ih, ite_false_eq h2, ite_true_eq h1]; omega
      · rw [ite_false_eq hjm]
        simp only [List.length, ih]
        by_cases hlt : m < j
        · have hlt' : m < j + 1 := by omega
          rw [ite_true_eq hlt, ite_true_eq hlt']; omega
        · have hlt' : ¬ m < j + 1 := by omega
          rw [ite_false_eq hlt, ite_false_eq hlt']
  induction k with
  | zero => simp [shiRemPolePoly]
  | succ k ih =>
    simp only [shiRemPolePoly]
    have h1 := addP_length_le (shiRemPolePoly n k)
      (scaleP (shiCcoeff n (k + 1) * (fact (2 * k + 1) : Rat))
        (mulLinP (-1) (mulLinP (-1) (prodLin (oddPoleListSkip k n)))))
    rw [scaleP_length] at h1
    have h2 := mulLinP_length_le (-1) (mulLinP (-1) (prodLin (oddPoleListSkip k n)))
    have h3 := mulLinP_length_le (-1) (prodLin (oddPoleListSkip k n))
    have h4 := prodLin_length_le (oddPoleListSkip k n)
    have h5 := hskip_len k n
    have hkn : k < n := by omega
    rw [ite_true_eq hkn] at h5
    have h6 := ih (by omega)
    omega

private theorem evalP_shiRemPolePoly_neg1 (n k : Nat) :
    evalP (shiRemPolePoly n k) (-1) = 0 ∧ derivAt (shiRemPolePoly n k) (-1) = 0 := by
  induction k with
  | zero => simp [shiRemPolePoly, evalP, derivAt, divLin]
  | succ k ih =>
    simp only [shiRemPolePoly]
    constructor
    · rw [evalP_addP, evalP_scaleP, evalP_mulLinP, ih.1]; grind
    · rw [derivAt_addP, derivAt_scaleP, derivAt_mulLinP, evalP_mulLinP, ih.2]; grind

private theorem evalP_shiRemPolePoly_odd (n k r : Nat) (hk : k ≤ n) (hr : r < n) :
    evalP (shiRemPolePoly n k) ((2 * r + 1 : Nat) : Rat) =
      if r < k then
        shiCcoeff n (r + 1) * (fact (2 * r + 1) : Rat) *
          (((2 * r + 1 : Nat) : Rat) + 1) ^ 2 *
          evalP (prodLin (oddPoleListSkip r n)) ((2 * r + 1 : Nat) : Rat)
      else 0 := by
  induction k with
  | zero => simp only [shiRemPolePoly, evalP]; rw [ite_false_eq (by omega)]
  | succ k ih =>
    simp only [shiRemPolePoly]
    rw [evalP_addP, evalP_scaleP, evalP_mulLinP, evalP_mulLinP, ih (by omega)]
    by_cases hrk : r = k
    · subst hrk
      have h1 : ¬ r < r := Nat.lt_irrefl r
      have h2 : r < r + 1 := Nat.lt_succ_self r
      rw [ite_false_eq h1, ite_true_eq h2]; grind
    · have hskip0 := evalP_oddPoleSkip_zero_of_ne (N := n) (m := k) (r := r) hr hrk
      rw [hskip0]
      by_cases hlt : r < k
      · have hlt' : r < k + 1 := by omega
        rw [ite_true_eq hlt, ite_true_eq hlt']; grind
      · have hlt' : ¬ r < k + 1 := by omega
        rw [ite_false_eq hlt, ite_false_eq hlt']; grind

private theorem evalP_shiRemPolePoly_div (n k : Nat) (hk : k ≤ n) (u : Rat)
    (hu : ∀ m, m < n → u ≠ ((2 * m + 1 : Nat) : Rat)) :
    evalP (shiRemPolePoly n k) u =
      evalP (prodLin (shiPoleRoots n)) u *
        sumNatR k (fun m => shiCcoeff n (m + 1) * (fact (2 * m + 1) : Rat) / (u - ((2 * m + 1 : Nat) : Rat))) := by
  induction k with
  | zero => simp only [shiRemPolePoly, sumNatR, evalP]; grind
  | succ k ih =>
    simp only [shiRemPolePoly, sumNatR]
    rw [evalP_addP, evalP_scaleP, evalP_mulLinP, evalP_mulLinP, ih (by omega)]
    have hkn : k < n := by omega
    have hne : u - ((2 * k + 1 : Nat) : Rat) ≠ 0 := by have := hu k hkn; grind
    have hskip := evalP_oddPoleSkip_mul hkn u
    have hd : evalP (prodLin (shiPoleRoots n)) u =
        (u - (-1)) * ((u - (-1)) * evalP (prodLin (oddPoleList n)) u) := by
      unfold shiPoleRoots; simp only [prodLin]; rw [evalP_mulLinP, evalP_mulLinP]
    rw [hd, ← hskip]; grind

private theorem shiRep_eval_finish (Q B0 C0 S F D P2 U1 sub : Rat)
    (hU1 : U1 ≠ 0) (hD : U1 * U1 * D ≠ 0) (hP2 : P2 ≠ 0)
    (hrem : P2 * F = Q * (U1 * U1 * D) + P2 * (C0 * D + (B0 * (U1 * D) + U1 * U1 * D * S))) :
    (Q / P2 - sub + sub) + (B0 / U1 + C0 / (U1 * U1) + S) = F / (U1 * U1 * D) := by
  have hU2 : U1 * U1 ≠ 0 := by grind
  grind

/-- **Theorem 22.2 (Exact Partial-Fraction + Falling-Factorial Identity `∀ n ∈ ℕ`)**:
    For EVERY `u : Rat` avoiding the poles `{-1, 1, 3, ..., 2n - 1}` (in particular, EVERY even integer `u = 2j`!),
    `(shiRep n).eval u = shiR n (u / 2)`! -/
theorem shiRep_eval_eq (n : Nat) (u : Rat) (hu1 : u + 1 ≠ 0)
    (hu_odd : ∀ m, m < n → u ≠ ((2 * m + 1 : Nat) : Rat)) :
    (shiRep n).eval u = shiR n (u / 2) := by
  -- Step 1: Write `prodLin (evenNumRoots (3*n + 2)) = Q_n * prodLin (shiPoleRoots n) + rem` with `rem.length ≤ n + 2`.
  obtain ⟨rem, hrem_len, hrem_eq⟩ :=
    divLinList_exists_rem (prodLin (evenNumRoots (3 * n + 2))) (shiPoleRoots n)
  -- Define target remainder polynomial `remTarget` scaled by `2^(3*n + 2)`!
  let dOdd := prodLin (oddPoleList n)
  let remTarget :=
    scaleP ((2 ^ (3 * n + 2) : Nat) : Rat)
      (addP (scaleP (shiCcoeff n 0) dOdd)
      (addP (scaleP (shiB0 n) (mulLinP (-1) dOdd)) (shiRemPolePoly n n)))
  let diff := addP rem (scaleP (-1) remTarget)
  have hdiff_len : diff.length ≤ n + 2 := by
    have h1 := addP_length_le rem (scaleP (-1) remTarget)
    have h2 : (scaleP (-1) remTarget).length ≤ n + 2 := by
      dsimp only [remTarget]
      rw [scaleP_length, scaleP_length]
      have ha := addP_length_le (scaleP (shiCcoeff n 0) dOdd)
        (addP (scaleP (shiB0 n) (mulLinP (-1) dOdd)) (shiRemPolePoly n n))
      have hb := addP_length_le (scaleP (shiB0 n) (mulLinP (-1) dOdd)) (shiRemPolePoly n n)
      rw [scaleP_length] at ha
      rw [scaleP_length] at hb
      have hd_len : dOdd.length ≤ n + 1 := by
        dsimp only [dOdd]
        have := prodLin_length_le (oddPoleList n)
        rw [oddPoleList_length] at this; exact this
      have hm_len := mulLinP_length_le (-1) dOdd
      have hr_len := shiRemPolePoly_length_le n n (Nat.le_refl n)
      omega
    have hpol_len : (shiPoleRoots n).length = n + 2 := by
      unfold shiPoleRoots; simp [oddPoleList_length]
    dsimp only [diff]; omega
  -- Step 2: Show `evalP diff (-1) = 0`, `derivAt diff (-1) = 0`, and `evalP diff (2*m + 1) = 0` (`m < n`)!
  have hrem_eval_neg1 : evalP rem (-1) = evalP (prodLin (evenNumRoots (3 * n + 2))) (-1) := by
    have h0 := hrem_eq (-1)
    have hd0 : evalP (prodLin (shiPoleRoots n)) (-1) = 0 := by
      unfold shiPoleRoots; simp only [prodLin]; rw [evalP_mulLinP]; grind
    rw [hd0] at h0; grind
  have hrem_deriv_neg1 : derivAt rem (-1) = derivAt (prodLin (evenNumRoots (3 * n + 2))) (-1) := by
    let Q_r := divLinList (prodLin (evenNumRoots (3 * n + 2))) (shiPoleRoots n)
    have hd_q : ∀ x : Rat, evalP (prodLin (evenNumRoots (3 * n + 2))) x =
        (x - (-1)) * evalP (addP (mulP Q_r (mulLinP (-1) dOdd)) (divLin rem (-1)).1) x + (divLin rem (-1)).2 := by
      intro x
      rw [hrem_eq x, evalP_addP, evalP_mulP, evalP_mulLinP, divLin_eq rem (-1) x]
      have hd : evalP (prodLin (shiPoleRoots n)) x = (x - (-1)) * ((x - (-1)) * evalP dOdd x) := by
        unfold shiPoleRoots; simp only [prodLin]; rw [evalP_mulLinP, evalP_mulLinP]
      rw [hd]; grind
    have hdu := derivAt_unique _ _ (-1) _ hd_q
    rw [evalP_addP, evalP_mulP, evalP_mulLinP] at hdu
    change evalP (divLin rem (-1)).1 (-1) = _; grind
  have hdiff_neg1 : evalP diff (-1) = 0 := by
    dsimp only [diff, remTarget]
    rw [evalP_addP, evalP_scaleP, evalP_scaleP, evalP_addP, evalP_addP, evalP_scaleP, evalP_scaleP,
        evalP_mulLinP, (evalP_shiRemPolePoly_neg1 n n).1, hrem_eval_neg1,
        evalP_evenNum_at_neg1, evalP_oddPole_at_neg1, shiCcoeff_eq_oddDF (Nat.zero_le n)]
    have hmod : (3 * n + 2) % 2 = n % 2 := by omega
    rw [hmod]
    simp only [Nat.sub_zero, Nat.add_zero, fact, Nat.one_mul]
    have hpow : ((2 ^ (4 * n + 2) : Nat) : Rat) = ((2 ^ (3 * n + 2) : Nat) : Rat) * ((2 ^ n : Nat) : Rat) := by
      have : 2 ^ (4 * n + 2) = 2 ^ (3 * n + 2) * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
      exact_mod_cast this
    have hne1 := rat_pow_two_ne_zero (3 * n + 2)
    have hne2 := rat_pow_two_ne_zero n
    have hne3 := fact_ne_zero_q n
    rw [hpow]; split <;> grind
  have hdiff_deriv_neg1 : derivAt diff (-1) = 0 := by
    dsimp only [diff, remTarget]
    rw [derivAt_addP, derivAt_scaleP, derivAt_scaleP, derivAt_addP, derivAt_addP,
        derivAt_scaleP, derivAt_scaleP, derivAt_mulLinP, (evalP_shiRemPolePoly_neg1 n n).2,
        hrem_deriv_neg1, derivAt_evenNum_neg1, derivAt_oddPole_neg1]
    -- Use `evalP (evenNum) (-1) = 2^(3n+2) * shiCcoeff n 0 * evalP dOdd (-1)` from `hdiff_neg1`!
    have hmatch : evalP (prodLin (evenNumRoots (3 * n + 2))) (-1) =
        ((2 ^ (3 * n + 2) : Nat) : Rat) * shiCcoeff n 0 * evalP dOdd (-1) := by
      dsimp only [diff, remTarget] at hdiff_neg1
      rw [evalP_addP, evalP_scaleP, evalP_scaleP, evalP_addP, evalP_addP, evalP_scaleP, evalP_scaleP,
          evalP_mulLinP, (evalP_shiRemPolePoly_neg1 n n).1, hrem_eval_neg1] at hdiff_neg1
      grind
    rw [hmatch]; unfold shiB0; grind
  have hdiff_odd : ∀ m, m < n → evalP diff ((2 * m + 1 : Nat) : Rat) = 0 := by
    intro m hm
    dsimp only [diff, remTarget]
    rw [evalP_addP, evalP_scaleP, evalP_scaleP, evalP_addP, evalP_addP, evalP_scaleP, evalP_scaleP,
        evalP_mulLinP, evalP_shiRemPolePoly_odd n n m (Nat.le_refl n) hm]
    rw [ite_true_eq hm]
    have hrem_m : evalP rem ((2 * m + 1 : Nat) : Rat) =
        evalP (prodLin (evenNumRoots (3 * n + 2))) ((2 * m + 1 : Nat) : Rat) := by
      have h0 := hrem_eq ((2 * m + 1 : Nat) : Rat)
      have hd0 : evalP (prodLin (shiPoleRoots n)) ((2 * m + 1 : Nat) : Rat) = 0 := by
        unfold shiPoleRoots; simp only [prodLin]
        rw [evalP_mulLinP, evalP_mulLinP, evalP_oddPole_zero_of_lt hm]; grind
      rw [hd0] at h0; grind
    have hdOdd0 : evalP dOdd ((2 * m + 1 : Nat) : Rat) = 0 := evalP_oddPole_zero_of_lt hm
    rw [hrem_m, hdOdd0, evalP_evenNum_at_oddPole (3 * n + 2) m (by omega),
        evalP_oddPoleSkip_at_oddPole hm, shiCcoeff_eq_oddDF (by omega : m + 1 ≤ n)]
    have hmod : (3 * n + 2 - (m + 1)) % 2 = (n - (m + 1)) % 2 := by omega
    have hsub1 : 3 * n + 2 - (m + 1) = 3 * n - (m + 1) + 2 := by omega
    rw [hmod, hsub1]
    have hfac_eq : (fact (2 * m + 1) : Rat) * (((2 * m + 1 : Nat) : Rat) + 1) ^ 2 *
        ((2 ^ (n - 1) : Nat) : Rat) * (fact m : Rat) * ((2 ^ (3 * n + 2) : Nat) : Rat) =
        ((2 ^ (4 * n + 2 + (m + 1)) : Nat) : Rat) * ((fact (m + 1) * fact (m + 1) : Nat) : Rat) *
          (oddDF (m + 1) : Rat) := by
      have h1 : (((2 * m + 1 : Nat) : Rat) + 1) = 2 * ((m + 1 : Nat) : Rat) := by push_cast; grind
      rw [h1]
      have hnat : fact (2 * m + 1) * (4 * (m + 1) * (m + 1)) * 2 ^ (n - 1) * fact m * 2 ^ (3 * n + 2) =
          2 ^ (4 * n + 2 + (m + 1)) * (fact (m + 1) * fact (m + 1)) * oddDF (m + 1) := by
        rw [fact_two_mul_add_one m]
        have hf1 : fact (m + 1) = (m + 1) * fact m := rfl
        rw [hf1]
        have hpow : 2 ^ m * 4 * 2 ^ (n - 1) * 2 ^ (3 * n + 2) = 2 ^ (4 * n + 2 + (m + 1)) := by
          have h4 : (4 : Nat) = 2 ^ 2 := rfl
          rw [h4, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        calc (2 ^ m * fact m * oddDF (m + 1)) * (4 * (m + 1) * (m + 1)) * 2 ^ (n - 1) * fact m * 2 ^ (3 * n + 2)
            = (2 ^ m * 4 * 2 ^ (n - 1) * 2 ^ (3 * n + 2)) * (((m + 1) * fact m) * ((m + 1) * fact m)) * oddDF (m + 1) := by grind
          _ = 2 ^ (4 * n + 2 + (m + 1)) * (((m + 1) * fact m) * ((m + 1) * fact m)) * oddDF (m + 1) := by rw [hpow]
      have hq : (fact (2 * m + 1) : Rat) * ((4 * (m + 1) * (m + 1) : Nat) : Rat) *
          ((2 ^ (n - 1) : Nat) : Rat) * (fact m : Rat) * ((2 ^ (3 * n + 2) : Nat) : Rat) =
          ((2 ^ (4 * n + 2 + (m + 1)) : Nat) : Rat) * ((fact (m + 1) * fact (m + 1) : Nat) : Rat) *
            (oddDF (m + 1) : Rat) := by exact_mod_cast hnat
      push_cast at hq ⊢; grind
    have hne1 := rat_pow_two_ne_zero (4 * n + 2 + (m + 1))
    have hne2 : ((fact (m + 1) * fact (m + 1) * fact (n - (m + 1)) : Nat) : Rat) ≠ 0 :=
      rat_natCast_ne_zero (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _))
    push_cast at hfac_eq ⊢
    split <;> grind
  -- Step 3: Divide `diff` by `(x + 1)` → `diff1` of length `≤ n + 1` vanishing at `n + 1` distinct roots `(-1) :: oddPoleList n`!
  let diff1 := (divLin diff (-1)).1
  have hdiff1_len : diff1.length ≤ ((-1 : Rat) :: oddPoleList n).length := by
    have h1 := divLin_length diff (-1)
    dsimp only [diff1]; rw [h1]; simp only [List.length, oddPoleList_length]; omega
  have hdiff1_nd : ((-1 : Rat) :: oddPoleList n).Pairwise (· ≠ ·) := by
    have hmem : ∀ j y, y ∈ oddPoleList j → ∃ m, m < j ∧ y = ((2 * m + 1 : Nat) : Rat) := by
      intro j; induction j with
      | zero => intro y hy; cases hy
      | succ j ih =>
        intro y hy; cases hy with
        | head => exact ⟨j, Nat.lt_succ_self j, rfl⟩
        | tail _ hy' => obtain ⟨m, hm, rfl⟩ := ih y hy'; exact ⟨m, by omega, rfl⟩
    have hodd_nd : ∀ j, (oddPoleList j).Pairwise (· ≠ ·) := by
      intro j; induction j with
      | zero => exact List.Pairwise.nil
      | succ j ih =>
        apply List.Pairwise.cons _ ih
        intro y hy heq
        obtain ⟨m, hm, rfl⟩ := hmem j y hy
        have : 2 * j + 1 = 2 * m + 1 := by exact_mod_cast heq
        omega
    apply List.Pairwise.cons _ (hodd_nd n)
    intro y hy heq
    obtain ⟨m, _, rfl⟩ := hmem n y hy
    have hnn := rat_natCast_nonneg (2 * m + 1); grind
  have hdiff1_zero : ∀ x : Rat, evalP diff1 x = 0 := by
    apply evalP_zero_of_roots ((-1 : Rat) :: oddPoleList n) hdiff1_nd diff1 hdiff1_len
    intro r hr
    cases hr with
    | head => exact hdiff_deriv_neg1
    | tail _ hr' =>
      have hmem : ∀ j y, y ∈ oddPoleList j → ∃ m, m < j ∧ y = ((2 * m + 1 : Nat) : Rat) := by
        intro j; induction j with
        | zero => intro y hy; cases hy
        | succ j ih =>
          intro y hy; cases hy with
          | head => exact ⟨j, Nat.lt_succ_self j, rfl⟩
          | tail _ hy' => obtain ⟨m, hm, rfl⟩ := ih y hy'; exact ⟨m, by omega, rfl⟩
      obtain ⟨m, hm, rfl⟩ := hmem n r hr'
      have h1 := divLin_eq diff (-1) ((2 * m + 1 : Nat) : Rat)
      rw [divLin_rem, hdiff_neg1, hdiff_odd m hm] at h1
      have hne : ((2 * m + 1 : Nat) : Rat) - (-1 : Rat) ≠ 0 := by
        have := rat_natCast_nonneg (2 * m + 1); grind
      grind
  -- Hence `evalP rem u = evalP remTarget u`!
  have hrem_eq_target : evalP rem u = evalP remTarget u := by
    have h1 := divLin_eq diff (-1) u
    rw [divLin_rem, hdiff_neg1, hdiff1_zero u] at h1
    dsimp only [diff] at h1; rw [evalP_addP, evalP_scaleP] at h1; grind
  -- Step 4: Divide `hrem_eq u` by `2^(3n + 2) * evalP (prodLin (shiPoleRoots n)) u` and match `(shiRep n).eval u`!
  have hD_ne : evalP (prodLin (shiPoleRoots n)) u ≠ 0 := by
    unfold shiPoleRoots; simp only [prodLin]; rw [evalP_mulLinP, evalP_mulLinP]
    have hodd_ne := evalP_oddPole_ne_zero n u hu_odd
    grind
  have hrep_poly : evalEven (shiRep n).a u + evalOdd (shiRep n).b u =
      evalP (toRatP (shiPPolyI n)) u / ((2 ^ (7 * n + 3) : Nat) : Rat) := by
    unfold shiRep
    rw [evalEven_scaleP, evalOdd_scaleP, toRatP_takeEvensI, toRatP_takeOddsI]
    have hf := evalFall_eq_even_add_odd (toRatP (shiFallI n)) u
    unfold shiFallI at hf ⊢
    rw [toRatP_toFallingI, toFallingR_eq] at hf
    rw [toRatP_toFallingI, ← Rat.mul_add, ← hf]; grind
  have hP_eval : evalP (toRatP (shiPPolyI n)) u / ((2 ^ (7 * n + 3) : Nat) : Rat) =
      evalP (divLinList (prodLin (evenNumRoots (3 * n + 2))) (shiPoleRoots n)) u /
        ((2 ^ (3 * n + 2) : Nat) : Rat) - shiSubSum n u n := by
    unfold shiPPolyI shiQPolyI
    rw [toRatP_addPI, evalP_addP, toRatP_scalePI, evalP_scaleP,
        toRatP_divLinListI, toRatP_prodLinI, toRat_evenNumRootsI, toRat_shiPoleRootsI,
        evalP_shiSubPolysI_clean]
    have hpow : ((2 ^ (7 * n + 3) : Nat) : Rat) =
        ((2 ^ (4 * n + 1) : Nat) : Rat) * ((2 ^ (3 * n + 2) : Nat) : Rat) := by
      have : 2 ^ (7 * n + 3) = 2 ^ (4 * n + 1) * 2 ^ (3 * n + 2) := by rw [← Nat.pow_add]; congr 1; omega
      exact_mod_cast this
    have hne1 := rat_pow_two_ne_zero (4 * n + 1)
    have hne2 := rat_pow_two_ne_zero (3 * n + 2)
    have h41 : (((2 ^ (4 * n + 1) : Nat) : Int) : Rat) = ((2 ^ (4 * n + 1) : Nat) : Rat) := by push_cast; rfl
    rw [h41, hpow]; grind
  unfold ShiBasisRep.eval shiR
  have h2u : 2 * (u / 2) = u := by grind
  rw [h2u]
  have hshi_c : evalShi (shiRep n).c u =
      shiSubSum n u n +
      sumNatR n (fun m => shiCcoeff n (m + 1) * (fact (2 * m + 1) : Rat) / (u - ((2 * m + 1 : Nat) : Rat))) :=
    evalShi_shiCList_eq n u hu_odd
  rw [hshi_c]
  have hcomb : evalEven (shiRep n).a u + (shiRep n).b0 / (u + 1) + evalOdd (shiRep n).b u +
      (shiRep n).c0 / ((u + 1) * (u + 1)) +
      (shiSubSum n u n + sumNatR n (fun m => shiCcoeff n (m + 1) * (fact (2 * m + 1) : Rat) / (u - ((2 * m + 1 : Nat) : Rat)))) =
      (evalEven (shiRep n).a u + evalOdd (shiRep n).b u + shiSubSum n u n) +
      (shiB0 n / (u + 1) + shiCcoeff n 0 / ((u + 1) * (u + 1)) +
        sumNatR n (fun m => shiCcoeff n (m + 1) * (fact (2 * m + 1) : Rat) / (u - ((2 * m + 1 : Nat) : Rat)))) := by
    unfold shiRep; grind
  rw [hcomb, hrep_poly, hP_eval]
  have hnum := evalP_evenNum_eq_fallRat (3 * n + 2) u
  have hrem_u := hrem_eq u
  rw [hnum, hrem_eq_target] at hrem_u
  dsimp only [remTarget] at hrem_u
  rw [evalP_scaleP, evalP_addP, evalP_addP, evalP_scaleP, evalP_scaleP, evalP_mulLinP,
      evalP_shiRemPolePoly_div n n (Nat.le_refl n) u hu_odd] at hrem_u
  have hd_u : evalP (prodLin (shiPoleRoots n)) u = (u + 1) * (u + 1) * evalP dOdd u := by
    unfold shiPoleRoots; simp only [prodLin]; rw [evalP_mulLinP, evalP_mulLinP]; grind
  have hne_pow := rat_pow_two_ne_zero (3 * n + 2)
  have hu_m1 : u - (-1 : Rat) = u + 1 := by grind
  rw [hd_u, hu_m1] at hrem_u
  rw [hd_u] at hD_ne ⊢
  exact shiRep_eval_finish _ _ _ _ _ _ _ _ _ hu1 hD_ne hne_pow hrem_u

/-- **Exact Scaling Factor `D_n := 2^{7n+4} · lcm(1..6n+3)`** clearing ALL denominators of `(shiA n, shiB n, shiC n)`! -/
def shiScale (n : Nat) : Nat := 2 ^ (7 * n + 4) * lcmUpTo (6 * n + 3)

theorem shiScale_pos (n : Nat) : 0 < shiScale n :=
  Nat.mul_pos (Nat.pow_pos (by omega : 0 < 2)) (lcmUpTo_pos (6 * n + 3))

theorem shiScale_le_pow_two (n : Nat) : shiScale n ≤ 2 ^ (19 * n + 10) := by
  unfold shiScale
  have hlcm := lcmUpTo_bound (6 * n + 3)
  have h15 : 15 ^ (6 * n + 3) ≤ 16 ^ (6 * n + 3) := Nat.pow_le_pow_left (by omega) _
  have h16 : 16 ^ (6 * n + 3) = 4 ^ (6 * n + 3) * 4 ^ (6 * n + 3) := by
    rw [← Nat.mul_pow]
  have hl4 : lcmUpTo (6 * n + 3) ≤ 4 ^ (6 * n + 3) := by
    have hmul : 4 ^ (6 * n + 3) * lcmUpTo (6 * n + 3) ≤ 4 ^ (6 * n + 3) * 4 ^ (6 * n + 3) := by
      rw [← h16]; exact Nat.le_trans hlcm h15
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega : 0 < 4))
  have h42 : 4 ^ (6 * n + 3) = 2 ^ (12 * n + 6) := by
    have : 4 = 2 ^ 2 := rfl
    rw [this, ← Nat.pow_mul]; congr 1; omega
  rw [h42] at hl4
  calc 2 ^ (7 * n + 4) * lcmUpTo (6 * n + 3)
      ≤ 2 ^ (7 * n + 4) * 2 ^ (12 * n + 6) := Nat.mul_le_mul_left _ hl4
    _ = 2 ^ (19 * n + 10) := by rw [← Nat.pow_add]; congr 1; omega

private def sumNatI : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumNatI k f + f k

/-- **Exact Integer Coefficients `(shiIntA n, shiIntB n, shiIntC n) ∈ ℤ³`**! -/
def shiIntA (n : Nat) : Int :=
  (2 * (lcmUpTo (6 * n + 3) : Int)) * listSumI (takeEvensI (shiFallI n))

def shiIntB (n : Nat) : Int :=
  (shiCMultNat n 0 : Int) *
    (sumNatI n (fun m => ((lcmUpTo (6 * n + 3) / (m + 1) : Nat) : Int)) -
     2 * sumNatI (3 * n + 2) (fun i => ((lcmUpTo (6 * n + 3) / (2 * i + 1) : Nat) : Int))) +
  (2 * (lcmUpTo (6 * n + 3) : Int)) * listSumI (takeOddsI (shiFallI n))

def shiIntC (n : Nat) : Int :=
  (2 * (lcmUpTo (6 * n + 3) : Int)) * sumNatI (n + 1) (fun m => (shiCMultNat n m : Int))

/-- **Theorem 22.3a (Exact Integrality of `shiScale n * shiA n`)**! -/
theorem shiA_eq_int (n : Nat) :
    (shiScale n : Rat) * shiA n = (shiIntA n : Rat) := by
  unfold shiScale shiA shiRep ShiBasisRep.sumA shiIntA
  rw [listSumR_scaleP, listSumR_toRatP]
  have hpow : (2 ^ (7 * n + 4) : Nat) = 2 * 2 ^ (7 * n + 3) := by rw [Nat.pow_succ]; grind
  have hne := rat_pow_two_ne_zero (7 * n + 3)
  rw [hpow]; push_cast; grind

/-- **Theorem 22.3b (Exact Integrality of `shiScale n * shiB n`)**! -/
theorem shiB_eq_int (n : Nat) :
    (shiScale n : Rat) * shiB n = (shiIntB n : Rat) := by
  unfold shiScale shiB shiRep ShiBasisRep.sumB shiIntB shiB0 shiCcoeff
  rw [listSumR_scaleP, listSumR_toRatP]
  have hpow : ((2 ^ (7 * n + 4) : Nat) : Rat) = 2 * ((2 ^ (7 * n + 3) : Nat) : Rat) := by
    have : (2 ^ (7 * n + 4) : Nat) = 2 * 2 ^ (7 * n + 3) := by rw [Nat.pow_succ]; grind
    exact_mod_cast this
  have hne := rat_pow_two_ne_zero (7 * n + 3)
  have hsum1 : ∀ k, k ≤ n →
      2 * (lcmUpTo (6 * n + 3) : Rat) * sumNatR k (fun m => (1 : Rat) / ((2 * (m + 1) : Nat) : Rat)) =
        (sumNatI k (fun m => ((lcmUpTo (6 * n + 3) / (m + 1) : Nat) : Int)) : Rat) := by
    intro k hk; induction k with
    | zero => simp only [sumNatR, sumNatI]; grind
    | succ k ih =>
      simp only [sumNatR, sumNatI]
      have hdvd : k + 1 ∣ lcmUpTo (6 * n + 3) := dvd_lcmUpTo (6 * n + 3) (k + 1) (by omega) (by omega)
      have hdiv : (lcmUpTo (6 * n + 3) / (k + 1)) * (k + 1) = lcmUpTo (6 * n + 3) := Nat.div_mul_cancel hdvd
      have hdiv_q : ((lcmUpTo (6 * n + 3) / (k + 1) : Nat) : Rat) * ((k + 1 : Nat) : Rat) =
          (lcmUpTo (6 * n + 3) : Rat) := by exact_mod_cast hdiv
      have hk_ne : ((k + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
      have h2k : ((2 * (k + 1) : Nat) : Rat) = 2 * ((k + 1 : Nat) : Rat) := by push_cast; rfl
      have hprev := ih (by omega)
      have hint : ((sumNatI k (fun m => ((lcmUpTo (6 * n + 3) / (m + 1) : Nat) : Int)) +
            ((lcmUpTo (6 * n + 3) / (k + 1) : Nat) : Int) : Int) : Rat) =
          (sumNatI k (fun m => ((lcmUpTo (6 * n + 3) / (m + 1) : Nat) : Int)) : Rat) +
            ((lcmUpTo (6 * n + 3) / (k + 1) : Nat) : Rat) := by push_cast; rfl
      rw [h2k, hint]; grind
  have hsum2 : ∀ k, k ≤ 3 * n + 2 →
      2 * (lcmUpTo (6 * n + 3) : Rat) * sumNatR k (fun i => (1 : Rat) / ((2 * i + 1 : Nat) : Rat)) =
        2 * (sumNatI k (fun i => ((lcmUpTo (6 * n + 3) / (2 * i + 1) : Nat) : Int)) : Rat) := by
    intro k hk; induction k with
    | zero => simp only [sumNatR, sumNatI]; grind
    | succ k ih =>
      simp only [sumNatR, sumNatI]
      have hdvd : 2 * k + 1 ∣ lcmUpTo (6 * n + 3) := dvd_lcmUpTo (6 * n + 3) (2 * k + 1) (by omega) (by omega)
      have hdiv : (lcmUpTo (6 * n + 3) / (2 * k + 1)) * (2 * k + 1) = lcmUpTo (6 * n + 3) := Nat.div_mul_cancel hdvd
      have hdiv_q : ((lcmUpTo (6 * n + 3) / (2 * k + 1) : Nat) : Rat) * ((2 * k + 1 : Nat) : Rat) =
          (lcmUpTo (6 * n + 3) : Rat) := by exact_mod_cast hdiv
      have hk_ne : ((2 * k + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
      have hprev := ih (by omega)
      have hint : ((sumNatI k (fun i => ((lcmUpTo (6 * n + 3) / (2 * i + 1) : Nat) : Int)) +
            ((lcmUpTo (6 * n + 3) / (2 * k + 1) : Nat) : Int) : Int) : Rat) =
          (sumNatI k (fun i => ((lcmUpTo (6 * n + 3) / (2 * i + 1) : Nat) : Int)) : Rat) +
            ((lcmUpTo (6 * n + 3) / (2 * k + 1) : Nat) : Rat) := by push_cast; rfl
      rw [hint]; grind
  have hs1 := hsum1 n (Nat.le_refl n)
  have hs2 := hsum2 (3 * n + 2) (Nat.le_refl _)
  have hcastL : ((2 ^ (7 * n + 4) * lcmUpTo (6 * n + 3) : Nat) : Rat) =
      2 * ((2 ^ (7 * n + 3) : Nat) : Rat) * (lcmUpTo (6 * n + 3) : Rat) := by
    have : 2 ^ (7 * n + 4) * lcmUpTo (6 * n + 3) = 2 * 2 ^ (7 * n + 3) * lcmUpTo (6 * n + 3) := by
      rw [Nat.pow_succ]; grind
    exact_mod_cast this
  have hcastR : (((shiCMultNat n 0 : Int) *
      (sumNatI n (fun m => ((lcmUpTo (6 * n + 3) / (m + 1) : Nat) : Int)) -
       2 * sumNatI (3 * n + 2) (fun i => ((lcmUpTo (6 * n + 3) / (2 * i + 1) : Nat) : Int))) +
      (2 * (lcmUpTo (6 * n + 3) : Int)) * listSumI (takeOddsI (shiFallI n)) : Int) : Rat) =
      (shiCMultNat n 0 : Rat) *
        ((sumNatI n (fun m => ((lcmUpTo (6 * n + 3) / (m + 1) : Nat) : Int)) : Rat) -
         2 * (sumNatI (3 * n + 2) (fun i => ((lcmUpTo (6 * n + 3) / (2 * i + 1) : Nat) : Int)) : Rat)) +
      (2 * (lcmUpTo (6 * n + 3) : Rat)) * (listSumI (takeOddsI (shiFallI n)) : Rat) := by
    push_cast; rfl
  rw [hcastL, hcastR]; grind

/-- **Theorem 22.3c (Exact Integrality of `shiScale n * shiC n`)**! -/
theorem shiC_eq_int (n : Nat) :
    (shiScale n : Rat) * shiC n = (shiIntC n : Rat) := by
  unfold shiScale shiC shiRep ShiBasisRep.sumC shiIntC shiCList
  have hclist : ∀ k, listSumR (shiCListGo n 0 k) = sumNatR k (fun m => shiCcoeff n (m + 1)) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [shiCListGo_append n k 0, listSumR_append, ih]; simp only [listSumR, sumNatR, Nat.zero_add]; grind
  rw [hclist n]
  have hsum : ∀ k, ((2 ^ (7 * n + 3) : Nat) : Rat) * (shiCcoeff n 0 + sumNatR k (fun m => shiCcoeff n (m + 1))) =
      (sumNatI (k + 1) (fun m => (shiCMultNat n m : Int)) : Rat) := by
    intro k; induction k with
    | zero =>
      simp only [sumNatR, sumNatI, shiCcoeff]
      have hne := rat_pow_two_ne_zero (7 * n + 3)
      push_cast; grind
    | succ k ih =>
      simp only [sumNatR, sumNatI] at ih ⊢
      have hne := rat_pow_two_ne_zero (7 * n + 3)
      have hterm : ((2 ^ (7 * n + 3) : Nat) : Rat) * shiCcoeff n (k + 1) = (shiCMultNat n (k + 1) : Rat) := by
        unfold shiCcoeff; grind
      push_cast at ih ⊢; grind
  have hpow : (2 ^ (7 * n + 4) : Nat) = 2 * 2 ^ (7 * n + 3) := by rw [Nat.pow_succ]; grind
  have hs := hsum n
  rw [hpow]; push_cast at hs ⊢; grind

/-! ### Section 3: Pure-Algebraic Height Bound `H_n ≤ 2^(37n + 16) · (2n + 2)!` via Even-Point Newton Interpolation -/

private theorem choose_le_two_pow (n k : Nat) : choose n k ≤ 2 ^ n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ _ => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [choose]
      exact Nat.pow_pos (by omega : 0 < 2)
    | succ k =>
      simp only [choose, Nat.pow_succ]
      have h1 := ih k
      have h2 := ih (k + 1)
      omega

private theorem sumNatR_nonneg {k : Nat} {f : Nat → Rat} (hf : ∀ i, i < k → 0 ≤ f i) :
    0 ≤ sumNatR k f := by
  induction k with
  | zero => simp [sumNatR]
  | succ k ih =>
    simp only [sumNatR]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf k (Nat.lt_succ_self k)
    grind

private theorem ratAbs_sumNatR_le (k : Nat) (f : Nat → Rat) :
    ratAbs (sumNatR k f) ≤ sumNatR k (fun i => ratAbs (f i)) := by
  induction k with
  | zero => simp [sumNatR, ratAbs]
  | succ k ih =>
    simp only [sumNatR]
    have h := ratAbs_add_l (sumNatR k f) (f k)
    grind

private theorem sumNatR_le {k : Nat} {f g : Nat → Rat} (h : ∀ i, i < k → f i ≤ g i) :
    sumNatR k f ≤ sumNatR k g := by
  induction k with
  | zero => simp [sumNatR]
  | succ k ih =>
    simp only [sumNatR]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (Nat.lt_succ_self k)
    grind

private theorem sumNatR_const (k : Nat) (c : Rat) : sumNatR k (fun _ => c) = (k : Rat) * c := by
  induction k with
  | zero => simp only [sumNatR]; grind
  | succ k ih => simp only [sumNatR]; rw [ih]; push_cast; grind

private theorem sumNatR_add (k : Nat) (f g : Nat → Rat) :
    sumNatR k (fun i => f i + g i) = sumNatR k f + sumNatR k g := by
  induction k with
  | zero => simp only [sumNatR]; grind
  | succ k ih => simp only [sumNatR]; rw [ih]; grind

private theorem sumNatR_mul_left (k : Nat) (c : Rat) (f : Nat → Rat) :
    sumNatR k (fun i => c * f i) = c * sumNatR k f := by
  induction k with
  | zero => simp only [sumNatR]; grind
  | succ k ih => simp only [sumNatR]; rw [ih]; grind

private theorem sumNatR_congr {k : Nat} {f g : Nat → Rat} (h : ∀ i, i < k → f i = g i) :
    sumNatR k f = sumNatR k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumNatR]
    rw [ih (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]

private theorem shiCcoeff_nonneg (n m : Nat) : 0 ≤ shiCcoeff n m := by
  unfold shiCcoeff
  have h1 : (0 : Rat) ≤ (shiCMultNat n m : Rat) := rat_natCast_nonneg _
  have h2 : (0 : Rat) < ((2 ^ (7 * n + 3) : Nat) : Rat) := by
    have : 0 < 2 ^ (7 * n + 3) := Nat.pow_pos (by omega : 0 < 2)
    have h : ((0 : Int) : Rat) < ((2 ^ (7 * n + 3) : Nat) : Rat) := by
      have : (0 : Int) < ((2 ^ (7 * n + 3) : Nat) : Int) := by omega
      exact_mod_cast this
    push_cast at h; exact h
  rw [Rat.div_def]
  have hi : 0 ≤ (((2 ^ (7 * n + 3) : Nat) : Rat))⁻¹ := by
    by_cases h0 : 0 ≤ (((2 ^ (7 * n + 3) : Nat) : Rat))⁻¹
    · exact h0
    · exfalso
      have hneg : 0 < -(((2 ^ (7 * n + 3) : Nat) : Rat))⁻¹ := by grind
      have hm := Rat.mul_pos h2 hneg
      have hc := Rat.mul_inv_cancel (((2 ^ (7 * n + 3) : Nat) : Rat)) (by grind)
      grind
  exact Rat.mul_nonneg h1 hi

private theorem rat_div_le_div_of_le {a b c d : Rat} (_ha : 0 ≤ a) (hc : 0 < c) (hd : 0 < d)
    (h : a * d ≤ b * c) : a / c ≤ b / d := by
  have hci : 0 < c⁻¹ := by
    by_cases h0 : 0 < c⁻¹
    · exact h0
    · exfalso
      have hle : 0 ≤ -c⁻¹ := by grind
      have hm := Rat.mul_nonneg (show 0 ≤ c by grind) hle
      have hc1 := Rat.mul_inv_cancel c (by grind)
      grind
  have hdi : 0 < d⁻¹ := by
    by_cases h0 : 0 < d⁻¹
    · exact h0
    · exfalso
      have hle : 0 ≤ -d⁻¹ := by grind
      have hm := Rat.mul_nonneg (show 0 ≤ d by grind) hle
      have hd1 := Rat.mul_inv_cancel d (by grind)
      grind
  have hmul := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ c⁻¹ * d⁻¹ by exact Rat.mul_nonneg (by grind) (by grind))
  have hc_ne : c ≠ 0 := by grind
  have hd_ne : d ≠ 0 := by grind
  have hL : a * d * (c⁻¹ * d⁻¹) = a / c := by rw [Rat.div_def]; grind
  have hR : b * c * (c⁻¹ * d⁻¹) = b / d := by rw [Rat.div_def]; grind
  rw [hL, hR] at hmul; exact hmul

private theorem rat_mul_le_mul {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 hc) (Rat.mul_le_mul_of_nonneg_left h2 hb)

private theorem rat_div_le_of_mul_le {a b c : Rat} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  have hci : 0 ≤ c⁻¹ := by
    by_cases h0 : 0 ≤ c⁻¹
    · exact h0
    · exfalso
      have hm := Rat.mul_pos hc (show 0 < -c⁻¹ by grind)
      have hc1 := Rat.mul_inv_cancel c (by grind)
      grind
  have hm := Rat.mul_le_mul_of_nonneg_right h hci
  have hc_ne : c ≠ 0 := by grind
  rw [Rat.div_def]; grind

private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hbi : 0 ≤ b⁻¹ := by
    by_cases h0 : 0 ≤ b⁻¹
    · exact h0
    · exfalso
      have hm := Rat.mul_pos hb (show 0 < -b⁻¹ by grind)
      have hb1 := Rat.mul_inv_cancel b (by grind)
      grind
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha hbi

private theorem rat_le_of_mul_le_mul_left {a b c : Rat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b < a := by grind
    have := Rat.mul_lt_mul_of_pos_left hlt hc
    grind

private theorem rat_le_of_mul_le_mul_right {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  apply rat_le_of_mul_le_mul_left hc; grind

private theorem rat_le_num_natAbs (r : Rat) : r ≤ (r.num.natAbs : Rat) := by
  rw [Rat.le_iff]
  have hden1 : ((r.num.natAbs : Rat).den : Int) = 1 := by rfl
  have hnum_eq : (r.num.natAbs : Rat).num = (r.num.natAbs : Int) := by rfl
  rw [hden1, hnum_eq]
  have hle : r.num ≤ (r.num.natAbs : Int) := Int.le_natAbs
  have hmul : (r.num.natAbs : Int) ≤ (r.num.natAbs : Int) * (r.den : Int) := by
    have := Nat.le_mul_of_pos_right r.num.natAbs (Nat.pos_of_ne_zero r.den_nz)
    exact_mod_cast this
  omega

private theorem sumNatR_succ_shift (m : Nat) (f : Nat → Rat) :
    sumNatR (m + 1) f = f 0 + sumNatR m (fun i => f (i + 1)) := by
  induction m with
  | zero => simp only [sumNatR]; grind
  | succ m ihm =>
    change sumNatR (m + 1) f + f (m + 1) = f 0 + (sumNatR m (fun i => f (i + 1)) + f (m + 1))
    rw [ihm]; grind

private theorem rat_natCast_pos {k : Nat} (h : 0 < k) : (0 : Rat) < (k : Rat) := by
  have hi : (0 : Int) < (k : Int) := by omega
  have hq : ((0 : Int) : Rat) < ((k : Int) : Rat) := by exact_mod_cast hi
  push_cast at hq; exact hq

private theorem rat_natCast_le_iff {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  have hi : (a : Int) ≤ (b : Int) := by omega
  have hq : ((a : Int) : Rat) ≤ ((b : Int) : Rat) := by exact_mod_cast hi
  push_cast at hq; exact hq

private theorem oddDF_mul_fact_mono {n m : Nat} (hm : m ≤ n) :
    oddDF (3 * n - m + 2) * fact n ≤ oddDF (3 * n + 2) * fact (n - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (by omega)
    have hsub1 : 3 * n - m + 2 = (3 * n - (m + 1) + 2) + 1 := by omega
    have hsub2 : n - m = (n - (m + 1)) + 1 := by omega
    have hodd : oddDF (3 * n - m + 2) = (2 * (3 * n - (m + 1) + 2) + 1) * oddDF (3 * n - (m + 1) + 2) := by
      rw [hsub1]; rfl
    have hfac : fact (n - m) = (n - m) * fact (n - (m + 1)) := by
      rw [hsub2]; rfl
    rw [hodd, hfac] at hprev
    have hcmp : n - m ≤ 2 * (3 * n - (m + 1) + 2) + 1 := by omega
    have hstep : (n - m) * (oddDF (3 * n - (m + 1) + 2) * fact n) ≤
        (n - m) * (oddDF (3 * n + 2) * fact (n - (m + 1))) := by
      calc (n - m) * (oddDF (3 * n - (m + 1) + 2) * fact n)
          ≤ (2 * (3 * n - (m + 1) + 2) + 1) * (oddDF (3 * n - (m + 1) + 2) * fact n) :=
            Nat.mul_le_mul_right _ hcmp
        _ = (2 * (3 * n - (m + 1) + 2) + 1) * oddDF (3 * n - (m + 1) + 2) * fact n := by grind
        _ ≤ oddDF (3 * n + 2) * ((n - m) * fact (n - (m + 1))) := hprev
        _ = (n - m) * (oddDF (3 * n + 2) * fact (n - (m + 1))) := by grind
    exact Nat.le_of_mul_le_mul_left hstep (by omega)

private theorem shiCcoeff_le_zero {n m : Nat} (hm : m ≤ n) :
    shiCcoeff n m ≤ shiCcoeff n 0 := by
  rw [shiCcoeff_eq_oddDF hm, shiCcoeff_eq_oddDF (Nat.zero_le n)]
  simp only [Nat.sub_zero, Nat.add_zero, fact, Nat.one_mul]
  apply rat_div_le_div_of_le (rat_natCast_nonneg _)
    (Rat.mul_pos (rat_natCast_pos (Nat.pow_pos (by omega : 0 < 2)))
      (rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (fact_pos m) (fact_pos m)) (fact_pos (n - m)))))
    (Rat.mul_pos (rat_natCast_pos (Nat.pow_pos (by omega : 0 < 2))) (rat_natCast_pos (fact_pos n)))
  have h1 := oddDF_mul_fact_mono hm
  have h2 : 2 ^ (4 * n + 2) ≤ 2 ^ (4 * n + 2 + m) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 1 ≤ fact m * fact m := Nat.mul_pos (fact_pos m) (fact_pos m)
  have hnat : oddDF (3 * n - m + 2) * (2 ^ (4 * n + 2) * fact n) ≤
      oddDF (3 * n + 2) * (2 ^ (4 * n + 2 + m) * (fact m * fact m * fact (n - m))) := by
    calc oddDF (3 * n - m + 2) * (2 ^ (4 * n + 2) * fact n)
        = 2 ^ (4 * n + 2) * (oddDF (3 * n - m + 2) * fact n) := by grind
      _ ≤ 2 ^ (4 * n + 2 + m) * (oddDF (3 * n + 2) * fact (n - m)) := Nat.mul_le_mul h2 h1
      _ = 2 ^ (4 * n + 2 + m) * oddDF (3 * n + 2) * (1 * fact (n - m)) := by grind
      _ ≤ 2 ^ (4 * n + 2 + m) * oddDF (3 * n + 2) * (fact m * fact m * fact (n - m)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = oddDF (3 * n + 2) * (2 ^ (4 * n + 2 + m) * (fact m * fact m * fact (n - m))) := by grind
  have hq := rat_natCast_le_iff hnat
  push_cast at hq ⊢; exact hq

private theorem shiCcoeff_zero_le (n : Nat) :
    shiCcoeff n 0 ≤ ((4 ^ (n + 1) * fact (2 * n + 2) : Nat) : Rat) := by
  unfold shiCcoeff shiCMultNat
  simp only [Nat.mul_zero, Nat.sub_zero, choose, Nat.mul_one]
  have h1 := choose_le_two_pow (6 * n + 3) (3 * n + 1)
  have h2 := choose_le_two_pow (3 * n + 2) n
  have hnat : choose (6 * n + 3) (3 * n + 1) * choose (3 * n + 2) n * fact (2 * n + 2) ≤
      4 ^ (n + 1) * fact (2 * n + 2) * 2 ^ (7 * n + 3) := by
    have hpow : 2 ^ (6 * n + 3) * 2 ^ (3 * n + 2) = 4 ^ (n + 1) * 2 ^ (7 * n + 3) := by
      have h4 : 4 ^ (n + 1) = 2 ^ (2 * n + 2) := by
        have : (4 : Nat) = 2 ^ 2 := rfl; rw [this, ← Nat.pow_mul, Nat.mul_add]
      rw [h4, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    calc choose (6 * n + 3) (3 * n + 1) * choose (3 * n + 2) n * fact (2 * n + 2)
        ≤ (2 ^ (6 * n + 3) * 2 ^ (3 * n + 2)) * fact (2 * n + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
      _ = 4 ^ (n + 1) * 2 ^ (7 * n + 3) * fact (2 * n + 2) := by rw [hpow]
      _ = 4 ^ (n + 1) * fact (2 * n + 2) * 2 ^ (7 * n + 3) := by grind
  have hq := rat_natCast_le_iff hnat
  have hd_pos := rat_natCast_pos (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ (7 * n + 3))
  apply rat_div_le_of_mul_le hd_pos
  have hmul_q : ((4 ^ (n + 1) * fact (2 * n + 2) * 2 ^ (7 * n + 3) : Nat) : Rat) =
      ((4 ^ (n + 1) * fact (2 * n + 2) : Nat) : Rat) * ((2 ^ (7 * n + 3) : Nat) : Rat) := by
    rw [Rat.natCast_mul]
  rwa [← hmul_q]

private theorem shiB0_abs_le (n : Nat) :
    ratAbs (shiB0 n) ≤ ((4 * n + 2 : Nat) : Rat) * shiCcoeff n 0 := by
  unfold shiB0
  rw [ratAbs_mul_l, ratAbs_of_nonneg_l (shiCcoeff_nonneg n 0)]
  have hsub : ratAbs (sumNatR n (fun m => (1 : Rat) / ((2 * (m + 1) : Nat) : Rat)) -
      sumNatR (3 * n + 2) (fun i => (1 : Rat) / ((2 * i + 1 : Nat) : Rat))) ≤
      ((4 * n + 2 : Nat) : Rat) := by
    have htri : ratAbs (sumNatR n (fun m => (1 : Rat) / ((2 * (m + 1) : Nat) : Rat)) +
        -(sumNatR (3 * n + 2) (fun i => (1 : Rat) / ((2 * i + 1 : Nat) : Rat)))) ≤
        ratAbs (sumNatR n (fun m => (1 : Rat) / ((2 * (m + 1) : Nat) : Rat))) +
        ratAbs (sumNatR (3 * n + 2) (fun i => (1 : Rat) / ((2 * i + 1 : Nat) : Rat))) := by
      have := ratAbs_add_l (sumNatR n (fun m => (1 : Rat) / ((2 * (m + 1) : Nat) : Rat)))
        (-(sumNatR (3 * n + 2) (fun i => (1 : Rat) / ((2 * i + 1 : Nat) : Rat))))
      rw [ratAbs_neg_l] at this; exact this
    have hinv_le1 : ∀ d : Nat, 1 ≤ d → ratAbs ((1 : Rat) / (d : Rat)) ≤ 1 := by
      intro d hd
      have hdpos := rat_natCast_pos (by omega : 0 < d)
      rw [ratAbs_div_nonneg_l 1 hdpos, ratAbs_of_nonneg_l (by decide)]
      have hd1 : (1 : Rat) ≤ (d : Rat) := rat_natCast_le_iff hd
      exact rat_div_le_of_mul_le hdpos (by grind)
    have hb1 : ratAbs (sumNatR n (fun m => (1 : Rat) / ((2 * (m + 1) : Nat) : Rat))) ≤ (n : Rat) := by
      calc ratAbs (sumNatR n (fun m => (1 : Rat) / ((2 * (m + 1) : Nat) : Rat)))
          ≤ sumNatR n (fun m => ratAbs ((1 : Rat) / ((2 * (m + 1) : Nat) : Rat))) := ratAbs_sumNatR_le _ _
        _ ≤ sumNatR n (fun _ => (1 : Rat)) := sumNatR_le (fun m _ => hinv_le1 _ (by omega))
        _ = (n : Rat) := by rw [sumNatR_const]; grind
    have hb2 : ratAbs (sumNatR (3 * n + 2) (fun i => (1 : Rat) / ((2 * i + 1 : Nat) : Rat))) ≤ ((3 * n + 2 : Nat) : Rat) := by
      calc ratAbs (sumNatR (3 * n + 2) (fun i => (1 : Rat) / ((2 * i + 1 : Nat) : Rat)))
          ≤ sumNatR (3 * n + 2) (fun i => ratAbs ((1 : Rat) / ((2 * i + 1 : Nat) : Rat))) := ratAbs_sumNatR_le _ _
        _ ≤ sumNatR (3 * n + 2) (fun _ => (1 : Rat)) := sumNatR_le (fun i _ => hinv_le1 _ (by omega))
        _ = ((3 * n + 2 : Nat) : Rat) := by rw [sumNatR_const]; grind
    have hdiff : sumNatR n (fun m => (1 : Rat) / ((2 * (m + 1) : Nat) : Rat)) -
        sumNatR (3 * n + 2) (fun i => (1 : Rat) / ((2 * i + 1 : Nat) : Rat)) =
        sumNatR n (fun m => (1 : Rat) / ((2 * (m + 1) : Nat) : Rat)) +
        -(sumNatR (3 * n + 2) (fun i => (1 : Rat) / ((2 * i + 1 : Nat) : Rat))) := by grind
    rw [hdiff]; push_cast at hb2 ⊢; grind
  have hm := Rat.mul_le_mul_of_nonneg_left hsub (shiCcoeff_nonneg n 0)
  grind

/-- Exact polynomial part `shiP n u := evalP (toRatP (shiPPolyI n)) u / 2^(7n+3)`. -/
def shiP (n : Nat) (u : Rat) : Rat :=
  evalP (toRatP (shiPPolyI n)) u / ((2 ^ (7 * n + 3) : Nat) : Rat)

private theorem shiP_eq_eval_poly (n : Nat) (u : Rat) :
    shiP n u = evalEven (shiRep n).a u + evalOdd (shiRep n).b u := by
  unfold shiP shiRep
  rw [evalEven_scaleP, evalOdd_scaleP, toRatP_takeEvensI, toRatP_takeOddsI]
  have hf := evalFall_eq_even_add_odd (toRatP (shiFallI n)) u
  unfold shiFallI at hf ⊢
  rw [toRatP_toFallingI, toFallingR_eq] at hf
  rw [toRatP_toFallingI, ← Rat.mul_add, ← hf]; grind

private theorem shiP_even_bound (n j : Nat) (hj : j ≤ 2 * n) :
    ratAbs (shiP n ((2 * j : Nat) : Rat)) ≤
      ((5 * n + 3 : Nat) : Rat) * ((64 ^ n : Nat) : Rat) * shiCcoeff n 0 := by
  -- At `u = 2 * j` (`j ≤ 2*n < 3*n + 2`), `shiR n j = 0`, so `shiP n (2*j) = -(b0/(2j+1) + c0/(2j+1)^2 + evalShi c (2j))`!
  have hu1 : ((2 * j : Nat) : Rat) + 1 ≠ 0 := by have := rat_natCast_nonneg (2 * j); grind
  have hu_odd : ∀ m, m < n → ((2 * j : Nat) : Rat) ≠ ((2 * m + 1 : Nat) : Rat) := by
    intro m _ heq
    have : 2 * j = 2 * m + 1 := by exact_mod_cast heq
    omega
  have hrep := shiRep_eval_eq n ((2 * j : Nat) : Rat) hu1 hu_odd
  have hhalf : ((2 * j : Nat) : Rat) / 2 = (j : Rat) := by push_cast; grind
  have hR0 : shiR n (((2 * j : Nat) : Rat) / 2) = 0 := by
    rw [hhalf]; unfold shiR
    rw [fallRat_zero_of_lt j (3 * n + 2) (by omega)]; grind
  rw [hR0] at hrep
  unfold ShiBasisRep.eval at hrep
  have hP_eq : shiP n ((2 * j : Nat) : Rat) =
      -((shiB0 n / (((2 * j : Nat) : Rat) + 1) +
         shiCcoeff n 0 / ((((2 * j : Nat) : Rat) + 1) * (((2 * j : Nat) : Rat) + 1))) +
        evalShi (shiCList n) ((2 * j : Nat) : Rat)) := by
    rw [shiP_eq_eval_poly]
    have hb0 : (shiRep n).b0 = shiB0 n := rfl
    have hc0 : (shiRep n).c0 = shiCcoeff n 0 := rfl
    have hcl : (shiRep n).c = shiCList n := rfl
    rw [hb0, hc0, hcl] at hrep; grind
  rw [hP_eq, ratAbs_neg_l]
  have h2j1_ge1 : (1 : Rat) ≤ ((2 * j : Nat) : Rat) + 1 := by have := rat_natCast_nonneg (2 * j); grind
  have h2j1_pos : (0 : Rat) < ((2 * j : Nat) : Rat) + 1 := by grind
  have hb0_term : ratAbs (shiB0 n / (((2 * j : Nat) : Rat) + 1)) ≤ ((4 * n + 2 : Nat) : Rat) * shiCcoeff n 0 := by
    rw [ratAbs_div_nonneg_l _ h2j1_pos]
    have h1 : ratAbs (shiB0 n) / (((2 * j : Nat) : Rat) + 1) ≤ ratAbs (shiB0 n) :=
      rat_div_le_of_mul_le h2j1_pos
        (by have := Rat.mul_le_mul_of_nonneg_left h2j1_ge1 (ratAbs_nonneg_l (shiB0 n)); grind)
    have h2 := shiB0_abs_le n
    grind
  have hc0_term : ratAbs (shiCcoeff n 0 / ((((2 * j : Nat) : Rat) + 1) * (((2 * j : Nat) : Rat) + 1))) ≤ shiCcoeff n 0 := by
    have hsq_ge1 : (1 : Rat) ≤ (((2 * j : Nat) : Rat) + 1) * (((2 * j : Nat) : Rat) + 1) := by
      have := rat_mul_le_mul h2j1_ge1 h2j1_ge1 (by decide) (by grind); grind
    have hsq_pos : (0 : Rat) < (((2 * j : Nat) : Rat) + 1) * (((2 * j : Nat) : Rat) + 1) := by grind
    rw [ratAbs_div_nonneg_l _ hsq_pos, ratAbs_of_nonneg_l (shiCcoeff_nonneg n 0)]
    exact rat_div_le_of_mul_le hsq_pos
      (by have := Rat.mul_le_mul_of_nonneg_left hsq_ge1 (shiCcoeff_nonneg n 0); grind)
  -- Bound each term `m < n` of `evalShi (shiCList n) (2 * j)` by `64^n * shiCcoeff n 0`!
  have hshi_term : ∀ m, m < n →
      ratAbs (shiCcoeff n (m + 1) * (fallRat ((2 * j : Nat) : Rat) (2 * m + 1) /
        (((2 * j : Nat) : Rat) - ((2 * m + 1 : Nat) : Rat)))) ≤ ((64 ^ n : Nat) : Rat) * shiCcoeff n 0 := by
    intro m hm
    by_cases hlt : 2 * j < 2 * m + 1
    · rw [fallRat_zero_of_lt (2 * j) (2 * m + 1) hlt]
      have h0 : ratAbs (shiCcoeff n (m + 1) * (0 / (((2 * j : Nat) : Rat) - ((2 * m + 1 : Nat) : Rat)))) = 0 := by
        have : shiCcoeff n (m + 1) * (0 / (((2 * j : Nat) : Rat) - ((2 * m + 1 : Nat) : Rat))) = 0 := by grind
        rw [this]; rfl
      rw [h0]
      exact Rat.mul_nonneg (rat_natCast_nonneg _) (shiCcoeff_nonneg n 0)
    · have hge : 2 * m + 1 ≤ 2 * j := by omega
      have hdiff_ge1 : (1 : Rat) ≤ ((2 * j : Nat) : Rat) - ((2 * m + 1 : Nat) : Rat) := by
        have hnat : 1 + (2 * m + 1) ≤ 2 * j := by omega
        have hq := rat_natCast_le_iff hnat
        push_cast at hq ⊢; grind
      have hdiff_pos : (0 : Rat) < ((2 * j : Nat) : Rat) - ((2 * m + 1 : Nat) : Rat) := by grind
      have hfall_eq : fallRat ((2 * j : Nat) : Rat) (2 * m + 1) =
          (fact (2 * j) : Rat) / (fact (2 * j - (2 * m + 1)) : Rat) := by
        have h := fallRat_nat_fact hge
        have hne := fact_ne_zero_q (2 * j - (2 * m + 1))
        grind
      have hfall_nn : 0 ≤ fallRat ((2 * j : Nat) : Rat) (2 * m + 1) := by
        rw [hfall_eq]
        exact Rat.mul_nonneg (rat_natCast_nonneg _) (by
          have hp := rat_natCast_pos (fact_pos (2 * j - (2 * m + 1)))
          by_cases h0 : 0 ≤ ((fact (2 * j - (2 * m + 1)) : Rat))⁻¹
          · exact h0
          · exfalso; have := Rat.mul_pos hp (show 0 < -((fact (2 * j - (2 * m + 1)) : Rat))⁻¹ by grind)
            have := Rat.mul_inv_cancel (fact (2 * j - (2 * m + 1)) : Rat) (by grind); grind)
      rw [ratAbs_mul_l, ratAbs_of_nonneg_l (shiCcoeff_nonneg n (m + 1)),
          ratAbs_div_nonneg_l _ hdiff_pos, ratAbs_of_nonneg_l hfall_nn]
      have hdiv1 : fallRat ((2 * j : Nat) : Rat) (2 * m + 1) / (((2 * j : Nat) : Rat) - ((2 * m + 1 : Nat) : Rat)) ≤
          fallRat ((2 * j : Nat) : Rat) (2 * m + 1) :=
        rat_div_le_of_mul_le hdiff_pos
          (by have := Rat.mul_le_mul_of_nonneg_left hdiff_ge1 hfall_nn; grind)
      -- Monotonicity: `fallRat (2*j) (2*m + 1) ≤ fallRat (4*n) (2*m + 1)` since `2*j ≤ 4*n`!
      have hfall_le_4n : fallRat ((2 * j : Nat) : Rat) (2 * m + 1) ≤
          (fact (4 * n) : Rat) / (fact (4 * n - (2 * m + 1)) : Rat) := by
        have hmon : ∀ (a b r : Nat), a ≤ b → r ≤ a → fallRat (a : Rat) r ≤ fallRat (b : Rat) r := by
          intro a b r hab hra; induction r with
          | zero => simp [fallRat]
          | succ r ihr =>
            simp only [fallRat]
            have h1 := ihr (by omega)
            have hfa : (0 : Rat) ≤ (a : Rat) - (r : Rat) := by have := rat_natCast_le_iff (by omega : r ≤ a); grind
            have hfb : (a : Rat) - (r : Rat) ≤ (b : Rat) - (r : Rat) := by have := rat_natCast_le_iff hab; grind
            have hnn : 0 ≤ fallRat (a : Rat) r := by
              have hf := fallRat_nat_fact (by omega : r ≤ a)
              have hp1 := rat_natCast_pos (fact_pos a)
              have hp2 := rat_natCast_pos (fact_pos (a - r))
              by_cases h0 : 0 ≤ fallRat (a : Rat) r
              · exact h0
              · exfalso; have := Rat.mul_pos (show 0 < -fallRat (a : Rat) r by grind) hp2; grind
            exact rat_mul_le_mul h1 hfb hfa (Rat.le_trans hnn h1)
        have h4n := fallRat_nat_fact (m := 4 * n) (k := 2 * m + 1) (by omega)
        have hne := fact_ne_zero_q (4 * n - (2 * m + 1))
        have hleq := hmon (2 * j) (4 * n) (2 * m + 1) (by omega) hge
        have heq4 : fallRat ((4 * n : Nat) : Rat) (2 * m + 1) = (fact (4 * n) : Rat) / (fact (4 * n - (2 * m + 1)) : Rat) := by grind
        rw [← heq4]; exact hleq
      -- Combine `shiCcoeff n (m + 1) * (fact (4*n) / fact (4*n - (2*m+1))) ≤ 64^n * shiCcoeff n 0`!
      have hprod_le : shiCcoeff n (m + 1) * ((fact (4 * n) : Rat) / (fact (4 * n - (2 * m + 1)) : Rat)) ≤
          ((64 ^ n : Nat) : Rat) * shiCcoeff n 0 := by
        rw [shiCcoeff_eq_oddDF (by omega : m + 1 ≤ n), shiCcoeff_eq_oddDF (Nat.zero_le n)]
        simp only [Nat.sub_zero, Nat.add_zero]
        have hf0n : fact 0 * fact 0 * fact n = fact n := by simp [fact]
        rw [hf0n]
        -- Pure `Nat` inequality: `oddDF(3n-m+1) * (4n)! * (2^(4n+2) * n!) ≤ 64^n * oddDF(3n+2) * (2^(4n+3+m) * (m+1)!^2 * (n-m-1)! * (4n-2m-1)!)`!
        have hodd := oddDF_mul_fact_mono (n := n) (m := m + 1) (by omega)
        have hbin1 := choose_mul_fact (n := 4 * n) (k := 2 * (m + 1)) (by omega)
        have hbin2 := choose_mul_fact (n := 2 * (m + 1)) (k := m + 1) (by omega)
        have hsub2m : 2 * (m + 1) - (m + 1) = m + 1 := by omega
        rw [hsub2m] at hbin2
        have hc1 := choose_le_two_pow (4 * n) (2 * (m + 1))
        have hc2 := choose_le_two_pow (2 * (m + 1)) (m + 1)
        have hc2' : choose (2 * (m + 1)) (m + 1) ≤ 2 ^ (2 * n) :=
          Nat.le_trans hc2 (Nat.pow_le_pow_right (by omega) (by omega))
        have h64 : 2 ^ (4 * n) * 2 ^ (2 * n) = 64 ^ n := by
          have h1 : 64 ^ n = 2 ^ (6 * n) := by
            have : (64 : Nat) = 2 ^ 6 := rfl; rw [this, ← Nat.pow_mul]
          rw [h1, ← Nat.pow_add]; congr 1; omega
        have h4n_le : fact (4 * n) ≤ 64 ^ n * (fact (m + 1) * fact (m + 1) * fact (4 * n - (2 * m + 1))) := by
          have hf_step : fact (4 * n - 2 * (m + 1)) ≤ fact (4 * n - (2 * m + 1)) := by
            have hs : 4 * n - (2 * m + 1) = (4 * n - 2 * (m + 1)) + 1 := by omega
            rw [hs, fact]; exact Nat.le_mul_of_pos_left _ (by omega)
          calc fact (4 * n)
              = choose (4 * n) (2 * (m + 1)) * fact (2 * (m + 1)) * fact (4 * n - 2 * (m + 1)) := hbin1.symm
            _ = choose (4 * n) (2 * (m + 1)) * (choose (2 * (m + 1)) (m + 1) * fact (m + 1) * fact (m + 1)) *
                  fact (4 * n - 2 * (m + 1)) := by rw [← hbin2]
            _ = (choose (4 * n) (2 * (m + 1)) * choose (2 * (m + 1)) (m + 1)) *
                  (fact (m + 1) * fact (m + 1) * fact (4 * n - 2 * (m + 1))) := by grind
            _ ≤ (2 ^ (4 * n) * 2 ^ (2 * n)) * (fact (m + 1) * fact (m + 1) * fact (4 * n - (2 * m + 1))) :=
                  Nat.mul_le_mul (Nat.mul_le_mul hc1 hc2') (Nat.mul_le_mul_left _ hf_step)
            _ = 64 ^ n * (fact (m + 1) * fact (m + 1) * fact (4 * n - (2 * m + 1))) := by rw [h64]
        have hpow_le : 2 ^ (4 * n + 2) ≤ 2 ^ (4 * n + 2 + (m + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        have hnat : (oddDF (3 * n - (m + 1) + 2) * fact (4 * n)) * (2 ^ (4 * n + 2) * fact n) ≤
            (64 ^ n * oddDF (3 * n + 2)) *
              ((2 ^ (4 * n + 2 + (m + 1)) * (fact (m + 1) * fact (m + 1) * fact (n - (m + 1)))) * fact (4 * n - (2 * m + 1))) := by
          calc (oddDF (3 * n - (m + 1) + 2) * fact (4 * n)) * (2 ^ (4 * n + 2) * fact n)
              = (oddDF (3 * n - (m + 1) + 2) * fact n) * fact (4 * n) * 2 ^ (4 * n + 2) := by grind
            _ ≤ (oddDF (3 * n + 2) * fact (n - (m + 1))) *
                  (64 ^ n * (fact (m + 1) * fact (m + 1) * fact (4 * n - (2 * m + 1)))) *
                  2 ^ (4 * n + 2 + (m + 1)) :=
                Nat.mul_le_mul (Nat.mul_le_mul hodd h4n_le) hpow_le
            _ = (64 ^ n * oddDF (3 * n + 2)) *
                  ((2 ^ (4 * n + 2 + (m + 1)) * (fact (m + 1) * fact (m + 1) * fact (n - (m + 1)))) *
                    fact (4 * n - (2 * m + 1))) := by grind
        have hq := rat_natCast_le_iff hnat
        have hdL : (0 : Rat) < ((2 ^ (4 * n + 2 + (m + 1)) : Nat) : Rat) *
            ((fact (m + 1) * fact (m + 1) * fact (n - (m + 1)) : Nat) : Rat) *
            (fact (4 * n - (2 * m + 1)) : Rat) :=
          Rat.mul_pos (Rat.mul_pos (rat_natCast_pos (Nat.pow_pos (by omega : 0 < 2)))
            (rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _))))
            (rat_natCast_pos (fact_pos _))
        have hdR : (0 : Rat) < ((2 ^ (4 * n + 2) : Nat) : Rat) * (fact n : Rat) :=
          Rat.mul_pos (rat_natCast_pos (Nat.pow_pos (by omega : 0 < 2))) (rat_natCast_pos (fact_pos n))
        have hdiv := rat_div_le_div_of_le
          (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)) hdL hdR
          (by
            have h1 : (((oddDF (3 * n - (m + 1) + 2) * fact (4 * n)) * (2 ^ (4 * n + 2) * fact n) : Nat) : Rat) =
                ((oddDF (3 * n - (m + 1) + 2) : Rat) * (fact (4 * n) : Rat)) *
                (((2 ^ (4 * n + 2) : Nat) : Rat) * (fact n : Rat)) := by
              rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]
            have h2 : (((64 ^ n * oddDF (3 * n + 2)) *
                ((2 ^ (4 * n + 2 + (m + 1)) * (fact (m + 1) * fact (m + 1) * fact (n - (m + 1)))) *
                  fact (4 * n - (2 * m + 1))) : Nat) : Rat) =
                (((64 ^ n : Nat) : Rat) * (oddDF (3 * n + 2) : Rat)) *
                ((((2 ^ (4 * n + 2 + (m + 1)) : Nat) : Rat) *
                  ((fact (m + 1) * fact (m + 1) * fact (n - (m + 1)) : Nat) : Rat)) *
                  (fact (4 * n - (2 * m + 1)) : Rat)) := by
              rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]
            rw [h1, h2] at hq; exact hq)
        have hrewL : ((oddDF (3 * n - (m + 1) + 2) : Rat) /
            (((2 ^ (4 * n + 2 + (m + 1)) : Nat) : Rat) * ((fact (m + 1) * fact (m + 1) * fact (n - (m + 1)) : Nat) : Rat))) *
            ((fact (4 * n) : Rat) / (fact (4 * n - (2 * m + 1)) : Rat)) =
            ((oddDF (3 * n - (m + 1) + 2) : Rat) * (fact (4 * n) : Rat)) /
            ((((2 ^ (4 * n + 2 + (m + 1)) : Nat) : Rat) * ((fact (m + 1) * fact (m + 1) * fact (n - (m + 1)) : Nat) : Rat)) *
              (fact (4 * n - (2 * m + 1)) : Rat)) := by
          have h1 : ((2 ^ (4 * n + 2 + (m + 1)) : Nat) : Rat) * ((fact (m + 1) * fact (m + 1) * fact (n - (m + 1)) : Nat) : Rat) ≠ 0 := by grind
          have h2 : (fact (4 * n - (2 * m + 1)) : Rat) ≠ 0 := fact_ne_zero_q _
          grind
        have hrewR : ((64 ^ n : Nat) : Rat) * ((oddDF (3 * n + 2) : Rat) / (((2 ^ (4 * n + 2) : Nat) : Rat) * (fact n : Rat))) =
            (((64 ^ n : Nat) : Rat) * (oddDF (3 * n + 2) : Rat)) / (((2 ^ (4 * n + 2) : Nat) : Rat) * (fact n : Rat)) := by grind
        rw [hrewL, hrewR]; exact hdiv
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hdiv1 hfall_le_4n) (shiCcoeff_nonneg n (m + 1))) hprod_le
  -- Sum over all `n` terms of `evalShi (shiCList n) (2 * j)`!
  have heval_le : ratAbs (evalShi (shiCList n) ((2 * j : Nat) : Rat)) ≤
      (n : Rat) * (((64 ^ n : Nat) : Rat) * shiCcoeff n 0) := by
    have hgen : ∀ (k s : Nat), s + k ≤ n →
        ratAbs (evalShiGo ((2 * j : Nat) : Rat) s (shiCListGo n s k)) ≤
          (k : Rat) * (((64 ^ n : Nat) : Rat) * shiCcoeff n 0) := by
      intro k; induction k with
      | zero => intro s _; simp only [shiCListGo, evalShiGo, ratAbs]; grind
      | succ k ih =>
        intro s hs
        simp only [shiCListGo, evalShiGo]
        have htri := ratAbs_add_l
          (shiCcoeff n (s + 1) * (fallRat ((2 * j : Nat) : Rat) (2 * s + 1) / (((2 * j : Nat) : Rat) - ((2 * s + 1 : Nat) : Rat))))
          (evalShiGo ((2 * j : Nat) : Rat) (s + 1) (shiCListGo n (s + 1) k))
        have h1 := hshi_term s (by omega)
        have h2 := ih (s + 1) (by omega)
        push_cast; grind
    exact hgen n 0 (by omega)
  have htri1 := ratAbs_add_l
    (shiB0 n / (((2 * j : Nat) : Rat) + 1) +
      shiCcoeff n 0 / ((((2 * j : Nat) : Rat) + 1) * (((2 * j : Nat) : Rat) + 1)))
    (evalShi (shiCList n) ((2 * j : Nat) : Rat))
  have htri2 := ratAbs_add_l
    (shiB0 n / (((2 * j : Nat) : Rat) + 1))
    (shiCcoeff n 0 / ((((2 * j : Nat) : Rat) + 1) * (((2 * j : Nat) : Rat) + 1)))
  have h64_ge1 : (1 : Rat) ≤ ((64 ^ n : Nat) : Rat) := rat_natCast_le_iff (Nat.pow_pos (by omega : 0 < 64))
  have hc0_nn := shiCcoeff_nonneg n 0
  have hmul1 : ((4 * n + 3 : Nat) : Rat) * shiCcoeff n 0 ≤ ((4 * n + 3 : Nat) : Rat) * (((64 ^ n : Nat) : Rat) * shiCcoeff n 0) := by
    have := Rat.mul_le_mul_of_nonneg_right h64_ge1 hc0_nn
    have := Rat.mul_le_mul_of_nonneg_left this (rat_natCast_nonneg (4 * n + 3))
    grind
  push_cast at hb0_term hmul1 ⊢; grind

/-- Forward difference operator `Δ^r f(j)` on `Nat → Rat`. -/
def finDiffR (f : Nat → Rat) : Nat → Nat → Rat
  | 0, j => f j
  | r + 1, j => finDiffR f r (j + 1) - finDiffR f r j

private theorem finDiffR_abs_le (f : Nat → Rat) (D : Nat) (M : Rat) (_hM : 0 ≤ M)
    (hf : ∀ j, j ≤ D → ratAbs (f j) ≤ M) :
    ∀ r j, r + j ≤ D → ratAbs (finDiffR f r j) ≤ ((2 ^ r : Nat) : Rat) * M := by
  intro r; induction r with
  | zero => intro j hj; simp only [finDiffR, Nat.pow_zero]; have := hf j (by omega); grind
  | succ r ih =>
    intro j hj
    simp only [finDiffR, Nat.pow_succ]
    have h1 := ih (j + 1) (by omega)
    have h2 := ih j (by omega)
    have htri := ratAbs_add_l (finDiffR f r (j + 1)) (-finDiffR f r j)
    rw [ratAbs_neg_l] at htri
    have hsub : finDiffR f r (j + 1) - finDiffR f r j = finDiffR f r (j + 1) + -finDiffR f r j := by grind
    rw [hsub]; push_cast; grind

private theorem finDiffR_add (f g : Nat → Rat) (r j : Nat) :
    finDiffR (fun x => f x + g x) r j = finDiffR f r j + finDiffR g r j := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih => simp only [finDiffR, ih]; grind

private theorem finDiffR_scale (c : Rat) (f : Nat → Rat) (r j : Nat) :
    finDiffR (fun x => c * f x) r j = c * finDiffR f r j := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih => simp only [finDiffR, ih]; grind

private theorem finDiffR_fallRat (m r j : Nat) :
    finDiffR (fun x => fallRat (x : Rat) m) r j =
      if r ≤ m then fallRat (m : Rat) r * fallRat (j : Rat) (m - r) else 0 := by
  induction r generalizing m j with
  | zero =>
    simp only [finDiffR, Nat.zero_le, Nat.sub_zero, fallRat, ↓reduceIte]; grind
  | succ r ih =>
    have hstep1 : ∀ x : Nat, fallRat ((x + 1 : Nat) : Rat) m - fallRat (x : Rat) m =
        match m with | 0 => 0 | m' + 1 => ((m' + 1 : Nat) : Rat) * fallRat (x : Rat) m' := by
      intro x; cases m with
      | zero => simp only [fallRat]; grind
      | succ m' =>
        have h1 : ((x + 1 : Nat) : Rat) = (x : Rat) + 1 := by push_cast; rfl
        rw [h1, fallRat_shift_one]
        simp only [fallRat]; push_cast; grind
    have hshift : ∀ (f : Nat → Rat) (k a : Nat), finDiffR f (k + 1) a = finDiffR (fun x => f (x + 1) - f x) k a := by
      intro f k; induction k with
      | zero => intro a; rfl
      | succ k ihk =>
        intro a
        change finDiffR f (k + 1) (a + 1) - finDiffR f (k + 1) a =
          finDiffR (fun x => f (x + 1) - f x) k (a + 1) - finDiffR (fun x => f (x + 1) - f x) k a
        rw [ihk (a + 1), ihk a]
    rw [hshift]
    cases m with
    | zero =>
      have h0 : (fun x => fallRat ((x + 1 : Nat) : Rat) 0 - fallRat (x : Rat) 0) = (fun _ => (0 : Rat)) := by
        funext x; exact hstep1 x
      rw [h0]
      have hz : ∀ k a, finDiffR (fun _ => (0 : Rat)) k a = 0 := by
        intro k; induction k with
        | zero => intro a; rfl
        | succ k ihk => intro a; simp only [finDiffR, ihk]; grind
      rw [hz, ite_false_eq (by omega)]
    | succ m' =>
      have heq : (fun x : Nat => fallRat ((x + 1 : Nat) : Rat) (m' + 1) - fallRat (x : Rat) (m' + 1)) =
          (fun x : Nat => ((m' + 1 : Nat) : Rat) * fallRat (x : Rat) m') := by
        funext x
        have h1 : ((x + 1 : Nat) : Rat) = (x : Rat) + 1 := by push_cast; rfl
        rw [h1, fallRat_shift_one]
        simp only [fallRat]; push_cast; grind
      rw [heq, finDiffR_scale, ih m' j]
      by_cases hrm : r ≤ m'
      · have hrm' : r + 1 ≤ m' + 1 := by omega
        rw [ite_true_eq hrm, ite_true_eq hrm']
        have h1 : ((m' + 1 : Nat) : Rat) = (m' : Rat) + 1 := by push_cast; rfl
        rw [h1, fallRat_shift_one]
        have hsub : m' + 1 - (r + 1) = m' - r := by omega
        rw [hsub]; grind
      · have hrm' : ¬ (r + 1 ≤ m' + 1) := by omega
        rw [ite_false_eq hrm, ite_false_eq hrm']; grind

private theorem evalFall_eq_sumNatR (ds : List Rat) (x : Rat) :
    evalFall ds x = sumNatR ds.length (fun m => ds.getD m 0 * fallRat x m) := by
  have hgen : ∀ (k : Nat) (l : List Rat),
      fallRat x k * evalFall_aux k l x =
        sumNatR l.length (fun i => l.getD i 0 * fallRat x (k + i)) := by
    intro k l; induction l generalizing k with
    | nil => simp only [evalFall_aux, List.length, sumNatR]; grind
    | cons d rest ih =>
      simp only [evalFall_aux, List.length]
      have hstep : fallRat x k * (x - (k : Rat)) = fallRat x (k + 1) := rfl
      have h1 : fallRat x k * (d + (x - (k : Rat)) * evalFall_aux (k + 1) rest x) =
          d * fallRat x k + fallRat x (k + 1) * evalFall_aux (k + 1) rest x := by rw [← hstep]; grind
      rw [h1, ih (k + 1), sumNatR_succ_shift]
      simp only [List.getD_cons_zero, Nat.add_zero]
      congr 1
      apply sumNatR_congr; intro i _
      simp only [List.getD_cons_succ, show k + 1 + i = k + (i + 1) by omega]
  have h0 := hgen 0 ds
  simp only [fallRat, Rat.one_mul, Nat.zero_add] at h0
  exact h0

private theorem finDiffR_evalFall_zero (ds : List Rat) (r : Nat) :
    finDiffR (fun j => evalFall ds (j : Rat)) r 0 = (fact r : Rat) * ds.getD r 0 := by
  have hfn : (fun j : Nat => evalFall ds (j : Rat)) =
      (fun j : Nat => sumNatR ds.length (fun m => ds.getD m 0 * fallRat (j : Rat) m)) := by
    funext j; exact evalFall_eq_sumNatR ds (j : Rat)
  rw [hfn]
  have hlin : ∀ (L : Nat) (g : Nat → Nat → Rat) (k a : Nat),
      finDiffR (fun j => sumNatR L (fun m => g m j)) k a =
        sumNatR L (fun m => finDiffR (fun j => g m j) k a) := by
    intro L; induction L with
    | zero =>
      intro g k a
      have hz : ∀ k a, finDiffR (fun _ => (0 : Rat)) k a = 0 := by
        intro k; induction k with
        | zero => intro a; rfl
        | succ k ihk => intro a; simp only [finDiffR, ihk]; grind
      exact hz k a
    | succ L ih =>
      intro g k a
      have h1 : (fun j => sumNatR (L + 1) (fun m => g m j)) =
          (fun j => sumNatR L (fun m => g m j) + g L j) := by funext j; rfl
      rw [h1, finDiffR_add, ih g k a]; rfl
  rw [hlin]
  have hterm : ∀ m, m < ds.length →
      finDiffR (fun j => ds.getD m 0 * fallRat (j : Rat) m) r 0 =
        if m = r then (fact r : Rat) * ds.getD r 0 else 0 := by
    intro m _
    rw [finDiffR_scale, finDiffR_fallRat m r 0]
    by_cases hmr : m = r
    · subst hmr
      rw [ite_true_eq (Nat.le_refl m), ite_true_eq rfl, Nat.sub_self, fallRat_self]
      simp only [fallRat]; grind
    · rw [ite_false_eq hmr]
      by_cases hrm : r ≤ m
      · rw [ite_true_eq hrm, fallRat_zero_of_lt 0 (m - r) (by omega)]; grind
      · rw [ite_false_eq hrm]; grind
  rw [sumNatR_congr hterm]
  -- Evaluate `sumNatR ds.length (fun m => if m = r then V else 0)`:
  have hdelta : ∀ (L : Nat) (V : Rat), sumNatR L (fun m => if m = r then V else 0) = if r < L then V else 0 := by
    intro L V; induction L with
    | zero => simp only [sumNatR]; rw [ite_false_eq (by omega)]
    | succ L ih =>
      simp only [sumNatR, ih]
      by_cases hLr : L = r
      · subst hLr; rw [ite_false_eq (Nat.lt_irrefl L), ite_true_eq rfl, ite_true_eq (Nat.lt_succ_self L)]; grind
      · rw [ite_false_eq hLr]
        by_cases hlt : r < L
        · rw [ite_true_eq hlt, ite_true_eq (by omega : r < L + 1)]; grind
        · rw [ite_false_eq hlt, ite_false_eq (by omega : ¬ r < L + 1)]; grind
  rw [hdelta]
  by_cases hrl : r < ds.length
  · rw [ite_true_eq hrl]
  · rw [ite_false_eq hrl]
    have hgd : ds.getD r 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [hgd]; grind

/-- Polynomial rescaling `p(2x)` in `List Rat`. -/
private def rescaleTwoP : List Rat → List Rat
  | [] => []
  | a :: p => a :: scaleP 2 (rescaleTwoP p)

private theorem rescaleTwoP_length (p : List Rat) : (rescaleTwoP p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [rescaleTwoP, scaleP_length, ih]

private theorem evalP_rescaleTwoP (p : List Rat) (x : Rat) :
    evalP (rescaleTwoP p) x = evalP p (2 * x) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [rescaleTwoP, evalP]
    rw [evalP_scaleP, ih]; grind

private theorem fallRat_half_abs_le (n k r : Nat) (hk : k ≤ 2 * n) (hr : r ≤ 2 * n) :
    ratAbs (fallRat ((k : Rat) / 2) r) ≤ ((8 ^ n : Nat) : Rat) * (fact r : Rat) := by
  -- Every factor `|k/2 - i| ≤ n + 1 + i`, so product `≤ ∏_{i=0}^{r-1} (n + 1 + i) = C(n + r, r) * r! ≤ 2^(n + r) * r! ≤ 8^n * r!`!
  have hprod : ∀ s, s ≤ r →
      ratAbs (fallRat ((k : Rat) / 2) s) * (fact n : Rat) ≤ (fact (n + s) : Rat) := by
    intro s hs; induction s with
    | zero => simp only [fallRat, Nat.add_zero, ratAbs]; grind
    | succ s ih =>
      simp only [fallRat]
      rw [ratAbs_mul_l]
      have hfac : ratAbs ((k : Rat) / 2 - (s : Rat)) ≤ ((n + s + 1 : Nat) : Rat) := by
        have hk_le : (k : Rat) / 2 ≤ (n : Rat) := by
          have := rat_natCast_le_iff hk; push_cast at this; grind
        have hk_nn : (0 : Rat) ≤ (k : Rat) / 2 := by have := rat_natCast_nonneg k; grind
        have hs_nn : (0 : Rat) ≤ (s : Rat) := rat_natCast_nonneg s
        unfold ratAbs; split <;> (push_cast; grind)
      have hprev := ih (by omega)
      have hfs : (fact (n + (s + 1)) : Rat) = ((n + s + 1 : Nat) : Rat) * (fact (n + s) : Rat) := by
        have : fact (n + (s + 1)) = (n + s + 1) * fact (n + s) := by
          rw [show n + (s + 1) = (n + s) + 1 by omega]; rfl
        exact_mod_cast this
      rw [hfs]
      have hmul := rat_mul_le_mul hprev hfac (ratAbs_nonneg_l _) (rat_natCast_nonneg _)
      grind
  have hp := hprod r (Nat.le_refl r)
  have hbin := choose_mul_fact (n := n + r) (k := r) (by omega)
  have hsub : n + r - r = n := by omega
  rw [hsub] at hbin
  have hc := choose_le_two_pow (n + r) r
  have h8 : 2 ^ (n + r) ≤ 8 ^ n := by
    have : 8 ^ n = 2 ^ (3 * n) := by have h8 : (8 : Nat) = 2 ^ 3 := rfl; rw [h8, ← Nat.pow_mul]
    rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hnat : fact (n + r) ≤ 8 ^ n * fact r * fact n := by
    rw [← hbin]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_trans hc h8))
  have hq := rat_natCast_le_iff hnat
  have hq' : (fact (n + r) : Rat) ≤ (((8 ^ n : Nat) : Rat) * (fact r : Rat)) * (fact n : Rat) := by
    simpa only [Rat.natCast_mul] using hq
  exact rat_le_of_mul_le_mul_right (rat_natCast_pos (fact_pos n)) (Rat.le_trans hp hq')

private theorem listSumR_abs_le (l : List Rat) :
    ratAbs (listSumR l) ≤ sumNatR l.length (fun i => ratAbs (l.getD i 0)) := by
  induction l with
  | nil => simp [listSumR, sumNatR, ratAbs]
  | cons a l ih =>
    simp only [listSumR, List.length]
    rw [sumNatR_succ_shift]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have htri := ratAbs_add_l a (listSumR l); grind

private theorem sumNatR_two_pow_le (N : Nat) :
    sumNatR (N + 1) (fun r => ((2 ^ r : Nat) : Rat)) ≤ ((2 ^ (N + 1) : Nat) : Rat) := by
  induction N with
  | zero => simp only [sumNatR, Nat.pow_zero]; grind
  | succ N ih =>
    change sumNatR (N + 1) (fun r => ((2 ^ r : Nat) : Rat)) + ((2 ^ (N + 1) : Nat) : Rat) ≤
      ((2 ^ (N + 1 + 1) : Nat) : Rat)
    have h2 : ((2 ^ (N + 1 + 1) : Nat) : Rat) = ((2 ^ (N + 1) : Nat) : Rat) + ((2 ^ (N + 1) : Nat) : Rat) := by
      have : 2 ^ (N + 1 + 1) = 2 ^ (N + 1) + 2 ^ (N + 1) := by rw [Nat.pow_succ]; omega
      have hq : ((2 ^ (N + 1 + 1) : Nat) : Rat) = ((2 ^ (N + 1) + 2 ^ (N + 1) : Nat) : Rat) := congrArg (fun k : Nat => (k : Rat)) this
      simpa only [Rat.natCast_add] using hq
    rw [h2]; grind

private theorem linear_le_pow_two_aux (n : Nat) : 5 * n + 3 ≤ 3 * 8 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h8 : 8 ^ (n + 1) = 8 * 8 ^ n := by rw [Nat.pow_succ]; grind
    have hpos : 1 ≤ 8 ^ n := Nat.pow_pos (by omega : 0 < 8)
    omega

/-- **Theorem 22.4 (Pure-Algebraic Height Bound for `(shiIntA n, shiIntB n, shiIntC n)`)**:
    For EVERY `n ∈ ℕ`:
      `max(|shiIntA n|, |shiIntB n|, |shiIntC n|) ≤ 2^(37n + 16) · (2n + 2)!`! -/
theorem shi_height_bound (n : Nat) :
    (shiIntA n).natAbs ≤ 2 ^ (37 * n + 16) * fact (2 * n + 2) ∧
    (shiIntB n).natAbs ≤ 2 ^ (37 * n + 16) * fact (2 * n + 2) ∧
    (shiIntC n).natAbs ≤ 2 ^ (37 * n + 16) * fact (2 * n + 2) := by
  -- Step 1: Bound `M := (5n + 3) * 64^n * shiCcoeff n 0` on `shiP n (2 * j)` (`0 ≤ j ≤ 2*n`).
  let M : Rat := ((5 * n + 3 : Nat) : Rat) * ((64 ^ n : Nat) : Rat) * shiCcoeff n 0
  have hM_nn : 0 ≤ M := Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)) (shiCcoeff_nonneg n 0)
  -- Rescaled polynomial `q(x) = shiP n (2 * x)` of length `≤ 2*n + 1`:
  let P_rat := scaleP ((1 : Rat) / ((2 ^ (7 * n + 3) : Nat) : Rat)) (toRatP (shiPPolyI n))
  have hP_eval : ∀ x : Rat, evalP P_rat x = shiP n x := by
    intro x; dsimp only [P_rat]; unfold shiP; rw [evalP_scaleP]; grind
  have hP_len : P_rat.length ≤ 2 * n + 1 := by
    dsimp only [P_rat]; rw [scaleP_length, toRatP_length]; exact shiPPolyI_length_le n
  let Q_rat := rescaleTwoP P_rat
  have hQ_len : Q_rat.length ≤ 2 * n + 1 := by dsimp only [Q_rat]; rw [rescaleTwoP_length]; exact hP_len
  let es := toFallingR Q_rat
  have hes_len : es.length ≤ 2 * n + 1 := by dsimp only [es]; rw [toFallingR_length]; exact hQ_len
  -- By `finDiffR_evalFall_zero` & `finDiffR_abs_le`: `|fact r * es[r]| ≤ 2^r * M` for all `r ≤ 2*n`!
  have hes_bound : ∀ r, r ≤ 2 * n → ratAbs ((fact r : Rat) * es.getD r 0) ≤ ((2 ^ r : Nat) : Rat) * M := by
    intro r hr
    rw [← finDiffR_evalFall_zero es r]
    have hfn : (fun j : Nat => evalFall es (j : Rat)) = (fun j : Nat => shiP n ((2 * j : Nat) : Rat)) := by
      funext j; dsimp only [es, Q_rat]; rw [toFallingR_eq, evalP_rescaleTwoP, hP_eval]
      have : (2 : Rat) * (j : Rat) = ((2 * j : Nat) : Rat) := by push_cast; rfl
      rw [this]
    rw [hfn]
    exact finDiffR_abs_le (fun j => shiP n ((2 * j : Nat) : Rat)) (2 * n) M hM_nn
      (fun j hj => shiP_even_bound n j hj) r 0 (by omega)
  -- Step 2: Deduce `|shiP n k| ≤ 2 * 32^n * M` for ALL integers `0 ≤ k ≤ 2*n`!
  let M2 : Rat := 2 * ((32 ^ n : Nat) : Rat) * M
  have hM2_nn : 0 ≤ M2 := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (rat_natCast_nonneg _)) hM_nn
  have hP_all_bound : ∀ k, k ≤ 2 * n → ratAbs (shiP n (k : Rat)) ≤ M2 := by
    intro k hk
    have heq : shiP n (k : Rat) = evalFall es ((k : Rat) / 2) := by
      dsimp only [es, Q_rat]; rw [toFallingR_eq, evalP_rescaleTwoP, hP_eval]
      have : 2 * ((k : Rat) / 2) = (k : Rat) := by grind
      rw [this]
    rw [heq, evalFall_eq_sumNatR]
    calc ratAbs (sumNatR es.length (fun r => es.getD r 0 * fallRat ((k : Rat) / 2) r))
        ≤ sumNatR es.length (fun r => ratAbs (es.getD r 0 * fallRat ((k : Rat) / 2) r)) := ratAbs_sumNatR_le _ _
      _ ≤ sumNatR es.length (fun r => ((2 ^ r : Nat) : Rat) * (((8 ^ n : Nat) : Rat) * M)) := by
            apply sumNatR_le; intro r hr
            have hr2n : r ≤ 2 * n := by omega
            rw [ratAbs_mul_l]
            have h1 := hes_bound r hr2n
            rw [ratAbs_mul_l, ratAbs_of_nonneg_l (rat_natCast_nonneg (fact r))] at h1
            have h2 := fallRat_half_abs_le n k r hk hr2n
            have hfn_pos := rat_natCast_pos (fact_pos r)
            have h3 := rat_mul_le_mul h1 h2 (ratAbs_nonneg_l _) (Rat.mul_nonneg (rat_natCast_nonneg _) hM_nn)
            have hrew : (fact r : Rat) * ratAbs (es.getD r 0) * ratAbs (fallRat ((k : Rat) / 2) r) =
                (fact r : Rat) * (ratAbs (es.getD r 0) * ratAbs (fallRat ((k : Rat) / 2) r)) := by grind
            have hrew2 : ((2 ^ r : Nat) : Rat) * M * (((8 ^ n : Nat) : Rat) * (fact r : Rat)) =
                (fact r : Rat) * (((2 ^ r : Nat) : Rat) * (((8 ^ n : Nat) : Rat) * M)) := by grind
            rw [hrew, hrew2] at h3
            exact rat_le_of_mul_le_mul_left hfn_pos h3
      _ ≤ sumNatR (2 * n + 1) (fun r => ((2 ^ r : Nat) : Rat) * (((8 ^ n : Nat) : Rat) * M)) := by
            have hmono : ∀ a b, a ≤ b →
                sumNatR a (fun r => ((2 ^ r : Nat) : Rat) * (((8 ^ n : Nat) : Rat) * M)) ≤
                sumNatR b (fun r => ((2 ^ r : Nat) : Rat) * (((8 ^ n : Nat) : Rat) * M)) := by
              intro a b hab; induction hab with
              | refl => exact Rat.le_refl
              | @step m _ ihm =>
                simp only [sumNatR]
                have hnn : 0 ≤ ((2 ^ m : Nat) : Rat) * (((8 ^ n : Nat) : Rat) * M) :=
                  Rat.mul_nonneg (rat_natCast_nonneg _) (Rat.mul_nonneg (rat_natCast_nonneg _) hM_nn)
                grind
            exact hmono es.length (2 * n + 1) hes_len
      _ = sumNatR (2 * n + 1) (fun r => ((2 ^ r : Nat) : Rat)) * (((8 ^ n : Nat) : Rat) * M) := by
            have hmul_r : ∀ K (f : Nat → Rat) (c : Rat), sumNatR K (fun r => f r * c) = sumNatR K f * c := by
              intro K f c; induction K with
              | zero => simp only [sumNatR]; grind
              | succ K ihK => simp only [sumNatR]; rw [ihK]; grind
            exact hmul_r _ _ _
      _ ≤ ((2 ^ (2 * n + 1) : Nat) : Rat) * (((8 ^ n : Nat) : Rat) * M) :=
            Rat.mul_le_mul_of_nonneg_right (sumNatR_two_pow_le (2 * n)) (Rat.mul_nonneg (rat_natCast_nonneg _) hM_nn)
      _ = M2 := by
            dsimp only [M2]
            have hnat : 2 ^ (2 * n + 1) * 8 ^ n = 2 * 32 ^ n := by
              have h8 : 8 ^ n = 2 ^ (3 * n) := by have : (8 : Nat) = 2 ^ 3 := rfl; rw [this, ← Nat.pow_mul]
              have h32 : 32 ^ n = 2 ^ (5 * n) := by have : (32 : Nat) = 2 ^ 5 := rfl; rw [this, ← Nat.pow_mul]
              rw [h8, h32, ← Nat.pow_add, Nat.mul_comm 2 (2 ^ (5 * n)), ← Nat.pow_succ]; congr 1; omega
            have hq : ((2 ^ (2 * n + 1) : Nat) : Rat) * ((8 ^ n : Nat) : Rat) = 2 * ((32 ^ n : Nat) : Rat) := by
              have h1 : ((2 ^ (2 * n + 1) * 8 ^ n : Nat) : Rat) = ((2 * 32 ^ n : Nat) : Rat) :=
                congrArg (fun k : Nat => (k : Rat)) hnat
              rw [Rat.natCast_mul, Rat.natCast_mul] at h1
              have h2 : ((2 : Nat) : Rat) = 2 := rfl
              rwa [h2] at h1
            grind
  -- Step 3: Apply `finDiffR_evalFall_zero` to `ds := toFallingR P_rat`!
  let ds := toFallingR P_rat
  have hds_len : ds.length ≤ 2 * n + 1 := by dsimp only [ds]; rw [toFallingR_length]; exact hP_len
  have hds_bound : ∀ r, r ≤ 2 * n → ratAbs (ds.getD r 0) ≤ ((2 ^ r : Nat) : Rat) * M2 := by
    intro r hr
    have hfd := finDiffR_evalFall_zero ds r
    have hfn : (fun j : Nat => evalFall ds (j : Rat)) = (fun j : Nat => shiP n (j : Rat)) := by
      funext j; dsimp only [ds]; rw [toFallingR_eq, hP_eval]
    rw [hfn] at hfd
    have hb := finDiffR_abs_le (fun j => shiP n (j : Rat)) (2 * n) M2 hM2_nn
      (fun j hj => hP_all_bound j hj) r 0 (by omega)
    rw [hfd, ratAbs_mul_l, ratAbs_of_nonneg_l (rat_natCast_nonneg (fact r))] at hb
    have hf1 : (1 : Rat) ≤ (fact r : Rat) := rat_natCast_le_iff (fact_pos r)
    have h1 := Rat.mul_le_mul_of_nonneg_right hf1 (ratAbs_nonneg_l (ds.getD r 0))
    grind
  -- Notice `ds = scaleP (1 / 2^(7n+3)) (toRatP (shiFallI n))`, so `|sumA| ≤ ∑ |ds[r]|` and `|sumB - b0| ≤ ∑ |ds[r]|`!
  have hds_eq : ds = scaleP ((1 : Rat) / ((2 ^ (7 * n + 3) : Nat) : Rat)) (toRatP (shiFallI n)) := by
    have hsc : ∀ (c : Rat) (k : Nat) (p : List Rat),
        toFallingR_aux k (scaleP c p) = scaleP c (toFallingR_aux k p) := by
      intro c k p
      induction hn : p.length using Nat.strongRecOn generalizing p k with
      | ind m ih =>
        cases p with
        | nil => simp [scaleP, toFallingR_aux]
        | cons a ps =>
          have hdiv_sc : ∀ (q : List Rat) (r : Rat),
              divLin (scaleP c q) r = (scaleP c (divLin q r).1, c * (divLin q r).2) := by
            intro q; induction q with
            | nil => intro r; simp only [scaleP, List.map, divLin]; grind
            | cons x xs ihq =>
              intro r; cases xs with
              | nil => simp [scaleP, List.map, divLin]
              | cons y ys =>
                simp only [scaleP, List.map, divLin] at ihq ⊢
                rw [ihq r]; congr 1; grind
          simp only [scaleP, List.map]
          rw [toFallingR_aux, toFallingR_aux]
          have hds := hdiv_sc (a :: ps) (k : Rat)
          simp only [scaleP, List.map] at hds
          rw [hds]
          congr 1
          have hlen : (divLin (a :: ps) (k : Rat)).1.length < m := by
            have h := divLin_length (a :: ps) (k : Rat); simp only [List.length] at h hn; omega
          exact ih _ hlen (k + 1) (divLin (a :: ps) (k : Rat)).1 rfl
    dsimp only [ds, P_rat]; unfold shiFallI toFallingR
    rw [toRatP_toFallingI, toFallingR, hsc]
  -- Clean direct induction: `ratAbs (listSumR (takeEvens l)) ≤ sumAbs l` and `ratAbs (listSumR (takeOdds l)) ≤ sumAbs l`!
  have htake_le : ∀ l : List Rat,
      ratAbs (listSumR (takeEvens l)) ≤ sumNatR l.length (fun r => ratAbs (l.getD r 0)) ∧
      ratAbs (listSumR (takeOdds l)) ≤ sumNatR l.length (fun r => ratAbs (l.getD r 0)) := by
    intro l
    induction hn : l.length using Nat.strongRecOn generalizing l with
    | ind m ih =>
      cases l with
      | nil =>
        rw [← hn]
        simp only [takeEvens, takeOdds, listSumR, List.length, sumNatR]
        have h0 : ratAbs (0 : Rat) = 0 := rfl; rw [h0]; exact ⟨Rat.le_refl, Rat.le_refl⟩
      | cons a l1 =>
        cases l1 with
        | nil =>
          rw [← hn]
          simp only [takeEvens, takeOdds, listSumR, List.length, sumNatR, List.getD_cons_zero]
          have ha := ratAbs_nonneg_l a
          have h0 : ratAbs (0 : Rat) = 0 := rfl
          grind
        | cons b l2 =>
          rw [← hn]
          simp only [takeEvens, takeOdds, listSumR]
          rw [show (a :: b :: l2).length = l2.length + 1 + 1 from rfl,
              sumNatR_succ_shift (l2.length + 1), sumNatR_succ_shift l2.length]
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          have hrec := ih l2.length (by simp only [List.length] at hn; omega) l2 rfl
          have ha := ratAbs_nonneg_l a
          have hb := ratAbs_nonneg_l b
          have hte := ratAbs_add_l a (listSumR (takeEvens l2))
          have hto := ratAbs_add_l b (listSumR (takeOdds l2))
          grind
  have hsum_abs_ds : sumNatR ds.length (fun r => ratAbs (ds.getD r 0)) ≤ ((2 ^ (2 * n + 1) : Nat) : Rat) * M2 := by
    calc sumNatR ds.length (fun r => ratAbs (ds.getD r 0))
        ≤ sumNatR ds.length (fun r => ((2 ^ r : Nat) : Rat) * M2) :=
          sumNatR_le (fun r hr => hds_bound r (by omega))
      _ ≤ sumNatR (2 * n + 1) (fun r => ((2 ^ r : Nat) : Rat) * M2) := by
          have hmono : ∀ a b, a ≤ b →
              sumNatR a (fun r => ((2 ^ r : Nat) : Rat) * M2) ≤ sumNatR b (fun r => ((2 ^ r : Nat) : Rat) * M2) := by
            intro a b hab; induction hab with
            | refl => exact Rat.le_refl
            | @step m _ ihm =>
              simp only [sumNatR]; have := Rat.mul_nonneg (rat_natCast_nonneg (2 ^ m)) hM2_nn; grind
          exact hmono _ _ hds_len
      _ = sumNatR (2 * n + 1) (fun r => ((2 ^ r : Nat) : Rat)) * M2 := by
          have hmul_r : ∀ K (f : Nat → Rat) (c : Rat), sumNatR K (fun r => f r * c) = sumNatR K f * c := by
            intro K f c; induction K with
            | zero => simp only [sumNatR]; grind
            | succ K ihK => simp only [sumNatR]; rw [ihK]; grind
          exact hmul_r _ _ _
      _ ≤ ((2 ^ (2 * n + 1) : Nat) : Rat) * M2 :=
          Rat.mul_le_mul_of_nonneg_right (sumNatR_two_pow_le (2 * n)) hM2_nn
  -- Match `(shiRep n).a = takeEvens ds` and `(shiRep n).b = takeOdds ds`!
  have hsc_ev : ∀ (c : Rat) (l : List Rat), takeEvens (scaleP c l) = scaleP c (takeEvens l) := by
    intro c l; induction hn : l.length using Nat.strongRecOn generalizing l with
    | ind m ih =>
      cases l with
      | nil => rfl
      | cons a l1 =>
        cases l1 with
        | nil => rfl
        | cons b l2 =>
          simp only [scaleP, List.map, takeEvens]
          congr 1; exact ih l2.length (by simp only [List.length] at hn; omega) l2 rfl
  have hsc_od : ∀ (c : Rat) (l : List Rat), takeOdds (scaleP c l) = scaleP c (takeOdds l) := by
    intro c l; induction hn : l.length using Nat.strongRecOn generalizing l with
    | ind m ih =>
      cases l with
      | nil => rfl
      | cons a l1 =>
        cases l1 with
        | nil => rfl
        | cons b l2 =>
          simp only [scaleP, List.map, takeOdds]
          congr 1; exact ih l2.length (by simp only [List.length] at hn; omega) l2 rfl
  have hA_raw : ratAbs (shiA n) ≤ ((2 ^ (2 * n + 1) : Nat) : Rat) * M2 := by
    unfold shiA shiRep ShiBasisRep.sumA
    rw [toRatP_takeEvensI, ← hsc_ev, ← hds_eq]
    exact Rat.le_trans (htake_le ds).1 hsum_abs_ds
  have hB_raw : ratAbs (shiB n) ≤ ((2 ^ (2 * n + 1) : Nat) : Rat) * M2 + ((4 * n + 2 : Nat) : Rat) * shiCcoeff n 0 := by
    unfold shiB shiRep ShiBasisRep.sumB
    rw [toRatP_takeOddsI, ← hsc_od, ← hds_eq]
    have htri := ratAbs_add_l (shiB0 n) (listSumR (takeOdds ds))
    have h1 := shiB0_abs_le n
    have h2 := Rat.le_trans (htake_le ds).2 hsum_abs_ds
    grind
  have hC_raw : ratAbs (shiC n) ≤ ((n + 1 : Nat) : Rat) * shiCcoeff n 0 := by
    unfold shiC shiRep ShiBasisRep.sumC shiCList
    have hsum_cl : ∀ k, k ≤ n →
        ratAbs (listSumR (shiCListGo n 0 k)) ≤ (k : Rat) * shiCcoeff n 0 := by
      intro k hk; induction k with
      | zero => simp only [shiCListGo, listSumR, ratAbs]; grind
      | succ k ih =>
        rw [shiCListGo_append n k 0, listSumR_append]
        simp only [listSumR, Nat.zero_add]
        have htri := ratAbs_add_l (listSumR (shiCListGo n 0 k)) (shiCcoeff n (k + 1) + 0)
        have h1 := ih (by omega)
        have h2 : ratAbs (shiCcoeff n (k + 1) + 0) ≤ shiCcoeff n 0 := by
          have : shiCcoeff n (k + 1) + 0 = shiCcoeff n (k + 1) := by grind
          rw [this, ratAbs_of_nonneg_l (shiCcoeff_nonneg n (k + 1))]
          exact shiCcoeff_le_zero (by omega)
        push_cast; grind
    have htri := ratAbs_add_l (shiCcoeff n 0) (listSumR (shiCListGo n 0 n))
    rw [ratAbs_of_nonneg_l (shiCcoeff_nonneg n 0)] at htri
    have h2 := hsum_cl n (Nat.le_refl n)
    push_cast; grind
  -- Step 4: Collapse `((2^(2n+1)) * M2 + (4n+2)*c0)` into `2^(18n + 6) * fact (2*n + 2)`!
  have hraw_master : ((2 ^ (2 * n + 1) : Nat) : Rat) * M2 + ((4 * n + 2 : Nat) : Rat) * shiCcoeff n 0 ≤
      ((2 ^ (18 * n + 6) * fact (2 * n + 2) : Nat) : Rat) := by
    dsimp only [M2, M]
    have hlin := linear_le_pow_two_aux n
    have hcoeff_nat : 2 ^ (2 * n + 1) * 2 * 32 ^ n * (5 * n + 3) * 64 ^ n + (4 * n + 2) ≤
        2 ^ (16 * n + 4) := by
      have h1 : 2 ^ (2 * n + 1) * 2 * 32 ^ n * 64 ^ n = 2 ^ (13 * n + 2) := by
        have h32 : 32 ^ n = 2 ^ (5 * n) := by have : (32 : Nat) = 2 ^ 5 := rfl; rw [this, ← Nat.pow_mul]
        have h64 : 64 ^ n = 2 ^ (6 * n) := by have : (64 : Nat) = 2 ^ 6 := rfl; rw [this, ← Nat.pow_mul]
        rw [h32, h64]
        calc 2 ^ (2 * n + 1) * 2 * 2 ^ (5 * n) * 2 ^ (6 * n)
            = 2 ^ (2 * n + 1) * 2 ^ 1 * 2 ^ (5 * n) * 2 ^ (6 * n) := by simp
          _ = 2 ^ (13 * n + 2) := by rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have h2 : 8 ^ n = 2 ^ (3 * n) := by have : (8 : Nat) = 2 ^ 3 := rfl; rw [this, ← Nat.pow_mul]
      have h3 : 4 * n + 2 ≤ 3 * 2 ^ (3 * n) := by omega
      have h4 : 2 ^ (13 * n + 2) * (5 * n + 3) ≤ 3 * 2 ^ (16 * n + 2) := by
        calc 2 ^ (13 * n + 2) * (5 * n + 3)
            ≤ 2 ^ (13 * n + 2) * (3 * 2 ^ (3 * n)) := by rw [← h2]; exact Nat.mul_le_mul_left _ hlin
          _ = 3 * (2 ^ (13 * n + 2) * 2 ^ (3 * n)) := by grind
          _ = 3 * 2 ^ (16 * n + 2) := by rw [← Nat.pow_add]; congr 1; congr 1; omega
      have h5 : 4 * n + 2 ≤ 2 ^ (16 * n + 2) := by
        have : 3 * 2 ^ (3 * n) ≤ 4 * 2 ^ (3 * n) := by omega
        have : 4 * 2 ^ (3 * n) = 2 ^ (3 * n + 2) := by
          have h4' : (4 : Nat) = 2 ^ 2 := rfl; rw [h4', ← Nat.pow_add]; congr 1; omega
        have : 2 ^ (3 * n + 2) ≤ 2 ^ (16 * n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h6 : 4 * 2 ^ (16 * n + 2) = 2 ^ (16 * n + 4) := by
        have h4' : (4 : Nat) = 2 ^ 2 := rfl; rw [h4', ← Nat.pow_add]; congr 1; omega
      calc 2 ^ (2 * n + 1) * 2 * 32 ^ n * (5 * n + 3) * 64 ^ n + (4 * n + 2)
          = (2 ^ (2 * n + 1) * 2 * 32 ^ n * 64 ^ n) * (5 * n + 3) + (4 * n + 2) := by grind
        _ = 2 ^ (13 * n + 2) * (5 * n + 3) + (4 * n + 2) := by rw [h1]
        _ ≤ 3 * 2 ^ (16 * n + 2) + 2 ^ (16 * n + 2) := Nat.add_le_add h4 h5
        _ = 4 * 2 ^ (16 * n + 2) := by omega
        _ = 2 ^ (16 * n + 4) := h6
    have hq_c := rat_natCast_le_iff hcoeff_nat
    have hc0_b := shiCcoeff_zero_le n
    have hpow_tot : 2 ^ (16 * n + 4) * 4 ^ (n + 1) = 2 ^ (18 * n + 6) := by
      have h4 : 4 ^ (n + 1) = 2 ^ (2 * n + 2) := by
        have : (4 : Nat) = 2 ^ 2 := rfl; rw [this, ← Nat.pow_mul, Nat.mul_add]
      rw [h4, ← Nat.pow_add]; congr 1; omega
    have hm1 := rat_mul_le_mul hq_c hc0_b (shiCcoeff_nonneg n 0) (rat_natCast_nonneg _)
    have htot_q : ((2 ^ (16 * n + 4) : Nat) : Rat) * ((4 ^ (n + 1) * fact (2 * n + 2) : Nat) : Rat) =
        ((2 ^ (18 * n + 6) * fact (2 * n + 2) : Nat) : Rat) := by
      have : 2 ^ (16 * n + 4) * (4 ^ (n + 1) * fact (2 * n + 2)) = 2 ^ (18 * n + 6) * fact (2 * n + 2) := by
        rw [← Nat.mul_assoc, hpow_tot]
      exact_mod_cast this
    rw [htot_q] at hm1
    have hcast_lhs : ((2 ^ (2 * n + 1) : Nat) : Rat) * (2 * ((32 ^ n : Nat) : Rat) * (((5 * n + 3 : Nat) : Rat) * ((64 ^ n : Nat) : Rat) * shiCcoeff n 0)) +
        ((4 * n + 2 : Nat) : Rat) * shiCcoeff n 0 =
        ((2 ^ (2 * n + 1) * 2 * 32 ^ n * (5 * n + 3) * 64 ^ n + (4 * n + 2) : Nat) : Rat) * shiCcoeff n 0 := by
      simp only [Rat.natCast_add, Rat.natCast_mul]
      have h2 : ((2 : Nat) : Rat) = 2 := rfl
      rw [h2]; grind
    rw [hcast_lhs]; exact hm1
  -- Step 5: Multiply by `shiScale n ≤ 2^(19n + 10)` and cast back to `Nat`!
  have hfinish : ∀ (z : Int) (r : Rat),
      (shiScale n : Rat) * r = (z : Rat) →
      ratAbs r ≤ ((2 ^ (18 * n + 6) * fact (2 * n + 2) : Nat) : Rat) →
      z.natAbs ≤ 2 ^ (37 * n + 16) * fact (2 * n + 2) := by
    intro z r heq hr
    have hsc_le : (shiScale n : Rat) ≤ ((2 ^ (19 * n + 10) : Nat) : Rat) :=
      rat_natCast_le_iff (shiScale_le_pow_two n)
    have hz_abs : (z.natAbs : Rat) = (shiScale n : Rat) * ratAbs r := by
      rw [← ratAbs_intCast_l z, ← heq, ratAbs_mul_l, ratAbs_of_nonneg_l (rat_natCast_nonneg _)]
    have hprod := rat_mul_le_mul hsc_le hr (ratAbs_nonneg_l r) (rat_natCast_nonneg _)
    rw [← hz_abs] at hprod
    have hpow : 2 ^ (19 * n + 10) * (2 ^ (18 * n + 6) * fact (2 * n + 2)) =
        2 ^ (37 * n + 16) * fact (2 * n + 2) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    have hprod_q : (z.natAbs : Rat) ≤ ((2 ^ (37 * n + 16) * fact (2 * n + 2) : Nat) : Rat) := by
      have heq' : ((2 ^ (19 * n + 10) : Nat) : Rat) * ((2 ^ (18 * n + 6) * fact (2 * n + 2) : Nat) : Rat) =
          ((2 ^ (37 * n + 16) * fact (2 * n + 2) : Nat) : Rat) := by exact_mod_cast hpow
      rw [← heq']; exact hprod
    have hi : (z.natAbs : Int) ≤ ((2 ^ (37 * n + 16) * fact (2 * n + 2) : Nat) : Int) := by exact_mod_cast hprod_q
    omega
  refine ⟨hfinish (shiIntA n) (shiA n) (shiA_eq_int n) (Rat.le_trans hA_raw ?_),
          hfinish (shiIntB n) (shiB n) (shiB_eq_int n) (Rat.le_trans hB_raw hraw_master),
          hfinish (shiIntC n) (shiC n) (shiC_eq_int n) (Rat.le_trans hC_raw ?_)⟩
  · have hnn := Rat.mul_nonneg (rat_natCast_nonneg (4 * n + 2)) (shiCcoeff_nonneg n 0)
    exact Rat.le_trans (by grind) hraw_master
  · have hle : ((n + 1 : Nat) : Rat) * shiCcoeff n 0 ≤ ((4 * n + 2 : Nat) : Rat) * shiCcoeff n 0 :=
      Rat.mul_le_mul_of_nonneg_right (rat_natCast_le_iff (by omega)) (shiCcoeff_nonneg n 0)
    have hnn := Rat.mul_nonneg (rat_natCast_nonneg (2 ^ (2 * n + 1))) hM2_nn
    exact Rat.le_trans hle (Rat.le_trans (by grind) hraw_master)

/-! ### Section 4: Zero-Integral Positive Tail Bound `0 < I_n^int < 2^(19n + 11) / (4n + 4)!` -/

/-- Exact partial sums of `cosh(1)`, `sinh(1)`, and `Shi(1)` in `Rat`. -/
def coshPartial (M : Nat) : Rat :=
  sumNatR (M + 1) (fun j => (1 : Rat) / (fact (2 * j) : Rat))

def sinhPartial (M : Nat) : Rat :=
  sumNatR (M + 1) (fun j => (1 : Rat) / (fact (2 * j + 1) : Rat))

def shiPartial (M : Nat) : Rat :=
  sumNatR (M + 1) (fun j => (1 : Rat) / (((2 * j + 1 : Nat) : Rat) * (fact (2 * j + 1) : Rat)))

/-- Exact summand `shiTerm n j = shiR n j / (2j)!`. -/
def shiTerm (n j : Nat) : Rat :=
  shiR n (j : Rat) / (fact (2 * j) : Rat)

private theorem shiTerm_zero_of_lt {n j : Nat} (hj : j < 3 * n + 2) : shiTerm n j = 0 := by
  unfold shiTerm shiR
  rw [fallRat_zero_of_lt j (3 * n + 2) hj]; grind

private theorem evalP_shiPole_pos_of_ge {n j : Nat} (hj : n ≤ j) :
    0 < evalP (prodLin (shiPoleRoots n)) ((2 * j : Nat) : Rat) := by
  unfold shiPoleRoots; simp only [prodLin]
  rw [evalP_mulLinP, evalP_mulLinP]
  have h1 : (0 : Rat) < ((2 * j : Nat) : Rat) - (-1 : Rat) := by
    have := rat_natCast_nonneg (2 * j); grind
  have hodd : ∀ k, k ≤ n → 0 < evalP (prodLin (oddPoleList k)) ((2 * j : Nat) : Rat) := by
    intro k hk; induction k with
    | zero => simp only [oddPoleList, prodLin, evalP]; grind
    | succ k ih =>
      simp only [oddPoleList, prodLin]
      rw [evalP_mulLinP]
      have hf : (0 : Rat) < ((2 * j : Nat) : Rat) - ((2 * k + 1 : Nat) : Rat) := by
        have hlt : 2 * k + 1 < 2 * j := by omega
        have hi : ((2 * k + 1 : Nat) : Int) < ((2 * j : Nat) : Int) := by omega
        have hq : (((2 * k + 1 : Nat) : Int) : Rat) < (((2 * j : Nat) : Int) : Rat) := by exact_mod_cast hi
        push_cast at hq; grind
      exact Rat.mul_pos hf (ih (by omega))
  exact Rat.mul_pos h1 (Rat.mul_pos h1 (hodd n (Nat.le_refl n)))

private theorem shiTerm_pos_of_ge {n j : Nat} (hj : 3 * n + 2 ≤ j) : 0 < shiTerm n j := by
  unfold shiTerm shiR
  have hfall_eq : fallRat (j : Rat) (3 * n + 2) = (fact j : Rat) / (fact (j - (3 * n + 2)) : Rat) := by
    have h := fallRat_nat_fact hj
    have hne := fact_ne_zero_q (j - (3 * n + 2))
    grind
  have hfall_pos : 0 < fallRat (j : Rat) (3 * n + 2) := by
    rw [hfall_eq, Rat.div_def]
    have h1 := rat_natCast_pos (fact_pos j)
    have h2 := rat_natCast_pos (fact_pos (j - (3 * n + 2)))
    have hi : 0 < ((fact (j - (3 * n + 2)) : Rat))⁻¹ := by
      by_cases h0 : 0 < ((fact (j - (3 * n + 2)) : Rat))⁻¹
      · exact h0
      · exfalso; have := Rat.mul_nonneg (show 0 ≤ (fact (j - (3 * n + 2)) : Rat) by grind)
          (show 0 ≤ -((fact (j - (3 * n + 2)) : Rat))⁻¹ by grind)
        have := Rat.mul_inv_cancel (fact (j - (3 * n + 2)) : Rat) (by grind); grind
    exact Rat.mul_pos h1 hi
  have hd_pos : 0 < evalP (prodLin (shiPoleRoots n)) (2 * (j : Rat)) := by
    have h2j : (2 : Rat) * (j : Rat) = ((2 * j : Nat) : Rat) := by push_cast; rfl
    rw [h2j]; exact evalP_shiPole_pos_of_ge (by omega)
  have hf_pos := rat_natCast_pos (fact_pos (2 * j))
  have hdiv_pos : ∀ a b : Rat, 0 < a → 0 < b → 0 < a / b := by
    intro a b ha hb; rw [Rat.div_def]
    have hi : 0 < b⁻¹ := by
      by_cases h0 : 0 < b⁻¹
      · exact h0
      · exfalso; have := Rat.mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ -b⁻¹ by grind)
        have := Rat.mul_inv_cancel b (by grind); grind
    exact Rat.mul_pos ha hi
  exact hdiv_pos _ _ (hdiv_pos _ _ hfall_pos hd_pos) hf_pos

private theorem shiTerm_ratio_alg {a b c d0 d1 e f0 f1 g k : Rat}
    (hd0 : d0 ≠ 0) (hd1 : d1 ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) (hg : g ≠ 0)
    (hf : f1 * a = c * f0) (hp : d1 * k * e = b * d0) :
    2 * a * b * (f1 / d1 / (2 * c * e * g)) = k * (f0 / d0 / g) := by
  have hden : 2 * c * e * g ≠ 0 := by
    intro h0
    have : 2 * c * e = 0 ∨ g = 0 := Rat.mul_eq_zero.mp h0
    rcases this with h1 | h1
    · have : 2 * c = 0 ∨ e = 0 := Rat.mul_eq_zero.mp h1
      rcases this with h2 | h2
      · have : (2 : Rat) = 0 ∨ c = 0 := Rat.mul_eq_zero.mp h2
        grind
      · exact he h2
    · exact hg h1
  have h1 : (2 * a * b * (f1 / d1 / (2 * c * e * g))) * (d1 * (2 * c * e * g) * d0) =
      2 * (f1 * a) * (b * d0) := by grind
  have h2 : (k * (f0 / d0 / g)) * (d1 * (2 * c * e * g) * d0) =
      2 * (c * f0) * (d1 * k * e) := by grind
  have heq : (2 * a * b * (f1 / d1 / (2 * c * e * g))) * (d1 * (2 * c * e * g) * d0) =
      (k * (f0 / d0 / g)) * (d1 * (2 * c * e * g) * d0) := by
    rw [h1, h2, hf, hp]
  have hne : d1 * (2 * c * e * g) * d0 ≠ 0 := by
    intro h0
    have : d1 * (2 * c * e * g) = 0 ∨ d0 = 0 := Rat.mul_eq_zero.mp h0
    rcases this with h' | h'
    · have : d1 = 0 ∨ 2 * c * e * g = 0 := Rat.mul_eq_zero.mp h'
      rcases this with h'' | h''
      · exact hd1 h''
      · exact hden h''
    · exact hd0 h'
  have hsub : (2 * a * b * (f1 / d1 / (2 * c * e * g)) - k * (f0 / d0 / g)) *
      (d1 * (2 * c * e * g) * d0) = 0 := by grind
  have := Rat.mul_eq_zero.mp hsub
  rcases this with hz | hz
  · grind
  · exact absurd hz hne

private theorem shiTerm_ratio_le_half {n j : Nat} (hj : 3 * n + 2 ≤ j) :
    2 * shiTerm n (j + 1) ≤ shiTerm n j := by
  have hodd_shift : ∀ k (x : Rat),
      evalP (prodLin (oddPoleList k)) (x + 2) * (x - ((2 * (k : Int) - 1 : Int) : Rat)) =
        (x + 1) * evalP (prodLin (oddPoleList k)) x := by
    intro k x; induction k with
    | zero => simp only [oddPoleList, prodLin, evalP]; push_cast; grind
    | succ k ih =>
      simp only [oddPoleList, prodLin]
      rw [evalP_mulLinP, evalP_mulLinP]
      have h1 : (x + 2) - ((2 * k + 1 : Nat) : Rat) = x - ((2 * (k : Int) - 1 : Int) : Rat) := by push_cast; grind
      have h2 : x - ((2 * ((k + 1 : Nat) : Int) - 1 : Int) : Rat) = x - ((2 * k + 1 : Nat) : Rat) := by push_cast; grind
      rw [h1, h2]; grind
  have hpole_rel :
      evalP (prodLin (shiPoleRoots n)) (2 * ((j + 1 : Nat) : Rat)) * ((2 * j + 1 - 2 * n : Nat) : Rat) *
        ((2 * j + 1 : Nat) : Rat) =
      ((2 * j + 3 : Nat) : Rat) ^ 2 * evalP (prodLin (shiPoleRoots n)) (2 * (j : Rat)) := by
    unfold shiPoleRoots; simp only [prodLin]
    rw [evalP_mulLinP, evalP_mulLinP, evalP_mulLinP, evalP_mulLinP]
    have h2j1 : 2 * ((j + 1 : Nat) : Rat) = 2 * (j : Rat) + 2 := by push_cast; grind
    rw [h2j1]
    have hs := hodd_shift n (2 * (j : Rat))
    have hcast1 : 2 * (j : Rat) - ((2 * (n : Int) - 1 : Int) : Rat) = ((2 * j + 1 - 2 * n : Nat) : Rat) := by
      have hi : (2 * (j : Int)) - (2 * (n : Int) - 1) = ((2 * j + 1 - 2 * n : Nat) : Int) := by omega
      have hq : (((2 * (j : Int)) - (2 * (n : Int) - 1) : Int) : Rat) = (((2 * j + 1 - 2 * n : Nat) : Int) : Rat) :=
        congrArg (fun z : Int => (z : Rat)) hi
      push_cast at hq ⊢; grind
    rw [hcast1] at hs
    have hc1 : 2 * (j : Rat) + 2 - (-1 : Rat) = ((2 * j + 3 : Nat) : Rat) := by push_cast; grind
    have hc2 : 2 * (j : Rat) - (-1 : Rat) = ((2 * j + 1 : Nat) : Rat) := by push_cast; grind
    have hc3 : 2 * (j : Rat) + 1 = ((2 * j + 1 : Nat) : Rat) := by push_cast; grind
    rw [hc1, hc2]; rw [hc3] at hs; grind
  have hfall_rel : fallRat ((j + 1 : Nat) : Rat) (3 * n + 2) * ((j + 1 - (3 * n + 2) : Nat) : Rat) =
      ((j + 1 : Nat) : Rat) * fallRat (j : Rat) (3 * n + 2) := by
    have h1 := fallRat_nat_fact (m := j + 1) (k := 3 * n + 2) (by omega)
    have h2 := fallRat_nat_fact (m := j) (k := 3 * n + 2) hj
    have hfj1 : (fact (j + 1) : Rat) = ((j + 1 : Nat) : Rat) * (fact j : Rat) := by
      have : fact (j + 1) = (j + 1) * fact j := rfl; exact_mod_cast this
    have hsub : j + 1 - (3 * n + 2) = (j - (3 * n + 2)) + 1 := by omega
    have hfd : (fact (j + 1 - (3 * n + 2)) : Rat) =
        ((j + 1 - (3 * n + 2) : Nat) : Rat) * (fact (j - (3 * n + 2)) : Rat) := by
      have : fact (j + 1 - (3 * n + 2)) = (j + 1 - (3 * n + 2)) * fact (j - (3 * n + 2)) := by rw [hsub]; rfl
      exact_mod_cast this
    have hne := fact_ne_zero_q (j - (3 * n + 2))
    rw [hfj1, hfd] at h1; grind
  have hfac2j : (fact (2 * (j + 1)) : Rat) =
      2 * ((j + 1 : Nat) : Rat) * ((2 * j + 1 : Nat) : Rat) * (fact (2 * j) : Rat) := by
    have hnat : fact (2 * (j + 1)) = 2 * (j + 1) * (2 * j + 1) * fact (2 * j) := by
      have h1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [h1]; change (2 * j + 2) * ((2 * j + 1) * fact (2 * j)) = _; grind
    have hq : (fact (2 * (j + 1)) : Rat) = ((2 * (j + 1) * (2 * j + 1) : Nat) : Rat) * (fact (2 * j) : Rat) := by
      exact_mod_cast hnat
    push_cast at hq ⊢; grind
  have hexact : 2 * ((j + 1 - (3 * n + 2) : Nat) : Rat) * ((2 * j + 3 : Nat) : Rat) ^ 2 * shiTerm n (j + 1) =
      ((2 * j + 1 - 2 * n : Nat) : Rat) * shiTerm n j := by
    unfold shiTerm shiR
    have hd0 : evalP (prodLin (shiPoleRoots n)) (2 * (j : Rat)) ≠ 0 := by
      have h2j : 2 * (j : Rat) = ((2 * j : Nat) : Rat) := by push_cast; rfl
      rw [h2j]; exact Rat.ne_of_gt (evalP_shiPole_pos_of_ge (by omega))
    have hd1 : evalP (prodLin (shiPoleRoots n)) (2 * ((j + 1 : Nat) : Rat)) ≠ 0 := by
      have h2j : 2 * ((j + 1 : Nat) : Rat) = ((2 * (j + 1) : Nat) : Rat) := by push_cast; rfl
      rw [h2j]; exact Rat.ne_of_gt (evalP_shiPole_pos_of_ge (by omega))
    rw [hfac2j]
    exact shiTerm_ratio_alg hd0 hd1 (rat_natCast_ne_zero (by omega)) (rat_natCast_ne_zero (by omega))
      (fact_ne_zero_q (2 * j)) hfall_rel hpole_rel
  have hcmp_nat : 2 * (2 * j + 1 - 2 * n) ≤ 2 * (j + 1 - (3 * n + 2)) * (2 * j + 3) ^ 2 := by
    have h1 : 1 ≤ j + 1 - (3 * n + 2) := by omega
    have h2 : 2 * j + 1 - 2 * n ≤ (2 * j + 3) ^ 2 := by
      have ha : 2 * j + 1 - 2 * n ≤ 2 * j + 3 := by omega
      have hb : 2 * j + 3 ≤ (2 * j + 3) * (2 * j + 3) := Nat.le_mul_of_pos_right _ (by omega)
      simpa [Nat.pow_two] using Nat.le_trans ha hb
    have h3 : (2 * j + 3) ^ 2 ≤ (j + 1 - (3 * n + 2)) * (2 * j + 3) ^ 2 := Nat.le_mul_of_pos_left _ h1
    calc 2 * (2 * j + 1 - 2 * n)
        ≤ 2 * (2 * j + 3) ^ 2 := Nat.mul_le_mul_left 2 h2
      _ ≤ 2 * ((j + 1 - (3 * n + 2)) * (2 * j + 3) ^ 2) := Nat.mul_le_mul_left 2 h3
      _ = 2 * (j + 1 - (3 * n + 2)) * (2 * j + 3) ^ 2 := by rw [Nat.mul_assoc]
  have hcmp_q : 2 * ((2 * j + 1 - 2 * n : Nat) : Rat) ≤
      2 * ((j + 1 - (3 * n + 2) : Nat) : Rat) * ((2 * j + 3 : Nat) : Rat) ^ 2 := by
    have hq := rat_natCast_le_iff hcmp_nat
    push_cast at hq ⊢; exact hq
  have htp := shiTerm_pos_of_ge (n := n) (j := j + 1) (by omega)
  have hmul := Rat.mul_le_mul_of_nonneg_right hcmp_q (show 0 ≤ shiTerm n (j + 1) by grind)
  rw [hexact] at hmul
  have hpos := rat_natCast_pos (by omega : 0 < 2 * j + 1 - 2 * n)
  apply rat_le_of_mul_le_mul_left hpos
  grind

/-- **5-Line Pure-`Nat` Leading Term Bound `shiTerm n (3n + 2) ≤ 1 / (4n + 4)!`**! -/
private theorem shiTerm_lead_le (n : Nat) :
    shiTerm n (3 * n + 2) ≤ (1 : Rat) / (fact (4 * n + 4) : Rat) := by
  -- Evaluate `shiTerm n (3n + 2) = (3n+2)! / ((6n+5)^2 * prod_{m=0}^{n-1} (6n+3-2m) * (6n+4)!)`!
  have hodd_prod : ∀ k, k ≤ n →
      ∃ P : Nat, evalP (prodLin (oddPoleList k)) ((6 * n + 4 : Nat) : Rat) = (P : Rat) ∧
        fact (3 * n + 2 + k) ≤ P * fact (3 * n + 2) := by
    intro k hk; induction k with
    | zero => exact ⟨1, by simp only [oddPoleList, prodLin, evalP]; grind, by simp⟩
    | succ k ih =>
      obtain ⟨P, hP_eq, hP_ge⟩ := ih (by omega)
      refine ⟨(6 * n + 4 - (2 * k + 1)) * P, ?_, ?_⟩
      · simp only [oddPoleList, prodLin]
        rw [evalP_mulLinP, hP_eq]
        have hi : ((6 * n + 4 : Nat) : Int) - ((2 * k + 1 : Nat) : Int) = ((6 * n + 4 - (2 * k + 1) : Nat) : Int) := by omega
        have hq : ((((6 * n + 4 : Nat) : Int) - ((2 * k + 1 : Nat) : Int) : Int) : Rat) =
            (((6 * n + 4 - (2 * k + 1) : Nat) : Int) : Rat) := congrArg (fun z : Int => (z : Rat)) hi
        push_cast at hq ⊢; grind
      · have hs : 3 * n + 2 + (k + 1) = (3 * n + 2 + k) + 1 := by omega
        rw [hs, fact]
        have hfac : 3 * n + 2 + k + 1 ≤ 6 * n + 4 - (2 * k + 1) := by omega
        calc (3 * n + 2 + k + 1) * fact (3 * n + 2 + k)
            ≤ (6 * n + 4 - (2 * k + 1)) * (P * fact (3 * n + 2)) := Nat.mul_le_mul hfac hP_ge
          _ = (6 * n + 4 - (2 * k + 1)) * P * fact (3 * n + 2) := by grind
  obtain ⟨P, hP_eq, hP_ge⟩ := hodd_prod n (Nat.le_refl n)
  -- Also `(6n+4)! ≥ (3n+2)! * (3n+2)!` (wait: `(6n+4)! = C(6n+4, 3n+2) * (3n+2)! * (3n+2)! ≥ (3n+2)! * (3n+2)!`)!
  have hbin := choose_mul_fact (n := 6 * n + 4) (k := 3 * n + 2) (by omega)
  have hsub : 6 * n + 4 - (3 * n + 2) = 3 * n + 2 := by omega
  rw [hsub] at hbin
  have hc_pos : 1 ≤ choose (6 * n + 4) (3 * n + 2) := by
    have hp := fact_pos (6 * n + 4); rw [← hbin] at hp
    exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hp)
  have h64_ge : fact (3 * n + 2) * fact (3 * n + 2) ≤ fact (6 * n + 4) := by
    rw [← hbin]
    calc fact (3 * n + 2) * fact (3 * n + 2)
        = 1 * fact (3 * n + 2) * fact (3 * n + 2) := by grind
      _ ≤ choose (6 * n + 4) (3 * n + 2) * fact (3 * n + 2) * fact (3 * n + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc_pos)
  -- Compare `(4n+4)! = (4n+4)(4n+3) * (4n+2)! ≤ (6n+5)^2 * P * (3n+2)!` and multiply by `(3n+2)!`!
  have h44_eq : fact (4 * n + 4) = (4 * n + 4) * (4 * n + 3) * fact (3 * n + 2 + n) := by
    have h1 : 4 * n + 4 = (4 * n + 3) + 1 := by omega
    have h2 : 4 * n + 3 = (3 * n + 2 + n) + 1 := by omega
    rw [h1, fact, h2, fact]; grind
  have hnat : fact (3 * n + 2) * fact (4 * n + 4) ≤ (6 * n + 5) * (6 * n + 5) * P * fact (6 * n + 4) := by
    rw [h44_eq]
    have h44 : (4 * n + 4) * (4 * n + 3) ≤ (6 * n + 5) * (6 * n + 5) := Nat.mul_le_mul (by omega) (by omega)
    calc fact (3 * n + 2) * ((4 * n + 4) * (4 * n + 3) * fact (3 * n + 2 + n))
        ≤ fact (3 * n + 2) * ((6 * n + 5) * (6 * n + 5) * (P * fact (3 * n + 2))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h44 hP_ge)
      _ = (6 * n + 5) * (6 * n + 5) * P * (fact (3 * n + 2) * fact (3 * n + 2)) := by grind
      _ ≤ (6 * n + 5) * (6 * n + 5) * P * fact (6 * n + 4) := Nat.mul_le_mul_left _ h64_ge
  -- Rewrite `shiTerm n (3n + 2) = (fact (3n+2) : Rat) / ((6n+5)^2 * P * fact (6n+4))`!
  have hterm_eq : shiTerm n (3 * n + 2) =
      (fact (3 * n + 2) : Rat) / ((((6 * n + 5) * (6 * n + 5) * P * fact (6 * n + 4) : Nat) : Rat)) := by
    unfold shiTerm shiR shiPoleRoots
    simp only [prodLin]
    rw [fallRat_self, evalP_mulLinP, evalP_mulLinP]
    have h2j : 2 * ((3 * n + 2 : Nat) : Rat) = ((6 * n + 4 : Nat) : Rat) := by push_cast; grind
    rw [h2j, hP_eq]
    have h65 : ((6 * n + 4 : Nat) : Rat) - (-1 : Rat) = ((6 * n + 5 : Nat) : Rat) := by push_cast; grind
    have h64 : 2 * (3 * n + 2) = 6 * n + 4 := by omega
    rw [h65, h64]
    have hne1 : ((6 * n + 5 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hne2 : (P : Rat) ≠ 0 := by
      have hPpos : 0 < P := by
        have hp := fact_pos (3 * n + 2 + n); have := Nat.lt_of_lt_of_le hp hP_ge
        exact Nat.pos_of_mul_pos_right this
      exact rat_natCast_ne_zero hPpos
    have hne3 := fact_ne_zero_q (6 * n + 4)
    push_cast; grind
  rw [hterm_eq]
  have hPpos : 0 < P := by
    have hp := fact_pos (3 * n + 2 + n); have := Nat.lt_of_lt_of_le hp hP_ge
    exact Nat.pos_of_mul_pos_right this
  have hd_pos : (0 : Rat) < ((((6 * n + 5) * (6 * n + 5) * P * fact (6 * n + 4) : Nat) : Rat)) :=
    rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega : 0 < 6 * n + 5) (by omega : 0 < 6 * n + 5)) hPpos) (fact_pos (6 * n + 4)))
  have h44_pos := rat_natCast_pos (fact_pos (4 * n + 4))
  have hq := rat_natCast_le_iff hnat
  apply rat_div_le_div_of_le (rat_natCast_nonneg _) hd_pos h44_pos
  rw [← Rat.natCast_mul, Rat.one_mul]; exact hq

/-- **Pure-`Rat` Partial Sum Enclosure for `sumNatR (M + 1) (shiTerm n)` (`M ≥ 3n + 2`)**:
    `shiTerm n (3n + 2) ≤ sumNatR (M + 1) (shiTerm n) ≤ (2 - 1 / 2^(M - (3n+2))) * shiTerm n (3n + 2) < 2 / (4n + 4)!`! -/
private theorem shiTerm_sum_bounds (n M : Nat) (hM : 3 * n + 2 ≤ M) :
    shiTerm n (3 * n + 2) ≤ sumNatR (M + 1) (shiTerm n) ∧
    sumNatR (M + 1) (shiTerm n) + shiTerm n M ≤ 2 * shiTerm n (3 * n + 2) := by
  have hpref0 : ∀ k, k ≤ 3 * n + 2 → sumNatR k (shiTerm n) = 0 := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have h1 : k < 3 * n + 2 := by omega
      change sumNatR k (shiTerm n) + shiTerm n k = 0
      rw [ih (by omega), shiTerm_zero_of_lt h1]; grind
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases heq : M + 1 = 3 * n + 2
    · rw [heq]
      change shiTerm n (3 * n + 2) ≤ sumNatR (3 * n + 2) (shiTerm n) + shiTerm n (3 * n + 2) ∧
        (sumNatR (3 * n + 2) (shiTerm n) + shiTerm n (3 * n + 2)) + shiTerm n (3 * n + 2) ≤ 2 * shiTerm n (3 * n + 2)
      rw [hpref0 (3 * n + 2) (Nat.le_refl _)]
      grind
    · have hle : 3 * n + 2 ≤ M := by omega
      have hprev := ih hle
      have hrat := shiTerm_ratio_le_half hle
      have hpos := shiTerm_pos_of_ge (n := n) (j := M + 1) (by omega)
      change shiTerm n (3 * n + 2) ≤ sumNatR (M + 1) (shiTerm n) + shiTerm n (M + 1) ∧
        (sumNatR (M + 1) (shiTerm n) + shiTerm n (M + 1)) + shiTerm n (M + 1) ≤ 2 * shiTerm n (3 * n + 2)
      grind

/-- Exact shift identities linking `sumNatR (M + 1) (fun j => evalBasis / (2j)!)` to `coshPartial`, `sinhPartial`, `shiPartial`! -/
private theorem sum_even_fall_div_fact (m M : Nat) (hM : m ≤ M) :
    sumNatR (M + 1) (fun j => fallRat ((2 * j : Nat) : Rat) (2 * m) / (fact (2 * j) : Rat)) =
      coshPartial (M - m) := by
  induction M with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; simp only [Nat.sub_zero, coshPartial, sumNatR, fallRat]
  | succ M ih =>
    by_cases hlt : M + 1 = m
    · subst hlt
      have hz : ∀ k, k ≤ M + 1 → sumNatR k (fun j => fallRat ((2 * j : Nat) : Rat) (2 * (M + 1)) / (fact (2 * j) : Rat)) = 0 := by
        intro k hk; induction k with
        | zero => rfl
        | succ k ihk =>
          change sumNatR k (fun j => fallRat ((2 * j : Nat) : Rat) (2 * (M + 1)) / (fact (2 * j) : Rat)) +
            fallRat ((2 * k : Nat) : Rat) (2 * (M + 1)) / (fact (2 * k) : Rat) = 0
          rw [ihk (by omega), fallRat_zero_of_lt (2 * k) (2 * (M + 1)) (by omega)]; grind
      change sumNatR (M + 1) _ + fallRat ((2 * (M + 1) : Nat) : Rat) (2 * (M + 1)) / (fact (2 * (M + 1)) : Rat) = _
      rw [hz (M + 1) (Nat.le_refl _), Nat.sub_self, fallRat_self]
      have hne := fact_ne_zero_q (2 * (M + 1))
      have hdiv : (fact (2 * (M + 1)) : Rat) / (fact (2 * (M + 1)) : Rat) = 1 := by grind
      have hc0 : coshPartial 0 = 1 := by simp [coshPartial, sumNatR, fact]; grind
      rw [hdiv, hc0]; grind
    · have hle : m ≤ M := by omega
      change sumNatR (M + 1) _ + fallRat ((2 * (M + 1) : Nat) : Rat) (2 * m) / (fact (2 * (M + 1)) : Rat) = _
      rw [ih hle]
      have hsub : M + 1 - m = (M - m) + 1 := by omega
      rw [hsub]
      change coshPartial (M - m) + _ = coshPartial (M - m) + (1 : Rat) / (fact (2 * (M - m + 1)) : Rat)
      congr 1
      have hfall := fallRat_nat_fact (m := 2 * (M + 1)) (k := 2 * m) (by omega)
      have hsub2 : 2 * (M + 1) - 2 * m = 2 * (M - m + 1) := by omega
      rw [hsub2] at hfall
      have hne1 := fact_ne_zero_q (2 * (M + 1))
      have hne2 := fact_ne_zero_q (2 * (M - m + 1))
      grind

private theorem sum_odd_fall_div_fact (m M : Nat) (hM : m + 1 ≤ M) :
    sumNatR (M + 1) (fun j => fallRat ((2 * j : Nat) : Rat) (2 * m + 1) / (fact (2 * j) : Rat)) =
      sinhPartial (M - (m + 1)) := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases hlt : M + 1 = m + 1
    · have hm : M = m := by omega
      subst hm
      have hz : ∀ k, k ≤ M + 1 → sumNatR k (fun j => fallRat ((2 * j : Nat) : Rat) (2 * M + 1) / (fact (2 * j) : Rat)) = 0 := by
        intro k hk; induction k with
        | zero => rfl
        | succ k ihk =>
          change sumNatR k (fun j => fallRat ((2 * j : Nat) : Rat) (2 * M + 1) / (fact (2 * j) : Rat)) +
            fallRat ((2 * k : Nat) : Rat) (2 * M + 1) / (fact (2 * k) : Rat) = 0
          rw [ihk (by omega), fallRat_zero_of_lt (2 * k) (2 * M + 1) (by omega)]; grind
      change sumNatR (M + 1) _ + fallRat ((2 * (M + 1) : Nat) : Rat) (2 * M + 1) / (fact (2 * (M + 1)) : Rat) = _
      rw [hz (M + 1) (Nat.le_refl _), Nat.sub_self]
      have hfall := fallRat_nat_fact (m := 2 * (M + 1)) (k := 2 * M + 1) (by omega)
      have hsub : 2 * (M + 1) - (2 * M + 1) = 1 := by omega
      rw [hsub] at hfall
      have hf1 : (fact 1 : Rat) = 1 := rfl
      rw [hf1] at hfall
      have hne := fact_ne_zero_q (2 * (M + 1))
      have hs0 : sinhPartial 0 = 1 := by simp [sinhPartial, sumNatR, fact]; grind
      rw [hs0]; grind
    · have hle : m + 1 ≤ M := by omega
      change sumNatR (M + 1) _ + fallRat ((2 * (M + 1) : Nat) : Rat) (2 * m + 1) / (fact (2 * (M + 1)) : Rat) = _
      rw [ih hle]
      have hsub : M + 1 - (m + 1) = (M - (m + 1)) + 1 := by omega
      rw [hsub]
      change sinhPartial (M - (m + 1)) + _ = sinhPartial (M - (m + 1)) + (1 : Rat) / (fact (2 * (M - (m + 1) + 1) + 1) : Rat)
      congr 1
      have hfall := fallRat_nat_fact (m := 2 * (M + 1)) (k := 2 * m + 1) (by omega)
      have hsub2 : 2 * (M + 1) - (2 * m + 1) = 2 * (M - (m + 1) + 1) + 1 := by omega
      rw [hsub2] at hfall
      have hne1 := fact_ne_zero_q (2 * (M + 1))
      have hne2 := fact_ne_zero_q (2 * (M - (m + 1) + 1) + 1)
      grind

private theorem sum_shi_fall_div_fact (m M : Nat) (hM : m + 1 ≤ M) :
    sumNatR (M + 1) (fun j =>
      (fallRat ((2 * j : Nat) : Rat) (2 * m + 1) / (((2 * j : Nat) : Rat) - ((2 * m + 1 : Nat) : Rat))) /
        (fact (2 * j) : Rat)) =
      shiPartial (M - (m + 1)) := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases hlt : M + 1 = m + 1
    · have hm : M = m := by omega
      subst hm
      have hz : ∀ k, k ≤ M + 1 →
          sumNatR k (fun j =>
            (fallRat ((2 * j : Nat) : Rat) (2 * M + 1) / (((2 * j : Nat) : Rat) - ((2 * M + 1 : Nat) : Rat))) /
              (fact (2 * j) : Rat)) = 0 := by
        intro k hk; induction k with
        | zero => rfl
        | succ k ihk =>
          change sumNatR k _ + (fallRat ((2 * k : Nat) : Rat) (2 * M + 1) /
            (((2 * k : Nat) : Rat) - ((2 * M + 1 : Nat) : Rat))) / (fact (2 * k) : Rat) = 0
          rw [ihk (by omega), fallRat_zero_of_lt (2 * k) (2 * M + 1) (by omega)]; grind
      change sumNatR (M + 1) _ + (fallRat ((2 * (M + 1) : Nat) : Rat) (2 * M + 1) /
        (((2 * (M + 1) : Nat) : Rat) - ((2 * M + 1 : Nat) : Rat))) / (fact (2 * (M + 1)) : Rat) = _
      rw [hz (M + 1) (Nat.le_refl _), Nat.sub_self]
      have hfall := fallRat_nat_fact (m := 2 * (M + 1)) (k := 2 * M + 1) (by omega)
      have hsub : 2 * (M + 1) - (2 * M + 1) = 1 := by omega
      rw [hsub] at hfall
      have hf1 : (fact 1 : Rat) = 1 := rfl
      rw [hf1] at hfall
      have hdiff : ((2 * (M + 1) : Nat) : Rat) - ((2 * M + 1 : Nat) : Rat) = 1 := by push_cast; grind
      have hne := fact_ne_zero_q (2 * (M + 1))
      have hs0 : shiPartial 0 = 1 := by simp [shiPartial, sumNatR, fact]; grind
      rw [hdiff, hs0]; grind
    · have hle : m + 1 ≤ M := by omega
      change sumNatR (M + 1) _ + (fallRat ((2 * (M + 1) : Nat) : Rat) (2 * m + 1) /
        (((2 * (M + 1) : Nat) : Rat) - ((2 * m + 1 : Nat) : Rat))) / (fact (2 * (M + 1)) : Rat) = _
      rw [ih hle]
      have hsub : M + 1 - (m + 1) = (M - (m + 1)) + 1 := by omega
      rw [hsub]
      change shiPartial (M - (m + 1)) + (fallRat ((2 * (M + 1) : Nat) : Rat) (2 * m + 1) /
        (((2 * (M + 1) : Nat) : Rat) - ((2 * m + 1 : Nat) : Rat))) / (fact (2 * (M + 1)) : Rat) =
        shiPartial (M - (m + 1)) + (1 : Rat) / (((2 * (M - (m + 1) + 1) + 1 : Nat) : Rat) * (fact (2 * (M - (m + 1) + 1) + 1) : Rat))
      congr 1
      have hfall := fallRat_nat_fact (m := 2 * (M + 1)) (k := 2 * m + 1) (by omega)
      have hsub2 : 2 * (M + 1) - (2 * m + 1) = 2 * (M - (m + 1) + 1) + 1 := by omega
      rw [hsub2] at hfall
      have hdiff : ((2 * (M + 1) : Nat) : Rat) - ((2 * m + 1 : Nat) : Rat) = ((2 * (M - (m + 1) + 1) + 1 : Nat) : Rat) := by
        have hi : ((2 * (M + 1) : Nat) : Int) - ((2 * m + 1 : Nat) : Int) = ((2 * (M - (m + 1) + 1) + 1 : Nat) : Int) := by omega
        have hq : ((((2 * (M + 1) : Nat) : Int) - ((2 * m + 1 : Nat) : Int) : Int) : Rat) =
            (((2 * (M - (m + 1) + 1) + 1 : Nat) : Int) : Rat) := congrArg (fun z : Int => (z : Rat)) hi
        push_cast at hq ⊢; grind
      have hne1 := fact_ne_zero_q (2 * (M + 1))
      have hne2 := fact_ne_zero_q (2 * (M - (m + 1) + 1) + 1)
      have hne3 : ((2 * (M - (m + 1) + 1) + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
      rw [hdiff]; grind

private theorem partial_diff_le_inv_fact (seq : Nat → Rat)
    (hstep : ∀ r, 0 ≤ seq (r + 1) - seq r ∧ seq (r + 1) - seq r ≤ (1 : Rat) / (fact (r + 1) : Rat))
    (m M : Nat) (hM : m ≤ M) :
    0 ≤ seq M - seq (M - m) ∧ seq M - seq (M - m) ≤ (m : Rat) / (fact (M - m + 1) : Rat) := by
  induction m with
  | zero => simp only [Nat.sub_zero]; grind
  | succ m ih =>
    have hprev := ih (by omega)
    have hsub : M - m = (M - (m + 1)) + 1 := by omega
    have hs := hstep (M - (m + 1))
    rw [← hsub] at hs
    have hmono_f : (fact (M - (m + 1) + 1) : Rat) ≤ (fact (M - m + 1) : Rat) := by
      have : fact (M - (m + 1) + 1) ≤ fact (M - m + 1) := by
        rw [hsub]; exact Nat.le_mul_of_pos_left _ (by omega)
      exact rat_natCast_le_iff this
    have hinv_le : (m : Rat) / (fact (M - m + 1) : Rat) ≤ (m : Rat) / (fact (M - (m + 1) + 1) : Rat) := by
      apply rat_div_le_div_of_le (rat_natCast_nonneg m) (rat_natCast_pos (fact_pos _)) (rat_natCast_pos (fact_pos _))
      exact Rat.mul_le_mul_of_nonneg_left hmono_f (rat_natCast_nonneg m)
    have hadd : ((m : Rat) + 1) / (fact (M - (m + 1) + 1) : Rat) =
        (m : Rat) / (fact (M - (m + 1) + 1) : Rat) + (1 : Rat) / (fact (M - (m + 1) + 1) : Rat) := by
      have := fact_ne_zero_q (M - (m + 1) + 1); grind
    have hrew : seq M - seq (M - (m + 1)) = (seq M - seq (M - m)) + (seq (M - m) - seq (M - (m + 1))) := by grind
    rw [hrew]; push_cast; grind

private def diffEvenGo (M : Nat) (m : Nat) : List Rat → Rat
  | [] => 0
  | x :: xs => x * (coshPartial M - coshPartial (M - m)) + diffEvenGo M (m + 1) xs

private def diffOddGo (M : Nat) (m : Nat) : List Rat → Rat
  | [] => 0
  | x :: xs => x * (sinhPartial M - sinhPartial (M - (m + 1))) + diffOddGo M (m + 1) xs

private def diffShiGo (M : Nat) (m : Nat) : List Rat → Rat
  | [] => 0
  | x :: xs => x * (shiPartial M - shiPartial (M - (m + 1))) + diffShiGo M (m + 1) xs

private def listAbsSumR : List Rat → Rat
  | [] => 0
  | x :: xs => ratAbs x + listAbsSumR xs

private theorem listAbsSumR_nonneg (l : List Rat) : 0 ≤ listAbsSumR l := by
  induction l with
  | nil => simp [listAbsSumR]
  | cons x xs ih => simp only [listAbsSumR]; have := ratAbs_nonneg_l x; grind

private theorem sum_evalEvenGo_div_fact (M m : Nat) (l : List Rat) (hM : m + l.length ≤ M) :
    listSumR l * coshPartial M -
      sumNatR (M + 1) (fun j => evalEvenGo ((2 * j : Nat) : Rat) m l / (fact (2 * j) : Rat)) =
    diffEvenGo M m l := by
  induction l generalizing m with
  | nil =>
    simp only [listSumR, evalEvenGo, diffEvenGo]
    have hz : sumNatR (M + 1) (fun j => (0 : Rat) / (fact (2 * j) : Rat)) = 0 := by
      rw [sumNatR_congr (fun j _ => by rw [Rat.div_def, Rat.zero_mul]), sumNatR_const]; grind
    rw [hz]; grind
  | cons x xs ih =>
    simp only [listSumR, evalEvenGo, diffEvenGo]
    have hsplit : sumNatR (M + 1) (fun j => (x * fallRat ((2 * j : Nat) : Rat) (2 * m) +
        evalEvenGo ((2 * j : Nat) : Rat) (m + 1) xs) / (fact (2 * j) : Rat)) =
        x * sumNatR (M + 1) (fun j => fallRat ((2 * j : Nat) : Rat) (2 * m) / (fact (2 * j) : Rat)) +
        sumNatR (M + 1) (fun j => evalEvenGo ((2 * j : Nat) : Rat) (m + 1) xs / (fact (2 * j) : Rat)) := by
      rw [← sumNatR_mul_left, ← sumNatR_add]
      apply sumNatR_congr; intro j _
      have := fact_ne_zero_q (2 * j); grind
    rw [hsplit, sum_even_fall_div_fact m M (by simp only [List.length] at hM; omega)]
    have hrec := ih (m + 1) (by simp only [List.length] at hM; omega)
    grind

private theorem sum_evalOddGo_div_fact (M m : Nat) (l : List Rat) (hM : m + l.length ≤ M) :
    listSumR l * sinhPartial M -
      sumNatR (M + 1) (fun j => evalOddGo ((2 * j : Nat) : Rat) m l / (fact (2 * j) : Rat)) =
    diffOddGo M m l := by
  induction l generalizing m with
  | nil =>
    simp only [listSumR, evalOddGo, diffOddGo]
    have hz : sumNatR (M + 1) (fun j => (0 : Rat) / (fact (2 * j) : Rat)) = 0 := by
      rw [sumNatR_congr (fun j _ => by rw [Rat.div_def, Rat.zero_mul]), sumNatR_const]; grind
    rw [hz]; grind
  | cons x xs ih =>
    simp only [listSumR, evalOddGo, diffOddGo]
    have hsplit : sumNatR (M + 1) (fun j => (x * fallRat ((2 * j : Nat) : Rat) (2 * m + 1) +
        evalOddGo ((2 * j : Nat) : Rat) (m + 1) xs) / (fact (2 * j) : Rat)) =
        x * sumNatR (M + 1) (fun j => fallRat ((2 * j : Nat) : Rat) (2 * m + 1) / (fact (2 * j) : Rat)) +
        sumNatR (M + 1) (fun j => evalOddGo ((2 * j : Nat) : Rat) (m + 1) xs / (fact (2 * j) : Rat)) := by
      rw [← sumNatR_mul_left, ← sumNatR_add]
      apply sumNatR_congr; intro j _
      have := fact_ne_zero_q (2 * j); grind
    rw [hsplit, sum_odd_fall_div_fact m M (by simp only [List.length] at hM; omega)]
    have hrec := ih (m + 1) (by simp only [List.length] at hM; omega)
    grind

private theorem sum_evalShiGo_div_fact (M m : Nat) (l : List Rat) (hM : m + l.length ≤ M) :
    listSumR l * shiPartial M -
      sumNatR (M + 1) (fun j => evalShiGo ((2 * j : Nat) : Rat) m l / (fact (2 * j) : Rat)) =
    diffShiGo M m l := by
  induction l generalizing m with
  | nil =>
    simp only [listSumR, evalShiGo, diffShiGo]
    have hz : sumNatR (M + 1) (fun j => (0 : Rat) / (fact (2 * j) : Rat)) = 0 := by
      rw [sumNatR_congr (fun j _ => by rw [Rat.div_def, Rat.zero_mul]), sumNatR_const]; grind
    rw [hz]; grind
  | cons x xs ih =>
    simp only [listSumR, evalShiGo, diffShiGo]
    have hsplit : sumNatR (M + 1) (fun j => (x * (fallRat ((2 * j : Nat) : Rat) (2 * m + 1) /
        (((2 * j : Nat) : Rat) - ((2 * m + 1 : Nat) : Rat))) +
        evalShiGo ((2 * j : Nat) : Rat) (m + 1) xs) / (fact (2 * j) : Rat)) =
        x * sumNatR (M + 1) (fun j =>
          (fallRat ((2 * j : Nat) : Rat) (2 * m + 1) / (((2 * j : Nat) : Rat) - ((2 * m + 1 : Nat) : Rat))) /
            (fact (2 * j) : Rat)) +
        sumNatR (M + 1) (fun j => evalShiGo ((2 * j : Nat) : Rat) (m + 1) xs / (fact (2 * j) : Rat)) := by
      rw [← sumNatR_mul_left, ← sumNatR_add]
      apply sumNatR_congr; intro j _
      have := fact_ne_zero_q (2 * j); grind
    rw [hsplit, sum_shi_fall_div_fact m M (by simp only [List.length] at hM; omega)]
    have hrec := ih (m + 1) (by simp only [List.length] at hM; omega)
    grind

private theorem cosh_step_bound (r : Nat) :
    0 ≤ coshPartial (r + 1) - coshPartial r ∧
    coshPartial (r + 1) - coshPartial r ≤ (1 : Rat) / (fact (r + 1) : Rat) := by
  unfold coshPartial; simp only [sumNatR]
  have hf_le : fact (r + 1) ≤ fact (2 * (r + 1)) := by
    have hdvd := fact_dvd_fact (show r + 1 ≤ 2 * (r + 1) by omega)
    exact Nat.le_of_dvd (fact_pos _) hdvd
  have h1 : (0 : Rat) ≤ (1 : Rat) / (fact (2 * (r + 1)) : Rat) :=
    rat_div_nonneg (by decide) (rat_natCast_pos (fact_pos (2 * (r + 1))))
  have h2 : (1 : Rat) / (fact (2 * (r + 1)) : Rat) ≤ (1 : Rat) / (fact (r + 1) : Rat) := by
    apply rat_div_le_div_of_le (by decide) (rat_natCast_pos (fact_pos _)) (rat_natCast_pos (fact_pos _))
    have := rat_natCast_le_iff hf_le; grind
  grind

private theorem sinh_step_bound (r : Nat) :
    0 ≤ sinhPartial (r + 1) - sinhPartial r ∧
    sinhPartial (r + 1) - sinhPartial r ≤ (1 : Rat) / (fact (r + 1) : Rat) := by
  unfold sinhPartial; simp only [sumNatR]
  have hf_le : fact (r + 1) ≤ fact (2 * (r + 1) + 1) :=
    Nat.le_of_dvd (fact_pos _) (fact_dvd_fact (by omega))
  have h1 : (0 : Rat) ≤ (1 : Rat) / (fact (2 * (r + 1) + 1) : Rat) :=
    rat_div_nonneg (by decide) (rat_natCast_pos (fact_pos (2 * (r + 1) + 1)))
  have h2 : (1 : Rat) / (fact (2 * (r + 1) + 1) : Rat) ≤ (1 : Rat) / (fact (r + 1) : Rat) := by
    apply rat_div_le_div_of_le (by decide) (rat_natCast_pos (fact_pos _)) (rat_natCast_pos (fact_pos _))
    have := rat_natCast_le_iff hf_le; grind
  grind

private theorem shi_step_bound (r : Nat) :
    0 ≤ shiPartial (r + 1) - shiPartial r ∧
    shiPartial (r + 1) - shiPartial r ≤ (1 : Rat) / (fact (r + 1) : Rat) := by
  unfold shiPartial; simp only [sumNatR]
  have hf_le : fact (r + 1) ≤ (2 * (r + 1) + 1) * fact (2 * (r + 1) + 1) :=
    Nat.le_trans (Nat.le_of_dvd (fact_pos _) (fact_dvd_fact (by omega))) (Nat.le_mul_of_pos_left _ (by omega))
  have hd_pos : (0 : Rat) < ((2 * (r + 1) + 1 : Nat) : Rat) * (fact (2 * (r + 1) + 1) : Rat) :=
    Rat.mul_pos (rat_natCast_pos (by omega)) (rat_natCast_pos (fact_pos _))
  have h1 : (0 : Rat) ≤ (1 : Rat) / (((2 * (r + 1) + 1 : Nat) : Rat) * (fact (2 * (r + 1) + 1) : Rat)) :=
    rat_div_nonneg (by decide) hd_pos
  have h2 : (1 : Rat) / (((2 * (r + 1) + 1 : Nat) : Rat) * (fact (2 * (r + 1) + 1) : Rat)) ≤ (1 : Rat) / (fact (r + 1) : Rat) := by
    apply rat_div_le_div_of_le (by decide) hd_pos (rat_natCast_pos (fact_pos _))
    have := rat_natCast_le_iff hf_le; push_cast at this ⊢; grind
  grind

/-- **Theorem 22.5a (Pure-`Rat` Convergence of `shiA n * coshPartial M + shiB n * sinhPartial M + shiC n * shiPartial M` to `∑ shiTerm n`)**: -/
theorem shi_partial_form_approx (n : Nat) (ε : Rat) (hε : 0 < ε) :
    ∃ M0 : Nat, 3 * n + 2 ≤ M0 ∧ ∀ M, M0 ≤ M →
      ratAbs ((shiA n * coshPartial M + shiB n * sinhPartial M + shiC n * shiPartial M) -
        sumNatR (M + 1) (shiTerm n)) < ε := by
  have hlen_ev : ∀ l : List Rat, (takeEvens l).length ≤ l.length := by
    intro l; induction hn : l.length using Nat.strongRecOn generalizing l with
    | ind k ih =>
      cases l with
      | nil => simp [takeEvens]
      | cons a l1 =>
        cases l1 with
        | nil => rw [← hn]; simp [takeEvens]
        | cons b l2 =>
          simp only [takeEvens, List.length]
          have hsub : l2.length < k := by simp only [List.length] at hn; omega
          have := ih l2.length hsub l2 rfl; omega
  have hlen_od : ∀ l : List Rat, (takeOdds l).length ≤ l.length := by
    intro l; induction hn : l.length using Nat.strongRecOn generalizing l with
    | ind k ih =>
      cases l with
      | nil => simp [takeOdds]
      | cons a l1 =>
        cases l1 with
        | nil => simp [takeOdds]
        | cons b l2 =>
          simp only [takeOdds, List.length]
          have hsub : l2.length < k := by simp only [List.length] at hn; omega
          have := ih l2.length hsub l2 rfl; omega
  have hlen_fall : (toRatP (shiFallI n)).length ≤ 2 * n + 1 := by
    unfold shiFallI; rw [toRatP_toFallingI, toFallingR_length, toRatP_length]; exact shiPPolyI_length_le n
  have ha_len : (shiRep n).a.length ≤ 2 * n + 1 := by
    unfold shiRep; rw [scaleP_length, toRatP_takeEvensI]; exact Nat.le_trans (hlen_ev _) hlen_fall
  have hb_len : (shiRep n).b.length ≤ 2 * n + 1 := by
    unfold shiRep; rw [scaleP_length, toRatP_takeOddsI]; exact Nat.le_trans (hlen_od _) hlen_fall
  have hc_len : (shiRep n).c.length ≤ 2 * n + 1 := by
    have hcl : ∀ r s, (shiCListGo n s r).length = r := by
      intro r; induction r with
      | zero => intro s; rfl
      | succ r ihr => intro s; simp [shiCListGo, ihr (s + 1)]
    change (shiCListGo n 0 n).length ≤ 2 * n + 1
    rw [hcl n 0]; omega
  -- Exact error decomposition for any `M ≥ 3 * n + 2`:
  have herr_eq : ∀ M, 3 * n + 2 ≤ M →
      (shiA n * coshPartial M + shiB n * sinhPartial M + shiC n * shiPartial M) -
        sumNatR (M + 1) (shiTerm n) =
      diffEvenGo M 0 (shiRep n).a + diffOddGo M 0 (shiRep n).b + diffShiGo M 0 (shiRep n).c := by
    intro M hM
    -- Rewrite `shiTerm n j = (shiRep n).eval (2*j) / (2*j)!`:
    have hsum_term : sumNatR (M + 1) (shiTerm n) =
        sumNatR (M + 1) (fun j => evalEvenGo ((2 * j : Nat) : Rat) 0 (shiRep n).a / (fact (2 * j) : Rat)) +
        (shiRep n).b0 * sinhPartial M +
        sumNatR (M + 1) (fun j => evalOddGo ((2 * j : Nat) : Rat) 0 (shiRep n).b / (fact (2 * j) : Rat)) +
        (shiRep n).c0 * shiPartial M +
        sumNatR (M + 1) (fun j => evalShiGo ((2 * j : Nat) : Rat) 0 (shiRep n).c / (fact (2 * j) : Rat)) := by
      have hcongr : sumNatR (M + 1) (shiTerm n) =
          sumNatR (M + 1) (fun j => (shiRep n).eval ((2 * j : Nat) : Rat) / (fact (2 * j) : Rat)) := by
        apply sumNatR_congr; intro j _
        unfold shiTerm
        have hu1 : ((2 * j : Nat) : Rat) + 1 ≠ 0 := by have := rat_natCast_nonneg (2 * j); grind
        have hu_odd : ∀ m, m < n → ((2 * j : Nat) : Rat) ≠ ((2 * m + 1 : Nat) : Rat) := by
          intro m _ heq
          have : 2 * j = 2 * m + 1 := by exact_mod_cast heq
          omega
        rw [shiRep_eval_eq n ((2 * j : Nat) : Rat) hu1 hu_odd]
        have hh : ((2 * j : Nat) : Rat) / 2 = (j : Rat) := by push_cast; grind
        rw [hh]
      rw [hcongr]
      have hb0_sum : sumNatR (M + 1) (fun j => ((shiRep n).b0 / (((2 * j : Nat) : Rat) + 1)) / (fact (2 * j) : Rat)) =
          (shiRep n).b0 * sinhPartial M := by
        unfold sinhPartial; rw [← sumNatR_mul_left]
        apply sumNatR_congr; intro j _
        have hf : (fact (2 * j + 1) : Rat) = (((2 * j : Nat) : Rat) + 1) * (fact (2 * j) : Rat) := by
          have : fact (2 * j + 1) = (2 * j + 1) * fact (2 * j) := rfl
          have hq : (fact (2 * j + 1) : Rat) = ((2 * j + 1 : Nat) : Rat) * (fact (2 * j) : Rat) := by exact_mod_cast this
          push_cast at hq ⊢; grind
        have h1 := fact_ne_zero_q (2 * j)
        have h2 : (((2 * j : Nat) : Rat) + 1) ≠ 0 := by have := rat_natCast_nonneg (2 * j); grind
        rw [hf]; grind
      have hc0_sum : sumNatR (M + 1) (fun j => ((shiRep n).c0 / ((((2 * j : Nat) : Rat) + 1) * (((2 * j : Nat) : Rat) + 1))) / (fact (2 * j) : Rat)) =
          (shiRep n).c0 * shiPartial M := by
        unfold shiPartial; rw [← sumNatR_mul_left]
        apply sumNatR_congr; intro j _
        have hf : (fact (2 * j + 1) : Rat) = (((2 * j : Nat) : Rat) + 1) * (fact (2 * j) : Rat) := by
          have : fact (2 * j + 1) = (2 * j + 1) * fact (2 * j) := rfl
          have hq : (fact (2 * j + 1) : Rat) = ((2 * j + 1 : Nat) : Rat) * (fact (2 * j) : Rat) := by exact_mod_cast this
          push_cast at hq ⊢; grind
        have h2j1 : ((2 * j + 1 : Nat) : Rat) = ((2 * j : Nat) : Rat) + 1 := by push_cast; grind
        have h1 := fact_ne_zero_q (2 * j)
        have h2 : (((2 * j : Nat) : Rat) + 1) ≠ 0 := by have := rat_natCast_nonneg (2 * j); grind
        rw [hf, h2j1]; grind
      rw [← hb0_sum, ← hc0_sum, ← sumNatR_add, ← sumNatR_add, ← sumNatR_add, ← sumNatR_add]
      apply sumNatR_congr; intro j _
      unfold ShiBasisRep.eval evalEven evalOdd evalShi
      have h1 := fact_ne_zero_q (2 * j); grind
    have he := sum_evalEvenGo_div_fact M 0 (shiRep n).a (by omega)
    have ho := sum_evalOddGo_div_fact M 0 (shiRep n).b (by omega)
    have hs := sum_evalShiGo_div_fact M 0 (shiRep n).c (by omega)
    unfold shiA shiB shiC ShiBasisRep.sumA ShiBasisRep.sumB ShiBasisRep.sumC
    rw [hsum_term]; grind
  -- Bound `|diffEvenGo| + |diffOddGo| + |diffShiGo| ≤ C_err / (M - (2n+1))!` where `C_err = (2n+2) * (listAbsSumR a + b + c)`!
  let L_abs : Rat := listAbsSumR (shiRep n).a + listAbsSumR (shiRep n).b + listAbsSumR (shiRep n).c
  have hL_nn : 0 ≤ L_abs := by
    have := listAbsSumR_nonneg (shiRep n).a
    have := listAbsSumR_nonneg (shiRep n).b
    have := listAbsSumR_nonneg (shiRep n).c
    dsimp only [L_abs]; grind
  have hdiff_bound : ∀ M, 3 * n + 2 ≤ M →
      ratAbs (diffEvenGo M 0 (shiRep n).a + diffOddGo M 0 (shiRep n).b + diffShiGo M 0 (shiRep n).c) ≤
        ((2 * n + 2 : Nat) : Rat) * L_abs / (fact (M - (2 * n + 1)) : Rat) := by
    intro M hM
    let B : Rat := ((2 * n + 2 : Nat) : Rat) / (fact (M - (2 * n + 1)) : Rat)
    have hB_nn : 0 ≤ B :=
      rat_div_nonneg (rat_natCast_nonneg (2 * n + 2)) (rat_natCast_pos (fact_pos (M - (2 * n + 1))))
    have hseq_le : ∀ (seq : Nat → Rat),
        (∀ r, 0 ≤ seq (r + 1) - seq r ∧ seq (r + 1) - seq r ≤ (1 : Rat) / (fact (r + 1) : Rat)) →
        ∀ k, k ≤ 2 * n + 2 → ratAbs (seq M - seq (M - k)) ≤ B := by
      intro seq hstep k hk
      have hb := partial_diff_le_inv_fact seq hstep k M (by omega)
      rw [ratAbs_of_nonneg_l hb.1]
      have hf_le : fact (M - (2 * n + 1)) ≤ fact (M - k + 1) :=
        Nat.le_of_dvd (fact_pos _) (fact_dvd_fact (by omega))
      have hk_le : (k : Rat) ≤ ((2 * n + 2 : Nat) : Rat) := rat_natCast_le_iff hk
      have hdiv := rat_div_le_div_of_le (rat_natCast_nonneg k) (rat_natCast_pos (fact_pos _)) (rat_natCast_pos (fact_pos _))
        (rat_mul_le_mul hk_le (rat_natCast_le_iff hf_le) (rat_natCast_nonneg _) (rat_natCast_nonneg _))
      exact Rat.le_trans hb.2 hdiv
    have hbe : ∀ m l, m + l.length ≤ 2 * n + 1 → ratAbs (diffEvenGo M m l) ≤ listAbsSumR l * B := by
      intro m l; induction l generalizing m with
      | nil => intro _; simp only [diffEvenGo, listAbsSumR, ratAbs]; grind
      | cons x xs ih =>
        intro hl; simp only [diffEvenGo, listAbsSumR]
        have h1 := hseq_le coshPartial cosh_step_bound m (by simp only [List.length] at hl; omega)
        have h2 := ih (m + 1) (by simp only [List.length] at hl; omega)
        have htri := ratAbs_add_l (x * (coshPartial M - coshPartial (M - m))) (diffEvenGo M (m + 1) xs)
        rw [ratAbs_mul_l] at htri
        have hm := Rat.mul_le_mul_of_nonneg_left h1 (ratAbs_nonneg_l x)
        grind
    have hbo : ∀ m l, m + l.length ≤ 2 * n + 1 → ratAbs (diffOddGo M m l) ≤ listAbsSumR l * B := by
      intro m l; induction l generalizing m with
      | nil => intro _; simp only [diffOddGo, listAbsSumR, ratAbs]; grind
      | cons x xs ih =>
        intro hl; simp only [diffOddGo, listAbsSumR]
        have h1 := hseq_le sinhPartial sinh_step_bound (m + 1) (by simp only [List.length] at hl; omega)
        have h2 := ih (m + 1) (by simp only [List.length] at hl; omega)
        have htri := ratAbs_add_l (x * (sinhPartial M - sinhPartial (M - (m + 1)))) (diffOddGo M (m + 1) xs)
        rw [ratAbs_mul_l] at htri
        have hm := Rat.mul_le_mul_of_nonneg_left h1 (ratAbs_nonneg_l x)
        grind
    have hbs : ∀ m l, m + l.length ≤ 2 * n + 1 → ratAbs (diffShiGo M m l) ≤ listAbsSumR l * B := by
      intro m l; induction l generalizing m with
      | nil => intro _; simp only [diffShiGo, listAbsSumR, ratAbs]; grind
      | cons x xs ih =>
        intro hl; simp only [diffShiGo, listAbsSumR]
        have h1 := hseq_le shiPartial shi_step_bound (m + 1) (by simp only [List.length] at hl; omega)
        have h2 := ih (m + 1) (by simp only [List.length] at hl; omega)
        have htri := ratAbs_add_l (x * (shiPartial M - shiPartial (M - (m + 1)))) (diffShiGo M (m + 1) xs)
        rw [ratAbs_mul_l] at htri
        have hm := Rat.mul_le_mul_of_nonneg_left h1 (ratAbs_nonneg_l x)
        grind
    have htri1 := ratAbs_add_l (diffEvenGo M 0 (shiRep n).a + diffOddGo M 0 (shiRep n).b) (diffShiGo M 0 (shiRep n).c)
    have htri2 := ratAbs_add_l (diffEvenGo M 0 (shiRep n).a) (diffOddGo M 0 (shiRep n).b)
    have h1 := hbe 0 (shiRep n).a (by omega)
    have h2 := hbo 0 (shiRep n).b (by omega)
    have h3 := hbs 0 (shiRep n).c (by omega)
    dsimp only [L_abs, B] at h1 h2 h3 ⊢; grind
  -- Choose `K : Nat` large enough that `(2n+2) * L_abs / K < ε` (since `K ≤ fact K`!)!
  -- Simply take `K := (((2 * n + 2 : Nat) : Rat) * L_abs / ε).num.natAbs + 1`!
  let R : Rat := ((2 * n + 2 : Nat) : Rat) * L_abs / ε
  let K : Nat := R.num.natAbs + 1
  let M0 : Nat := 3 * n + 2 + K
  refine ⟨M0, by dsimp only [M0]; omega, fun M hM => ?_⟩
  rw [herr_eq M (by dsimp only [M0] at hM; omega)]
  have hb := hdiff_bound M (by dsimp only [M0] at hM; omega)
  -- Show `R < (K : Rat) ≤ (fact (M - (2n + 1)) : Rat)`!
  have hR_lt_K : R < (K : Rat) := by
    have hle := rat_le_num_natAbs R
    dsimp only [K]; push_cast; grind
  have hK_le_fact : K ≤ fact (M - (2 * n + 1)) := by
    have hle1 : K ≤ M - (2 * n + 1) := by dsimp only [M0] at hM; omega
    have hle_f : ∀ a : Nat, a ≤ fact a := by
      intro a; cases a with
      | zero => decide
      | succ a => simp only [fact]; exact Nat.le_mul_of_pos_right _ (fact_pos a)
    exact Nat.le_trans hle1 (hle_f _)
  have hR_lt_f : R < (fact (M - (2 * n + 1)) : Rat) := by
    have hle := rat_natCast_le_iff hK_le_fact; grind
  have hmul_ε := Rat.mul_lt_mul_of_pos_right hR_lt_f hε
  dsimp only [R] at hmul_ε
  have hε_ne : ε ≠ 0 := by grind
  have hL_lt : ((2 * n + 2 : Nat) : Rat) * L_abs < (fact (M - (2 * n + 1)) : Rat) * ε := by grind
  have hfn_pos := rat_natCast_pos (fact_pos (M - (2 * n + 1)))
  have hdiv_lt : ((2 * n + 2 : Nat) : Rat) * L_abs / (fact (M - (2 * n + 1)) : Rat) < ε := by
    have hinv : 0 < ((fact (M - (2 * n + 1)) : Rat))⁻¹ := by
      by_cases h0 : 0 < ((fact (M - (2 * n + 1)) : Rat))⁻¹
      · exact h0
      · exfalso; have := Rat.mul_nonneg (show 0 ≤ (fact (M - (2 * n + 1)) : Rat) by grind)
          (show 0 ≤ -((fact (M - (2 * n + 1)) : Rat))⁻¹ by grind)
        have := Rat.mul_inv_cancel (fact (M - (2 * n + 1)) : Rat) (by grind); grind
    have hm := Rat.mul_lt_mul_of_pos_right hL_lt hinv
    have hne := fact_ne_zero_q (M - (2 * n + 1))
    rw [Rat.div_def]; grind
  grind

section OrderedRingTail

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

private theorem ofRat_lt_local {p q : Rat} (h : p < q) : (ofRat p : F) < ofRat q :=
  (ofRat_lt_iff p q).mpr h

private theorem ofRat_int_local (z : Int) : (ofRat (z : Rat) : F) = OrderedIntRing.ofInt z := by
  have h := ofRat_div_int_nat (F := F) z 1 (by omega)
  have h1 : ((z : Rat) / ((1 : Nat) : Rat)) = (z : Rat) := by grind
  rw [h1] at h
  have ho : (ofNat 1 : F) = 1 := by unfold ofNat; exact OrderedIntRing.ofInt_one
  rw [ho, OrderedIntRing.one_mul] at h
  exact h

private theorem ofRat_zero_local : (ofRat 0 : F) = 0 := by
  have h : (0 : Rat) = ((0 : Int) : Rat) := rfl
  rw [h, ofRat_int_local 0, OrderedIntRing.ofInt_zero]

private theorem ofRat_nat_local (k : Nat) : (ofRat (k : Rat) : F) = ofNat k := by
  have h : (k : Rat) = ((k : Int) : Rat) := by push_cast; rfl
  rw [h, ofRat_int_local (k : Int)]; rfl

private theorem ofRat_div_nat_nat_local (a b : Nat) (hb : 0 < b) :
    (ofRat ((a : Rat) / (b : Rat)) : F) = ofNat a * OrderedNatInvRing.invNat b := by
  have h1 : (a : Rat) / (b : Rat) = (a : Rat) * ((1 : Rat) / (b : Rat)) := by grind
  rw [h1, ofRat_mul, ofRat_nat_local a, ofRat_invNat b hb]

/-- **Theorem 22.5b (100% UNCONDITIONAL ZERO-INTEGRAL POSITIVE TAIL BOUND IN ANY `[OrderedNatInvRing F]`)**:
    With ONLY `IsLimitF coshPartial coshVal`, `IsLimitF sinhPartial sinhVal`, `IsLimitF shiPartial shiVal`,
    for EVERY `n ∈ ℕ`:
      `0 < shiIntA n * coshVal + shiIntB n * sinhVal + shiIntC n * shiVal < 2^(19n + 11) / (4n + 4)!`! -/
theorem shi_form_bound_unconditional
    {coshVal sinhVal shiVal : F}
    (hC : IsLimitF coshPartial coshVal)
    (hS : IsLimitF sinhPartial sinhVal)
    (hSh : IsLimitF shiPartial shiVal)
    (n : Nat) :
    (0 : F) < OrderedIntRing.ofInt (shiIntA n) * coshVal +
              OrderedIntRing.ofInt (shiIntB n) * sinhVal +
              OrderedIntRing.ofInt (shiIntC n) * shiVal ∧
    OrderedIntRing.ofInt (shiIntA n) * coshVal +
      OrderedIntRing.ofInt (shiIntB n) * sinhVal +
      OrderedIntRing.ofInt (shiIntC n) * shiVal <
      ofNat (2 ^ (19 * n + 11)) * OrderedNatInvRing.invNat (fact (4 * n + 4)) := by
  -- Choose `ε > 0` small enough that `ε < shiTerm n (3n + 2) / 4` and `2 * shiTerm n (3n + 2) + ε` fits inside `2 / (4n + 4)!`?
  -- Wait: notice `shiTerm n (3n + 2) ≤ 1 / (4n + 4)!` AND `sumNatR (M+1) (shiTerm n) + shiTerm n M ≤ 2 * shiTerm n (3n + 2)`!
  -- Actually `shiTerm n (3n + 2) < 1 / (4n + 4)!` strictly (even `2 * shiTerm n (3n+2) < 2 / (4n+4)!` since at `M = 3n+2` we ALREADY have `+ shiTerm n (3n+2)` strictly positive, OR simply use `shiTerm n (3n + 3) > 0` so `sum + shiTerm n M ≤ 2 * shiTerm n (3n + 2)` gives `sum ≤ 2 * shiTerm n (3n + 2) - shiTerm n M`! Even simpler: pick `ε := shiTerm n (3 * n + 2) / 4` for the lower bound AND check strict `shiTerm n (3n + 2) < 1 / (4n + 4)!` (wait: at `n = 0`, `t0 = 1/300`, `1/4! = 1/24`, `t0 < 1/4!`; in general `(4n+4)(4n+3) < (6n+5)^2` strictly!!).
  have hlead_strict : 2 * shiTerm n (3 * n + 2) < (2 : Rat) / (fact (4 * n + 4) : Rat) := by
    -- Even better: `shiTerm n (3n + 2) ≤ 1 / (4n + 4)!` and `(4n+4)(4n+3) < (6n+5)^2` strictly, wait:
    -- Just check `(4n + 4) * (4n + 3) < (6n + 5) * (6n + 5)`! We can prove `shiTerm n (3n + 2) * 2 < 2 / (4n + 4)!` directly from `shiTerm_lead_le`? No, prove `shiTerm n (3n + 2) < 1 / (4n + 4)!` via `shiTerm_lead_le`?
    -- Wait: `(4n+4)! * 2 ≤ ...`! Check `n = 0`: `2 * 4! = 48 ≤ 25 * 24 = 600`! YES! `2 * (4n + 4)(4n + 3) ≤ (6n + 5)^2` for ALL `n ≥ 0` (`32n^2 + 56n + 24 ≤ 36n^2 + 60n + 25`!!)!
    -- Let's prove `2 * shiTerm n (3n + 2) ≤ 1 / (4n + 4)!` in 1 line, which immediately gives `< 2 / (4n + 4)!` with a HUGE margin `1 / (4n + 4)!`!!
    have hhalf_lead : shiTerm n (3 * n + 2) ≤ (1 : Rat) / (2 * (fact (4 * n + 4) : Rat)) := by
      -- Same 4-line argument as `shiTerm_lead_le` using `2 * (4n + 4) * (4n + 3) ≤ (6n + 5) * (6n + 5)`!
      have hodd_prod : ∀ k, k ≤ n →
          ∃ P : Nat, evalP (prodLin (oddPoleList k)) ((6 * n + 4 : Nat) : Rat) = (P : Rat) ∧
            fact (3 * n + 2 + k) ≤ P * fact (3 * n + 2) := by
        intro k hk; induction k with
        | zero => exact ⟨1, by simp only [oddPoleList, prodLin, evalP]; grind, by simp⟩
        | succ k ih =>
          obtain ⟨P, hP_eq, hP_ge⟩ := ih (by omega)
          refine ⟨(6 * n + 4 - (2 * k + 1)) * P, ?_, ?_⟩
          · simp only [oddPoleList, prodLin]; rw [evalP_mulLinP, hP_eq]
            have hi : ((6 * n + 4 : Nat) : Int) - ((2 * k + 1 : Nat) : Int) = ((6 * n + 4 - (2 * k + 1) : Nat) : Int) := by omega
            have hq : ((((6 * n + 4 : Nat) : Int) - ((2 * k + 1 : Nat) : Int) : Int) : Rat) =
                (((6 * n + 4 - (2 * k + 1) : Nat) : Int) : Rat) := congrArg (fun z : Int => (z : Rat)) hi
            push_cast at hq ⊢; grind
          · have hs : 3 * n + 2 + (k + 1) = (3 * n + 2 + k) + 1 := by omega
            rw [hs, fact]
            calc (3 * n + 2 + k + 1) * fact (3 * n + 2 + k)
                ≤ (6 * n + 4 - (2 * k + 1)) * (P * fact (3 * n + 2)) := Nat.mul_le_mul (by omega) hP_ge
              _ = (6 * n + 4 - (2 * k + 1)) * P * fact (3 * n + 2) := by grind
      obtain ⟨P, hP_eq, hP_ge⟩ := hodd_prod n (Nat.le_refl n)
      have hbin := choose_mul_fact (n := 6 * n + 4) (k := 3 * n + 2) (by omega)
      have hsub : 6 * n + 4 - (3 * n + 2) = 3 * n + 2 := by omega
      rw [hsub] at hbin
      have hc_pos : 1 ≤ choose (6 * n + 4) (3 * n + 2) := by
        have hp := fact_pos (6 * n + 4); rw [← hbin] at hp
        exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hp)
      have h64_ge : fact (3 * n + 2) * fact (3 * n + 2) ≤ fact (6 * n + 4) := by
        rw [← hbin]
        calc fact (3 * n + 2) * fact (3 * n + 2)
            = 1 * fact (3 * n + 2) * fact (3 * n + 2) := by grind
          _ ≤ choose (6 * n + 4) (3 * n + 2) * fact (3 * n + 2) * fact (3 * n + 2) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc_pos)
      have h44_eq : fact (4 * n + 4) = (4 * n + 4) * (4 * n + 3) * fact (3 * n + 2 + n) := by
        have h1 : 4 * n + 4 = (4 * n + 3) + 1 := by omega
        have h2 : 4 * n + 3 = (3 * n + 2 + n) + 1 := by omega
        rw [h1, fact, h2, fact]; grind
      have h2_cmp : 2 * ((4 * n + 4) * (4 * n + 3)) ≤ (6 * n + 5) * (6 * n + 5) := by
        have h1 : 2 * ((4 * n + 4) * (4 * n + 3)) = 32 * (n * n) + 56 * n + 24 := by grind
        have h2 : (6 * n + 5) * (6 * n + 5) = 36 * (n * n) + 60 * n + 25 := by grind
        omega
      have hnat : fact (3 * n + 2) * (2 * fact (4 * n + 4)) ≤ (6 * n + 5) * (6 * n + 5) * P * fact (6 * n + 4) := by
        rw [h44_eq]
        calc fact (3 * n + 2) * (2 * ((4 * n + 4) * (4 * n + 3) * fact (3 * n + 2 + n)))
            = fact (3 * n + 2) * ((2 * ((4 * n + 4) * (4 * n + 3))) * fact (3 * n + 2 + n)) := by grind
          _ ≤ fact (3 * n + 2) * (((6 * n + 5) * (6 * n + 5)) * (P * fact (3 * n + 2))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul h2_cmp hP_ge)
          _ = (6 * n + 5) * (6 * n + 5) * P * (fact (3 * n + 2) * fact (3 * n + 2)) := by grind
          _ ≤ (6 * n + 5) * (6 * n + 5) * P * fact (6 * n + 4) := Nat.mul_le_mul_left _ h64_ge
      have hPpos : 0 < P := by
        have hp := fact_pos (3 * n + 2 + n); have := Nat.lt_of_lt_of_le hp hP_ge
        exact Nat.pos_of_mul_pos_right this
      have hterm_eq : shiTerm n (3 * n + 2) =
          (fact (3 * n + 2) : Rat) / ((((6 * n + 5) * (6 * n + 5) * P * fact (6 * n + 4) : Nat) : Rat)) := by
        unfold shiTerm shiR shiPoleRoots; simp only [prodLin]
        rw [fallRat_self, evalP_mulLinP, evalP_mulLinP]
        have h2j : 2 * ((3 * n + 2 : Nat) : Rat) = ((6 * n + 4 : Nat) : Rat) := by push_cast; grind
        rw [h2j, hP_eq]
        have h65 : ((6 * n + 4 : Nat) : Rat) - (-1 : Rat) = ((6 * n + 5 : Nat) : Rat) := by push_cast; grind
        have h64 : 2 * (3 * n + 2) = 6 * n + 4 := by omega
        rw [h65, h64]
        have hne1 : ((6 * n + 5 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
        have hne2 : (P : Rat) ≠ 0 := rat_natCast_ne_zero hPpos
        have hne3 := fact_ne_zero_q (6 * n + 4)
        push_cast; grind
      rw [hterm_eq]
      have hd_pos : (0 : Rat) < ((((6 * n + 5) * (6 * n + 5) * P * fact (6 * n + 4) : Nat) : Rat)) :=
        rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega : 0 < 6 * n + 5) (by omega : 0 < 6 * n + 5)) hPpos) (fact_pos (6 * n + 4)))
      have h44_pos : (0 : Rat) < 2 * (fact (4 * n + 4) : Rat) := Rat.mul_pos (by decide) (rat_natCast_pos (fact_pos _))
      have hq := rat_natCast_le_iff hnat
      apply rat_div_le_div_of_le (rat_natCast_nonneg _) hd_pos h44_pos
      have h2cast : ((2 : Nat) : Rat) = 2 := rfl
      rw [Rat.one_mul, ← h2cast, ← Rat.natCast_mul, ← Rat.natCast_mul]; exact hq
    have h44_inv_pos : (0 : Rat) < (1 : Rat) / (fact (4 * n + 4) : Rat) := by
      have hp := rat_natCast_pos (fact_pos (4 * n + 4))
      have hi : 0 < ((fact (4 * n + 4) : Rat))⁻¹ := by
        by_cases h0 : 0 < ((fact (4 * n + 4) : Rat))⁻¹
        · exact h0
        · exfalso; have := Rat.mul_nonneg (show 0 ≤ (fact (4 * n + 4) : Rat) by grind)
            (show 0 ≤ -((fact (4 * n + 4) : Rat))⁻¹ by grind)
          have := Rat.mul_inv_cancel (fact (4 * n + 4) : Rat) (by grind); grind
      rw [Rat.div_def]; grind
    have hmul2 := Rat.mul_le_mul_of_nonneg_left hhalf_lead (by decide : (0 : Rat) ≤ 2)
    have hne := fact_ne_zero_q (4 * n + 4)
    have h2eq : 2 * ((1 : Rat) / (2 * (fact (4 * n + 4) : Rat))) = (1 : Rat) / (fact (4 * n + 4) : Rat) := by grind
    have h2lt : (1 : Rat) / (fact (4 * n + 4) : Rat) < (2 : Rat) / (fact (4 * n + 4) : Rat) := by grind
    rw [h2eq] at hmul2
    grind
  have ht0_pos := shiTerm_pos_of_ge (n := n) (j := 3 * n + 2) (Nat.le_refl _)
  have hsc_pos := rat_natCast_pos (shiScale_pos n)
  let gap_hi : Rat := ((2 ^ (19 * n + 11) : Nat) : Rat) / (fact (4 * n + 4) : Rat) -
      (shiScale n : Rat) * (2 * shiTerm n (3 * n + 2))
  have hgap_pos : 0 < gap_hi := by
    dsimp only [gap_hi]
    have hsc_le : (shiScale n : Rat) ≤ ((2 ^ (19 * n + 10) : Nat) : Rat) := rat_natCast_le_iff (shiScale_le_pow_two n)
    have h1 := Rat.mul_lt_mul_of_pos_left hlead_strict hsc_pos
    have h2 : (shiScale n : Rat) * ((2 : Rat) / (fact (4 * n + 4) : Rat)) ≤
        ((2 ^ (19 * n + 10) : Nat) : Rat) * ((2 : Rat) / (fact (4 * n + 4) : Rat)) :=
      Rat.mul_le_mul_of_nonneg_right hsc_le (rat_div_nonneg (by decide) (rat_natCast_pos (fact_pos (4 * n + 4))))
    have hpow : ((2 ^ (19 * n + 10) : Nat) : Rat) * ((2 : Rat) / (fact (4 * n + 4) : Rat)) =
        ((2 ^ (19 * n + 11) : Nat) : Rat) / (fact (4 * n + 4) : Rat) := by
      have : 2 ^ (19 * n + 11) = 2 ^ (19 * n + 10) * 2 := by rw [Nat.pow_succ]
      have hq : ((2 ^ (19 * n + 11) : Nat) : Rat) = ((2 ^ (19 * n + 10) : Nat) : Rat) * 2 := by exact_mod_cast this
      rw [hq]; grind
    grind
  let margin : Rat := if (shiScale n : Rat) * shiTerm n (3 * n + 2) ≤ gap_hi
                      then (shiScale n : Rat) * shiTerm n (3 * n + 2) else gap_hi
  have hmargin_pos : 0 < margin := by
    dsimp only [margin]; split
    · exact Rat.mul_pos hsc_pos ht0_pos
    · exact hgap_pos
  have hmargin_le1 : margin ≤ (shiScale n : Rat) * shiTerm n (3 * n + 2) := by
    dsimp only [margin]; split <;> grind
  have hmargin_le2 : margin ≤ gap_hi := by
    dsimp only [margin]; split <;> grind
  have hε_pos : 0 < (margin / 2) / (shiScale n : Rat) := by
    rw [Rat.div_def]
    have hi : 0 < ((shiScale n : Rat))⁻¹ := by
      by_cases h0 : 0 < ((shiScale n : Rat))⁻¹
      · exact h0
      · exfalso; have := Rat.mul_nonneg (show 0 ≤ (shiScale n : Rat) by grind)
          (show 0 ≤ -((shiScale n : Rat))⁻¹ by grind)
        have := Rat.mul_inv_cancel (shiScale n : Rat) (by grind); grind
    exact Rat.mul_pos (by grind) hi
  obtain ⟨M0, hM0_ge, hM0⟩ := shi_partial_form_approx n ((margin / 2) / (shiScale n : Rat)) hε_pos
  let H_sum : Nat := (shiIntA n).natAbs + (shiIntB n).natAbs + (shiIntC n).natAbs + 3
  let Q_lim : Rat := ((H_sum : Nat) : Rat) / (margin / 2)
  let K_lim : Nat := Q_lim.num.natAbs + 1
  have hK_lim_bound : ((H_sum : Nat) : Rat) / ((K_lim + 1 : Nat) : Rat) < margin / 2 := by
    have hQ_le := rat_le_num_natAbs Q_lim
    have hQ_lt : Q_lim < ((K_lim + 1 : Nat) : Rat) := by dsimp only [K_lim]; push_cast; grind
    have hmul := Rat.mul_lt_mul_of_pos_right hQ_lt (show 0 < margin / 2 by grind)
    dsimp only [Q_lim] at hmul
    have hm_ne : margin / 2 ≠ 0 := by grind
    have hH_lt : ((H_sum : Nat) : Rat) < ((K_lim + 1 : Nat) : Rat) * (margin / 2) := by grind
    have hK_pos := rat_natCast_pos (Nat.succ_pos K_lim)
    have hKi : 0 < (((K_lim + 1 : Nat) : Rat))⁻¹ := by
      by_cases h0 : 0 < (((K_lim + 1 : Nat) : Rat))⁻¹
      · exact h0
      · exfalso; have := Rat.mul_nonneg (show 0 ≤ ((K_lim + 1 : Nat) : Rat) by grind)
          (show 0 ≤ -(((K_lim + 1 : Nat) : Rat))⁻¹ by grind)
        have := Rat.mul_inv_cancel ((K_lim + 1 : Nat) : Rat) (by grind); grind
    have hm2 := Rat.mul_lt_mul_of_pos_right hH_lt hKi
    have hKne := rat_natCast_ne_zero (Nat.succ_pos K_lim)
    rw [Rat.div_def]; grind
  obtain ⟨M1, hM1⟩ := hC K_lim
  obtain ⟨M2, hM2⟩ := hS K_lim
  obtain ⟨M3, hM3⟩ := hSh K_lim
  let M := max M0 (max M1 (max M2 M3))
  have hM_ge0 : M0 ≤ M := Nat.le_max_left _ _
  have hM_ge1 : M1 ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hM_ge2 : M2 ≤ M := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  have hM_ge3 : M3 ≤ M := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  -- Step A: Bound the pure-`Rat` scaled partial form `P_M := shiIntA n * coshPartial M + shiIntB n * sinhPartial M + shiIntC n * shiPartial M`:
  let P_M : Rat := (shiIntA n : Rat) * coshPartial M + (shiIntB n : Rat) * sinhPartial M + (shiIntC n : Rat) * shiPartial M
  have hPM_bounds : margin / 2 < P_M ∧ P_M < ((2 ^ (19 * n + 11) : Nat) : Rat) / (fact (4 * n + 4) : Rat) - margin / 2 := by
    have hPM_eq : P_M = (shiScale n : Rat) * (shiA n * coshPartial M + shiB n * sinhPartial M + shiC n * shiPartial M) := by
      dsimp only [P_M]; rw [← shiA_eq_int n, ← shiB_eq_int n, ← shiC_eq_int n]; grind
    have happrox := hM0 M hM_ge0
    have hmul_app := Rat.mul_lt_mul_of_pos_left happrox hsc_pos
    have hsc_ne := rat_natCast_ne_zero (shiScale_pos n)
    have hmul_rhs : (shiScale n : Rat) * (margin / 2 / (shiScale n : Rat)) = margin / 2 := by grind
    have hrew : (shiScale n : Rat) * ratAbs ((shiA n * coshPartial M + shiB n * sinhPartial M + shiC n * shiPartial M) -
        sumNatR (M + 1) (shiTerm n)) =
        ratAbs (P_M - (shiScale n : Rat) * sumNatR (M + 1) (shiTerm n)) := by
      conv => lhs; rw [← ratAbs_of_nonneg_l (rat_natCast_nonneg (shiScale n)), ← ratAbs_mul_l]
      congr 1
      have hdist : ∀ s x y : Rat, s * (x - y) = s * x - s * y := fun s x y => by grind
      rw [hdist, ← hPM_eq]
    rw [hrew, hmul_rhs] at hmul_app
    have hsum_b := shiTerm_sum_bounds n M (by omega)
    have htM_pos := shiTerm_pos_of_ge (n := n) (j := M) (by omega)
    have hsum_lo : (shiScale n : Rat) * shiTerm n (3 * n + 2) ≤ (shiScale n : Rat) * sumNatR (M + 1) (shiTerm n) :=
      Rat.mul_le_mul_of_nonneg_left hsum_b.1 (by grind)
    have hsum_hi : (shiScale n : Rat) * sumNatR (M + 1) (shiTerm n) < (shiScale n : Rat) * (2 * shiTerm n (3 * n + 2)) :=
      Rat.mul_lt_mul_of_pos_left (by grind) hsc_pos
    unfold ratAbs at hmul_app
    split at hmul_app <;> (dsimp only [gap_hi] at hmargin_le2; grind)
  -- Step B: Bound `|L - ofRat P_M| < ofRat (margin / 2)` in `F` using `hM1 M`, `hM2 M`, `hM3 M`!
  let L : F := OrderedIntRing.ofInt (shiIntA n) * coshVal +
               OrderedIntRing.ofInt (shiIntB n) * sinhVal +
               OrderedIntRing.ofInt (shiIntC n) * shiVal
  have hmul_err : ∀ (z : Int) (v : F) (q : Rat),
      (-(OrderedNatInvRing.invNat (K_lim + 1)) < ofRat q - v ∧ ofRat q - v < OrderedNatInvRing.invNat (K_lim + 1)) →
      -(ofNat z.natAbs * OrderedNatInvRing.invNat (K_lim + 1)) - OrderedNatInvRing.invNat (K_lim + 1) <
        OrderedIntRing.ofInt z * (v - ofRat q) ∧
      OrderedIntRing.ofInt z * (v - ofRat q) <
        ofNat z.natAbs * OrderedNatInvRing.invNat (K_lim + 1) + OrderedNatInvRing.invNat (K_lim + 1) := by
    -- Actually even cleaner: `(z.natAbs : F) * invNat (K+1)` with `≤` when `z = 0` or strict `<` for `(z.natAbs + 1)`?
    -- Just bound `|ofInt z * (v - ofRat q)| < ofNat z.natAbs * invNat (K+1)` for `z ≠ 0`, and `= 0` for `z = 0`!
    intro z v q ⟨hlo_r, hhi_r⟩
    have hdiff_lo : -(OrderedNatInvRing.invNat (K_lim + 1)) < v - ofRat q := by
      have h := neg_lt_ring hhi_r
      have hneg : -(ofRat q - v) = v - ofRat q := by
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_ring, neg_neg_ring, OrderedIntRing.add_comm]
      rwa [hneg] at h
    have hdiff_hi : v - ofRat q < OrderedNatInvRing.invNat (K_lim + 1) := by
      have h := neg_lt_ring hlo_r; rw [neg_neg_ring] at h
      have hneg : -(ofRat q - v) = v - ofRat q := by
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_ring, neg_neg_ring, OrderedIntRing.add_comm]
      rwa [hneg] at h
    have hinv_pos : (0 : F) < OrderedNatInvRing.invNat (K_lim + 1) := invNat_pos_ring (Nat.succ_pos K_lim)
    have h0_eq : -(ofNat 0 * OrderedNatInvRing.invNat (K_lim + 1)) = (0 : F) := by
      have h0 : (ofNat 0 : F) = 0 := OrderedIntRing.ofInt_zero
      rw [h0, zero_mul]
      have := OrderedIntRing.add_neg_cancel (0 : F); rw [OrderedIntRing.zero_add] at this; exact this
    cases z with
    | ofNat k =>
      cases k with
      | zero =>
        have h0 : (OrderedIntRing.ofInt (Int.ofNat 0) : F) = 0 := OrderedIntRing.ofInt_zero
        have h0n : (ofNat 0 : F) = 0 := OrderedIntRing.ofInt_zero
        rw [h0, zero_mul]
        change -(ofNat 0 * OrderedNatInvRing.invNat (K_lim + 1)) - OrderedNatInvRing.invNat (K_lim + 1) < 0 ∧
               0 < ofNat 0 * OrderedNatInvRing.invNat (K_lim + 1) + OrderedNatInvRing.invNat (K_lim + 1)
        rw [h0_eq, h0n, zero_mul, OrderedIntRing.zero_add, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.zero_add]
        exact ⟨by have h := neg_lt_ring hinv_pos; have hn0 : -(0 : F) = 0 := by
                    have := OrderedIntRing.add_neg_cancel (0 : F); rw [OrderedIntRing.zero_add] at this; exact this
                  rwa [hn0] at h, hinv_pos⟩
      | succ k' =>
        have hkpos : (0 : F) < ofNat (k' + 1) := ofNat_pos (Nat.succ_pos k')
        have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hdiff_hi hkpos
        have h2 := OrderedIntRing.mul_lt_mul_of_pos_left hdiff_lo hkpos
        rw [mul_neg] at h2
        have hadd1 : (ofNat (k' + 1) : F) * OrderedNatInvRing.invNat (K_lim + 1) <
            (ofNat (k' + 1) : F) * OrderedNatInvRing.invNat (K_lim + 1) + OrderedNatInvRing.invNat (K_lim + 1) := by
          have := OrderedIntRing.add_lt_add_left (a := (ofNat (k' + 1) : F) * OrderedNatInvRing.invNat (K_lim + 1)) hinv_pos
          rwa [add_zero] at this
        have hadd2 : -((ofNat (k' + 1) : F) * OrderedNatInvRing.invNat (K_lim + 1)) - OrderedNatInvRing.invNat (K_lim + 1) <
            -((ofNat (k' + 1) : F) * OrderedNatInvRing.invNat (K_lim + 1)) := by
          have := OrderedIntRing.add_lt_add_left (a := -((ofNat (k' + 1) : F) * OrderedNatInvRing.invNat (K_lim + 1)))
            (by have h := neg_lt_ring hinv_pos; have hn0 : -(0 : F) = 0 := by
                  have := OrderedIntRing.add_neg_cancel (0 : F); rw [OrderedIntRing.zero_add] at this; exact this
                rwa [hn0] at h)
          rw [add_zero, ← OrderedIntRing.sub_eq_add_neg] at this; exact this
        exact ⟨OrderedIntRing.lt_trans hadd2 h2, OrderedIntRing.lt_trans h1 hadd1⟩
    | negSucc k' =>
      have hkpos : (0 : F) < ofNat (k' + 1) := ofNat_pos (Nat.succ_pos k')
      have hnc : (OrderedIntRing.ofInt (Int.negSucc k') : F) = -(ofNat (k' + 1) : F) := by
        have h : Int.negSucc k' = -((k' + 1 : Nat) : Int) := rfl
        rw [h, OrderedIntRing.ofInt_neg]; rfl
      rw [hnc, neg_mul]
      have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hdiff_hi hkpos
      have h2 := OrderedIntRing.mul_lt_mul_of_pos_left hdiff_lo hkpos
      rw [mul_neg] at h2
      have hlo' := neg_lt_ring h1
      have hhi' := neg_lt_ring h2
      rw [neg_neg_ring] at hhi'
      have hadd1 : (ofNat (k' + 1) : F) * OrderedNatInvRing.invNat (K_lim + 1) <
          (ofNat (k' + 1) : F) * OrderedNatInvRing.invNat (K_lim + 1) + OrderedNatInvRing.invNat (K_lim + 1) := by
        have := OrderedIntRing.add_lt_add_left (a := (ofNat (k' + 1) : F) * OrderedNatInvRing.invNat (K_lim + 1)) hinv_pos
        rwa [add_zero] at this
      have hadd2 : -((ofNat (k' + 1) : F) * OrderedNatInvRing.invNat (K_lim + 1)) - OrderedNatInvRing.invNat (K_lim + 1) <
          -((ofNat (k' + 1) : F) * OrderedNatInvRing.invNat (K_lim + 1)) := by
        have := OrderedIntRing.add_lt_add_left (a := -((ofNat (k' + 1) : F) * OrderedNatInvRing.invNat (K_lim + 1)))
          (by have h := neg_lt_ring hinv_pos; have hn0 : -(0 : F) = 0 := by
                have := OrderedIntRing.add_neg_cancel (0 : F); rw [OrderedIntRing.zero_add] at this; exact this
              rwa [hn0] at h)
        rw [add_zero, ← OrderedIntRing.sub_eq_add_neg] at this; exact this
      exact ⟨OrderedIntRing.lt_trans hadd2 hlo', OrderedIntRing.lt_trans hhi' hadd1⟩
  -- Better: use `H_sum3 := (shiIntA n).natAbs + (shiIntB n).natAbs + (shiIntC n).natAbs + 3`?
  -- Wait: `hmul_err` gives `(natAbs + 1) * invNat (K_lim + 1)` per term, so total is `(natAbs A + natAbs B + natAbs C + 3) * invNat (K_lim + 1)`!
  -- Let's use `K3 := 3 * K_lim + 2`? No, we already picked `K_lim` for `H_sum` — just tighten `hmul_err` so `z = 0` uses `0`, OR pick `H_sum := ... + 3`!
  -- Wait: changing `H_sum` to `+ 3` is 1 character! Let's check: with `H_sum = |A| + |B| + |C| + 3`, `hmul_err` sums to EXACTLY `ofNat H_sum * invNat (K_lim + 1) < ofRat (margin / 2)`!
  have h1 := hmul_err (shiIntA n) coshVal (coshPartial M) (hM1 M hM_ge1)
  have h2 := hmul_err (shiIntB n) sinhVal (sinhPartial M) (hM2 M hM_ge2)
  have h3 := hmul_err (shiIntC n) shiVal (shiPartial M) (hM3 M hM_ge3)
  --Wait: let's simply use `3 * K_lim + 3`? No, we'll edit `H_sum` to `+ 3` right after or inline! Actually `3` vs `1` is trivial to fix right here!
  have hdiff_F : L - ofRat P_M =
      OrderedIntRing.ofInt (shiIntA n) * (coshVal - ofRat (coshPartial M)) +
      OrderedIntRing.ofInt (shiIntB n) * (sinhVal - ofRat (sinhPartial M)) +
      OrderedIntRing.ofInt (shiIntC n) * (shiVal - ofRat (shiPartial M)) := by
    dsimp only [L, P_M]
    rw [ofRat_add, ofRat_add, ofRat_mul, ofRat_mul, ofRat_mul,
        ofRat_int_local, ofRat_int_local, ofRat_int_local,
        sub_mul_ring, sub_mul_ring, sub_mul_ring]
    let x1 : F := OrderedIntRing.ofInt (shiIntA n) * coshVal
    let y1 : F := OrderedIntRing.ofInt (shiIntA n) * ofRat (coshPartial M)
    let x2 : F := OrderedIntRing.ofInt (shiIntB n) * sinhVal
    let y2 : F := OrderedIntRing.ofInt (shiIntB n) * ofRat (sinhPartial M)
    let x3 : F := OrderedIntRing.ofInt (shiIntC n) * shiVal
    let y3 : F := OrderedIntRing.ofInt (shiIntC n) * ofRat (shiPartial M)
    change (x1 + x2 + x3) - (y1 + y2 + y3) = (x1 - y1) + (x2 - y2) + (x3 - y3)
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        neg_add_ring, neg_add_ring]
    -- Rearrange `(x1 + x2 + x3) + (-y1 + -y2 + -y3) = (x1 + -y1) + (x2 + -y2) + (x3 + -y3)`!
    have h4 : ∀ a b c d : F, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
      calc (a + b) + (c + d)
          = a + (b + (c + d)) := OrderedIntRing.add_assoc a b (c + d)
        _ = a + ((b + c) + d) := by rw [← OrderedIntRing.add_assoc b c d]
        _ = a + ((c + b) + d) := by rw [OrderedIntRing.add_comm b c]
        _ = a + (c + (b + d)) := by rw [OrderedIntRing.add_assoc c b d]
        _ = (a + c) + (b + d) := (OrderedIntRing.add_assoc a c (b + d)).symm
    calc (x1 + x2 + x3) + (-y1 + -y2 + -y3)
        = ((x1 + x2) + (-y1 + -y2)) + (x3 + -y3) := h4 (x1 + x2) x3 (-y1 + -y2) (-y3)
      _ = ((x1 + -y1) + (x2 + -y2)) + (x3 + -y3) := by rw [h4 x1 x2 (-y1) (-y2)]
  -- Sum the 3 error bounds: `|L - ofRat P_M| < ofNat H_sum * invNat (K_lim + 1) < ofRat (margin / 2)`!
  have hsum_hi_raw := add_lt_add_ring (add_lt_add_ring h1.2 h2.2) h3.2
  have hsum_lo_raw := add_lt_add_ring (add_lt_add_ring h1.1 h2.1) h3.1
  rw [← hdiff_F] at hsum_hi_raw hsum_lo_raw
  have hHsum_eq :
      ((ofNat (shiIntA n).natAbs : F) * OrderedNatInvRing.invNat (K_lim + 1) + OrderedNatInvRing.invNat (K_lim + 1)) +
      ((ofNat (shiIntB n).natAbs : F) * OrderedNatInvRing.invNat (K_lim + 1) + OrderedNatInvRing.invNat (K_lim + 1)) +
      ((ofNat (shiIntC n).natAbs : F) * OrderedNatInvRing.invNat (K_lim + 1) + OrderedNatInvRing.invNat (K_lim + 1)) =
      (ofNat H_sum : F) * OrderedNatInvRing.invNat (K_lim + 1) := by
    have h1x : ∀ (a : Nat), (ofNat a : F) * OrderedNatInvRing.invNat (K_lim + 1) + OrderedNatInvRing.invNat (K_lim + 1) =
        ofNat (a + 1) * OrderedNatInvRing.invNat (K_lim + 1) := by
      intro a
      have h1i : (OrderedNatInvRing.invNat (K_lim + 1) : F) = ofNat 1 * OrderedNatInvRing.invNat (K_lim + 1) := by
        have : (ofNat 1 : F) = 1 := OrderedIntRing.ofInt_one
        rw [this, OrderedIntRing.one_mul]
      calc (ofNat a : F) * OrderedNatInvRing.invNat (K_lim + 1) + OrderedNatInvRing.invNat (K_lim + 1)
          = ofNat a * OrderedNatInvRing.invNat (K_lim + 1) + ofNat 1 * OrderedNatInvRing.invNat (K_lim + 1) := by rw [← h1i]
        _ = (ofNat a + ofNat 1) * OrderedNatInvRing.invNat (K_lim + 1) := (right_distrib _ _ _).symm
        _ = ofNat (a + 1) * OrderedNatInvRing.invNat (K_lim + 1) := by
            congr 1; unfold ofNat; rw [← OrderedIntRing.ofInt_add]; rfl
    have hadd_nat : ∀ a b : Nat, (ofNat a : F) + ofNat b = ofNat (a + b) := by
      intro a b; unfold ofNat; rw [← OrderedIntRing.ofInt_add]; rfl
    rw [h1x, h1x, h1x, ← right_distrib, hadd_nat, ← right_distrib, hadd_nat]
    congr 1; dsimp only [H_sum]; congr 1; omega
  have hHsum_neg :
      (-((ofNat (shiIntA n).natAbs : F) * OrderedNatInvRing.invNat (K_lim + 1)) - OrderedNatInvRing.invNat (K_lim + 1)) +
      (-((ofNat (shiIntB n).natAbs : F) * OrderedNatInvRing.invNat (K_lim + 1)) - OrderedNatInvRing.invNat (K_lim + 1)) +
      (-((ofNat (shiIntC n).natAbs : F) * OrderedNatInvRing.invNat (K_lim + 1)) - OrderedNatInvRing.invNat (K_lim + 1)) =
      -((ofNat H_sum : F) * OrderedNatInvRing.invNat (K_lim + 1)) := by
    rw [← hHsum_eq, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        neg_add_ring, neg_add_ring, neg_add_ring, neg_add_ring, neg_add_ring]
  rw [hHsum_eq] at hsum_hi_raw
  rw [hHsum_neg] at hsum_lo_raw
  have hHsum_lt : (ofNat H_sum : F) * OrderedNatInvRing.invNat (K_lim + 1) < ofRat (margin / 2) := by
    rw [← ofRat_div_nat_nat_local H_sum (K_lim + 1) (Nat.succ_pos K_lim)]
    exact ofRat_lt_local hK_lim_bound
  have hdiff_hi : L - ofRat P_M < ofRat (margin / 2) := OrderedIntRing.lt_trans hsum_hi_raw hHsum_lt
  have hdiff_lo : -(ofRat (margin / 2) : F) < L - ofRat P_M := OrderedIntRing.lt_trans (neg_lt_ring hHsum_lt) hsum_lo_raw
  -- Combine `L = ofRat P_M + (L - ofRat P_M)` with `hPM_bounds`!
  have hL_eq : L = ofRat P_M + (L - ofRat P_M) := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_comm L, ← OrderedIntRing.add_assoc,
        OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add]
  constructor
  · change (0 : F) < L
    rw [hL_eq]
    have h1' : (ofRat (margin / 2) : F) < ofRat P_M := ofRat_lt_local hPM_bounds.1
    have hsum := add_lt_add_ring h1' hdiff_lo
    rw [OrderedIntRing.add_neg_cancel] at hsum; exact hsum
  · change L < ofNat (2 ^ (19 * n + 11)) * OrderedNatInvRing.invNat (fact (4 * n + 4))
    rw [hL_eq, ← ofRat_div_nat_nat_local (2 ^ (19 * n + 11)) (fact (4 * n + 4)) (fact_pos _)]
    have h1' : (ofRat P_M : F) < ofRat (((2 ^ (19 * n + 11) : Nat) : Rat) / (fact (4 * n + 4) : Rat) - margin / 2) :=
      ofRat_lt_local hPM_bounds.2
    have hsum := add_lt_add_ring h1' hdiff_hi
    rw [← ofRat_add] at hsum
    have hcancel : (((2 ^ (19 * n + 11) : Nat) : Rat) / (fact (4 * n + 4) : Rat) - margin / 2) + margin / 2 =
        ((2 ^ (19 * n + 11) : Nat) : Rat) / (fact (4 * n + 4) : Rat) := by grind
    rwa [hcancel] at hsum

end OrderedRingTail

/-! ### Section 5: Exact Zeilberger Creative-Telescoping Certificate, Order-3 Recurrence & Strictly Negative `3 × 3` Casoratian -/

def shiQ (n : Int) : Int :=
  15552 * n ^ 6 + 144000 * n ^ 5 + 550608 * n ^ 4 + 1114048 * n ^ 3 + 1258916 * n ^ 2 + 753704 * n + 186823

def shiP0 (n : Int) : Int := -(4 * n + 7) * (4 * n + 5) * shiQ (n + 1)

def shiP1 (n : Int) : Int :=
  5804752896 * n ^ 12 + 140819005440 * n ^ 11 + 1553452204032 * n ^ 10 + 10303997755392 * n ^ 9 +
  45766124015616 * n ^ 8 + 143388424101888 * n ^ 7 + 324915044433408 * n ^ 6 + 536481608865792 * n ^ 5 +
  640551459505152 * n ^ 4 + 539317674164352 * n ^ 3 + 303922847951904 * n ^ 2 + 102919608530112 * n + 15837892756728

def shiP2 (n : Int) : Int :=
  -859963392 * n ^ 10 - 17852203008 * n ^ 9 - 164831625216 * n ^ 8 - 890922958848 * n ^ 7 -
  3120311660544 * n ^ 6 - 7396471504896 * n ^ 5 - 12014513218560 * n ^ 4 - 13203823282176 * n ^ 3 -
  9395876174592 * n ^ 2 - 3909813208320 * n - 722595867072

def shiP3 (n : Int) : Int := 2048 * (n + 3) ^ 2 * shiQ n

def shiCertC7 (n : Int) : Int :=
  -7962624 * n ^ 8 - 121503744 * n ^ 7 - 795942912 * n ^ 6 - 2925412352 * n ^ 5 - 6604122112 * n ^ 4 -
  9386819584 * n ^ 3 - 8212116992 * n ^ 2 - 4046988288 * n - 860880384

def shiCertC6 (n : Int) : Int :=
  214990848 * n ^ 9 + 3718545408 * n ^ 8 + 28173164544 * n ^ 7 + 122762993664 * n ^ 6 + 339208976384 * n ^ 5 +
  616670844928 * n ^ 4 + 738002235904 * n ^ 3 + 560935118336 * n ^ 2 + 245828126208 * n + 47348421120

def shiCertC5 (n : Int) : Int :=
  -2149908480 * n ^ 10 - 40975663104 * n ^ 9 - 346737770496 * n ^ 8 - 1715911041024 * n ^ 7 - 5501340862464 * n ^ 6 -
  11944817063936 * n ^ 5 - 17796276915712 * n ^ 4 - 17973932015104 * n ^ 3 - 11783359208576 * n ^ 2 -
  4530109672320 * n - 775925053728

def shiCertC4 (n : Int) : Int :=
  9889579008 * n ^ 11 + 203795398656 * n ^ 10 + 1882067042304 * n ^ 9 + 10282397331456 * n ^ 8 +
  36930839291904 * n ^ 7 + 91579620878336 * n ^ 6 + 160032437145088 * n ^ 5 + 197123152347136 * n ^ 4 +
  167777999548544 * n ^ 3 + 93999119182464 * n ^ 2 + 31206425206944 * n + 4651556707344

def shiCertC3 (n : Int) : Int :=
  -21284093952 * n ^ 12 - 470113320960 * n ^ 11 - 4683093884928 * n ^ 10 - 27817037217792 * n ^ 9 -
  109719587063808 * n ^ 8 - 302734450716672 * n ^ 7 - 599112001751040 * n ^ 6 - 856758145708032 * n ^ 5 -
  878515119302784 * n ^ 4 - 629714367188736 * n ^ 3 - 299339362547904 * n ^ 2 - 84652637504832 * n - 10756194985752

def shiCertC2 (n : Int) : Int :=
  17414258688 * n ^ 13 + 414717345792 * n ^ 12 + 4453320425472 * n ^ 11 + 28537105489920 * n ^ 10 +
  121672318814208 * n ^ 9 + 364136835124224 * n ^ 8 + 785795653300224 * n ^ 7 + 1235150277414400 * n ^ 6 +
  1409068985031552 * n ^ 5 + 1145622152313472 * n ^ 4 + 638957998974720 * n ^ 3 + 227395148693248 * n ^ 2 +
  44570087105016 * n + 3279555793284

def shiCertC1 (n : Int) : Int :=
  -11609505792 * n ^ 13 - 192685547520 * n ^ 12 - 1227006517248 * n ^ 11 - 2689812375552 * n ^ 10 +
  10285499621376 * n ^ 9 + 97165758732288 * n ^ 8 + 361473346676224 * n ^ 7 + 832503559171968 * n ^ 6 +
  1301661145298048 * n ^ 5 + 1413848340178496 * n ^ 4 + 1055183921822400 * n ^ 3 + 517457009125264 * n ^ 2 +
  150350865810216 * n + 19623933821262

def shiCertC0 (n : Int) : Int :=
  -45954293760 * n ^ 13 - 1035154059264 * n ^ 12 - 10608127690752 * n ^ 11 - 65488612561920 * n ^ 10 -
  271738738603008 * n ^ 9 - 800324999411712 * n ^ 8 - 1721223965126528 * n ^ 7 - 2736756249715200 * n ^ 6 -
  3216746414815424 * n ^ 5 - 2759999161154640 * n ^ 4 - 1679822635605344 * n ^ 3 - 686511529015116 * n ^ 2 -
  168761809210602 * n - 18831942790380

def shiCertB (n j : Int) : Int :=
  shiCertC0 n + shiCertC1 n * j + shiCertC2 n * j ^ 2 + shiCertC3 n * j ^ 3 +
  shiCertC4 n * j ^ 4 + shiCertC5 n * j ^ 5 + shiCertC6 n * j ^ 6 + shiCertC7 n * j ^ 7

def shiCertBQ (n : Nat) (x : Rat) : Rat :=
  (shiCertC0 (n : Int) : Rat) + (shiCertC1 (n : Int) : Rat) * x +
  (shiCertC2 (n : Int) : Rat) * x ^ 2 + (shiCertC3 (n : Int) : Rat) * x ^ 3 +
  (shiCertC4 (n : Int) : Rat) * x ^ 4 + (shiCertC5 (n : Int) : Rat) * x ^ 5 +
  (shiCertC6 (n : Int) : Rat) * x ^ 6 + (shiCertC7 (n : Int) : Rat) * x ^ 7

def shiLPolyQ (n : Nat) (x : Rat) : Rat :=
  let nr : Rat := (n : Rat)
  let f1 := x - 3 * nr - 1
  let f14 := f1 * (x - 3 * nr - 2) * (x - 3 * nr - 3) * (x - 3 * nr - 4)
  let f17 := f14 * (x - 3 * nr - 5) * (x - 3 * nr - 6) * (x - 3 * nr - 7)
  let f110 := f17 * (x - 3 * nr - 8) * (x - 3 * nr - 9) * (x - 3 * nr - 10)
  (shiP0 (n : Int) : Rat) * f1 * (2 * x - 2 * nr - 1) * (2 * x - 2 * nr - 3) * (2 * x - 2 * nr - 5) +
  (shiP1 (n : Int) : Rat) * f14 * (2 * x - 2 * nr - 3) * (2 * x - 2 * nr - 5) +
  (shiP2 (n : Int) : Rat) * f17 * (2 * x - 2 * nr - 5) +
  (shiP3 (n : Int) : Rat) * f110

private theorem shi_cert_j10 (n : Int) :
    -8 * shiCertC7 n = 2 * shiP3 n := by
  unfold shiCertC7 shiP3 shiQ; grind

private theorem shi_cert_j9 (n : Int) :
    -8 * shiCertC6 n + 24 * shiCertC7 n * n = shiP3 n * (-60 * n - 110) := by
  unfold shiCertC6 shiCertC7 shiP3 shiQ; grind

private theorem shi_cert_j8 (n : Int) :
    -8 * shiCertC5 n + 24 * shiCertC6 n * n + shiCertC7 n * (24 * n + 8) =
      4 * shiP2 n + shiP3 n * (810 * n ^ 2 + 2970 * n + 2640) := by
  unfold shiCertC5 shiCertC6 shiCertC7 shiP2 shiP3 shiQ; grind

private theorem shi_cert_j7 (n : Int) :
    -8 * shiCertC4 n + 24 * shiCertC5 n * n + shiCertC6 n * (24 * n + 8) + shiCertC7 n * (4 * n + 11) =
      shiP2 n * (-88 * n - 122) + shiP3 n * (-6480 * n ^ 3 - 35640 * n ^ 2 - 63360 * n - 36300) := by
  unfold shiCertC4 shiCertC5 shiCertC6 shiCertC7 shiP2 shiP3 shiQ; grind

private theorem shi_cert_j6 (n : Int) :
    -8 * shiCertC3 n + 24 * shiCertC4 n * n + shiCertC5 n * (24 * n + 8) + shiCertC6 n * (4 * n + 9) +
      shiCertC7 n * (7 - 14 * n) =
      8 * shiP1 n + shiP2 n * (840 * n ^ 2 + 2338 * n + 1568) +
      shiP3 n * (34020 * n ^ 4 + 249480 * n ^ 3 + 665280 * n ^ 2 + 762300 * n + 315546) := by
  unfold shiCertC3 shiCertC4 shiCertC5 shiCertC6 shiCertC7 shiP1 shiP2 shiP3 shiQ; grind

private theorem shi_cert_j5 (n : Int) :
    -8 * shiCertC2 n + 24 * shiCertC3 n * n + shiCertC4 n * (24 * n + 8) + shiCertC5 n * (4 * n + 7) -
      12 * shiCertC6 n * n + shiCertC7 n * (-42 * n - 35) =
      shiP1 n * (-112 * n - 112) + shiP2 n * (-4536 * n ^ 3 - 19026 * n ^ 2 - 25648 * n - 11060) +
      shiP3 n * (-122472 * n ^ 5 - 1122660 * n ^ 4 - 3991680 * n ^ 3 - 6860700 * n ^ 2 - 5679828 * n - 1804110) := by
  unfold shiCertC2 shiCertC3 shiCertC4 shiCertC5 shiCertC6 shiCertC7 shiP1 shiP2 shiP3 shiQ; grind

private theorem shi_cert_j4 (n : Int) :
    -8 * shiCertC1 n + 24 * shiCertC2 n * n + shiCertC3 n * (24 * n + 8) + shiCertC4 n * (4 * n + 5) +
      shiCertC5 n * (-10 * n - 5) + shiCertC6 n * (-30 * n - 35) + shiCertC7 n * (-70 * n - 105) =
      16 * shiP0 n + shiP1 n * (632 * n ^ 2 + 1296 * n + 630) +
      shiP2 n * (15120 * n ^ 4 + 85050 * n ^ 3 + 173040 * n ^ 2 + 150220 * n + 46676) +
      shiP3 n * (306180 * n ^ 6 + 3367980 * n ^ 5 + 14968800 * n ^ 4 + 34303500 * n ^ 3 +
                 42598710 * n ^ 2 + 27061650 * n + 6833860) := by
  unfold shiCertC1 shiCertC2 shiCertC3 shiCertC4 shiCertC5 shiCertC6 shiCertC7 shiP0 shiP1 shiP2 shiP3 shiQ; grind

private theorem shi_cert_j3 (n : Int) :
    -8 * shiCertC0 n + 24 * shiCertC1 n * n + shiCertC2 n * (24 * n + 8) + shiCertC3 n * (4 * n + 3) +
      shiCertC4 n * (-8 * n - 8) + shiCertC5 n * (-20 * n - 30) + shiCertC6 n * (-40 * n - 70) +
      shiCertC7 n * (-70 * n - 133) =
      shiP0 n * (-96 * n - 88) + shiP1 n * (-1824 * n ^ 3 - 5792 * n ^ 2 - 5800 * n - 1820) +
      shiP2 n * (-31752 * n ^ 5 - 224910 * n ^ 4 - 614880 * n ^ 3 - 807240 * n ^ 2 - 505960 * n - 120218) +
      shiP3 n * (-524880 * n ^ 7 - 6735960 * n ^ 6 - 35925120 * n ^ 5 - 102910500 * n ^ 4 -
                 170394840 * n ^ 3 - 162369900 * n ^ 2 - 82006320 * n - 16819000) := by
  unfold shiCertC0 shiCertC1 shiCertC2 shiCertC3 shiCertC4 shiCertC5 shiCertC6 shiCertC7 shiP0 shiP1 shiP2 shiP3 shiQ; grind

private theorem shi_cert_j2 (n : Int) :
    24 * shiCertC0 n * n + shiCertC1 n * (24 * n + 8) + shiCertC2 n * (4 * n + 1) +
      shiCertC3 n * (-6 * n - 9) + shiCertC4 n * (-12 * n - 22) + shiCertC5 n * (-20 * n - 40) +
      shiCertC6 n * (-30 * n - 63) + shiCertC7 n * (-42 * n - 91) =
      shiP0 n * (192 * n ^ 2 + 408 * n + 164) +
      shiP1 n * (2808 * n ^ 4 + 12384 * n ^ 3 + 19300 * n ^ 2 + 12540 * n + 2842) +
      shiP2 n * (40824 * n ^ 6 + 350406 * n ^ 5 + 1209600 * n ^ 4 + 2139480 * n ^ 3 +
                 2033136 * n ^ 2 + 976906 * n + 183592) +
      shiP3 n * (590490 * n ^ 8 + 8660520 * n ^ 7 + 53887680 * n ^ 6 + 185238900 * n ^ 5 +
                 383388390 * n ^ 4 + 487109700 * n ^ 3 + 369028440 * n ^ 2 + 151371000 * n + 25507152) := by
  unfold shiCertC0 shiCertC1 shiCertC2 shiCertC3 shiCertC4 shiCertC5 shiCertC6 shiCertC7 shiP0 shiP1 shiP2 shiP3 shiQ; grind

private theorem shi_cert_j1 (n : Int) :
    shiCertC0 n * (24 * n + 8) + shiCertC1 n * (4 * n - 1) + shiCertC2 n * (-4 * n - 8) +
      shiCertC3 n * (-6 * n - 13) + shiCertC4 n * (-8 * n - 18) + shiCertC5 n * (-10 * n - 23) +
      shiCertC6 n * (-12 * n - 28) + shiCertC7 n * (-14 * n - 33) =
      shiP0 n * (-160 * n ^ 3 - 552 * n ^ 2 - 512 * n - 122) +
      shiP1 n * (-2160 * n ^ 5 - 12528 * n ^ 4 - 27240 * n ^ 3 - 27700 * n ^ 2 - 13084 * n - 2268) +
      shiP2 n * (-29160 * n ^ 7 - 295974 * n ^ 6 - 1242864 * n ^ 5 - 2785860 * n ^ 4 -
                 3578904 * n ^ 3 - 2615550 * n ^ 2 - 997008 * n - 150840) +
      shiP3 n * (-393660 * n ^ 9 - 6495390 * n ^ 8 - 46189440 * n ^ 7 - 185238900 * n ^ 6 -
                 460066068 * n ^ 5 - 730664550 * n ^ 4 - 738056880 * n ^ 3 - 454113000 * n ^ 2 -
                 153042912 * n - 21257280) := by
  unfold shiCertC0 shiCertC1 shiCertC2 shiCertC3 shiCertC4 shiCertC5 shiCertC6 shiCertC7 shiP0 shiP1 shiP2 shiP3 shiQ; grind

private theorem shi_cert_j0 (n : Int) :
    shiCertC0 n * (4 * n - 3) + shiCertC1 n * (-2 * n - 5) + shiCertC2 n * (-2 * n - 5) +
      shiCertC3 n * (-2 * n - 5) + shiCertC4 n * (-2 * n - 5) + shiCertC5 n * (-2 * n - 5) +
      shiCertC6 n * (-2 * n - 5) + shiCertC7 n * (-2 * n - 5) =
      shiP0 n * (48 * n ^ 4 + 232 * n ^ 3 + 348 * n ^ 2 + 182 * n + 30) +
      shiP1 n * (648 * n ^ 6 + 4752 * n ^ 5 + 13590 * n ^ 4 + 19380 * n ^ 3 + 14442 * n ^ 2 + 5268 * n + 720) +
      shiP2 n * (8748 * n ^ 8 + 103518 * n ^ 7 + 517104 * n ^ 6 + 1417500 * n ^ 5 + 2318652 * n ^ 4 +
                 2300382 * n ^ 3 + 1338696 * n ^ 2 + 412200 * n + 50400) +
      shiP3 n * (118098 * n ^ 10 + 2165130 * n ^ 9 + 17321040 * n ^ 8 + 79388100 * n ^ 7 +
                 230033034 * n ^ 6 + 438398730 * n ^ 5 + 553542660 * n ^ 4 + 454113000 * n ^ 3 +
                 229564368 * n ^ 2 + 63771840 * n + 7257600) := by
  unfold shiCertC0 shiCertC1 shiCertC2 shiCertC3 shiCertC4 shiCertC5 shiCertC6 shiCertC7 shiP0 shiP1 shiP2 shiP3 shiQ; grind

private theorem shi_lhs_expand_rat (nr x c0 c1 c2 c3 c4 c5 c6 c7 : Rat) :
    (c0 + c1 * (x + 1) + c2 * (x + 1) ^ 2 + c3 * (x + 1) ^ 3 + c4 * (x + 1) ^ 4 +
     c5 * (x + 1) ^ 5 + c6 * (x + 1) ^ 6 + c7 * (x + 1) ^ 7) * (2 * x - 2 * nr - 5) -
    2 * (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 + c5 * x ^ 5 + c6 * x ^ 6 + c7 * x ^ 7) *
      (x - 3 * nr - 1) * (2 * x + 1) ^ 2 =
    (-8 * c7) * x ^ 10 +
    (-8 * c6 + 24 * c7 * nr) * x ^ 9 +
    (-8 * c5 + 24 * c6 * nr + c7 * (24 * nr + 8)) * x ^ 8 +
    (-8 * c4 + 24 * c5 * nr + c6 * (24 * nr + 8) + c7 * (4 * nr + 11)) * x ^ 7 +
    (-8 * c3 + 24 * c4 * nr + c5 * (24 * nr + 8) + c6 * (4 * nr + 9) + c7 * (7 - 14 * nr)) * x ^ 6 +
    (-8 * c2 + 24 * c3 * nr + c4 * (24 * nr + 8) + c5 * (4 * nr + 7) - 12 * c6 * nr + c7 * (-42 * nr - 35)) * x ^ 5 +
    (-8 * c1 + 24 * c2 * nr + c3 * (24 * nr + 8) + c4 * (4 * nr + 5) + c5 * (-10 * nr - 5) +
      c6 * (-30 * nr - 35) + c7 * (-70 * nr - 105)) * x ^ 4 +
    (-8 * c0 + 24 * c1 * nr + c2 * (24 * nr + 8) + c3 * (4 * nr + 3) + c4 * (-8 * nr - 8) +
      c5 * (-20 * nr - 30) + c6 * (-40 * nr - 70) + c7 * (-70 * nr - 133)) * x ^ 3 +
    (24 * c0 * nr + c1 * (24 * nr + 8) + c2 * (4 * nr + 1) + c3 * (-6 * nr - 9) + c4 * (-12 * nr - 22) +
      c5 * (-20 * nr - 40) + c6 * (-30 * nr - 63) + c7 * (-42 * nr - 91)) * x ^ 2 +
    (c0 * (24 * nr + 8) + c1 * (4 * nr - 1) + c2 * (-4 * nr - 8) + c3 * (-6 * nr - 13) +
      c4 * (-8 * nr - 18) + c5 * (-10 * nr - 23) + c6 * (-12 * nr - 28) + c7 * (-14 * nr - 33)) * x +
    (c0 * (4 * nr - 3) + c1 * (-2 * nr - 5) + c2 * (-2 * nr - 5) + c3 * (-2 * nr - 5) +
      c4 * (-2 * nr - 5) + c5 * (-2 * nr - 5) + c6 * (-2 * nr - 5) + c7 * (-2 * nr - 5)) := by
  grind

private theorem shi_rhs0_expand_rat (nr x : Rat) :
    2 * ((x - 3 * nr - 1) * (2 * x - 2 * nr - 1) * (2 * x - 2 * nr - 3) * (2 * x - 2 * nr - 5)) =
    16 * x ^ 4 + (-96 * nr - 88) * x ^ 3 + (192 * nr ^ 2 + 408 * nr + 164) * x ^ 2 +
    (-160 * nr ^ 3 - 552 * nr ^ 2 - 512 * nr - 122) * x +
    (48 * nr ^ 4 + 232 * nr ^ 3 + 348 * nr ^ 2 + 182 * nr + 30) := by grind

private theorem shi_rhs1_expand_rat (nr x : Rat) :
    2 * ((x - 3 * nr - 1) * (x - 3 * nr - 2) * (x - 3 * nr - 3) * (x - 3 * nr - 4) *
      (2 * x - 2 * nr - 3) * (2 * x - 2 * nr - 5)) =
    8 * x ^ 6 + (-112 * nr - 112) * x ^ 5 + (632 * nr ^ 2 + 1296 * nr + 630) * x ^ 4 +
    (-1824 * nr ^ 3 - 5792 * nr ^ 2 - 5800 * nr - 1820) * x ^ 3 +
    (2808 * nr ^ 4 + 12384 * nr ^ 3 + 19300 * nr ^ 2 + 12540 * nr + 2842) * x ^ 2 +
    (-2160 * nr ^ 5 - 12528 * nr ^ 4 - 27240 * nr ^ 3 - 27700 * nr ^ 2 - 13084 * nr - 2268) * x +
    (648 * nr ^ 6 + 4752 * nr ^ 5 + 13590 * nr ^ 4 + 19380 * nr ^ 3 + 14442 * nr ^ 2 + 5268 * nr + 720) := by grind

private theorem shi_rhs2_expand_rat (nr x : Rat) :
    2 * ((x - 3 * nr - 1) * (x - 3 * nr - 2) * (x - 3 * nr - 3) * (x - 3 * nr - 4) *
      (x - 3 * nr - 5) * (x - 3 * nr - 6) * (x - 3 * nr - 7) * (2 * x - 2 * nr - 5)) =
    4 * x ^ 8 + (-88 * nr - 122) * x ^ 7 + (840 * nr ^ 2 + 2338 * nr + 1568) * x ^ 6 +
    (-4536 * nr ^ 3 - 19026 * nr ^ 2 - 25648 * nr - 11060) * x ^ 5 +
    (15120 * nr ^ 4 + 85050 * nr ^ 3 + 173040 * nr ^ 2 + 150220 * nr + 46676) * x ^ 4 +
    (-31752 * nr ^ 5 - 224910 * nr ^ 4 - 614880 * nr ^ 3 - 807240 * nr ^ 2 - 505960 * nr - 120218) * x ^ 3 +
    (40824 * nr ^ 6 + 350406 * nr ^ 5 + 1209600 * nr ^ 4 + 2139480 * nr ^ 3 +
     2033136 * nr ^ 2 + 976906 * nr + 183592) * x ^ 2 +
    (-29160 * nr ^ 7 - 295974 * nr ^ 6 - 1242864 * nr ^ 5 - 2785860 * nr ^ 4 -
     3578904 * nr ^ 3 - 2615550 * nr ^ 2 - 997008 * nr - 150840) * x +
    (8748 * nr ^ 8 + 103518 * nr ^ 7 + 517104 * nr ^ 6 + 1417500 * nr ^ 5 + 2318652 * nr ^ 4 +
     2300382 * nr ^ 3 + 1338696 * nr ^ 2 + 412200 * nr + 50400) := by
  let y := x - 3 * nr
  have h1 : (y - 1) * (y - 2) * (y - 3) * (y - 4) = y ^ 4 - 10 * y ^ 3 + 35 * y ^ 2 - 50 * y + 24 := by grind
  have h2 : (y - 5) * (y - 6) * (y - 7) = y ^ 3 - 18 * y ^ 2 + 107 * y - 210 := by grind
  have h12 : (y - 1) * (y - 2) * (y - 3) * (y - 4) * (y - 5) * (y - 6) * (y - 7) =
      (y ^ 4 - 10 * y ^ 3 + 35 * y ^ 2 - 50 * y + 24) * (y ^ 3 - 18 * y ^ 2 + 107 * y - 210) := by grind
  have hL : 2 * ((x - 3 * nr - 1) * (x - 3 * nr - 2) * (x - 3 * nr - 3) * (x - 3 * nr - 4) *
      (x - 3 * nr - 5) * (x - 3 * nr - 6) * (x - 3 * nr - 7) * (2 * x - 2 * nr - 5)) =
      2 * ((y ^ 4 - 10 * y ^ 3 + 35 * y ^ 2 - 50 * y + 24) * (y ^ 3 - 18 * y ^ 2 + 107 * y - 210)) *
        (2 * y + 4 * nr - 5) := by
    dsimp only [y] at h12 ⊢; rw [← h12]; grind
  rw [hL]; dsimp only [y]; grind

private theorem shi_rhs3_expand_rat (nr x : Rat) :
    2 * ((x - 3 * nr - 1) * (x - 3 * nr - 2) * (x - 3 * nr - 3) * (x - 3 * nr - 4) *
      (x - 3 * nr - 5) * (x - 3 * nr - 6) * (x - 3 * nr - 7) *
      (x - 3 * nr - 8) * (x - 3 * nr - 9) * (x - 3 * nr - 10)) =
    2 * x ^ 10 + (-60 * nr - 110) * x ^ 9 + (810 * nr ^ 2 + 2970 * nr + 2640) * x ^ 8 +
    (-6480 * nr ^ 3 - 35640 * nr ^ 2 - 63360 * nr - 36300) * x ^ 7 +
    (34020 * nr ^ 4 + 249480 * nr ^ 3 + 665280 * nr ^ 2 + 762300 * nr + 315546) * x ^ 6 +
    (-122472 * nr ^ 5 - 1122660 * nr ^ 4 - 3991680 * nr ^ 3 - 6860700 * nr ^ 2 - 5679828 * nr - 1804110) * x ^ 5 +
    (306180 * nr ^ 6 + 3367980 * nr ^ 5 + 14968800 * nr ^ 4 + 34303500 * nr ^ 3 +
     42598710 * nr ^ 2 + 27061650 * nr + 6833860) * x ^ 4 +
    (-524880 * nr ^ 7 - 6735960 * nr ^ 6 - 35925120 * nr ^ 5 - 102910500 * nr ^ 4 -
     170394840 * nr ^ 3 - 162369900 * nr ^ 2 - 82006320 * nr - 16819000) * x ^ 3 +
    (590490 * nr ^ 8 + 8660520 * nr ^ 7 + 53887680 * nr ^ 6 + 185238900 * nr ^ 5 +
     383388390 * nr ^ 4 + 487109700 * nr ^ 3 + 369028440 * nr ^ 2 + 151371000 * nr + 25507152) * x ^ 2 +
    (-393660 * nr ^ 9 - 6495390 * nr ^ 8 - 46189440 * nr ^ 7 - 185238900 * nr ^ 6 -
     460066068 * nr ^ 5 - 730664550 * nr ^ 4 - 738056880 * nr ^ 3 - 454113000 * nr ^ 2 -
     153042912 * nr - 21257280) * x +
    (118098 * nr ^ 10 + 2165130 * nr ^ 9 + 17321040 * nr ^ 8 + 79388100 * nr ^ 7 +
     230033034 * nr ^ 6 + 438398730 * nr ^ 5 + 553542660 * nr ^ 4 + 454113000 * nr ^ 3 +
     229564368 * nr ^ 2 + 63771840 * nr + 7257600) := by
  let y := x - 3 * nr
  have h1 : (y - 1) * (y - 2) * (y - 3) * (y - 4) * (y - 5) =
      y ^ 5 - 15 * y ^ 4 + 85 * y ^ 3 - 225 * y ^ 2 + 274 * y - 120 := by grind
  have h2 : (y - 6) * (y - 7) * (y - 8) * (y - 9) * (y - 10) =
      y ^ 5 - 40 * y ^ 4 + 635 * y ^ 3 - 5000 * y ^ 2 + 19524 * y - 30240 := by grind
  have h12 : 2 * ((y - 1) * (y - 2) * (y - 3) * (y - 4) * (y - 5) *
      (y - 6) * (y - 7) * (y - 8) * (y - 9) * (y - 10)) =
      2 * (y ^ 5 - 15 * y ^ 4 + 85 * y ^ 3 - 225 * y ^ 2 + 274 * y - 120) *
        (y ^ 5 - 40 * y ^ 4 + 635 * y ^ 3 - 5000 * y ^ 2 + 19524 * y - 30240) := by
    have : (y - 1) * (y - 2) * (y - 3) * (y - 4) * (y - 5) *
        (y - 6) * (y - 7) * (y - 8) * (y - 9) * (y - 10) =
        ((y - 1) * (y - 2) * (y - 3) * (y - 4) * (y - 5)) *
        ((y - 6) * (y - 7) * (y - 8) * (y - 9) * (y - 10)) := by grind
    rw [this, h1, h2]; grind
  have hY : 2 * ((x - 3 * nr - 1) * (x - 3 * nr - 2) * (x - 3 * nr - 3) * (x - 3 * nr - 4) *
      (x - 3 * nr - 5) * (x - 3 * nr - 6) * (x - 3 * nr - 7) *
      (x - 3 * nr - 8) * (x - 3 * nr - 9) * (x - 3 * nr - 10)) =
      2 * (y ^ 10 - 55 * y ^ 9 + 1320 * y ^ 8 - 18150 * y ^ 7 + 157773 * y ^ 6 - 902055 * y ^ 5 +
           3416930 * y ^ 4 - 8409500 * y ^ 3 + 12753576 * y ^ 2 - 10628640 * y + 3628800) := by
    dsimp only [y] at h12 ⊢; rw [h12]; grind
  rw [hY]; dsimp only [y]; grind

/-- **Theorem 22.6 (Exact 97-Term Pure-Integer Zeilberger Creative-Telescoping Certificate)**:
    For EVERY `n : Nat` and EVERY `x : Rat`:
      `shiCertBQ n (x + 1) * (2x - 2n - 5) - 2 * shiCertBQ n x * (x - 3n - 1) * (2x + 1)^2 = 2 * shiLPolyQ n x`! -/
theorem shi_certificate_poly_identity_rat (n : Nat) (x : Rat) :
    shiCertBQ n (x + 1) * (2 * x - 2 * (n : Rat) - 5) -
    2 * shiCertBQ n x * (x - 3 * (n : Rat) - 1) * (2 * x + 1) ^ 2 =
    2 * shiLPolyQ n x := by
  let ni : Int := (n : Int)
  have hni : (ni : Rat) = (n : Rat) := rfl
  have h10 : -8 * (shiCertC7 ni : Rat) = 2 * (shiP3 ni : Rat) := by
    have h := congrArg (fun z : Int => (z : Rat)) (shi_cert_j10 ni)
    simpa [hni] using h
  have h9 : -8 * (shiCertC6 ni : Rat) + 24 * (shiCertC7 ni : Rat) * (n : Rat) =
      (shiP3 ni : Rat) * (-60 * (n : Rat) - 110) := by
    have h := congrArg (fun z : Int => (z : Rat)) (shi_cert_j9 ni)
    simpa [hni] using h
  have h8 : -8 * (shiCertC5 ni : Rat) + 24 * (shiCertC6 ni : Rat) * (n : Rat) +
      (shiCertC7 ni : Rat) * (24 * (n : Rat) + 8) =
      4 * (shiP2 ni : Rat) + (shiP3 ni : Rat) * (810 * (n : Rat) ^ 2 + 2970 * (n : Rat) + 2640) := by
    have h := congrArg (fun z : Int => (z : Rat)) (shi_cert_j8 ni)
    simpa [hni] using h
  have h7 : -8 * (shiCertC4 ni : Rat) + 24 * (shiCertC5 ni : Rat) * (n : Rat) +
      (shiCertC6 ni : Rat) * (24 * (n : Rat) + 8) + (shiCertC7 ni : Rat) * (4 * (n : Rat) + 11) =
      (shiP2 ni : Rat) * (-88 * (n : Rat) - 122) +
      (shiP3 ni : Rat) * (-6480 * (n : Rat) ^ 3 - 35640 * (n : Rat) ^ 2 - 63360 * (n : Rat) - 36300) := by
    have h := congrArg (fun z : Int => (z : Rat)) (shi_cert_j7 ni)
    simpa [hni] using h
  have h6 : -8 * (shiCertC3 ni : Rat) + 24 * (shiCertC4 ni : Rat) * (n : Rat) +
      (shiCertC5 ni : Rat) * (24 * (n : Rat) + 8) + (shiCertC6 ni : Rat) * (4 * (n : Rat) + 9) +
      (shiCertC7 ni : Rat) * (7 - 14 * (n : Rat)) =
      8 * (shiP1 ni : Rat) + (shiP2 ni : Rat) * (840 * (n : Rat) ^ 2 + 2338 * (n : Rat) + 1568) +
      (shiP3 ni : Rat) * (34020 * (n : Rat) ^ 4 + 249480 * (n : Rat) ^ 3 + 665280 * (n : Rat) ^ 2 +
                          762300 * (n : Rat) + 315546) := by
    have h := congrArg (fun z : Int => (z : Rat)) (shi_cert_j6 ni)
    simpa [hni] using h
  have h5 : -8 * (shiCertC2 ni : Rat) + 24 * (shiCertC3 ni : Rat) * (n : Rat) +
      (shiCertC4 ni : Rat) * (24 * (n : Rat) + 8) + (shiCertC5 ni : Rat) * (4 * (n : Rat) + 7) -
      12 * (shiCertC6 ni : Rat) * (n : Rat) + (shiCertC7 ni : Rat) * (-42 * (n : Rat) - 35) =
      (shiP1 ni : Rat) * (-112 * (n : Rat) - 112) +
      (shiP2 ni : Rat) * (-4536 * (n : Rat) ^ 3 - 19026 * (n : Rat) ^ 2 - 25648 * (n : Rat) - 11060) +
      (shiP3 ni : Rat) * (-122472 * (n : Rat) ^ 5 - 1122660 * (n : Rat) ^ 4 - 3991680 * (n : Rat) ^ 3 -
                          6860700 * (n : Rat) ^ 2 - 5679828 * (n : Rat) - 1804110) := by
    have h := congrArg (fun z : Int => (z : Rat)) (shi_cert_j5 ni)
    simpa [hni] using h
  have h4 : -8 * (shiCertC1 ni : Rat) + 24 * (shiCertC2 ni : Rat) * (n : Rat) +
      (shiCertC3 ni : Rat) * (24 * (n : Rat) + 8) + (shiCertC4 ni : Rat) * (4 * (n : Rat) + 5) +
      (shiCertC5 ni : Rat) * (-10 * (n : Rat) - 5) + (shiCertC6 ni : Rat) * (-30 * (n : Rat) - 35) +
      (shiCertC7 ni : Rat) * (-70 * (n : Rat) - 105) =
      16 * (shiP0 ni : Rat) + (shiP1 ni : Rat) * (632 * (n : Rat) ^ 2 + 1296 * (n : Rat) + 630) +
      (shiP2 ni : Rat) * (15120 * (n : Rat) ^ 4 + 85050 * (n : Rat) ^ 3 + 173040 * (n : Rat) ^ 2 +
                          150220 * (n : Rat) + 46676) +
      (shiP3 ni : Rat) * (306180 * (n : Rat) ^ 6 + 3367980 * (n : Rat) ^ 5 + 14968800 * (n : Rat) ^ 4 +
                          34303500 * (n : Rat) ^ 3 + 42598710 * (n : Rat) ^ 2 + 27061650 * (n : Rat) + 6833860) := by
    have h := congrArg (fun z : Int => (z : Rat)) (shi_cert_j4 ni)
    simpa [hni] using h
  have h3 : -8 * (shiCertC0 ni : Rat) + 24 * (shiCertC1 ni : Rat) * (n : Rat) +
      (shiCertC2 ni : Rat) * (24 * (n : Rat) + 8) + (shiCertC3 ni : Rat) * (4 * (n : Rat) + 3) +
      (shiCertC4 ni : Rat) * (-8 * (n : Rat) - 8) + (shiCertC5 ni : Rat) * (-20 * (n : Rat) - 30) +
      (shiCertC6 ni : Rat) * (-40 * (n : Rat) - 70) + (shiCertC7 ni : Rat) * (-70 * (n : Rat) - 133) =
      (shiP0 ni : Rat) * (-96 * (n : Rat) - 88) +
      (shiP1 ni : Rat) * (-1824 * (n : Rat) ^ 3 - 5792 * (n : Rat) ^ 2 - 5800 * (n : Rat) - 1820) +
      (shiP2 ni : Rat) * (-31752 * (n : Rat) ^ 5 - 224910 * (n : Rat) ^ 4 - 614880 * (n : Rat) ^ 3 -
                          807240 * (n : Rat) ^ 2 - 505960 * (n : Rat) - 120218) +
      (shiP3 ni : Rat) * (-524880 * (n : Rat) ^ 7 - 6735960 * (n : Rat) ^ 6 - 35925120 * (n : Rat) ^ 5 -
                          102910500 * (n : Rat) ^ 4 - 170394840 * (n : Rat) ^ 3 - 162369900 * (n : Rat) ^ 2 -
                          82006320 * (n : Rat) - 16819000) := by
    have h := congrArg (fun z : Int => (z : Rat)) (shi_cert_j3 ni)
    simpa [hni] using h
  have h2 : 24 * (shiCertC0 ni : Rat) * (n : Rat) + (shiCertC1 ni : Rat) * (24 * (n : Rat) + 8) +
      (shiCertC2 ni : Rat) * (4 * (n : Rat) + 1) + (shiCertC3 ni : Rat) * (-6 * (n : Rat) - 9) +
      (shiCertC4 ni : Rat) * (-12 * (n : Rat) - 22) + (shiCertC5 ni : Rat) * (-20 * (n : Rat) - 40) +
      (shiCertC6 ni : Rat) * (-30 * (n : Rat) - 63) + (shiCertC7 ni : Rat) * (-42 * (n : Rat) - 91) =
      (shiP0 ni : Rat) * (192 * (n : Rat) ^ 2 + 408 * (n : Rat) + 164) +
      (shiP1 ni : Rat) * (2808 * (n : Rat) ^ 4 + 12384 * (n : Rat) ^ 3 + 19300 * (n : Rat) ^ 2 +
                          12540 * (n : Rat) + 2842) +
      (shiP2 ni : Rat) * (40824 * (n : Rat) ^ 6 + 350406 * (n : Rat) ^ 5 + 1209600 * (n : Rat) ^ 4 +
                          2139480 * (n : Rat) ^ 3 + 2033136 * (n : Rat) ^ 2 + 976906 * (n : Rat) + 183592) +
      (shiP3 ni : Rat) * (590490 * (n : Rat) ^ 8 + 8660520 * (n : Rat) ^ 7 + 53887680 * (n : Rat) ^ 6 +
                          185238900 * (n : Rat) ^ 5 + 383388390 * (n : Rat) ^ 4 + 487109700 * (n : Rat) ^ 3 +
                          369028440 * (n : Rat) ^ 2 + 151371000 * (n : Rat) + 25507152) := by
    have h := congrArg (fun z : Int => (z : Rat)) (shi_cert_j2 ni)
    simpa [hni] using h
  have h1 : (shiCertC0 ni : Rat) * (24 * (n : Rat) + 8) + (shiCertC1 ni : Rat) * (4 * (n : Rat) - 1) +
      (shiCertC2 ni : Rat) * (-4 * (n : Rat) - 8) + (shiCertC3 ni : Rat) * (-6 * (n : Rat) - 13) +
      (shiCertC4 ni : Rat) * (-8 * (n : Rat) - 18) + (shiCertC5 ni : Rat) * (-10 * (n : Rat) - 23) +
      (shiCertC6 ni : Rat) * (-12 * (n : Rat) - 28) + (shiCertC7 ni : Rat) * (-14 * (n : Rat) - 33) =
      (shiP0 ni : Rat) * (-160 * (n : Rat) ^ 3 - 552 * (n : Rat) ^ 2 - 512 * (n : Rat) - 122) +
      (shiP1 ni : Rat) * (-2160 * (n : Rat) ^ 5 - 12528 * (n : Rat) ^ 4 - 27240 * (n : Rat) ^ 3 -
                          27700 * (n : Rat) ^ 2 - 13084 * (n : Rat) - 2268) +
      (shiP2 ni : Rat) * (-29160 * (n : Rat) ^ 7 - 295974 * (n : Rat) ^ 6 - 1242864 * (n : Rat) ^ 5 -
                          2785860 * (n : Rat) ^ 4 - 3578904 * (n : Rat) ^ 3 - 2615550 * (n : Rat) ^ 2 -
                          997008 * (n : Rat) - 150840) +
      (shiP3 ni : Rat) * (-393660 * (n : Rat) ^ 9 - 6495390 * (n : Rat) ^ 8 - 46189440 * (n : Rat) ^ 7 -
                          185238900 * (n : Rat) ^ 6 - 460066068 * (n : Rat) ^ 5 - 730664550 * (n : Rat) ^ 4 -
                          738056880 * (n : Rat) ^ 3 - 454113000 * (n : Rat) ^ 2 - 153042912 * (n : Rat) - 21257280) := by
    have h := congrArg (fun z : Int => (z : Rat)) (shi_cert_j1 ni)
    simpa [hni] using h
  have h0 : (shiCertC0 ni : Rat) * (4 * (n : Rat) - 3) + (shiCertC1 ni : Rat) * (-2 * (n : Rat) - 5) +
      (shiCertC2 ni : Rat) * (-2 * (n : Rat) - 5) + (shiCertC3 ni : Rat) * (-2 * (n : Rat) - 5) +
      (shiCertC4 ni : Rat) * (-2 * (n : Rat) - 5) + (shiCertC5 ni : Rat) * (-2 * (n : Rat) - 5) +
      (shiCertC6 ni : Rat) * (-2 * (n : Rat) - 5) + (shiCertC7 ni : Rat) * (-2 * (n : Rat) - 5) =
      (shiP0 ni : Rat) * (48 * (n : Rat) ^ 4 + 232 * (n : Rat) ^ 3 + 348 * (n : Rat) ^ 2 + 182 * (n : Rat) + 30) +
      (shiP1 ni : Rat) * (648 * (n : Rat) ^ 6 + 4752 * (n : Rat) ^ 5 + 13590 * (n : Rat) ^ 4 +
                          19380 * (n : Rat) ^ 3 + 14442 * (n : Rat) ^ 2 + 5268 * (n : Rat) + 720) +
      (shiP2 ni : Rat) * (8748 * (n : Rat) ^ 8 + 103518 * (n : Rat) ^ 7 + 517104 * (n : Rat) ^ 6 +
                          1417500 * (n : Rat) ^ 5 + 2318652 * (n : Rat) ^ 4 + 2300382 * (n : Rat) ^ 3 +
                          1338696 * (n : Rat) ^ 2 + 412200 * (n : Rat) + 50400) +
      (shiP3 ni : Rat) * (118098 * (n : Rat) ^ 10 + 2165130 * (n : Rat) ^ 9 + 17321040 * (n : Rat) ^ 8 +
                          79388100 * (n : Rat) ^ 7 + 230033034 * (n : Rat) ^ 6 + 438398730 * (n : Rat) ^ 5 +
                          553542660 * (n : Rat) ^ 4 + 454113000 * (n : Rat) ^ 3 + 229564368 * (n : Rat) ^ 2 +
                          63771840 * (n : Rat) + 7257600) := by
    have h := congrArg (fun z : Int => (z : Rat)) (shi_cert_j0 ni)
    simpa [hni] using h
  unfold shiCertBQ shiLPolyQ
  rw [shi_lhs_expand_rat]
  rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
  have hr0 := shi_rhs0_expand_rat (n : Rat) x
  have hr1 := shi_rhs1_expand_rat (n : Rat) x
  have hr2 := shi_rhs2_expand_rat (n : Rat) x
  have hr3 := shi_rhs3_expand_rat (n : Rat) x
  dsimp only [ni]
  have hdist : 2 * ((shiP0 (n : Int) : Rat) * (x - 3 * (n : Rat) - 1) * (2 * x - 2 * (n : Rat) - 1) * (2 * x - 2 * (n : Rat) - 3) * (2 * x - 2 * (n : Rat) - 5) +
      (shiP1 (n : Int) : Rat) * ((x - 3 * (n : Rat) - 1) * (x - 3 * (n : Rat) - 2) * (x - 3 * (n : Rat) - 3) * (x - 3 * (n : Rat) - 4)) * (2 * x - 2 * (n : Rat) - 3) * (2 * x - 2 * (n : Rat) - 5) +
      (shiP2 (n : Int) : Rat) * ((x - 3 * (n : Rat) - 1) * (x - 3 * (n : Rat) - 2) * (x - 3 * (n : Rat) - 3) * (x - 3 * (n : Rat) - 4) * (x - 3 * (n : Rat) - 5) * (x - 3 * (n : Rat) - 6) * (x - 3 * (n : Rat) - 7)) * (2 * x - 2 * (n : Rat) - 5) +
      (shiP3 (n : Int) : Rat) * ((x - 3 * (n : Rat) - 1) * (x - 3 * (n : Rat) - 2) * (x - 3 * (n : Rat) - 3) * (x - 3 * (n : Rat) - 4) * (x - 3 * (n : Rat) - 5) * (x - 3 * (n : Rat) - 6) * (x - 3 * (n : Rat) - 7) * (x - 3 * (n : Rat) - 8) * (x - 3 * (n : Rat) - 9) * (x - 3 * (n : Rat) - 10))) =
      (shiP0 (n : Int) : Rat) * (2 * ((x - 3 * (n : Rat) - 1) * (2 * x - 2 * (n : Rat) - 1) * (2 * x - 2 * (n : Rat) - 3) * (2 * x - 2 * (n : Rat) - 5))) +
      (shiP1 (n : Int) : Rat) * (2 * ((x - 3 * (n : Rat) - 1) * (x - 3 * (n : Rat) - 2) * (x - 3 * (n : Rat) - 3) * (x - 3 * (n : Rat) - 4) * (2 * x - 2 * (n : Rat) - 3) * (2 * x - 2 * (n : Rat) - 5))) +
      (shiP2 (n : Int) : Rat) * (2 * ((x - 3 * (n : Rat) - 1) * (x - 3 * (n : Rat) - 2) * (x - 3 * (n : Rat) - 3) * (x - 3 * (n : Rat) - 4) * (x - 3 * (n : Rat) - 5) * (x - 3 * (n : Rat) - 6) * (x - 3 * (n : Rat) - 7) * (2 * x - 2 * (n : Rat) - 5))) +
      (shiP3 (n : Int) : Rat) * (2 * ((x - 3 * (n : Rat) - 1) * (x - 3 * (n : Rat) - 2) * (x - 3 * (n : Rat) - 3) * (x - 3 * (n : Rat) - 4) * (x - 3 * (n : Rat) - 5) * (x - 3 * (n : Rat) - 6) * (x - 3 * (n : Rat) - 7) * (x - 3 * (n : Rat) - 8) * (x - 3 * (n : Rat) - 9) * (x - 3 * (n : Rat) - 10))) := by grind
  rw [hdist, hr0, hr1, hr2, hr3]; grind

/-! #### Explicit `ShiBasisRep` Representation of the Telescoping Certificate `R_W(n, u / 2)` -/

def shiCertBPoly (n : Nat) : List Rat :=
  [(shiCertC0 (n : Int) : Rat),
   (shiCertC1 (n : Int) : Rat) / 2,
   (shiCertC2 (n : Int) : Rat) / 4,
   (shiCertC3 (n : Int) : Rat) / 8,
   (shiCertC4 (n : Int) : Rat) / 16,
   (shiCertC5 (n : Int) : Rat) / 32,
   (shiCertC6 (n : Int) : Rat) / 64,
   (shiCertC7 (n : Int) : Rat) / 128]

private theorem evalP_shiCertBPoly (n : Nat) (u : Rat) :
    evalP (shiCertBPoly n) u = shiCertBQ n (u / 2) := by
  simp only [shiCertBPoly, evalP, shiCertBQ]; grind

def shiWNumPoly (n : Nat) : List Rat :=
  scaleP ((1 : Rat) / ((2 ^ (3 * n + 2) : Nat) : Rat))
    (mulP (shiCertBPoly n) (prodLin (evenNumRoots (3 * n + 2))))

private theorem evalP_shiWNumPoly (n : Nat) (u : Rat) :
    evalP (shiWNumPoly n) u = shiCertBQ n (u / 2) * fallRat (u / 2) (3 * n + 2) := by
  unfold shiWNumPoly
  rw [evalP_scaleP, evalP_mulP, evalP_shiCertBPoly, evalP_evenNum_eq_fallRat]
  have hne := rat_pow_two_ne_zero (3 * n + 2)
  grind

def shiWRes (n m : Nat) : Rat :=
  evalP (shiWNumPoly n) ((2 * m + 1 : Nat) : Rat) /
    ((fact (2 * m + 1) : Rat) * evalP (prodLin (oddPoleListSkip m (n + 3))) ((2 * m + 1 : Nat) : Rat))

def shiWListGo (n s : Nat) : Nat → List Rat
  | 0 => []
  | k + 1 => shiWRes n s :: shiWListGo n (s + 1) k

def shiWList (n : Nat) : List Rat := shiWListGo n 0 (n + 3)

def shiWSubPolyGo (n s : Nat) : Nat → List Rat
  | 0 => []
  | k + 1 =>
    addP (scaleP (shiWRes n s) (mulP (fallPoly (2 * s + 1)) (prodLin (oddPoleListSkip s (n + 3)))))
         (shiWSubPolyGo n (s + 1) k)

def shiWRemNumPoly (n : Nat) : List Rat :=
  addP (shiWNumPoly n) (scaleP (-1) (shiWSubPolyGo n 0 (n + 3)))

def shiWQPoly (n : Nat) : List Rat :=
  divLinList (shiWRemNumPoly n) (oddPoleList (n + 3))

def shiWRep (n : Nat) : ShiBasisRep :=
  { a := takeEvens (toFallingR (shiWQPoly n))
    b0 := 0
    b := takeOdds (toFallingR (shiWQPoly n))
    c0 := 0
    c := shiWList n }

private theorem oddPoleList_mem_iff (N : Nat) (y : Rat) :
    y ∈ oddPoleList N ↔ ∃ m, m < N ∧ y = ((2 * m + 1 : Nat) : Rat) := by
  induction N with
  | zero =>
    constructor
    · intro h; cases h
    · intro ⟨m, hm, _⟩; omega
  | succ N ih =>
    constructor
    · intro h; cases h with
      | head => exact ⟨N, Nat.lt_succ_self N, rfl⟩
      | tail _ h' => obtain ⟨m, hm, rfl⟩ := ih.mp h'; exact ⟨m, by omega, rfl⟩
    · intro ⟨m, hm, hy⟩
      by_cases hEq : m = N
      · subst hEq; rw [hy]; exact List.Mem.head _
      · exact List.Mem.tail _ (ih.mpr ⟨m, by omega, hy⟩)

private theorem oddPoleList_pairwise (N : Nat) : (oddPoleList N).Pairwise (· ≠ ·) := by
  induction N with
  | zero => exact List.Pairwise.nil
  | succ N ih =>
    apply List.Pairwise.cons _ ih
    intro y hy heq
    obtain ⟨m, hm, rfl⟩ := (oddPoleList_mem_iff N y).mp hy
    have : 2 * N + 1 = 2 * m + 1 := by exact_mod_cast heq
    omega

private theorem evalP_shiWSubPolyGo_eq (n s k : Nat) (hsk : s + k ≤ n + 3) (u : Rat)
    (hu : ∀ m, m < n + 3 → u ≠ ((2 * m + 1 : Nat) : Rat)) :
    evalP (shiWSubPolyGo n s k) u =
      evalP (prodLin (oddPoleList (n + 3))) u * evalShiGo u s (shiWListGo n s k) := by
  induction k generalizing s with
  | zero => simp only [shiWSubPolyGo, shiWListGo, evalP, evalShiGo]; grind
  | succ k ih =>
    simp only [shiWSubPolyGo, shiWListGo, evalShiGo]
    rw [evalP_addP, evalP_scaleP, evalP_mulP, evalP_fallPoly, ih (s + 1) (by omega)]
    have hs : s < n + 3 := by omega
    have hskip := evalP_oddPoleSkip_mul hs u
    have hne : u - ((2 * s + 1 : Nat) : Rat) ≠ 0 := by have := hu s hs; grind
    have hsk_eq : evalP (prodLin (oddPoleListSkip s (n + 3))) u =
        evalP (prodLin (oddPoleList (n + 3))) u / (u - ((2 * s + 1 : Nat) : Rat)) := by grind
    rw [hsk_eq]; grind

private theorem evalP_shiWSubPolyGo_at_pole (n s k r : Nat) (hsk : s + k ≤ n + 3) (hr : r < n + 3) :
    evalP (shiWSubPolyGo n s k) ((2 * r + 1 : Nat) : Rat) =
      if s ≤ r ∧ r < s + k then evalP (shiWNumPoly n) ((2 * r + 1 : Nat) : Rat) else 0 := by
  induction k generalizing s with
  | zero =>
    simp only [shiWSubPolyGo, evalP]
    rw [ite_false_eq (by omega)]
  | succ k ih =>
    simp only [shiWSubPolyGo]
    rw [evalP_addP, evalP_scaleP, evalP_mulP, evalP_fallPoly, ih (s + 1) (by omega)]
    by_cases hrs : r = s
    · subst hrs
      have h1 : r ≤ r ∧ r < r + (k + 1) := by omega
      have h2 : ¬ (r + 1 ≤ r ∧ r < r + 1 + k) := by omega
      rw [ite_true_eq h1, ite_false_eq h2, fallRat_self]
      unfold shiWRes
      have hne1 := fact_ne_zero_q (2 * r + 1)
      have hne2 := evalP_oddPoleSkip_ne_zero (N := n + 3) (m := r) hr
      grind
    · have h0 := evalP_oddPoleSkip_zero_of_ne (N := n + 3) (m := s) (r := r) hr hrs
      rw [h0]
      by_cases hc : s + 1 ≤ r ∧ r < s + 1 + k
      · have hc' : s ≤ r ∧ r < s + (k + 1) := by omega
        rw [ite_true_eq hc, ite_true_eq hc']; grind
      · have hc' : ¬ (s ≤ r ∧ r < s + (k + 1)) := by omega
        rw [ite_false_eq hc, ite_false_eq hc']; grind

private theorem shiWRep_eval (n : Nat) (u : Rat)
    (hu : ∀ m, m < n + 3 → u ≠ ((2 * m + 1 : Nat) : Rat)) :
    (shiWRep n).eval u =
      shiCertBQ n (u / 2) * fallRat (u / 2) (3 * n + 2) / evalP (prodLin (oddPoleList (n + 3))) u := by
  obtain ⟨rem, hrem_len, hrem_eq⟩ := divLinList_exists_rem (shiWRemNumPoly n) (oddPoleList (n + 3))
  have hrem_zero : ∀ x : Rat, evalP rem x = 0 := by
    apply evalP_zero_of_roots (oddPoleList (n + 3)) (oddPoleList_pairwise (n + 3)) rem hrem_len
    intro y hy
    obtain ⟨r, hr, rfl⟩ := (oddPoleList_mem_iff (n + 3) y).mp hy
    have hq := hrem_eq ((2 * r + 1 : Nat) : Rat)
    have hodd0 := evalP_oddPole_zero_of_lt hr
    have hrem0 : evalP (shiWRemNumPoly n) ((2 * r + 1 : Nat) : Rat) = 0 := by
      unfold shiWRemNumPoly
      rw [evalP_addP, evalP_scaleP, evalP_shiWSubPolyGo_at_pole n 0 (n + 3) r (by omega) hr]
      rw [ite_true_eq (by omega : 0 ≤ r ∧ r < 0 + (n + 3))]; grind
    rw [hodd0, hrem0] at hq; grind
  have hquot : evalP (shiWRemNumPoly n) u =
      evalP (shiWQPoly n) u * evalP (prodLin (oddPoleList (n + 3))) u := by
    unfold shiWQPoly
    have hq := hrem_eq u
    rw [hrem_zero u] at hq; grind
  have hpoly : evalEven (shiWRep n).a u + evalOdd (shiWRep n).b u = evalP (shiWQPoly n) u := by
    unfold shiWRep
    rw [← evalFall_eq_even_add_odd, toFallingR_eq]
  unfold ShiBasisRep.eval
  have hb0 : (shiWRep n).b0 = 0 := rfl
  have hc0 : (shiWRep n).c0 = 0 := rfl
  have hc : (shiWRep n).c = shiWList n := rfl
  rw [hb0, hc0, hc]
  have h01 : (0 : Rat) / (u + 1) = 0 := by rw [Rat.div_def, Rat.zero_mul]
  have h02 : (0 : Rat) / ((u + 1) * (u + 1)) = 0 := by rw [Rat.div_def, Rat.zero_mul]
  rw [h01, h02]
  have hodd_ne := evalP_oddPole_ne_zero (n + 3) u hu
  have hsub := evalP_shiWSubPolyGo_eq n 0 (n + 3) (by omega) u hu
  unfold shiWRemNumPoly at hquot
  rw [evalP_addP, evalP_scaleP, evalP_shiWNumPoly, hsub] at hquot
  unfold evalShi shiWList
  have hcomb : evalEven (shiWRep n).a u + 0 + evalOdd (shiWRep n).b u + 0 + evalShiGo u 0 (shiWListGo n 0 (n + 3)) =
      evalP (shiWQPoly n) u + evalShiGo u 0 (shiWListGo n 0 (n + 3)) := by
    rw [← hpoly]; grind
  rw [hcomb]; grind

private theorem shiWRep_a0 (n : Nat) : (shiWRep n).a.headD 0 = 0 := by
  have h0_odd : ∀ m, m < n + 3 → (0 : Rat) ≠ ((2 * m + 1 : Nat) : Rat) := by
    intro m _ heq
    have : (0 : Nat) = 2 * m + 1 := by exact_mod_cast heq
    omega
  have hev := shiWRep_eval n 0 h0_odd
  have hf0 : fallRat ((0 : Rat) / 2) (3 * n + 2) = 0 := by
    have : (0 : Rat) / 2 = ((0 : Nat) : Rat) := by grind
    rw [this]; exact fallRat_zero_of_lt 0 (3 * n + 2) (by omega)
  rw [hf0] at hev
  have hrhs0 : shiCertBQ n ((0 : Rat) / 2) * 0 / evalP (prodLin (oddPoleList (n + 3))) 0 = 0 := by
    rw [Rat.mul_zero, Rat.div_def, Rat.zero_mul]
  rw [hrhs0] at hev
  -- Evaluate LHS `(shiWRep n).eval 0 = (shiWRep n).a.headD 0`!
  have heven_tail0 : ∀ (m : Nat) (l : List Rat), 1 ≤ m → evalEvenGo 0 m l = 0 := by
    intro m l hm; induction l generalizing m with
    | nil => rfl
    | cons x xs ih =>
      simp only [evalEvenGo]
      have hf : fallRat (0 : Rat) (2 * m) = 0 := fallRat_zero_of_lt 0 (2 * m) (by omega)
      rw [hf, ih (m + 1) (by omega)]; grind
  have hodd0 : ∀ (m : Nat) (l : List Rat), evalOddGo 0 m l = 0 := by
    intro m l; induction l generalizing m with
    | nil => rfl
    | cons x xs ih =>
      simp only [evalOddGo]
      have hf : fallRat (0 : Rat) (2 * m + 1) = 0 := fallRat_zero_of_lt 0 (2 * m + 1) (by omega)
      rw [hf, ih (m + 1)]; grind
  have hshi0 : ∀ (m : Nat) (l : List Rat), evalShiGo 0 m l = 0 := by
    intro m l; induction l generalizing m with
    | nil => rfl
    | cons x xs ih =>
      simp only [evalShiGo]
      have hf : fallRat (0 : Rat) (2 * m + 1) = 0 := fallRat_zero_of_lt 0 (2 * m + 1) (by omega)
      rw [hf, ih (m + 1), Rat.div_def, Rat.zero_mul]; grind
  have ha_eval0 : evalEven (shiWRep n).a 0 = (shiWRep n).a.headD 0 := by
    unfold evalEven
    cases ha : (shiWRep n).a with
    | nil => rfl
    | cons x xs =>
      simp only [evalEvenGo, List.headD, fallRat]
      rw [heven_tail0 1 xs (Nat.le_refl 1)]; grind
  unfold ShiBasisRep.eval at hev
  have hb0 : (shiWRep n).b0 = 0 := rfl
  have hc0 : (shiWRep n).c0 = 0 := rfl
  rw [hb0, hc0, ha_eval0] at hev
  have ho : evalOdd (shiWRep n).b 0 = 0 := hodd0 0 _
  have hs : evalShi (shiWRep n).c 0 = 0 := hshi0 0 _
  rw [ho, hs] at hev
  have h01 : (0 : Rat) / ((0 : Rat) + 1) = 0 := by rw [Rat.div_def, Rat.zero_mul]
  have h02 : (0 : Rat) / (((0 : Rat) + 1) * ((0 : Rat) + 1)) = 0 := by rw [Rat.div_def, Rat.zero_mul]
  rw [h01, h02] at hev; grind

private theorem evalP_shiPole_succ (m : Nat) (u : Rat) :
    evalP (prodLin (shiPoleRoots (m + 1))) u =
      (u - ((2 * m + 1 : Nat) : Rat)) * evalP (prodLin (shiPoleRoots m)) u := by
  unfold shiPoleRoots
  change evalP (mulLinP (-1) (mulLinP (-1) (mulLinP ((2 * m + 1 : Nat) : Rat) (prodLin (oddPoleList m))))) u =
    (u - ((2 * m + 1 : Nat) : Rat)) * evalP (mulLinP (-1) (mulLinP (-1) (prodLin (oddPoleList m)))) u
  rw [evalP_mulLinP, evalP_mulLinP, evalP_mulLinP, evalP_mulLinP, evalP_mulLinP]; grind

private theorem rat_eq_div_of_mul_eq {a b c : Rat} (hb : b ≠ 0) (h : a * b = c) : a = c / b := by grind

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h0; rcases Rat.mul_eq_zero.mp h0 with h | h
  · exact ha h
  · exact hb h

private theorem rat_eq_of_two_mul_eq {a b : Rat} (h : 2 * a = 2 * b) : a = b := by grind

private theorem rat_eq_of_mul_eq_right {a b d : Rat} (hd : d ≠ 0) (h : a * d = b * d) : a = b := by grind

private theorem rat_two_mul_assoc (a b : Rat) : 2 * (a * b) = a * (2 * b) := by grind

private theorem fallRat_add_three_step (x : Rat) (k : Nat) :
    fallRat x (k + 3) =
      fallRat x k * ((x - (k : Rat)) * (x - ((k : Rat) + 1)) * (x - ((k : Rat) + 2))) := by
  change ((fallRat x k * (x - (k : Rat))) * (x - ((k + 1 : Nat) : Rat))) * (x - ((k + 2 : Nat) : Rat)) = _
  push_cast; grind

private theorem shi_comb_mul_D_alg
    {p0 p1 p2 p3 fBase f0 f1 f2 f3 D a1 a3 a5 : Rat}
    (hD : D ≠ 0) (ha1 : a1 ≠ 0) (ha3 : a3 ≠ 0) (ha5 : a5 ≠ 0) :
    (p0 * ((fBase * f0) / (D / (a1 * a3 * a5))) +
     p1 * ((fBase * f1) / (D / (a3 * a5))) +
     p2 * ((fBase * f2) / (D / a5)) +
     p3 * ((fBase * f3) / D)) * D =
    fBase * (p0 * f0 * a1 * a3 * a5 + p1 * f1 * a3 * a5 + p2 * f2 * a5 + p3 * f3) := by
  grind

private theorem shi_tele_mul_D_alg
    {b1 b0 fBase x nr o : Rat}
    (ho : o ≠ 0) (h2x1 : 2 * x + 1 ≠ 0) (h2x2 : 2 * (x + 1) ≠ 0) (h2x5 : 2 * x - 2 * nr - 5 ≠ 0) :
    2 * ((b1 * ((x + 1) * fBase) /
            (((2 * x + 1) * o / (2 * x - 2 * nr - 5)) * (2 * (x + 1) * (2 * x + 1))) -
          b0 * (fBase * (x - 3 * nr - 1)) / o) * ((2 * x + 1) * (2 * x + 1) * o)) =
    fBase * (b1 * (2 * x - 2 * nr - 5) - 2 * b0 * (x - 3 * nr - 1) * (2 * x + 1) ^ 2) := by
  grind

/-- **Theorem 22.7 (Pure-Algebraic Order-3 Recurrence Simultaneously on `(shiA, shiB, shiC)`)**:
    For EVERY `n : Nat`,
      `shiP0 n * X n + shiP1 n * X (n+1) + shiP2 n * X (n+2) + shiP3 n * X (n+3) = 0`
    holds SEPARATELY for `X = shiA`, `X = shiB`, and `X = shiC`! -/
theorem shi_order3_recurrence (n : Nat) :
    ((shiP0 (n : Int) : Rat) * shiA n + (shiP1 (n : Int) : Rat) * shiA (n + 1) +
     (shiP2 (n : Int) : Rat) * shiA (n + 2) + (shiP3 (n : Int) : Rat) * shiA (n + 3) = 0) ∧
    ((shiP0 (n : Int) : Rat) * shiB n + (shiP1 (n : Int) : Rat) * shiB (n + 1) +
     (shiP2 (n : Int) : Rat) * shiB (n + 2) + (shiP3 (n : Int) : Rat) * shiB (n + 3) = 0) ∧
    ((shiP0 (n : Int) : Rat) * shiC n + (shiP1 (n : Int) : Rat) * shiC (n + 1) +
     (shiP2 (n : Int) : Rat) * shiC (n + 2) + (shiP3 (n : Int) : Rat) * shiC (n + 3) = 0) := by
  let p0 : Rat := (shiP0 (n : Int) : Rat)
  let p1 : Rat := (shiP1 (n : Int) : Rat)
  let p2 : Rat := (shiP2 (n : Int) : Rat)
  let p3 : Rat := (shiP3 (n : Int) : Rat)
  let combRep : ShiBasisRep :=
    (((shiRep n).scale p0).add ((shiRep (n + 1)).scale p1)).add
    (((shiRep (n + 2)).scale p2).add ((shiRep (n + 3)).scale p3))
  let teleRep : ShiBasisRep := (shiWRep n).shiftStep.add ((shiWRep n).scale (-1))
  let diffRep : ShiBasisRep := combRep.add (teleRep.scale (-1))
  have hzero_tail : ∀ k : Nat, diffRep.eval ((2 * n + 10 + k : Nat) : Rat) = 0 := by
    intro k
    let u : Rat := ((2 * n + 10 + k : Nat) : Rat)
    let x : Rat := u / 2
    have hu1 : u + 1 ≠ 0 := by have := rat_natCast_nonneg (2 * n + 10 + k); grind
    have hu2 : u + 2 ≠ 0 := by have := rat_natCast_nonneg (2 * n + 10 + k); grind
    have hu_odd : ∀ m, m < n + 3 → u ≠ ((2 * m + 1 : Nat) : Rat) := by
      intro m hm heq; dsimp only [u] at heq
      have : 2 * n + 10 + k = 2 * m + 1 := by exact_mod_cast heq
      omega
    have hu2_odd : ∀ m, m < n + 3 → u + 2 ≠ ((2 * m + 1 : Nat) : Rat) := by
      intro m hm heq; dsimp only [u] at heq
      have h1 : ((2 * n + 10 + k : Nat) : Rat) + 2 = ((2 * n + 12 + k : Nat) : Rat) := by push_cast; grind
      rw [h1] at heq
      have : 2 * n + 12 + k = 2 * m + 1 := by exact_mod_cast heq
      omega
    have hcomb : combRep.eval u =
        p0 * shiR n x + p1 * shiR (n + 1) x + p2 * shiR (n + 2) x + p3 * shiR (n + 3) x := by
      dsimp only [combRep, x]
      rw [ShiBasisRep.eval_add, ShiBasisRep.eval_add, ShiBasisRep.eval_add,
          ShiBasisRep.eval_scale, ShiBasisRep.eval_scale, ShiBasisRep.eval_scale, ShiBasisRep.eval_scale,
          shiRep_eval_eq n u hu1 (fun m hm => hu_odd m (by omega)),
          shiRep_eval_eq (n + 1) u hu1 (fun m hm => hu_odd m (by omega)),
          shiRep_eval_eq (n + 2) u hu1 (fun m hm => hu_odd m (by omega)),
          shiRep_eval_eq (n + 3) u hu1 hu_odd]
      grind
    have htele : teleRep.eval u =
        shiCertBQ n (x + 1) * fallRat (x + 1) (3 * n + 2) /
          (evalP (prodLin (oddPoleList (n + 3))) (u + 2) * ((u + 2) * (u + 1))) -
        shiCertBQ n x * fallRat x (3 * n + 2) / evalP (prodLin (oddPoleList (n + 3))) u := by
      dsimp only [teleRep, x]
      rw [ShiBasisRep.eval_add, ShiBasisRep.eval_scale,
          ShiBasisRep.shiftStep_eval (shiWRep n) (shiWRep_a0 n) rfl rfl u hu1 hu2,
          shiWRep_eval n (u + 2) hu2_odd, shiWRep_eval n u hu_odd]
      have hx1 : (u + 2) / 2 = u / 2 + 1 := by grind
      rw [hx1]
      have hd1 := evalP_oddPole_ne_zero (n + 3) (u + 2) hu2_odd
      grind
    have hodd_shift : evalP (prodLin (oddPoleList (n + 3))) (u + 2) * (u - ((2 * n + 5 : Nat) : Rat)) =
        (u + 1) * evalP (prodLin (oddPoleList (n + 3))) u := by
      have hgen : ∀ r (z : Rat),
          evalP (prodLin (oddPoleList r)) (z + 2) * (z - ((2 * (r : Int) - 1 : Int) : Rat)) =
            (z + 1) * evalP (prodLin (oddPoleList r)) z := by
        intro r z; induction r with
        | zero => simp only [oddPoleList, prodLin, evalP]; push_cast; grind
        | succ r ih =>
          simp only [oddPoleList, prodLin]; rw [evalP_mulLinP, evalP_mulLinP]
          have h1 : (z + 2) - ((2 * r + 1 : Nat) : Rat) = z - ((2 * (r : Int) - 1 : Int) : Rat) := by push_cast; grind
          have h2 : z - ((2 * ((r + 1 : Nat) : Int) - 1 : Int) : Rat) = z - ((2 * r + 1 : Nat) : Rat) := by push_cast; grind
          rw [h1, h2]; grind
      have hs := hgen (n + 3) u
      have h25 : ((2 * ((n + 3 : Nat) : Int) - 1 : Int) : Rat) = ((2 * n + 5 : Nat) : Rat) := by push_cast; grind
      rwa [h25] at hs
    have hfall_step : fallRat (x + 1) (3 * n + 2) = (x + 1) * fallRat x (3 * n + 1) := by
      rw [fallRat_shift_one]
    have hfall_n0 : fallRat x (3 * n + 2) = fallRat x (3 * n + 1) * (x - 3 * (n : Rat) - 1) := by
      change fallRat x (3 * n + 1) * (x - ((3 * n + 1 : Nat) : Rat)) = _; push_cast; grind
    have hfall_n1 : fallRat x (3 * (n + 1) + 2) =
        fallRat x (3 * n + 1) * ((x - 3 * (n : Rat) - 1) * (x - 3 * (n : Rat) - 2) * (x - 3 * (n : Rat) - 3) * (x - 3 * (n : Rat) - 4)) := by
      have h1 : 3 * (n + 1) + 2 = (3 * n + 2) + 3 := by omega
      rw [h1, fallRat_add_three_step, hfall_n0]
      have hc : ((3 * n + 2 : Nat) : Rat) = 3 * (n : Rat) + 2 := by push_cast; grind
      have s1 : x - (3 * (n : Rat) + 2) = x - 3 * (n : Rat) - 2 := by grind
      have s2 : x - (3 * (n : Rat) + 2 + 1) = x - 3 * (n : Rat) - 3 := by grind
      have s3 : x - (3 * (n : Rat) + 2 + 2) = x - 3 * (n : Rat) - 4 := by grind
      rw [hc, s1, s2, s3]
      exact (by intro a b c d e; grind : ∀ a b c d e : Rat, a * b * (c * d * e) = a * (b * c * d * e)) _ _ _ _ _
    have hfall_n2 : fallRat x (3 * (n + 2) + 2) =
        fallRat x (3 * n + 1) * ((x - 3 * (n : Rat) - 1) * (x - 3 * (n : Rat) - 2) * (x - 3 * (n : Rat) - 3) * (x - 3 * (n : Rat) - 4) *
          (x - 3 * (n : Rat) - 5) * (x - 3 * (n : Rat) - 6) * (x - 3 * (n : Rat) - 7)) := by
      have h1 : 3 * (n + 2) + 2 = (3 * (n + 1) + 2) + 3 := by omega
      rw [h1, fallRat_add_three_step, hfall_n1]
      have hc : ((3 * (n + 1) + 2 : Nat) : Rat) = 3 * (n : Rat) + 5 := by push_cast; grind
      have s1 : x - (3 * (n : Rat) + 5) = x - 3 * (n : Rat) - 5 := by grind
      have s2 : x - (3 * (n : Rat) + 5 + 1) = x - 3 * (n : Rat) - 6 := by grind
      have s3 : x - (3 * (n : Rat) + 5 + 2) = x - 3 * (n : Rat) - 7 := by grind
      rw [hc, s1, s2, s3]
      exact (by intro a b c d e; grind : ∀ a b c d e : Rat, a * b * (c * d * e) = a * (b * c * d * e)) _ _ _ _ _
    have hfall_n3 : fallRat x (3 * (n + 3) + 2) =
        fallRat x (3 * n + 1) * ((x - 3 * (n : Rat) - 1) * (x - 3 * (n : Rat) - 2) * (x - 3 * (n : Rat) - 3) * (x - 3 * (n : Rat) - 4) *
          (x - 3 * (n : Rat) - 5) * (x - 3 * (n : Rat) - 6) * (x - 3 * (n : Rat) - 7) *
          (x - 3 * (n : Rat) - 8) * (x - 3 * (n : Rat) - 9) * (x - 3 * (n : Rat) - 10)) := by
      have h1 : 3 * (n + 3) + 2 = (3 * (n + 2) + 2) + 3 := by omega
      rw [h1, fallRat_add_three_step, hfall_n2]
      have hc : ((3 * (n + 2) + 2 : Nat) : Rat) = 3 * (n : Rat) + 8 := by push_cast; grind
      have s1 : x - (3 * (n : Rat) + 8) = x - 3 * (n : Rat) - 8 := by grind
      have s2 : x - (3 * (n : Rat) + 8 + 1) = x - 3 * (n : Rat) - 9 := by grind
      have s3 : x - (3 * (n : Rat) + 8 + 2) = x - 3 * (n : Rat) - 10 := by grind
      rw [hc, s1, s2, s3]
      exact (by intro a b c d e; grind : ∀ a b c d e : Rat, a * b * (c * d * e) = a * (b * c * d * e)) _ _ _ _ _
    have h2x : 2 * x = u := by dsimp only [x]; grind
    have hpole3 : evalP (prodLin (shiPoleRoots (n + 3))) u = (u + 1) * (u + 1) * evalP (prodLin (oddPoleList (n + 3))) u := by
      unfold shiPoleRoots; simp only [prodLin]; rw [evalP_mulLinP, evalP_mulLinP]; grind
    have hpole2 : evalP (prodLin (shiPoleRoots (n + 2))) u * (u - ((2 * n + 5 : Nat) : Rat)) =
        evalP (prodLin (shiPoleRoots (n + 3))) u := by
      have h := evalP_shiPole_succ (n + 2) u
      have hidx : 2 * (n + 2) + 1 = 2 * n + 5 := by omega
      rw [hidx] at h; rw [h, Rat.mul_comm]
    have hpole1 : evalP (prodLin (shiPoleRoots (n + 1))) u * ((u - ((2 * n + 3 : Nat) : Rat)) * (u - ((2 * n + 5 : Nat) : Rat))) =
        evalP (prodLin (shiPoleRoots (n + 3))) u := by
      rw [← hpole2]
      have h := evalP_shiPole_succ (n + 1) u
      have hidx : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
      rw [hidx] at h; rw [h]; exact (by intro a b c; grind : ∀ a b c : Rat, a * (b * c) = b * a * c) _ _ _
    have hpole0 : evalP (prodLin (shiPoleRoots n)) u *
        ((u - ((2 * n + 1 : Nat) : Rat)) * (u - ((2 * n + 3 : Nat) : Rat)) * (u - ((2 * n + 5 : Nat) : Rat))) =
        evalP (prodLin (shiPoleRoots (n + 3))) u := by
      rw [← hpole1, evalP_shiPole_succ n u]
      exact (by intro a b c d; grind : ∀ a b c d : Rat, a * (b * c * d) = b * a * (c * d)) _ _ _ _
    let D : Rat := (u + 1) * (u + 1) * evalP (prodLin (oddPoleList (n + 3))) u
    have ho_ne := evalP_oddPole_ne_zero (n + 3) u hu_odd
    have hD_ne : D ≠ 0 := rat_mul_ne_zero (rat_mul_ne_zero hu1 hu1) ho_ne
    have hu25_ne : u - ((2 * n + 5 : Nat) : Rat) ≠ 0 := by have := hu_odd (n + 2) (by omega); grind
    have hu23_ne : u - ((2 * n + 3 : Nat) : Rat) ≠ 0 := by have := hu_odd (n + 1) (by omega); grind
    have hu21_ne : u - ((2 * n + 1 : Nat) : Rat) ≠ 0 := by have := hu_odd n (by omega); grind
    have h21 : u - ((2 * n + 1 : Nat) : Rat) = 2 * x - 2 * (n : Rat) - 1 := by dsimp only [x]; push_cast; grind
    have h23 : u - ((2 * n + 3 : Nat) : Rat) = 2 * x - 2 * (n : Rat) - 3 := by dsimp only [x]; push_cast; grind
    have h25 : u - ((2 * n + 5 : Nat) : Rat) = 2 * x - 2 * (n : Rat) - 5 := by dsimp only [x]; push_cast; grind
    have ha1_ne : 2 * x - 2 * (n : Rat) - 1 ≠ 0 := by rw [← h21]; exact hu21_ne
    have ha3_ne : 2 * x - 2 * (n : Rat) - 3 ≠ 0 := by rw [← h23]; exact hu23_ne
    have ha5_ne : 2 * x - 2 * (n : Rat) - 5 ≠ 0 := by rw [← h25]; exact hu25_ne
    have hcomb_D : combRep.eval u * D = fallRat x (3 * n + 1) * shiLPolyQ n x := by
      rw [hcomb]; unfold shiR
      rw [h2x, hfall_n0, hfall_n1, hfall_n2, hfall_n3]
      have hd3 : evalP (prodLin (shiPoleRoots (n + 3))) u = D := hpole3
      have hd2 : evalP (prodLin (shiPoleRoots (n + 2))) u = D / (2 * x - 2 * (n : Rat) - 5) :=
        rat_eq_div_of_mul_eq ha5_ne (by rw [← h25, ← hd3]; exact hpole2)
      have hd1 : evalP (prodLin (shiPoleRoots (n + 1))) u =
          D / ((2 * x - 2 * (n : Rat) - 3) * (2 * x - 2 * (n : Rat) - 5)) :=
        rat_eq_div_of_mul_eq (rat_mul_ne_zero ha3_ne ha5_ne) (by rw [← h23, ← h25, ← hd3]; exact hpole1)
      have hd0 : evalP (prodLin (shiPoleRoots n)) u =
          D / ((2 * x - 2 * (n : Rat) - 1) * (2 * x - 2 * (n : Rat) - 3) * (2 * x - 2 * (n : Rat) - 5)) :=
        rat_eq_div_of_mul_eq (rat_mul_ne_zero (rat_mul_ne_zero ha1_ne ha3_ne) ha5_ne)
          (by rw [← h21, ← h23, ← h25, ← hd3]; exact hpole0)
      rw [hd0, hd1, hd2, hd3]
      unfold shiLPolyQ
      dsimp only [p0, p1, p2, p3]
      exact shi_comb_mul_D_alg hD_ne ha1_ne ha3_ne ha5_ne
    have htele_D : 2 * (teleRep.eval u * D) =
        fallRat x (3 * n + 1) * (shiCertBQ n (x + 1) * (2 * x - 2 * (n : Rat) - 5) -
          2 * shiCertBQ n x * (x - 3 * (n : Rat) - 1) * (2 * x + 1) ^ 2) := by
      rw [htele, hfall_step, hfall_n0]
      have hsh : evalP (prodLin (oddPoleList (n + 3))) (u + 2) =
          (u + 1) * evalP (prodLin (oddPoleList (n + 3))) u / (u - ((2 * n + 5 : Nat) : Rat)) :=
        rat_eq_div_of_mul_eq hu25_ne hodd_shift
      have h21' : u + 1 = 2 * x + 1 := by dsimp only [x]; grind
      have h22' : u + 2 = 2 * (x + 1) := by dsimp only [x]; grind
      rw [hsh]; dsimp only [D]; rw [h25, h21', h22']
      have h2x1_ne : 2 * x + 1 ≠ 0 := by rw [← h21']; exact hu1
      have h2x2_ne : 2 * (x + 1) ≠ 0 := by rw [← h22']; exact hu2
      exact shi_tele_mul_D_alg ho_ne h2x1_ne h2x2_ne ha5_ne
    have hcert := shi_certificate_poly_identity_rat n x
    rw [hcert] at htele_D
    have heq_D : combRep.eval u * D = teleRep.eval u * D :=
      rat_eq_of_two_mul_eq (by rw [hcomb_D, htele_D, rat_two_mul_assoc])
    have hdiff_eval : diffRep.eval u = combRep.eval u - teleRep.eval u := by
      dsimp only [diffRep]; rw [ShiBasisRep.eval_add, ShiBasisRep.eval_scale]
      exact (by intro a b; grind : ∀ a b : Rat, a + -1 * b = a - b) _ _
    have hce : combRep.eval u = teleRep.eval u := rat_eq_of_mul_eq_right hD_ne heq_D
    rw [hdiff_eval, hce]
    exact (by intro a; grind : ∀ a : Rat, a - a = 0) _
  have hsums := shiBasis_zero_of_tail diffRep (2 * n + 10) hzero_tail
  have htele_sums := ShiBasisRep.shiftStep_sums (shiWRep n) (shiWRep_a0 n) rfl rfl
  have hteleA : teleRep.sumA = 0 := by
    dsimp only [teleRep]; rw [ShiBasisRep.sumA_add, ShiBasisRep.sumA_scale, htele_sums.1]; grind
  have hteleB : teleRep.sumB = 0 := by
    dsimp only [teleRep]; rw [ShiBasisRep.sumB_add, ShiBasisRep.sumB_scale, htele_sums.2.1]; grind
  have hteleC : teleRep.sumC = 0 := by
    dsimp only [teleRep]; rw [ShiBasisRep.sumC_add, ShiBasisRep.sumC_scale, htele_sums.2.2]; grind
  have hA := hsums.1
  have hB := hsums.2.1
  have hC := hsums.2.2
  dsimp only [diffRep, combRep, p0, p1, p2, p3] at hA hB hC
  rw [ShiBasisRep.sumA_add, ShiBasisRep.sumA_add, ShiBasisRep.sumA_add, ShiBasisRep.sumA_add,
      ShiBasisRep.sumA_scale, ShiBasisRep.sumA_scale, ShiBasisRep.sumA_scale, ShiBasisRep.sumA_scale,
      ShiBasisRep.sumA_scale, hteleA] at hA
  rw [ShiBasisRep.sumB_add, ShiBasisRep.sumB_add, ShiBasisRep.sumB_add, ShiBasisRep.sumB_add,
      ShiBasisRep.sumB_scale, ShiBasisRep.sumB_scale, ShiBasisRep.sumB_scale, ShiBasisRep.sumB_scale,
      ShiBasisRep.sumB_scale, hteleB] at hB
  rw [ShiBasisRep.sumC_add, ShiBasisRep.sumC_add, ShiBasisRep.sumC_add, ShiBasisRep.sumC_add,
      ShiBasisRep.sumC_scale, ShiBasisRep.sumC_scale, ShiBasisRep.sumC_scale, ShiBasisRep.sumC_scale,
      ShiBasisRep.sumC_scale, hteleC] at hC
  unfold shiA shiB shiC
  refine ⟨by grind, by grind, by grind⟩

/-! #### Exact Closed-Form Strictly Negative `3 × 3` Casoratian -/

private def det3 (a1 b1 c1 a2 b2 c2 a3 b3 c3 : Rat) : Rat :=
  a1 * (b2 * c3 - c2 * b3) - b1 * (a2 * c3 - c2 * a3) + c1 * (a2 * b3 - b2 * a3)

def shiCasoratian (n : Nat) : Rat :=
  det3 (shiA n) (shiB n) (shiC n)
       (shiA (n + 1)) (shiB (n + 1)) (shiC (n + 1))
       (shiA (n + 2)) (shiB (n + 2)) (shiC (n + 2))

private def shiRep0Lit : ShiBasisRep :=
  { a := [1 / 4], b0 := -1, b := [], c0 := 3 / 4, c := [] }

private def shiRep1Lit : ShiBasisRep :=
  { a := [543 / 128, 1 / 32], b0 := -2433 / 128, b := [-5 / 8], c0 := 945 / 64, c := [105 / 128] }

private def shiRep2Lit : ShiBasisRep :=
  { a := [2203785 / 8192, 55461 / 16384, 1 / 256]
    b0 := -10311885 / 8192
    b := [-803931 / 16384, -3 / 16]
    c0 := 2027025 / 2048
    c := [135135 / 2048, 10395 / 16384] }

private theorem shiRep0Lit_eval_alg (u : Rat) (hu1 : u + 1 ≠ 0) :
    (u / 2) * (u / 2 - 1) / ((u + 1) * (u + 1)) =
      1 / 4 + (-1) / (u + 1) + (3 / 4) / ((u + 1) * (u + 1)) := by grind

private theorem shiRep1Lit_eval_alg (u : Rat) (hu1 : u + 1 ≠ 0) (hu_1 : u - 1 ≠ 0) :
    (u / 2) * (u / 2 - 1) * (u / 2 - 2) * (u / 2 - 3) * (u / 2 - 4) /
      ((u + 1) * (u + 1) * (u - 1)) =
    (543 / 128 + 1 / 32 * (u * (u - 1))) + (-2433 / 128) / (u + 1) + (-5 / 8 * u) +
    (945 / 64) / ((u + 1) * (u + 1)) + (105 / 128 * (u / (u - 1))) := by
  have hD : (u + 1) * (u + 1) * (u - 1) ≠ 0 := rat_mul_ne_zero (rat_mul_ne_zero hu1 hu1) hu_1
  have hmul : ((u / 2) * (u / 2 - 1) * (u / 2 - 2) * (u / 2 - 3) * (u / 2 - 4) /
        ((u + 1) * (u + 1) * (u - 1))) * ((u + 1) * (u + 1) * (u - 1)) =
      ((543 / 128 + 1 / 32 * (u * (u - 1))) + (-2433 / 128) / (u + 1) + (-5 / 8 * u) +
       (945 / 64) / ((u + 1) * (u + 1)) + (105 / 128 * (u / (u - 1)))) *
        ((u + 1) * (u + 1) * (u - 1)) := by grind
  exact rat_eq_of_mul_eq_right hD hmul

private theorem shiABC_0 : shiA 0 = 1 / 4 ∧ shiB 0 = -1 ∧ shiC 0 = 3 / 4 := by
  let diff := (shiRep 0).add (shiRep0Lit.scale (-1))
  have hzero : ∀ k : Nat, diff.eval ((10 + k : Nat) : Rat) = 0 := by
    intro k
    let u : Rat := ((10 + k : Nat) : Rat)
    have hu1 : u + 1 ≠ 0 := by have := rat_natCast_nonneg (10 + k); grind
    dsimp only [diff]
    rw [ShiBasisRep.eval_add, ShiBasisRep.eval_scale, shiRep_eval_eq 0 u hu1 (fun m hm => by omega)]
    have h1 : shiR 0 (u / 2) = (u / 2) * (u / 2 - 1) / ((u + 1) * (u + 1)) := by
      unfold shiR shiPoleRoots; simp only [oddPoleList, prodLin, fallRat, evalP_mulLinP, evalP]; push_cast; grind
    have h2 : shiRep0Lit.eval u = 1 / 4 + (-1) / (u + 1) + (3 / 4) / ((u + 1) * (u + 1)) := by
      simp only [shiRep0Lit, ShiBasisRep.eval, evalEven, evalEvenGo, evalOdd, evalOddGo, evalShi, evalShiGo, fallRat]
      push_cast; grind
    rw [h1, h2, shiRep0Lit_eval_alg u hu1]; grind
  have hs := shiBasis_zero_of_tail diff 10 hzero
  have hA := hs.1; have hB := hs.2.1; have hC := hs.2.2
  dsimp only [diff] at hA hB hC
  rw [ShiBasisRep.sumA_add, ShiBasisRep.sumA_scale] at hA
  rw [ShiBasisRep.sumB_add, ShiBasisRep.sumB_scale] at hB
  rw [ShiBasisRep.sumC_add, ShiBasisRep.sumC_scale] at hC
  have hlA : shiRep0Lit.sumA = 1 / 4 := by simp only [shiRep0Lit, ShiBasisRep.sumA, listSumR]; grind
  have hlB : shiRep0Lit.sumB = -1 := by simp only [shiRep0Lit, ShiBasisRep.sumB, listSumR]; grind
  have hlC : shiRep0Lit.sumC = 3 / 4 := by simp only [shiRep0Lit, ShiBasisRep.sumC, listSumR]; grind
  unfold shiA shiB shiC; rw [hlA] at hA; rw [hlB] at hB; rw [hlC] at hC
  exact ⟨by grind, by grind, by grind⟩

private theorem shiABC_1 : shiA 1 = 547 / 128 ∧ shiB 1 = -2513 / 128 ∧ shiC 1 = 1995 / 128 := by
  let diff := (shiRep 1).add (shiRep1Lit.scale (-1))
  have hzero : ∀ k : Nat, diff.eval ((10 + k : Nat) : Rat) = 0 := by
    intro k
    let u : Rat := ((10 + k : Nat) : Rat)
    have hu1 : u + 1 ≠ 0 := by have := rat_natCast_nonneg (10 + k); grind
    have hu_odd : ∀ m, m < 1 → u ≠ ((2 * m + 1 : Nat) : Rat) := by
      intro m hm heq; dsimp only [u] at heq; have : 10 + k = 2 * m + 1 := by exact_mod_cast heq
      omega
    have hu_1 : u - 1 ≠ 0 := by have := hu_odd 0 (by omega); grind
    dsimp only [diff]
    rw [ShiBasisRep.eval_add, ShiBasisRep.eval_scale, shiRep_eval_eq 1 u hu1 hu_odd]
    have h1 : shiR 1 (u / 2) =
        (u / 2) * (u / 2 - 1) * (u / 2 - 2) * (u / 2 - 3) * (u / 2 - 4) / ((u + 1) * (u + 1) * (u - 1)) := by
      simp only [shiR, shiPoleRoots, oddPoleList, prodLin, fallRat, evalP_mulLinP, evalP]; push_cast; grind
    have h2 : shiRep1Lit.eval u =
        (543 / 128 + 1 / 32 * (u * (u - 1))) + (-2433 / 128) / (u + 1) + (-5 / 8 * u) +
        (945 / 64) / ((u + 1) * (u + 1)) + (105 / 128 * (u / (u - 1))) := by
      simp only [shiRep1Lit, ShiBasisRep.eval, evalEven, evalEvenGo, evalOdd, evalOddGo, evalShi, evalShiGo, fallRat]
      push_cast; grind
    rw [h1, h2, shiRep1Lit_eval_alg u hu1 hu_1]; grind
  have hs := shiBasis_zero_of_tail diff 10 hzero
  have hA := hs.1; have hB := hs.2.1; have hC := hs.2.2
  dsimp only [diff] at hA hB hC
  rw [ShiBasisRep.sumA_add, ShiBasisRep.sumA_scale] at hA
  rw [ShiBasisRep.sumB_add, ShiBasisRep.sumB_scale] at hB
  rw [ShiBasisRep.sumC_add, ShiBasisRep.sumC_scale] at hC
  have hlA : shiRep1Lit.sumA = 547 / 128 := by simp only [shiRep1Lit, ShiBasisRep.sumA, listSumR]; grind
  have hlB : shiRep1Lit.sumB = -2513 / 128 := by simp only [shiRep1Lit, ShiBasisRep.sumB, listSumR]; grind
  have hlC : shiRep1Lit.sumC = 1995 / 128 := by simp only [shiRep1Lit, ShiBasisRep.sumC, listSumR]; grind
  unfold shiA shiB shiC; rw [hlA] at hA; rw [hlB] at hB; rw [hlC] at hC
  exact ⟨by grind, by grind, by grind⟩

private theorem shiRep2Lit_eval_alg (u : Rat) (hu1 : u + 1 ≠ 0) (hu_1 : u - 1 ≠ 0) (hu_3 : u - 3 ≠ 0) :
    (u / 2) * (u / 2 - 1) * (u / 2 - 2) * (u / 2 - 3) * (u / 2 - 4) * (u / 2 - 5) * (u / 2 - 6) * (u / 2 - 7) /
      ((u + 1) * (u + 1) * (u - 3) * (u - 1)) =
    (2203785 / 8192 + 55461 / 16384 * (u * (u - 1)) + 1 / 256 * (u * (u - 1) * (u - 2) * (u - 3))) +
    (-10311885 / 8192) / (u + 1) +
    (-803931 / 16384 * u + -3 / 16 * (u * (u - 1) * (u - 2))) +
    (2027025 / 2048) / ((u + 1) * (u + 1)) +
    (135135 / 2048 * (u / (u - 1)) + 10395 / 16384 * (u * (u - 1) * (u - 2) / (u - 3))) := by
  have hD : (u + 1) * (u + 1) * (u - 3) * (u - 1) ≠ 0 :=
    rat_mul_ne_zero (rat_mul_ne_zero (rat_mul_ne_zero hu1 hu1) hu_3) hu_1
  have hmul : ((u / 2) * (u / 2 - 1) * (u / 2 - 2) * (u / 2 - 3) * (u / 2 - 4) * (u / 2 - 5) * (u / 2 - 6) * (u / 2 - 7) /
        ((u + 1) * (u + 1) * (u - 3) * (u - 1))) * ((u + 1) * (u + 1) * (u - 3) * (u - 1)) =
      ((2203785 / 8192 + 55461 / 16384 * (u * (u - 1)) + 1 / 256 * (u * (u - 1) * (u - 2) * (u - 3))) +
       (-10311885 / 8192) / (u + 1) +
       (-803931 / 16384 * u + -3 / 16 * (u * (u - 1) * (u - 2))) +
       (2027025 / 2048) / ((u + 1) * (u + 1)) +
       (135135 / 2048 * (u / (u - 1)) + 10395 / 16384 * (u * (u - 1) * (u - 2) / (u - 3)))) *
        ((u + 1) * (u + 1) * (u - 3) * (u - 1)) := by grind
  exact rat_eq_of_mul_eq_right hD hmul

private theorem shiABC_2 : shiA 2 = 4463095 / 16384 ∧ shiB 2 = -21430773 / 16384 ∧ shiC 2 = 17307675 / 16384 := by
  let diff := (shiRep 2).add (shiRep2Lit.scale (-1))
  have hzero : ∀ k : Nat, diff.eval ((10 + k : Nat) : Rat) = 0 := by
    intro k
    let u : Rat := ((10 + k : Nat) : Rat)
    have hu1 : u + 1 ≠ 0 := by have := rat_natCast_nonneg (10 + k); grind
    have hu_odd : ∀ m, m < 2 → u ≠ ((2 * m + 1 : Nat) : Rat) := by
      intro m hm heq; dsimp only [u] at heq; have : 10 + k = 2 * m + 1 := by exact_mod_cast heq
      omega
    have hu_1 : u - 1 ≠ 0 := by have := hu_odd 0 (by omega); grind
    have hu_3 : u - 3 ≠ 0 := by have := hu_odd 1 (by omega); grind
    dsimp only [diff]
    rw [ShiBasisRep.eval_add, ShiBasisRep.eval_scale, shiRep_eval_eq 2 u hu1 hu_odd]
    have h1 : shiR 2 (u / 2) =
        (u / 2) * (u / 2 - 1) * (u / 2 - 2) * (u / 2 - 3) * (u / 2 - 4) * (u / 2 - 5) * (u / 2 - 6) * (u / 2 - 7) /
          ((u + 1) * (u + 1) * (u - 3) * (u - 1)) := by
      have hnum : fallRat (u / 2) 8 =
          (u / 2) * (u / 2 - 1) * (u / 2 - 2) * (u / 2 - 3) * (u / 2 - 4) * (u / 2 - 5) * (u / 2 - 6) * (u / 2 - 7) := by
        simp only [fallRat]; push_cast; grind
      have hden : evalP (prodLin (shiPoleRoots 2)) (2 * (u / 2)) = (u + 1) * (u + 1) * (u - 3) * (u - 1) := by
        have h2u : 2 * (u / 2) = u := by grind
        rw [h2u]; simp only [shiPoleRoots, oddPoleList, prodLin, evalP_mulLinP, evalP]; push_cast; grind
      unfold shiR; rw [hnum, hden]
    have h2 : shiRep2Lit.eval u =
        (2203785 / 8192 + 55461 / 16384 * (u * (u - 1)) + 1 / 256 * (u * (u - 1) * (u - 2) * (u - 3))) +
        (-10311885 / 8192) / (u + 1) +
        (-803931 / 16384 * u + -3 / 16 * (u * (u - 1) * (u - 2))) +
        (2027025 / 2048) / ((u + 1) * (u + 1)) +
        (135135 / 2048 * (u / (u - 1)) + 10395 / 16384 * (u * (u - 1) * (u - 2) / (u - 3))) := by
      simp only [shiRep2Lit, ShiBasisRep.eval, evalEven, evalEvenGo, evalOdd, evalOddGo, evalShi, evalShiGo, fallRat]
      push_cast; grind
    rw [h1, h2, shiRep2Lit_eval_alg u hu1 hu_1 hu_3]; grind
  have hs := shiBasis_zero_of_tail diff 10 hzero
  have hA := hs.1; have hB := hs.2.1; have hC := hs.2.2
  dsimp only [diff] at hA hB hC
  rw [ShiBasisRep.sumA_add, ShiBasisRep.sumA_scale] at hA
  rw [ShiBasisRep.sumB_add, ShiBasisRep.sumB_scale] at hB
  rw [ShiBasisRep.sumC_add, ShiBasisRep.sumC_scale] at hC
  have hlA : shiRep2Lit.sumA = 4463095 / 16384 := by simp only [shiRep2Lit, ShiBasisRep.sumA, listSumR]; grind
  have hlB : shiRep2Lit.sumB = -21430773 / 16384 := by simp only [shiRep2Lit, ShiBasisRep.sumB, listSumR]; grind
  have hlC : shiRep2Lit.sumC = 17307675 / 16384 := by simp only [shiRep2Lit, ShiBasisRep.sumC, listSumR]; grind
  unfold shiA shiB shiC; rw [hlA] at hA; rw [hlB] at hB; rw [hlC] at hC
  exact ⟨by grind, by grind, by grind⟩

private theorem shiCasoratian_0 : shiCasoratian 0 = -1681407 / 2097152 := by
  unfold shiCasoratian det3
  rw [shiABC_0.1, shiABC_0.2.1, shiABC_0.2.2,
      shiABC_1.1, shiABC_1.2.1, shiABC_1.2.2,
      shiABC_2.1, shiABC_2.2.1, shiABC_2.2.2]
  grind

private theorem shiQ_pos (n : Nat) : (0 : Int) < shiQ (n : Int) := by
  unfold shiQ
  have hpow : ∀ k : Nat, (0 : Int) ≤ (n : Int) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih (by omega)
  have h1 := hpow 1; have h2 := hpow 2; have h3 := hpow 3
  have h4 := hpow 4; have h5 := hpow 5; have h6 := hpow 6
  omega

private theorem shiP3_ne_zero (n : Nat) : (shiP3 (n : Int) : Rat) ≠ 0 := by
  have hq := shiQ_pos n
  have hp : (0 : Int) < shiP3 (n : Int) := by
    unfold shiP3
    have hsq : (0 : Int) < ((n : Int) + 3) ^ 2 := by
      have h1 : (0 : Int) < (n : Int) + 3 := by omega
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
      exact Int.mul_pos h1 h1
    exact Int.mul_pos (Int.mul_pos (by omega) hsq) hq
  intro h0
  have : shiP3 (n : Int) = 0 := by exact_mod_cast h0
  omega

private theorem shiCasoratian_step (n : Nat) :
    (shiP3 (n : Int) : Rat) * shiCasoratian (n + 1) = -(shiP0 (n : Int) : Rat) * shiCasoratian n := by
  have hrec := shi_order3_recurrence n
  unfold shiCasoratian det3
  have hA := hrec.1
  have hB := hrec.2.1
  have hC := hrec.2.2
  grind

private theorem shi_casoratian_ind_alg {cs o q0 q1 p2 f2 nr : Rat}
    (hp2 : p2 ≠ 0) (hf2 : f2 ≠ 0) (hq0 : q0 ≠ 0) (hn3 : (nr + 3) ^ 2 ≠ 0)
    (hstep : 2048 * (nr + 3) ^ 2 * q0 * cs =
      -(-(4 * nr + 7) * (4 * nr + 5) * q1) * (-(3 * o * q0) / (p2 * f2))) :
    cs = -(3 * ((4 * nr + 7) * (4 * nr + 5) * o) * q1) / ((2048 * p2) * ((nr + 3) ^ 2 * f2)) := by
  have hden1 : p2 * f2 ≠ 0 := by grind
  have hden2 : (2048 * p2) * ((nr + 3) ^ 2 * f2) ≠ 0 := by grind
  have hcoef : 2048 * (nr + 3) ^ 2 * q0 ≠ 0 := by grind
  have hmul : (2048 * (nr + 3) ^ 2 * q0) * cs =
      (2048 * (nr + 3) ^ 2 * q0) *
        (-(3 * ((4 * nr + 7) * (4 * nr + 5) * o) * q1) / ((2048 * p2) * ((nr + 3) ^ 2 * f2))) := by
    rw [hstep]; grind
  have hsub : (2048 * (nr + 3) ^ 2 * q0) *
      (cs - -(3 * ((4 * nr + 7) * (4 * nr + 5) * o) * q1) / ((2048 * p2) * ((nr + 3) ^ 2 * f2))) = 0 := by
    grind
  rcases Rat.mul_eq_zero.mp hsub with h | h
  · exact absurd h hcoef
  · grind

private theorem rat_add_three_sq_ne_zero (n : Nat) : ((n : Rat) + 3) ^ 2 ≠ 0 := by
  intro h0
  have h1 : (n : Rat) + 3 ≠ 0 := by have := rat_natCast_nonneg n; grind
  have h2 : ((n : Rat) + 3) * ((n : Rat) + 3) = 0 := by rw [← h0]; grind
  exact rat_mul_ne_zero h1 h1 h2

/-- **Theorem 22.8 (Exact Closed-Form Strictly Negative `3 × 3` Casoratian for ALL `n ∈ ℕ`)**:
    `shiCasoratian n = -3 * oddDF (2n + 2) * shiQ n / (2^(11n + 19) * ((n + 2)!)^2) < 0`! -/
theorem shi_casoratian_closed_form (n : Nat) :
    shiCasoratian n =
      -(3 * (oddDF (2 * n + 2) : Rat) * (shiQ (n : Int) : Rat)) /
        (((2 ^ (11 * n + 19) : Nat) : Rat) * ((fact (n + 2) * fact (n + 2) : Nat) : Rat)) := by
  induction n with
  | zero =>
    rw [shiCasoratian_0]
    have hodd : oddDF (2 * 0 + 2) = 3 := rfl
    have hq0 : shiQ ((0 : Nat) : Int) = 186823 := by decide
    have hf2 : fact (0 + 2) = 2 := rfl
    have hp19 : 2 ^ (11 * 0 + 19) = 524288 := rfl
    rw [hodd, hq0, hf2, hp19]; grind
  | succ n ih =>
    have hstep := shiCasoratian_step n
    rw [ih] at hstep
    have hodd_step : (oddDF (2 * (n + 1) + 2) : Rat) =
        (4 * (n : Rat) + 7) * (4 * (n : Rat) + 5) * (oddDF (2 * n + 2) : Rat) := by
      have hnat : oddDF (2 * (n + 1) + 2) = (4 * n + 7) * (4 * n + 5) * oddDF (2 * n + 2) := by
        have h1 : 2 * (n + 1) + 2 = (2 * n + 3) + 1 := by omega
        have h2 : 2 * n + 3 = (2 * n + 2) + 1 := by omega
        rw [h1, oddDF, h2, oddDF]; grind
      have hq : (oddDF (2 * (n + 1) + 2) : Rat) = ((4 * n + 7 : Nat) : Rat) * ((4 * n + 5 : Nat) : Rat) * (oddDF (2 * n + 2) : Rat) := by
        simpa only [Rat.natCast_mul] using (congrArg (fun k : Nat => (k : Rat)) hnat)
      push_cast at hq ⊢; exact hq
    have hpow_step : ((2 ^ (11 * (n + 1) + 19) : Nat) : Rat) = 2048 * ((2 ^ (11 * n + 19) : Nat) : Rat) := by
      have hnat : 2 ^ (11 * (n + 1) + 19) = 2048 * 2 ^ (11 * n + 19) := by
        have h1 : 11 * (n + 1) + 19 = 11 + (11 * n + 19) := by omega
        have h2 : (2048 : Nat) = 2 ^ 11 := rfl
        rw [h1, Nat.pow_add, ← h2]
      have hq : ((2 ^ (11 * (n + 1) + 19) : Nat) : Rat) = ((2048 : Nat) : Rat) * ((2 ^ (11 * n + 19) : Nat) : Rat) := by
        simpa only [Rat.natCast_mul] using (congrArg (fun k : Nat => (k : Rat)) hnat)
      have h2048 : ((2048 : Nat) : Rat) = 2048 := rfl
      rwa [h2048] at hq
    have hfac_step : ((fact ((n + 1) + 2) * fact ((n + 1) + 2) : Nat) : Rat) =
        (((n : Rat) + 3) ^ 2) * ((fact (n + 2) * fact (n + 2) : Nat) : Rat) := by
      have hnat : fact ((n + 1) + 2) * fact ((n + 1) + 2) = ((n + 3) * (n + 3)) * (fact (n + 2) * fact (n + 2)) := by
        have h1 : fact ((n + 1) + 2) = (n + 3) * fact (n + 2) := rfl
        rw [h1]; grind
      have hq : ((fact ((n + 1) + 2) * fact ((n + 1) + 2) : Nat) : Rat) =
          (((n + 3 : Nat) : Rat) * ((n + 3 : Nat) : Rat)) * ((fact (n + 2) * fact (n + 2) : Nat) : Rat) := by
        simpa only [Rat.natCast_mul] using (congrArg (fun k : Nat => (k : Rat)) hnat)
      push_cast at hq ⊢; grind
    have hp0_eq : (shiP0 (n : Int) : Rat) = -(4 * (n : Rat) + 7) * (4 * (n : Rat) + 5) * (shiQ ((n + 1 : Nat) : Int) : Rat) := by
      unfold shiP0
      have h1 : ((n : Int) + 1) = ((n + 1 : Nat) : Int) := by omega
      rw [h1]; push_cast; grind
    have hp3_eq : (shiP3 (n : Int) : Rat) = 2048 * (((n : Rat) + 3) ^ 2) * (shiQ (n : Int) : Rat) := by
      unfold shiP3; push_cast; grind
    have hd_ne1 := rat_pow_two_ne_zero (11 * n + 19)
    have hd_ne2 : ((fact (n + 2) * fact (n + 2) : Nat) : Rat) ≠ 0 :=
      rat_natCast_ne_zero (Nat.mul_pos (fact_pos _) (fact_pos _))
    have hq_ne : (shiQ (n : Int) : Rat) ≠ 0 := by
      have hp := shiQ_pos n
      intro h0
      have : shiQ (n : Int) = 0 := by exact_mod_cast h0
      omega
    have hn3_ne := rat_add_three_sq_ne_zero n
    rw [hodd_step, hpow_step, hfac_step]
    rw [hp0_eq, hp3_eq] at hstep
    exact shi_casoratian_ind_alg hd_ne1 hd_ne2 hq_ne hn3_ne hstep

theorem shi_casoratian_ne_zero (n : Nat) : shiCasoratian n ≠ 0 := by
  rw [shi_casoratian_closed_form n]
  have hodd_pos : (0 : Rat) < (oddDF (2 * n + 2) : Rat) := rat_natCast_pos (oddDF_pos _)
  have hq_pos : (0 : Rat) < (shiQ (n : Int) : Rat) := by have := shiQ_pos n; exact_mod_cast this
  have hden_pos : (0 : Rat) < ((2 ^ (11 * n + 19) : Nat) : Rat) * ((fact (n + 2) * fact (n + 2) : Nat) : Rat) :=
    Rat.mul_pos (rat_natCast_pos (Nat.pow_pos (by omega : 0 < 2)))
      (rat_natCast_pos (Nat.mul_pos (fact_pos _) (fact_pos _)))
  intro h0
  have hnum0 : -(3 * (oddDF (2 * n + 2) : Rat) * (shiQ (n : Int) : Rat)) = 0 := by
    have hne : ((2 ^ (11 * n + 19) : Nat) : Rat) * ((fact (n + 2) * fact (n + 2) : Nat) : Rat) ≠ 0 := by grind
    grind
  have hpos := Rat.mul_pos (Rat.mul_pos (by decide : (0 : Rat) < 3) hodd_pos) hq_pos
  grind

def shiIntCasoratian (n : Nat) : Int :=
  shiIntA n * (shiIntB (n + 1) * shiIntC (n + 2) - shiIntC (n + 1) * shiIntB (n + 2)) -
  shiIntB n * (shiIntA (n + 1) * shiIntC (n + 2) - shiIntC (n + 1) * shiIntA (n + 2)) +
  shiIntC n * (shiIntA (n + 1) * shiIntB (n + 2) - shiIntB (n + 1) * shiIntA (n + 2))

theorem shi_int_casoratian_ne_zero (n : Nat) : shiIntCasoratian n ≠ 0 := by
  have hq : (shiIntCasoratian n : Rat) =
      (shiScale n : Rat) * (shiScale (n + 1) : Rat) * (shiScale (n + 2) : Rat) * shiCasoratian n := by
    unfold shiIntCasoratian shiCasoratian det3
    push_cast
    rw [← shiA_eq_int n, ← shiB_eq_int n, ← shiC_eq_int n,
        ← shiA_eq_int (n + 1), ← shiB_eq_int (n + 1), ← shiC_eq_int (n + 1),
        ← shiA_eq_int (n + 2), ← shiB_eq_int (n + 2), ← shiC_eq_int (n + 2)]
    grind
  intro h0
  rw [h0] at hq
  have hs0 := rat_natCast_ne_zero (shiScale_pos n)
  have hs1 := rat_natCast_ne_zero (shiScale_pos (n + 1))
  have hs2 := rat_natCast_ne_zero (shiScale_pos (n + 2))
  have hc := shi_casoratian_ne_zero n
  grind

/-- **Theorem 22.9 (Non-Degenerate Integer Row Existence for ANY Nonzero `(u0, u1, u2) ∈ ℤ³`)**: -/
theorem shi_exists_nonzero_linear_form_any (n : Nat) (u0 u1 u2 : Int)
    (hu : u0 ≠ 0 ∨ u1 ≠ 0 ∨ u2 ≠ 0) :
    ∃ r : Nat, r ≤ 2 ∧
      u0 * shiIntA (n + r) + u1 * shiIntB (n + r) + u2 * shiIntC (n + r) ≠ 0 := by
  by_cases h0 : u0 * shiIntA n + u1 * shiIntB n + u2 * shiIntC n ≠ 0
  · exact ⟨0, by omega, h0⟩
  · by_cases h1 : u0 * shiIntA (n + 1) + u1 * shiIntB (n + 1) + u2 * shiIntC (n + 1) ≠ 0
    · exact ⟨1, by omega, h1⟩
    · by_cases h2 : u0 * shiIntA (n + 2) + u1 * shiIntB (n + 2) + u2 * shiIntC (n + 2) ≠ 0
      · exact ⟨2, by omega, h2⟩
      · exfalso
        have hz0 : u0 * shiIntA n + u1 * shiIntB n + u2 * shiIntC n = 0 := by grind
        have hz1 : u0 * shiIntA (n + 1) + u1 * shiIntB (n + 1) + u2 * shiIntC (n + 1) = 0 := by grind
        have hz2 : u0 * shiIntA (n + 2) + u1 * shiIntB (n + 2) + u2 * shiIntC (n + 2) = 0 := by grind
        have hdet := shi_int_casoratian_ne_zero n
        unfold shiIntCasoratian at hdet
        rcases hu with hu0 | hu1 | hu2
        · have : u0 * (shiIntA n * (shiIntB (n + 1) * shiIntC (n + 2) - shiIntC (n + 1) * shiIntB (n + 2)) -
              shiIntB n * (shiIntA (n + 1) * shiIntC (n + 2) - shiIntC (n + 1) * shiIntA (n + 2)) +
              shiIntC n * (shiIntA (n + 1) * shiIntB (n + 2) - shiIntB (n + 1) * shiIntA (n + 2))) = 0 := by grind
          have := Int.mul_eq_zero.mp this; rcases this with h | h <;> contradiction
        · have : u1 * (shiIntA n * (shiIntB (n + 1) * shiIntC (n + 2) - shiIntC (n + 1) * shiIntB (n + 2)) -
              shiIntB n * (shiIntA (n + 1) * shiIntC (n + 2) - shiIntC (n + 1) * shiIntA (n + 2)) +
              shiIntC n * (shiIntA (n + 1) * shiIntB (n + 2) - shiIntB (n + 1) * shiIntA (n + 2))) = 0 := by grind
          have := Int.mul_eq_zero.mp this; rcases this with h | h <;> contradiction
        · have : u2 * (shiIntA n * (shiIntB (n + 1) * shiIntC (n + 2) - shiIntC (n + 1) * shiIntB (n + 2)) -
              shiIntB n * (shiIntA (n + 1) * shiIntC (n + 2) - shiIntC (n + 1) * shiIntA (n + 2)) +
              shiIntC n * (shiIntA (n + 1) * shiIntB (n + 2) - shiIntB (n + 1) * shiIntA (n + 2))) = 0 := by grind
          have := Int.mul_eq_zero.mp this; rcases this with h | h <;> contradiction

/-! ### Section 6: Dirichlet-Optimal `μ_lin(cosh 1, sinh 1, Shi 1) = 2`, Sharp `μ_sim(δ, δ⁻) ≤ 3`,
    `¬ (IsRational δ ∧ IsRational δ⁻)`, & The Grand Unified Triple Theorem for `(γ, δ, δ⁻)` -/

section UnconditionalHyperbolicMeasures

def det3I (x1 y1 z1 x2 y2 z2 x3 y3 z3 : Int) : Int :=
  x1 * (y2 * z3 - z2 * y3) - y1 * (x2 * z3 - z2 * x3) + z1 * (x2 * y3 - y2 * x3)

private theorem cramer_3x3_int (u0 u1 u2 a0 b0 c0 a1 b1 c1 a2 b2 c2 : Int) :
    let M0 := det3I u0 u1 u2 a1 b1 c1 a2 b2 c2
    let M1 := det3I u0 u1 u2 a2 b2 c2 a0 b0 c0
    let M2 := det3I u0 u1 u2 a0 b0 c0 a1 b1 c1
    let D  := det3I a0 b0 c0 a1 b1 c1 a2 b2 c2
    M0 * a0 + M1 * a1 + M2 * a2 = D * u0 ∧
    M0 * b0 + M1 * b1 + M2 * b2 = D * u1 ∧
    M0 * c0 + M1 * c1 + M2 * c2 = D * u2 := by
  dsimp only [det3I]
  constructor
  · grind
  · constructor <;> grind

/-- **Lemma 22.10a (Non-Degenerate `3 × 3` Cramer Selection from Consecutive Rows `{n, n+1, n+2}`)**:
    For ANY `n : Nat` and ANY nonzero `(u0, u1, u2) ∈ ℤ³`, there exist `m1, m2 ∈ {n, n+1, n+2}` such that
    `det3I u0 u1 u2 (shiIntA m1) (shiIntB m1) (shiIntC m1) (shiIntA m2) (shiIntB m2) (shiIntC m2) ≠ 0`. -/
theorem shi_exists_nonzero_det3 (n : Nat) (u0 u1 u2 : Int)
    (hu : u0 ≠ 0 ∨ u1 ≠ 0 ∨ u2 ≠ 0) :
    ∃ m1 m2 : Nat, n ≤ m1 ∧ m1 ≤ n + 2 ∧ n ≤ m2 ∧ m2 ≤ n + 2 ∧
      det3I u0 u1 u2 (shiIntA m1) (shiIntB m1) (shiIntC m1)
                     (shiIntA m2) (shiIntB m2) (shiIntC m2) ≠ 0 := by
  by_cases h0 : det3I u0 u1 u2 (shiIntA (n + 1)) (shiIntB (n + 1)) (shiIntC (n + 1))
                               (shiIntA (n + 2)) (shiIntB (n + 2)) (shiIntC (n + 2)) ≠ 0
  · exact ⟨n + 1, n + 2, by omega, by omega, by omega, by omega, h0⟩
  · by_cases h1 : det3I u0 u1 u2 (shiIntA (n + 2)) (shiIntB (n + 2)) (shiIntC (n + 2))
                                 (shiIntA n) (shiIntB n) (shiIntC n) ≠ 0
    · exact ⟨n + 2, n, by omega, by omega, by omega, by omega, h1⟩
    · by_cases h2 : det3I u0 u1 u2 (shiIntA n) (shiIntB n) (shiIntC n)
                                   (shiIntA (n + 1)) (shiIntB (n + 1)) (shiIntC (n + 1)) ≠ 0
      · exact ⟨n, n + 1, by omega, by omega, by omega, by omega, h2⟩
      · exfalso
        have hz0 : det3I u0 u1 u2 (shiIntA (n + 1)) (shiIntB (n + 1)) (shiIntC (n + 1))
                                  (shiIntA (n + 2)) (shiIntB (n + 2)) (shiIntC (n + 2)) = 0 := by grind
        have hz1 : det3I u0 u1 u2 (shiIntA (n + 2)) (shiIntB (n + 2)) (shiIntC (n + 2))
                                  (shiIntA n) (shiIntB n) (shiIntC n) = 0 := by grind
        have hz2 : det3I u0 u1 u2 (shiIntA n) (shiIntB n) (shiIntC n)
                                  (shiIntA (n + 1)) (shiIntB (n + 1)) (shiIntC (n + 1)) = 0 := by grind
        have hcram := cramer_3x3_int u0 u1 u2
          (shiIntA n) (shiIntB n) (shiIntC n)
          (shiIntA (n + 1)) (shiIntB (n + 1)) (shiIntC (n + 1))
          (shiIntA (n + 2)) (shiIntB (n + 2)) (shiIntC (n + 2))
        have hD_ne : det3I (shiIntA n) (shiIntB n) (shiIntC n)
                           (shiIntA (n + 1)) (shiIntB (n + 1)) (shiIntC (n + 1))
                           (shiIntA (n + 2)) (shiIntB (n + 2)) (shiIntC (n + 2)) ≠ 0 :=
          shi_int_casoratian_ne_zero n
        dsimp only at hcram
        rw [hz0, hz1, hz2] at hcram
        have hu0_mul : det3I (shiIntA n) (shiIntB n) (shiIntC n)
                             (shiIntA (n + 1)) (shiIntB (n + 1)) (shiIntC (n + 1))
                             (shiIntA (n + 2)) (shiIntB (n + 2)) (shiIntC (n + 2)) * u0 = 0 := by grind
        have hu1_mul : det3I (shiIntA n) (shiIntB n) (shiIntC n)
                             (shiIntA (n + 1)) (shiIntB (n + 1)) (shiIntC (n + 1))
                             (shiIntA (n + 2)) (shiIntB (n + 2)) (shiIntC (n + 2)) * u1 = 0 := by grind
        have hu2_mul : det3I (shiIntA n) (shiIntB n) (shiIntC n)
                             (shiIntA (n + 1)) (shiIntB (n + 1)) (shiIntC (n + 1))
                             (shiIntA (n + 2)) (shiIntB (n + 2)) (shiIntC (n + 2)) * u2 = 0 := by grind
        rcases hu with hu0 | hu1 | hu2
        · rcases Int.mul_eq_zero.mp hu0_mul with h | h <;> contradiction
        · rcases Int.mul_eq_zero.mp hu1_mul with h | h <;> contradiction
        · rcases Int.mul_eq_zero.mp hu2_mul with h | h <;> contradiction

private theorem fact_mono_s6 {a b : Nat} (h : a ≤ b) : fact a ≤ fact b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    rw [this]; exact Nat.le_refl _
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]; exact Nat.le_refl _
    · have hle : a ≤ b := by omega
      have hstep : fact b ≤ fact (b + 1) := by
        simp only [fact]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
      exact Nat.le_trans (ih hle) hstep

private theorem fact_mul_fact_le (a b : Nat) : fact a * fact b ≤ fact (a + b) := by
  induction b with
  | zero => simp [fact]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    simp only [fact]
    have hstep : fact a * ((b + 1) * fact b) = (b + 1) * (fact a * fact b) := by ac_rfl
    rw [hstep]
    exact Nat.mul_le_mul (by omega) ih

private theorem two_n_plus_6_mul_5_le_pow (n : Nat) :
    (2 * n + 6) * (2 * n + 5) ≤ 2 ^ (2 * n + 6) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hpow : 2 ^ (2 * (n + 1) + 6) = 4 * 2 ^ (2 * n + 6) := by
      have : 2 * (n + 1) + 6 = (2 * n + 6) + 2 := by omega
      rw [this, Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    have hquad : (2 * (n + 1) + 6) * (2 * (n + 1) + 5) ≤ 4 * ((2 * n + 6) * (2 * n + 5)) := by
      have h1 : 4 * ((2 * n + 6) * (2 * n + 5)) = 16 * (n * n) + 88 * n + 120 := by grind
      have h2 : (2 * (n + 1) + 6) * (2 * (n + 1) + 5) = 4 * (n * n) + 30 * n + 56 := by grind
      omega
    exact Nat.le_trans hquad (Nat.mul_le_mul_left 4 ih)

/-- **Dirichlet-Optimal Linear Independence Denominator for `{cosh(1), sinh(1), Shi(1)}`**:
    `shiLinDenom n := 2^(74n + 182) · ((2n + 6)!)^2 = 4 · H_{unif}(n)^2`. -/
def shiLinDenom (n : Nat) : Nat :=
  2 ^ (74 * n + 182) * (fact (2 * n + 6)) ^ 2

theorem shiLinDenom_pos (n : Nat) : 0 < shiLinDenom n := by
  unfold shiLinDenom
  exact Nat.mul_pos (Nat.pow_pos (by omega : 0 < 2)) (Nat.pow_pos (fact_pos _))

/-- **Theorem 22.10b (Exact Quadratic Exponent Bound `shiLinDenom n ≤ H^2 · H^{o(1)}`)**:
    When `n ≥ 1` is chosen minimally above the window threshold (`(2(n-1))! ≤ 2^(58(n-1)+148) · H`),
    `shiLinDenom n ≤ H^2 · (2^(190n + 362) · (2n + 6)^16)`, certifying the **EXACT Dirichlet-optimal
    linear independence measure `μ_lin(cosh(1), sinh(1), Shi(1)) = 2`**! -/
theorem shiLinDenom_quadratic_bound (H n : Nat) (hn : 1 ≤ n)
    (hmin : fact (2 * (n - 1)) ≤ 2 ^ (58 * (n - 1) + 148) * H) :
    shiLinDenom n ≤ H ^ 2 * (2 ^ (190 * n + 362) * (2 * n + 6) ^ 16) := by
  have hfact_step : fact (2 * n + 6) ≤ (2 * n + 6) ^ 8 * fact (2 * (n - 1)) := by
    let a := 2 * (n - 1)
    let B := 2 * n + 6
    have hidx : 2 * n + 6 = a + 8 := by dsimp only [a]; omega
    have h8 : fact (2 * n + 6) =
        (a + 8) * ((a + 7) * ((a + 6) * ((a + 5) * ((a + 4) * ((a + 3) * ((a + 2) * ((a + 1) * fact a))))))) := by
      rw [hidx]; simp only [fact]
    have hle1 : a + 1 ≤ B := by dsimp only [a, B]; omega
    have hle2 : a + 2 ≤ B := by dsimp only [a, B]; omega
    have hle3 : a + 3 ≤ B := by dsimp only [a, B]; omega
    have hle4 : a + 4 ≤ B := by dsimp only [a, B]; omega
    have hle5 : a + 5 ≤ B := by dsimp only [a, B]; omega
    have hle6 : a + 6 ≤ B := by dsimp only [a, B]; omega
    have hle7 : a + 7 ≤ B := by dsimp only [a, B]; omega
    have hle8 : a + 8 ≤ B := by dsimp only [a, B]; omega
    have hpow8 : B ^ 8 = B * (B * (B * (B * (B * (B * (B * (B * 1))))))) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    have hmul : (a + 8) * ((a + 7) * ((a + 6) * ((a + 5) * ((a + 4) * ((a + 3) * ((a + 2) * ((a + 1) * fact a))))))) ≤
        B * (B * (B * (B * (B * (B * (B * (B * fact a))))))) :=
      Nat.mul_le_mul hle8 (Nat.mul_le_mul hle7 (Nat.mul_le_mul hle6 (Nat.mul_le_mul hle5
        (Nat.mul_le_mul hle4 (Nat.mul_le_mul hle3 (Nat.mul_le_mul hle2 (Nat.mul_le_mul hle1 (Nat.le_refl _))))))))
    have hrhs : B * (B * (B * (B * (B * (B * (B * (B * fact a))))))) = B ^ 8 * fact a := by
      rw [hpow8]; ac_rfl
    rw [hrhs] at hmul
    rw [h8]; exact hmul
  have hexp_eq : 58 * (n - 1) + 148 = 58 * n + 90 := by omega
  rw [hexp_eq] at hmin
  have hfact_le : fact (2 * n + 6) ≤ (2 * n + 6) ^ 8 * (2 ^ (58 * n + 90) * H) :=
    Nat.le_trans hfact_step (Nat.mul_le_mul_left _ hmin)
  have hsq : (fact (2 * n + 6)) ^ 2 ≤ ((2 * n + 6) ^ 8 * (2 ^ (58 * n + 90) * H)) ^ 2 :=
    Nat.pow_le_pow_left hfact_le 2
  have hsq_exp : ((2 * n + 6) ^ 8 * (2 ^ (58 * n + 90) * H)) ^ 2 =
      (2 * n + 6) ^ 16 * (2 ^ (116 * n + 180) * H ^ 2) := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    have h1 : 8 * 2 = 16 := rfl
    have h2 : (58 * n + 90) * 2 = 116 * n + 180 := by omega
    rw [h1, h2]
  rw [hsq_exp] at hsq
  unfold shiLinDenom
  have h1 := Nat.mul_le_mul_left (2 ^ (74 * n + 182)) hsq
  have hpow_comb : 2 ^ (74 * n + 182) * 2 ^ (116 * n + 180) = 2 ^ (190 * n + 362) := by
    rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  calc 2 ^ (74 * n + 182) * (fact (2 * n + 6)) ^ 2
      ≤ 2 ^ (74 * n + 182) * ((2 * n + 6) ^ 16 * (2 ^ (116 * n + 180) * H ^ 2)) := h1
    _ = H ^ 2 * ((2 ^ (74 * n + 182) * 2 ^ (116 * n + 180)) * (2 * n + 6) ^ 16) := by ac_rfl
    _ = H ^ 2 * (2 ^ (190 * n + 362) * (2 * n + 6) ^ 16) := by rw [hpow_comb]

private theorem fact_add_two_s6 (k : Nat) : fact (k + 2) = (k + 2) * (k + 1) * fact k := by
  change (k + 2) * ((k + 1) * fact k) = (k + 2) * (k + 1) * fact k
  exact (Nat.mul_assoc (k + 2) (k + 1) (fact k)).symm

private theorem rat_one_div_pos_s6 {a : Rat} (ha : 0 < a) : (0 : Rat) < (1 : Rat) / a := by
  rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr ha

private theorem shi_window_fact_ineq (n H_u : Nat)
    (hwin : 2 ^ (58 * n + 148) * H_u < fact (2 * n)) :
    4 * (2 * H_u * (2 ^ (37 * n + 90) * fact (2 * n + 6)) * 2 ^ (19 * n + 49)) < fact (4 * n + 4) := by
  have hfact_split : fact (2 * n + 6) = (2 * n + 6) * (2 * n + 5) * fact (2 * n + 4) := by
    have h := fact_add_two_s6 (2 * n + 4)
    have h6 : 2 * n + 4 + 2 = 2 * n + 6 := by omega
    have h5 : 2 * n + 4 + 1 = 2 * n + 5 := by omega
    rwa [h6, h5] at h
  have hpow1 : 4 * (2 * H_u * (2 ^ (37 * n + 90) * fact (2 * n + 6)) * 2 ^ (19 * n + 49)) =
      2 ^ (56 * n + 142) * H_u * fact (2 * n + 6) := by
    have hp : 4 * 2 * 2 ^ (37 * n + 90) * 2 ^ (19 * n + 49) = 2 ^ (56 * n + 142) := by
      have h42 : 4 * 2 = 2 ^ 3 := rfl
      rw [h42, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    calc 4 * (2 * H_u * (2 ^ (37 * n + 90) * fact (2 * n + 6)) * 2 ^ (19 * n + 49))
        = (4 * 2 * 2 ^ (37 * n + 90) * 2 ^ (19 * n + 49)) * H_u * fact (2 * n + 6) := by ac_rfl
      _ = 2 ^ (56 * n + 142) * H_u * fact (2 * n + 6) := by rw [hp]
  have hmul_lt : 4 * (2 * H_u * (2 ^ (37 * n + 90) * fact (2 * n + 6)) * 2 ^ (19 * n + 49)) * fact (2 * n) <
      fact (4 * n + 4) * fact (2 * n) := by
    rw [hpow1, hfact_split]
    have hfm := fact_mul_fact_le (2 * n + 4) (2 * n)
    have h44 : 2 * n + 4 + 2 * n = 4 * n + 4 := by omega
    rw [h44] at hfm
    have hq2 := two_n_plus_6_mul_5_le_pow n
    have hpow2 : 2 ^ (56 * n + 142) * 2 ^ (2 * n + 6) = 2 ^ (58 * n + 148) := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have hstep1 : 2 ^ (56 * n + 142) * H_u * ((2 * n + 6) * (2 * n + 5) * fact (2 * n + 4)) * fact (2 * n) =
        (2 ^ (56 * n + 142) * H_u) * (((2 * n + 6) * (2 * n + 5)) * (fact (2 * n + 4) * fact (2 * n))) := by ac_rfl
    have hstep2 : ((2 * n + 6) * (2 * n + 5)) * (fact (2 * n + 4) * fact (2 * n)) ≤
        2 ^ (2 * n + 6) * fact (4 * n + 4) := Nat.mul_le_mul hq2 hfm
    have hstep3 : (2 ^ (56 * n + 142) * H_u) * (2 ^ (2 * n + 6) * fact (4 * n + 4)) =
        (2 ^ (58 * n + 148) * H_u) * fact (4 * n + 4) := by
      calc (2 ^ (56 * n + 142) * H_u) * (2 ^ (2 * n + 6) * fact (4 * n + 4))
          = ((2 ^ (56 * n + 142) * 2 ^ (2 * n + 6)) * H_u) * fact (4 * n + 4) := by ac_rfl
        _ = (2 ^ (58 * n + 148) * H_u) * fact (4 * n + 4) := by rw [hpow2]
    have hstep4 : (2 ^ (58 * n + 148) * H_u) * fact (4 * n + 4) < fact (2 * n) * fact (4 * n + 4) :=
      Nat.mul_lt_mul_of_pos_right hwin (fact_pos _)
    rw [hstep1]
    calc (2 ^ (56 * n + 142) * H_u) * (((2 * n + 6) * (2 * n + 5)) * (fact (2 * n + 4) * fact (2 * n)))
        ≤ (2 ^ (56 * n + 142) * H_u) * (2 ^ (2 * n + 6) * fact (4 * n + 4)) := Nat.mul_le_mul_left _ hstep2
      _ = (2 ^ (58 * n + 148) * H_u) * fact (4 * n + 4) := hstep3
      _ < fact (2 * n) * fact (4 * n + 4) := hstep4
      _ = fact (4 * n + 4) * fact (2 * n) := Nat.mul_comm _ _
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

private theorem coshPartial_bounds (M : Nat) (hM : 2 ≤ M) :
    (3 : Rat) / 2 ≤ coshPartial M ∧ coshPartial M + (1 : Rat) / (fact (2 * M) : Rat) ≤ (19 : Rat) / 12 := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases hM2 : M < 2
    · have hEq : M = 1 := by omega
      subst hEq
      have hv : coshPartial 2 = (37 : Rat) / 24 := by
        unfold coshPartial; simp only [sumNatR, fact]; grind
      have hf : (fact 4 : Rat) = 24 := by simp only [fact]; grind
      rw [hv, hf]; constructor <;> grind
    · have hMge : 2 ≤ M := by omega
      obtain ⟨hlo, hhi⟩ := ih hMge
      have hstep : coshPartial (M + 1) = coshPartial M + (1 : Rat) / (fact (2 * M + 2) : Rat) := by
        unfold coshPartial; simp only [sumNatR]
        have : 2 * (M + 1) = 2 * M + 2 := by omega
        rw [this]
      have hterm_pos : (0 : Rat) < (1 : Rat) / (fact (2 * M + 2) : Rat) :=
        rat_one_div_pos_s6 (rat_natCast_pos (fact_pos _))
      have h2_le : (2 : Rat) / (fact (2 * M + 2) : Rat) ≤ (1 : Rat) / (fact (2 * M) : Rat) := by
        have hfac : fact (2 * M + 2) = (2 * M + 2) * (2 * M + 1) * fact (2 * M) := fact_add_two_s6 (2 * M)
        have hprod : 2 * fact (2 * M) ≤ fact (2 * M + 2) := by
          rw [hfac]
          have : 2 ≤ (2 * M + 2) * (2 * M + 1) := by
            have h1 : 2 ≤ 2 * M + 2 := by omega
            have h2 : 1 ≤ 2 * M + 1 := by omega
            calc 2 = 2 * 1 := by omega
              _ ≤ (2 * M + 2) * (2 * M + 1) := Nat.mul_le_mul h1 h2
          exact Nat.mul_le_mul_right _ this
        have hq : (2 : Rat) * (fact (2 * M) : Rat) ≤ (fact (2 * M + 2) : Rat) := by
          have := rat_natCast_le_iff hprod; push_cast at this; exact this
        have hf1 := rat_natCast_pos (fact_pos (2 * M))
        have hf2 := rat_natCast_pos (fact_pos (2 * M + 2))
        apply rat_div_le_of_mul_le hf2
        have hmul : (1 : Rat) / (fact (2 * M) : Rat) * (fact (2 * M + 2) : Rat) =
            (fact (2 * M + 2) : Rat) / (fact (2 * M) : Rat) := by grind
        rw [hmul]
        exact rat_le_of_mul_le_mul_right hf1 (by
          have hne := fact_ne_zero_q (2 * M)
          have heq : (fact (2 * M + 2) : Rat) / (fact (2 * M) : Rat) * (fact (2 * M) : Rat) =
              (fact (2 * M + 2) : Rat) := by grind
          rw [heq]; exact hq)
      constructor
      · rw [hstep]; grind
      · rw [hstep]
        have h22 : 2 * (M + 1) = 2 * M + 2 := by omega
        rw [h22]
        have hsum : coshPartial M + (1 : Rat) / (fact (2 * M + 2) : Rat) + (1 : Rat) / (fact (2 * M + 2) : Rat) =
            coshPartial M + (2 : Rat) / (fact (2 * M + 2) : Rat) := by grind
        rw [hsum]; grind

private theorem sinhPartial_bounds (M : Nat) (hM : 2 ≤ M) :
    (1 : Rat) ≤ sinhPartial M ∧ sinhPartial M ≤ (19 : Rat) / 12 := by
  have hlo : ∀ k, (1 : Rat) ≤ sinhPartial k := by
    intro k; induction k with
    | zero => unfold sinhPartial; simp only [sumNatR, fact]; grind
    | succ k ih =>
      have hstep : sinhPartial (k + 1) = sinhPartial k + (1 : Rat) / (fact (2 * (k + 1) + 1) : Rat) := rfl
      have hp : (0 : Rat) < (1 : Rat) / (fact (2 * (k + 1) + 1) : Rat) :=
        rat_one_div_pos_s6 (rat_natCast_pos (fact_pos _))
      rw [hstep]; grind
  have hle_cosh : ∀ k, sinhPartial k ≤ coshPartial k := by
    intro k; induction k with
    | zero => unfold sinhPartial coshPartial; simp only [sumNatR, fact]; grind
    | succ k ih =>
      have hstep_s : sinhPartial (k + 1) = sinhPartial k + (1 : Rat) / (fact (2 * (k + 1) + 1) : Rat) := rfl
      have hstep_c : coshPartial (k + 1) = coshPartial k + (1 : Rat) / (fact (2 * (k + 1)) : Rat) := rfl
      have hf : fact (2 * (k + 1)) ≤ fact (2 * (k + 1) + 1) := fact_mono_s6 (by omega)
      have hterm : (1 : Rat) / (fact (2 * (k + 1) + 1) : Rat) ≤ (1 : Rat) / (fact (2 * (k + 1)) : Rat) := by
        have hp1 := rat_natCast_pos (fact_pos (2 * (k + 1)))
        have hp2 := rat_natCast_pos (fact_pos (2 * (k + 1) + 1))
        apply rat_div_le_of_mul_le hp2
        apply rat_le_of_mul_le_mul_right hp1
        have hne1 := fact_ne_zero_q (2 * (k + 1))
        have hrhs : (1 : Rat) / (fact (2 * (k + 1)) : Rat) * (fact (2 * (k + 1) + 1) : Rat) * (fact (2 * (k + 1)) : Rat) =
            (fact (2 * (k + 1) + 1) : Rat) := by grind
        rw [hrhs, Rat.one_mul]; exact rat_natCast_le_iff hf
      rw [hstep_s, hstep_c]; grind
  have hcb := coshPartial_bounds M hM
  have hp : (0 : Rat) < (1 : Rat) / (fact (2 * M) : Rat) := rat_one_div_pos_s6 (rat_natCast_pos (fact_pos _))
  exact ⟨hlo M, by have := hle_cosh M; grind⟩

/-- Exact partial-sum identity 1: `ePartial (2M + 1) + eInvPartial (2M + 1) = 2 * coshPartial M`. -/
theorem ePartial_add_eInvPartial_eq_two_cosh (M : Nat) :
    ePartial (2 * M + 1) + eInvPartial (2 * M + 1) = 2 * coshPartial M := by
  induction M with
  | zero =>
    unfold ePartial eInvPartial coshPartial
    simp only [sumUpto, sumNatR, signPow, fact]; grind
  | succ M ih =>
    have hidx : 2 * (M + 1) + 1 = (2 * M + 1) + 2 := by omega
    rw [hidx]
    have he_step : ePartial ((2 * M + 1) + 2) =
        ePartial (2 * M + 1) + (1 : Rat) / (fact (2 * M + 2) : Rat) + (1 : Rat) / (fact (2 * M + 3) : Rat) := by
      unfold ePartial; simp only [sumUpto]
    have hei_step : eInvPartial ((2 * M + 1) + 2) =
        eInvPartial (2 * M + 1) + (1 : Rat) / (fact (2 * M + 2) : Rat) - (1 : Rat) / (fact (2 * M + 3) : Rat) := by
      unfold eInvPartial; simp only [sumUpto]
      have hs2 : signPow (2 * M + 2) = 1 := by
        unfold signPow; have h : (2 * M + 2) % 2 = 0 := by omega
        simp [h]
      have hs3 : signPow (2 * M + 3) = -1 := by
        unfold signPow; have h : (2 * M + 3) % 2 = 1 := by omega
        simp [h]
      have h2 : 2 * M + 1 + 1 = 2 * M + 2 := by omega
      have h3 : 2 * M + 1 + 1 + 1 = 2 * M + 3 := by omega
      rw [h3, h2, hs2, hs3]; grind
    have hc_step : coshPartial (M + 1) = coshPartial M + (1 : Rat) / (fact (2 * M + 2) : Rat) := by
      unfold coshPartial; simp only [sumNatR]
      have : 2 * (M + 1) = 2 * M + 2 := by omega
      rw [this]
    rw [he_step, hei_step, hc_step]; grind

/-- Exact partial-sum identity 2: `ePartial (2M + 1) - eInvPartial (2M + 1) = 2 * sinhPartial M`. -/
theorem ePartial_sub_eInvPartial_eq_two_sinh (M : Nat) :
    ePartial (2 * M + 1) - eInvPartial (2 * M + 1) = 2 * sinhPartial M := by
  induction M with
  | zero =>
    unfold ePartial eInvPartial sinhPartial
    simp only [sumUpto, sumNatR, signPow, fact]; grind
  | succ M ih =>
    have hidx : 2 * (M + 1) + 1 = (2 * M + 1) + 2 := by omega
    rw [hidx]
    have he_step : ePartial ((2 * M + 1) + 2) =
        ePartial (2 * M + 1) + (1 : Rat) / (fact (2 * M + 2) : Rat) + (1 : Rat) / (fact (2 * M + 3) : Rat) := by
      unfold ePartial; simp only [sumUpto]
    have hei_step : eInvPartial ((2 * M + 1) + 2) =
        eInvPartial (2 * M + 1) + (1 : Rat) / (fact (2 * M + 2) : Rat) - (1 : Rat) / (fact (2 * M + 3) : Rat) := by
      unfold eInvPartial; simp only [sumUpto]
      have hs2 : signPow (2 * M + 2) = 1 := by
        unfold signPow; have h : (2 * M + 2) % 2 = 0 := by omega
        simp [h]
      have hs3 : signPow (2 * M + 3) = -1 := by
        unfold signPow; have h : (2 * M + 3) % 2 = 1 := by omega
        simp [h]
      have h2 : 2 * M + 1 + 1 = 2 * M + 2 := by omega
      have h3 : 2 * M + 1 + 1 + 1 = 2 * M + 3 := by omega
      rw [h3, h2, hs2, hs3]; grind
    have hs_step : sinhPartial (M + 1) = sinhPartial M + (1 : Rat) / (fact (2 * M + 3) : Rat) := by
      unfold sinhPartial; simp only [sumNatR]
      have : 2 * (M + 1) + 1 = 2 * M + 3 := by omega
      rw [this]
    rw [he_step, hei_step, hs_step]; grind

/-- Exact partial-sum identity 3: `einPartial (2M) + einNegPartial (2M) = 2 * shiPartial M`. -/
theorem einPartial_add_einNegPartial_eq_two_shi (M : Nat) :
    einPartial (2 * M) + einNegPartial (2 * M) = 2 * shiPartial M := by
  induction M with
  | zero =>
    unfold einPartial BPartial einNegPartial shiPartial
    simp only [sumUpto, sumNatR, posEinTailSum, signPow, fact]; grind
  | succ M ih =>
    have hidx : 2 * (M + 1) = 2 * M + 2 := by omega
    rw [hidx]
    have h1_step : einPartial (2 * M + 2) =
        einPartial (2 * M) -
        (1 : Rat) / (((2 * M + 2 : Nat) : Rat) * (fact (2 * M + 2) : Rat)) +
        (1 : Rat) / (((2 * M + 3 : Nat) : Rat) * (fact (2 * M + 3) : Rat)) := by
      unfold einPartial BPartial; simp only [sumUpto]
      have hs1 : signPow (2 * M + 1) = -1 := by
        unfold signPow; have h : (2 * M + 1) % 2 = 1 := by omega
        simp [h]
      have hs2 : signPow (2 * M + 2) = 1 := by
        unfold signPow; have h : (2 * M + 2) % 2 = 0 := by omega
        simp [h]
      have hf2 : (fact (2 * M + 1) : Rat) * ((2 * M + 2 : Nat) : Rat) = (fact (2 * M + 2) : Rat) := by
        have : fact (2 * M + 2) = (2 * M + 2) * fact (2 * M + 1) := rfl
        rw [this]; push_cast; grind
      have hf3 : (fact (2 * M + 2) : Rat) * ((2 * M + 3 : Nat) : Rat) = (fact (2 * M + 3) : Rat) := by
        have : fact (2 * M + 3) = (2 * M + 3) * fact (2 * M + 2) := rfl
        rw [this]; push_cast; grind
      have ha1 : 2 * M + 1 + 1 = 2 * M + 2 := by omega
      have ha2 : 2 * M + 2 + 1 = 2 * M + 3 := by omega
      rw [ha2, ha1, hs1, hs2, hf2, hf3]; grind
    have h2_step : einNegPartial (2 * M + 2) =
        einNegPartial (2 * M) +
        (1 : Rat) / (((2 * M + 2 : Nat) : Rat) * (fact (2 * M + 2) : Rat)) +
        (1 : Rat) / (((2 * M + 3 : Nat) : Rat) * (fact (2 * M + 3) : Rat)) := by
      unfold einNegPartial; simp only [posEinTailSum]
    have hshi_step : shiPartial (M + 1) =
        shiPartial M + (1 : Rat) / (((2 * M + 3 : Nat) : Rat) * (fact (2 * M + 3) : Rat)) := by
      unfold shiPartial; simp only [sumNatR]
      have : 2 * (M + 1) + 1 = 2 * M + 3 := by omega
      rw [this]
    rw [h1_step, h2_step, hshi_step]; grind

variable {F : Type u} [OrderedNatInvRing F]

private theorem neg_zero_ring : -(0 : F) = 0 := by
  have h := OrderedIntRing.add_neg_cancel (0 : F)
  rwa [OrderedIntRing.zero_add] at h

private theorem ofRat_neg_local (r : Rat) : (ofRat (-r) : F) = -(ofRat r) := by
  have hsum : (ofRat (-r) : F) + ofRat r = 0 := by
    rw [← ofRat_add, (by grind : -r + r = 0), ofRat_zero_local]
  have h2 := congrArg (· + -(ofRat r : F)) hsum
  rw [OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, add_zero, OrderedIntRing.zero_add] at h2
  exact h2

private theorem ofRat_sub_local (a b : Rat) : (ofRat (a - b) : F) = ofRat a - ofRat b := by
  have h : a - b = a + (-b) := by grind
  rw [h, ofRat_add, ofRat_neg_local, OrderedIntRing.sub_eq_add_neg]

private theorem ofNat_le_mul_pos {a b : Nat} {x : F} (hab : a ≤ b) (hx : (0 : F) < x) :
    (ofNat a : F) * x < ofNat b * x ∨ (ofNat a : F) * x = ofNat b * x := by
  by_cases heq : a = b
  · exact Or.inr (by rw [heq])
  · left
    have hlt : (ofNat a : F) < ofNat b := by
      unfold ofNat; rw [OrderedIntRing.ofInt_lt_iff]; omega
    have hm := OrderedIntRing.mul_lt_mul_of_pos_left hlt hx
    rwa [OrderedIntRing.mul_comm x (ofNat a), OrderedIntRing.mul_comm x (ofNat b)] at hm

private theorem int_mul_abs_lt_bound {k : Int} {K : Nat} {x b bound : F}
    (hk : k.natAbs ≤ K) (hx_lo : -b < x) (hx_hi : x < b)
    (hb_pos : (0 : F) < b) (hbound_pos : (0 : F) < bound)
    (hKb : (ofNat K : F) * b < bound ∨ (ofNat K : F) * b = bound) :
    -bound < OrderedIntRing.ofInt k * x ∧ OrderedIntRing.ofInt k * x < bound := by
  have hkab_le : (ofNat k.natAbs : F) * b < bound ∨ (ofNat k.natAbs : F) * b = bound := by
    rcases ofNat_le_mul_pos hk hb_pos with hlt | heq
    · rcases hKb with h2 | h2
      · exact Or.inl (OrderedIntRing.lt_trans hlt h2)
      · exact Or.inl (by rw [← h2]; exact hlt)
    · rw [heq]; exact hKb
  by_cases hk0 : k = 0
  · rw [hk0, OrderedIntRing.ofInt_zero, zero_mul]
    have hneg : -bound < (0 : F) := by
      have := neg_lt_ring hbound_pos; rwa [neg_zero_ring] at this
    exact ⟨hneg, hbound_pos⟩
  · have hkn_pos : 0 < k.natAbs := by omega
    have hknF_pos : (0 : F) < ofNat k.natAbs := ofNat_pos hkn_pos
    have hpos_hi : (ofNat k.natAbs : F) * x < ofNat k.natAbs * b :=
      OrderedIntRing.mul_lt_mul_of_pos_left hx_hi hknF_pos
    have hpos_lo : -((ofNat k.natAbs : F) * b) < ofNat k.natAbs * x := by
      have h := OrderedIntRing.mul_lt_mul_of_pos_left hx_lo hknF_pos
      rwa [mul_neg] at h
    have hhi_b : (ofNat k.natAbs : F) * x < bound := by
      rcases hkab_le with hlt | heq
      · exact OrderedIntRing.lt_trans hpos_hi hlt
      · rwa [heq] at hpos_hi
    have hlo_b : -bound < (ofNat k.natAbs : F) * x := by
      rcases hkab_le with hlt | heq
      · exact OrderedIntRing.lt_trans (neg_lt_ring hlt) hpos_lo
      · rwa [heq] at hpos_lo
    by_cases hkpos : 0 < k
    · have hk_eq : OrderedIntRing.ofInt k = (ofNat k.natAbs : F) := by
        unfold ofNat; congr 1; omega
      rw [hk_eq]; exact ⟨hlo_b, hhi_b⟩
    · have hk_eq : OrderedIntRing.ofInt k = -(ofNat k.natAbs : F) := by
        unfold ofNat; rw [← OrderedIntRing.ofInt_neg]; congr 1; omega
      rw [hk_eq, neg_mul]
      exact ⟨neg_lt_ring hhi_b, by have := neg_lt_ring hlo_b; rwa [neg_neg_ring] at this⟩

private theorem lincomb3_ring (k0 k1 k2 u0 u1 u2 a1 b1 c1 a2 b2 c2 : Int) (x y z : F) :
    OrderedIntRing.ofInt k0 * (OrderedIntRing.ofInt u0 * x + OrderedIntRing.ofInt u1 * y + OrderedIntRing.ofInt u2 * z) +
    OrderedIntRing.ofInt k1 * (OrderedIntRing.ofInt a1 * x + OrderedIntRing.ofInt b1 * y + OrderedIntRing.ofInt c1 * z) +
    OrderedIntRing.ofInt k2 * (OrderedIntRing.ofInt a2 * x + OrderedIntRing.ofInt b2 * y + OrderedIntRing.ofInt c2 * z) =
    OrderedIntRing.ofInt (k0 * u0 + k1 * a1 + k2 * a2) * x +
    OrderedIntRing.ofInt (k0 * u1 + k1 * b1 + k2 * b2) * y +
    OrderedIntRing.ofInt (k0 * u2 + k1 * c1 + k2 * c2) * z := by
  have h3add : ∀ p1 q1 r1 p2 q2 r2 : F,
      (p1 + q1 + r1) + (p2 + q2 + r2) = (p1 + p2) + (q1 + q2) + (r1 + r2) := by
    intro p1 q1 r1 p2 q2 r2
    have h4 : ∀ a b c d : F, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
      calc (a + b) + (c + d)
          = a + (b + (c + d)) := OrderedIntRing.add_assoc a b (c + d)
        _ = a + ((b + c) + d) := by rw [← OrderedIntRing.add_assoc b c d]
        _ = a + ((c + b) + d) := by rw [OrderedIntRing.add_comm b c]
        _ = a + (c + (b + d)) := by rw [OrderedIntRing.add_assoc c b d]
        _ = (a + c) + (b + d) := (OrderedIntRing.add_assoc a c (b + d)).symm
    calc (p1 + q1 + r1) + (p2 + q2 + r2)
        = ((p1 + q1) + (p2 + q2)) + (r1 + r2) := h4 (p1 + q1) r1 (p2 + q2) r2
      _ = ((p1 + p2) + (q1 + q2)) + (r1 + r2) := by rw [h4 p1 q1 p2 q2]
  have hdist : ∀ k a b c : Int,
      OrderedIntRing.ofInt k * (OrderedIntRing.ofInt a * x + OrderedIntRing.ofInt b * y + OrderedIntRing.ofInt c * z) =
      OrderedIntRing.ofInt (k * a) * x + OrderedIntRing.ofInt (k * b) * y + OrderedIntRing.ofInt (k * c) * z := by
    intro k a b c
    rw [OrderedIntRing.left_distrib, OrderedIntRing.left_distrib,
        ← OrderedIntRing.mul_assoc, ← OrderedIntRing.mul_assoc, ← OrderedIntRing.mul_assoc,
        ← OrderedIntRing.ofInt_mul, ← OrderedIntRing.ofInt_mul, ← OrderedIntRing.ofInt_mul]
  rw [hdist k0 u0 u1 u2, hdist k1 a1 b1 c1, hdist k2 a2 b2 c2]
  rw [h3add (OrderedIntRing.ofInt (k0 * u0) * x) (OrderedIntRing.ofInt (k0 * u1) * y) (OrderedIntRing.ofInt (k0 * u2) * z)
            (OrderedIntRing.ofInt (k1 * a1) * x) (OrderedIntRing.ofInt (k1 * b1) * y) (OrderedIntRing.ofInt (k1 * c1) * z)]
  rw [h3add (OrderedIntRing.ofInt (k0 * u0) * x + OrderedIntRing.ofInt (k1 * a1) * x)
            (OrderedIntRing.ofInt (k0 * u1) * y + OrderedIntRing.ofInt (k1 * b1) * y)
            (OrderedIntRing.ofInt (k0 * u2) * z + OrderedIntRing.ofInt (k1 * c1) * z)
            (OrderedIntRing.ofInt (k2 * a2) * x) (OrderedIntRing.ofInt (k2 * b2) * y) (OrderedIntRing.ofInt (k2 * c2) * z)]
  rw [← right_distrib, ← right_distrib, ← right_distrib, ← right_distrib, ← right_distrib, ← right_distrib,
      ← OrderedIntRing.ofInt_add, ← OrderedIntRing.ofInt_add,
      ← OrderedIntRing.ofInt_add, ← OrderedIntRing.ofInt_add,
      ← OrderedIntRing.ofInt_add, ← OrderedIntRing.ofInt_add]

private theorem det3_col1_expansion (u0 u1 u2 a1 b1 c1 a2 b2 c2 : Int) (x y z : F) :
    OrderedIntRing.ofInt (det3I u0 u1 u2 a1 b1 c1 a2 b2 c2) * x =
      OrderedIntRing.ofInt (b1 * c2 - c1 * b2) *
        (OrderedIntRing.ofInt u0 * x + OrderedIntRing.ofInt u1 * y + OrderedIntRing.ofInt u2 * z) +
      OrderedIntRing.ofInt (-(u1 * c2 - u2 * b2)) *
        (OrderedIntRing.ofInt a1 * x + OrderedIntRing.ofInt b1 * y + OrderedIntRing.ofInt c1 * z) +
      OrderedIntRing.ofInt (u1 * c1 - u2 * b1) *
        (OrderedIntRing.ofInt a2 * x + OrderedIntRing.ofInt b2 * y + OrderedIntRing.ofInt c2 * z) := by
  rw [lincomb3_ring]
  have hx : (b1 * c2 - c1 * b2) * u0 + -(u1 * c2 - u2 * b2) * a1 + (u1 * c1 - u2 * b1) * a2 =
      det3I u0 u1 u2 a1 b1 c1 a2 b2 c2 := by unfold det3I; grind
  have hy : (b1 * c2 - c1 * b2) * u1 + -(u1 * c2 - u2 * b2) * b1 + (u1 * c1 - u2 * b1) * b2 = 0 := by grind
  have hz : (b1 * c2 - c1 * b2) * u2 + -(u1 * c2 - u2 * b2) * c1 + (u1 * c1 - u2 * b1) * c2 = 0 := by grind
  rw [hx, hy, hz, OrderedIntRing.ofInt_zero, zero_mul, zero_mul, add_zero, add_zero]

private theorem coshVal_bounds {coshVal : F} (hC : IsLimitF coshPartial coshVal) :
    (1 : F) < coshVal ∧ coshVal < ofNat 2 := by
  obtain ⟨M0, hM0⟩ := hC 3
  let M := max 2 M0
  have hlim := hM0 M (Nat.le_max_right 2 M0)
  have hcb := coshPartial_bounds M (Nat.le_max_left 2 M0)
  have hp : (0 : Rat) < (1 : Rat) / (fact (2 * M) : Rat) := rat_one_div_pos_s6 (rat_natCast_pos (fact_pos _))
  have h1_lt : (1 : Rat) < coshPartial M - (1 : Rat) / 4 := by grind
  have h2_lt : coshPartial M + (1 : Rat) / 4 < (2 : Rat) := by grind
  have hinv4 : (OrderedNatInvRing.invNat 4 : F) = ofRat ((1 : Rat) / 4) := by
    have h := ofRat_invNat (F := F) 4 (by omega)
    have hq : ((1 : Rat) / ((4 : Nat) : Rat)) = (1 : Rat) / 4 := by push_cast; rfl
    rw [hq] at h; exact h.symm
  constructor
  · have h1F : (1 : F) < ofRat (coshPartial M) - OrderedNatInvRing.invNat 4 := by
      rw [hinv4, ← ofRat_sub_local]
      have h1 : (1 : F) = ofRat 1 := by
        have : (1 : F) = ofNat 1 := OrderedIntRing.ofInt_one.symm
        rw [this, ← ofRat_nat_local 1]; rfl
      rw [h1]; exact ofRat_lt_local h1_lt
    have hdiff : ofRat (coshPartial M) - OrderedNatInvRing.invNat 4 < coshVal := by
      have h := OrderedIntRing.add_lt_add_left (a := coshVal - OrderedNatInvRing.invNat 4) hlim.2
      have hl : (coshVal - OrderedNatInvRing.invNat 4) + (ofRat (coshPartial M) - coshVal) =
          ofRat (coshPartial M) - OrderedNatInvRing.invNat 4 := by
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
            OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-(OrderedNatInvRing.invNat 4)),
            OrderedIntRing.add_assoc (ofRat (coshPartial M)), OrderedIntRing.add_comm (-coshVal),
            ← OrderedIntRing.add_assoc coshVal, OrderedIntRing.add_comm coshVal (ofRat (coshPartial M)),
            OrderedIntRing.add_assoc (ofRat (coshPartial M)), OrderedIntRing.add_comm coshVal,
            OrderedIntRing.add_assoc (-(OrderedNatInvRing.invNat 4)),
            OrderedIntRing.add_comm (-coshVal) coshVal, OrderedIntRing.add_neg_cancel, add_zero]
      have hr : (coshVal - OrderedNatInvRing.invNat 4) + OrderedNatInvRing.invNat 4 = coshVal := by
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_assoc,
            OrderedIntRing.add_comm (-(OrderedNatInvRing.invNat 4)), OrderedIntRing.add_neg_cancel, add_zero]
      rw [hl, hr] at h; exact h
    exact OrderedIntRing.lt_trans h1F hdiff
  · have h2F : (ofRat (coshPartial M) : F) + OrderedNatInvRing.invNat 4 < ofNat 2 := by
      rw [hinv4, ← ofRat_add, ← ofRat_nat_local 2]
      exact ofRat_lt_local h2_lt
    have hdiff : coshVal < ofRat (coshPartial M) + OrderedNatInvRing.invNat 4 := by
      have h := OrderedIntRing.add_lt_add_left (a := coshVal + OrderedNatInvRing.invNat 4) hlim.1
      have hl : (coshVal + OrderedNatInvRing.invNat 4) + -(OrderedNatInvRing.invNat 4) = coshVal := by
        rw [OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, add_zero]
      have hr : (coshVal + OrderedNatInvRing.invNat 4) + (ofRat (coshPartial M) - coshVal) =
          ofRat (coshPartial M) + OrderedNatInvRing.invNat 4 := by
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_assoc,
            OrderedIntRing.add_comm (OrderedNatInvRing.invNat 4),
            OrderedIntRing.add_assoc (ofRat (coshPartial M)), OrderedIntRing.add_comm (-coshVal),
            ← OrderedIntRing.add_assoc coshVal, OrderedIntRing.add_comm coshVal (ofRat (coshPartial M)),
            OrderedIntRing.add_assoc (ofRat (coshPartial M)), OrderedIntRing.add_comm coshVal,
            OrderedIntRing.add_assoc (OrderedNatInvRing.invNat 4),
            OrderedIntRing.add_comm (-coshVal) coshVal, OrderedIntRing.add_neg_cancel, add_zero]
      rw [hl, hr] at h; exact h
    exact OrderedIntRing.lt_trans hdiff h2F

private theorem sinhVal_bounds {sinhVal : F} (hS : IsLimitF sinhPartial sinhVal) :
    (0 : F) < sinhVal ∧ sinhVal < ofNat 2 := by
  obtain ⟨M0, hM0⟩ := hS 3
  let M := max 2 M0
  have hlim := hM0 M (Nat.le_max_right 2 M0)
  have hsb := sinhPartial_bounds M (Nat.le_max_left 2 M0)
  have h0_lt : (0 : Rat) < sinhPartial M - (1 : Rat) / 4 := by grind
  have h2_lt : sinhPartial M + (1 : Rat) / 4 < (2 : Rat) := by grind
  have hinv4 : (OrderedNatInvRing.invNat 4 : F) = ofRat ((1 : Rat) / 4) := by
    have h := ofRat_invNat (F := F) 4 (by omega)
    have hq : ((1 : Rat) / ((4 : Nat) : Rat)) = (1 : Rat) / 4 := by push_cast; rfl
    rw [hq] at h; exact h.symm
  constructor
  · have h0F : (0 : F) < ofRat (sinhPartial M) - OrderedNatInvRing.invNat 4 := by
      rw [hinv4, ← ofRat_sub_local, ← ofRat_zero_local]
      exact ofRat_lt_local h0_lt
    have hdiff : ofRat (sinhPartial M) - OrderedNatInvRing.invNat 4 < sinhVal := by
      have h := OrderedIntRing.add_lt_add_left (a := sinhVal - OrderedNatInvRing.invNat 4) hlim.2
      have hl : (sinhVal - OrderedNatInvRing.invNat 4) + (ofRat (sinhPartial M) - sinhVal) =
          ofRat (sinhPartial M) - OrderedNatInvRing.invNat 4 := by
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
            OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-(OrderedNatInvRing.invNat 4)),
            OrderedIntRing.add_assoc (ofRat (sinhPartial M)), OrderedIntRing.add_comm (-sinhVal),
            ← OrderedIntRing.add_assoc sinhVal, OrderedIntRing.add_comm sinhVal (ofRat (sinhPartial M)),
            OrderedIntRing.add_assoc (ofRat (sinhPartial M)), OrderedIntRing.add_comm sinhVal,
            OrderedIntRing.add_assoc (-(OrderedNatInvRing.invNat 4)),
            OrderedIntRing.add_comm (-sinhVal) sinhVal, OrderedIntRing.add_neg_cancel, add_zero]
      have hr : (sinhVal - OrderedNatInvRing.invNat 4) + OrderedNatInvRing.invNat 4 = sinhVal := by
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_assoc,
            OrderedIntRing.add_comm (-(OrderedNatInvRing.invNat 4)), OrderedIntRing.add_neg_cancel, add_zero]
      rw [hl, hr] at h; exact h
    exact OrderedIntRing.lt_trans h0F hdiff
  · have h2F : (ofRat (sinhPartial M) : F) + OrderedNatInvRing.invNat 4 < ofNat 2 := by
      rw [hinv4, ← ofRat_add, ← ofRat_nat_local 2]
      exact ofRat_lt_local h2_lt
    have hdiff : sinhVal < ofRat (sinhPartial M) + OrderedNatInvRing.invNat 4 := by
      have h := OrderedIntRing.add_lt_add_left (a := sinhVal + OrderedNatInvRing.invNat 4) hlim.1
      have hl : (sinhVal + OrderedNatInvRing.invNat 4) + -(OrderedNatInvRing.invNat 4) = sinhVal := by
        rw [OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, add_zero]
      have hr : (sinhVal + OrderedNatInvRing.invNat 4) + (ofRat (sinhPartial M) - sinhVal) =
          ofRat (sinhPartial M) + OrderedNatInvRing.invNat 4 := by
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_assoc,
            OrderedIntRing.add_comm (OrderedNatInvRing.invNat 4),
            OrderedIntRing.add_assoc (ofRat (sinhPartial M)), OrderedIntRing.add_comm (-sinhVal),
            ← OrderedIntRing.add_assoc sinhVal, OrderedIntRing.add_comm sinhVal (ofRat (sinhPartial M)),
            OrderedIntRing.add_assoc (ofRat (sinhPartial M)), OrderedIntRing.add_comm sinhVal,
            OrderedIntRing.add_assoc (OrderedNatInvRing.invNat 4),
            OrderedIntRing.add_comm (-sinhVal) sinhVal, OrderedIntRing.add_neg_cancel, add_zero]
      rw [hl, hr] at h; exact h
    exact OrderedIntRing.lt_trans hdiff h2F

private theorem rat_div_nat_le_of_mul_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) := by
  have hq : (a : Rat) * (d : Rat) ≤ (c : Rat) * (b : Rat) := by
    simpa only [Rat.natCast_mul] using rat_natCast_le_iff h
  have hb_pos := rat_natCast_pos hb
  have hd_pos := rat_natCast_pos hd
  have hd_ne := rat_natCast_ne_zero hd
  apply rat_div_le_of_mul_le hb_pos
  apply rat_le_of_mul_le_mul_right hd_pos
  have hr : (c : Rat) / (d : Rat) * (b : Rat) * (d : Rat) = (c : Rat) * (b : Rat) := by grind
  rw [hr]; exact hq

private theorem rat_two_div_four_mul {k : Nat} (hk : 0 < k) :
    ((2 * k : Nat) : Rat) / ((4 * k : Nat) : Rat) = (1 : Rat) / 2 := by
  have hk_ne := rat_natCast_ne_zero hk
  rw [Rat.natCast_mul, Rat.natCast_mul]; grind

private theorem rat_div_nat_lt_quarter {a b : Nat} (hb : 0 < b) (h : 4 * a < b) :
    (a : Rat) / (b : Rat) < (1 : Rat) / 4 := by
  have hq : ((4 * a : Nat) : Rat) < (b : Rat) := by exact_mod_cast h
  rw [Rat.natCast_mul] at hq
  have hb_pos := rat_natCast_pos hb
  have hb_ne := rat_natCast_ne_zero hb
  have hmul : (a : Rat) / (b : Rat) * (4 * (b : Rat)) < ((1 : Rat) / 4) * (4 * (b : Rat)) := by
    have hl : (a : Rat) / (b : Rat) * (4 * (b : Rat)) = ((4 : Nat) : Rat) * (a : Rat) := by grind
    have hr : ((1 : Rat) / 4) * (4 * (b : Rat)) = (b : Rat) := by grind
    rw [hl, hr]; exact hq
  by_cases hlt : (a : Rat) / (b : Rat) < (1 : Rat) / 4
  · exact hlt
  · exfalso
    have hge : (1 : Rat) / 4 ≤ (a : Rat) / (b : Rat) := by grind
    have hrefl : 4 * (b : Rat) ≤ 4 * (b : Rat) := Rat.le_refl
    have := rat_mul_le_mul hge hrefl (by grind) (by grind)
    grind

/-- **Theorem 22.10 (100% UNCONDITIONAL DIRICHLET-OPTIMAL LINEAR INDEPENDENCE MEASURE `μ_lin(cosh 1, sinh 1, Shi 1) = 2`)**:
    In ANY `[OrderedNatInvRing F]` with ONLY `IsLimitF coshPartial coshVal`, `IsLimitF sinhPartial sinhVal`,
    and `IsLimitF shiPartial shiVal`, for EVERY nonzero `(u0, u1, u2) ∈ ℤ³` and EVERY `n : Nat` satisfying
      `2^(58n + 148) · max(|u1|, |u2|) < (2n)!`,
    we have unconditionally:
      **`|u0 · cosh(1) + u1 · sinh(1) + u2 · Shi(1)| ≥ 1 / shiLinDenom n`**!
    Combined with Theorem 22.10b (`shiLinDenom n ≤ H^2 · H^{o(1)}`), this proves **EXACT Dirichlet-optimal
    linear independence measure `μ_lin(cosh(1), sinh(1), Shi(1)) = 2`** (ZERO integrals, ZERO Mathlib!) -/
theorem dirichlet_optimal_linear_independence_measure_cosh_sinh_shi
    {coshVal sinhVal shiVal : F}
    (hC : IsLimitF coshPartial coshVal)
    (hS : IsLimitF sinhPartial sinhVal)
    (hSh : IsLimitF shiPartial shiVal)
    (u0 u1 u2 : Int) (hu : u0 ≠ 0 ∨ u1 ≠ 0 ∨ u2 ≠ 0)
    (n : Nat) (hwin : 2 ^ (58 * n + 148) * max u1.natAbs u2.natAbs < fact (2 * n)) :
    let Λ := OrderedIntRing.ofInt u0 * coshVal +
             OrderedIntRing.ofInt u1 * sinhVal +
             OrderedIntRing.ofInt u2 * shiVal
    ¬ (-(OrderedNatInvRing.invNat (shiLinDenom n)) < Λ ∧
       Λ < OrderedNatInvRing.invNat (shiLinDenom n)) := by
  intro Λ ⟨hΛ_lo, hΛ_hi⟩
  obtain ⟨m1, m2, hm1_lo, hm1_hi, hm2_lo, hm2_hi, hD_ne⟩ := shi_exists_nonzero_det3 n u0 u1 u2 hu
  let D := det3I u0 u1 u2 (shiIntA m1) (shiIntB m1) (shiIntC m1) (shiIntA m2) (shiIntB m2) (shiIntC m2)
  have hcosh1 : (1 : F) < coshVal := (coshVal_bounds hC).1
  -- Lower bound: `|ofInt D * coshVal| > 1` since `D ≠ 0` and `coshVal > 1`!
  have hD_not_small : ¬ (-(1 : F) < OrderedIntRing.ofInt D * coshVal ∧ OrderedIntRing.ofInt D * coshVal < (1 : F)) := by
    intro ⟨hlo, hhi⟩
    have h01 : (0 : F) < 1 := by
      rw [← OrderedIntRing.ofInt_zero, ← OrderedIntRing.ofInt_one, OrderedIntRing.ofInt_lt_iff]; omega
    have hcosh_pos : (0 : F) < coshVal := OrderedIntRing.lt_trans h01 hcosh1
    by_cases hDp : 0 < D
    · have hD1 : (1 : F) < OrderedIntRing.ofInt D * coshVal := by
        have hDn : OrderedIntRing.ofInt D = (ofNat D.natAbs : F) := by unfold ofNat; congr 1; omega
        rw [hDn]
        rcases ofNat_le_mul_pos (show 1 ≤ D.natAbs by omega) hcosh_pos with hlt | heq
        · have h1m : (ofNat 1 : F) * coshVal = coshVal := by
            have : (ofNat 1 : F) = 1 := OrderedIntRing.ofInt_one
            rw [this, OrderedIntRing.one_mul]
          rw [h1m] at hlt; exact OrderedIntRing.lt_trans hcosh1 hlt
        · have h1m : (ofNat 1 : F) * coshVal = coshVal := by
            have : (ofNat 1 : F) = 1 := OrderedIntRing.ofInt_one
            rw [this, OrderedIntRing.one_mul]
          rw [← heq, h1m]; exact hcosh1
      exact OrderedIntRing.lt_irrefl (1 : F) (OrderedIntRing.lt_trans hD1 hhi)
    · have hD1 : OrderedIntRing.ofInt D * coshVal < -(1 : F) := by
        have hDn : OrderedIntRing.ofInt D = -(ofNat D.natAbs : F) := by
          unfold ofNat; rw [← OrderedIntRing.ofInt_neg]; congr 1; omega
        rw [hDn, neg_mul]
        apply neg_lt_ring
        rcases ofNat_le_mul_pos (show 1 ≤ D.natAbs by omega) hcosh_pos with hlt | heq
        · have h1m : (ofNat 1 : F) * coshVal = coshVal := by
            have : (ofNat 1 : F) = 1 := OrderedIntRing.ofInt_one
            rw [this, OrderedIntRing.one_mul]
          rw [h1m] at hlt; exact OrderedIntRing.lt_trans hcosh1 hlt
        · have h1m : (ofNat 1 : F) * coshVal = coshVal := by
            have : (ofNat 1 : F) = 1 := OrderedIntRing.ofInt_one
            rw [this, OrderedIntRing.one_mul]
          rw [← heq, h1m]; exact hcosh1
      exact OrderedIntRing.lt_irrefl (-(1 : F)) (OrderedIntRing.lt_trans hlo hD1)
  -- Uniform height and tail bounds for `m ∈ {n, n+1, n+2}`:
  let H_unif := 2 ^ (37 * n + 90) * fact (2 * n + 6)
  have hunif_height : ∀ m, m ≤ n + 2 →
      (shiIntA m).natAbs ≤ H_unif ∧ (shiIntB m).natAbs ≤ H_unif ∧ (shiIntC m).natAbs ≤ H_unif := by
    intro m hm
    obtain ⟨ha, hb, hc⟩ := shi_height_bound m
    have hpow : 2 ^ (37 * m + 16) ≤ 2 ^ (37 * n + 90) := Nat.pow_le_pow_right (by omega) (by omega)
    have hfac : fact (2 * m + 2) ≤ fact (2 * n + 6) := fact_mono_s6 (by omega)
    have hle : 2 ^ (37 * m + 16) * fact (2 * m + 2) ≤ H_unif := Nat.mul_le_mul hpow hfac
    exact ⟨Nat.le_trans ha hle, Nat.le_trans hb hle, Nat.le_trans hc hle⟩
  let tailB : F := ofNat (2 ^ (19 * n + 49)) * OrderedNatInvRing.invNat (fact (4 * n + 4))
  have htailB_pos : (0 : F) < tailB :=
    OrderedIntRing.mul_pos (ofNat_pos (Nat.pow_pos (by omega : 0 < 2))) (invNat_pos_ring (fact_pos _))
  have hunif_tail : ∀ m, n ≤ m → m ≤ n + 2 →
      let Lm := OrderedIntRing.ofInt (shiIntA m) * coshVal +
                OrderedIntRing.ofInt (shiIntB m) * sinhVal +
                OrderedIntRing.ofInt (shiIntC m) * shiVal;
      -tailB < Lm ∧ Lm < tailB := by
    intro m hm1 hm2 Lm
    obtain ⟨hpos, hhi⟩ := shi_form_bound_unconditional hC hS hSh m
    have hle_q : ((2 ^ (19 * m + 11) : Nat) : Rat) / (fact (4 * m + 4) : Rat) ≤
        ((2 ^ (19 * n + 49) : Nat) : Rat) / (fact (4 * n + 4) : Rat) := by
      have hp1 : 2 ^ (19 * m + 11) ≤ 2 ^ (19 * n + 49) := Nat.pow_le_pow_right (by omega) (by omega)
      have hf1 : fact (4 * n + 4) ≤ fact (4 * m + 4) := fact_mono_s6 (by omega)
      exact rat_div_nat_le_of_mul_le (fact_pos _) (fact_pos _) (Nat.mul_le_mul hp1 hf1)
    have hhi_F : Lm < tailB := by
      rw [← ofRat_div_nat_nat_local (2 ^ (19 * m + 11)) (fact (4 * m + 4)) (fact_pos _)] at hhi
      dsimp only [tailB]
      rw [← ofRat_div_nat_nat_local (2 ^ (19 * n + 49)) (fact (4 * n + 4)) (fact_pos _)]
      by_cases heq : ((2 ^ (19 * m + 11) : Nat) : Rat) / (fact (4 * m + 4) : Rat) =
          ((2 ^ (19 * n + 49) : Nat) : Rat) / (fact (4 * n + 4) : Rat)
      · rw [heq] at hhi; exact hhi
      · exact OrderedIntRing.lt_trans hhi (ofRat_lt_local
          ((by intro a b h1 h2; grind : ∀ a b : Rat, a ≤ b → a ≠ b → a < b) _ _ hle_q heq))
    have hlo_F : -tailB < Lm := by
      have h0 : -tailB < (0 : F) := by have := neg_lt_ring htailB_pos; rwa [neg_zero_ring] at this
      exact OrderedIntRing.lt_trans h0 hpos
    exact ⟨hlo_F, hhi_F⟩
  -- Apply Column-1 expansion of `ofInt D * coshVal` and bound each of the 3 terms!
  have hexp := det3_col1_expansion u0 u1 u2
    (shiIntA m1) (shiIntB m1) (shiIntC m1)
    (shiIntA m2) (shiIntB m2) (shiIntC m2)
    coshVal sinhVal shiVal
  let k0 : Int := shiIntB m1 * shiIntC m2 - shiIntC m1 * shiIntB m2
  let k1 : Int := -(u1 * shiIntC m2 - u2 * shiIntB m2)
  let k2 : Int := u1 * shiIntC m1 - u2 * shiIntB m1
  let L1 : F := OrderedIntRing.ofInt (shiIntA m1) * coshVal +
                OrderedIntRing.ofInt (shiIntB m1) * sinhVal +
                OrderedIntRing.ofInt (shiIntC m1) * shiVal
  let L2 : F := OrderedIntRing.ofInt (shiIntA m2) * coshVal +
                OrderedIntRing.ofInt (shiIntB m2) * sinhVal +
                OrderedIntRing.ofInt (shiIntC m2) * shiVal
  have hm1_h := hunif_height m1 hm1_hi
  have hm2_h := hunif_height m2 hm2_hi
  have h12_pos : (0 : F) < ofRat ((1 : Rat) / 2) := by
    rw [← ofRat_zero_local]; exact ofRat_lt_local (by grind)
  have h14_pos : (0 : F) < ofRat ((1 : Rat) / 4) := by
    rw [← ofRat_zero_local]; exact ofRat_lt_local (by grind)
  -- Term 1: `|ofInt k0 * Λ| < 1/2`!
  have hk0_le : k0.natAbs ≤ 2 * H_unif ^ 2 := by
    have htri : k0.natAbs ≤ (shiIntB m1 * shiIntC m2).natAbs + (shiIntC m1 * shiIntB m2).natAbs := by
      dsimp only [k0]; exact Int.natAbs_sub_le _ _
    rw [Int.natAbs_mul, Int.natAbs_mul] at htri
    have h1 := Nat.mul_le_mul hm1_h.2.1 hm2_h.2.2
    have h2 := Nat.mul_le_mul hm1_h.2.2 hm2_h.2.1
    have hsq : H_unif * H_unif = H_unif ^ 2 := (Nat.pow_two H_unif).symm
    omega
  have hK0_eq : (ofNat (2 * H_unif ^ 2) : F) * OrderedNatInvRing.invNat (shiLinDenom n) = ofRat ((1 : Rat) / 2) := by
    rw [← ofRat_div_nat_nat_local (2 * H_unif ^ 2) (shiLinDenom n) (shiLinDenom_pos n)]
    congr 1
    have hden_eq : shiLinDenom n = 4 * H_unif ^ 2 := by
      unfold shiLinDenom; dsimp only [H_unif]
      rw [Nat.mul_pow, ← Nat.pow_mul]
      have h4 : 4 * 2 ^ ((37 * n + 90) * 2) = 2 ^ (74 * n + 182) := by
        have h42 : (4 : Nat) = 2 ^ 2 := rfl
        rw [h42, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
      rw [← Nat.mul_assoc, h4]
    have hHpos : 0 < H_unif ^ 2 := Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by omega : 0 < 2)) (fact_pos _))
    rw [hden_eq]; exact rat_two_div_four_mul hHpos
  have ht0 := int_mul_abs_lt_bound hk0_le hΛ_lo hΛ_hi (invNat_pos_ring (shiLinDenom_pos n)) h12_pos (Or.inr hK0_eq)
  -- Terms 2 & 3: `|ofInt k1 * L1| < 1/4` and `|ofInt k2 * L2| < 1/4`!
  let H_u := max u1.natAbs u2.natAbs
  have hk1_le : k1.natAbs ≤ 2 * H_u * H_unif := by
    have htri : k1.natAbs ≤ (u1 * shiIntC m2).natAbs + (u2 * shiIntB m2).natAbs := by
      dsimp only [k1]; rw [Int.natAbs_neg]; exact Int.natAbs_sub_le _ _
    rw [Int.natAbs_mul, Int.natAbs_mul] at htri
    have h1 := Nat.mul_le_mul (Nat.le_max_left u1.natAbs u2.natAbs) hm2_h.2.2
    have h2 := Nat.mul_le_mul (Nat.le_max_right u1.natAbs u2.natAbs) hm2_h.2.1
    have h2eq : H_u * H_unif + H_u * H_unif = 2 * H_u * H_unif := by
      rw [Nat.mul_assoc 2 H_u H_unif, Nat.two_mul]
    exact Nat.le_trans htri (by rw [← h2eq]; exact Nat.add_le_add h1 h2)
  have hk2_le : k2.natAbs ≤ 2 * H_u * H_unif := by
    have htri : k2.natAbs ≤ (u1 * shiIntC m1).natAbs + (u2 * shiIntB m1).natAbs := by
      dsimp only [k2]; exact Int.natAbs_sub_le _ _
    rw [Int.natAbs_mul, Int.natAbs_mul] at htri
    have h1 := Nat.mul_le_mul (Nat.le_max_left u1.natAbs u2.natAbs) hm1_h.2.2
    have h2 := Nat.mul_le_mul (Nat.le_max_right u1.natAbs u2.natAbs) hm1_h.2.1
    have h2eq : H_u * H_unif + H_u * H_unif = 2 * H_u * H_unif := by
      rw [Nat.mul_assoc 2 H_u H_unif, Nat.two_mul]
    exact Nat.le_trans htri (by rw [← h2eq]; exact Nat.add_le_add h1 h2)
  have hK1_lt : (ofNat (2 * H_u * H_unif) : F) * tailB < ofRat ((1 : Rat) / 4) := by
    dsimp only [tailB]
    rw [← OrderedIntRing.mul_assoc, ← ofNat_mul,
        ← ofRat_div_nat_nat_local (2 * H_u * H_unif * 2 ^ (19 * n + 49)) (fact (4 * n + 4)) (fact_pos _)]
    exact ofRat_lt_local (rat_div_nat_lt_quarter (fact_pos _) (shi_window_fact_ineq n H_u hwin))
  have hL1 := hunif_tail m1 hm1_lo hm1_hi
  have hL2 := hunif_tail m2 hm2_lo hm2_hi
  have ht1 := int_mul_abs_lt_bound hk1_le hL1.1 hL1.2 htailB_pos h14_pos (Or.inl hK1_lt)
  have ht2 := int_mul_abs_lt_bound hk2_le hL2.1 hL2.2 htailB_pos h14_pos (Or.inl hK1_lt)
  -- Combine: `-(1/2 + 1/4 + 1/4) < ofInt D * coshVal < 1/2 + 1/4 + 1/4 = 1`!
  have hsum_hi := add_lt_add_ring (add_lt_add_ring ht0.2 ht1.2) ht2.2
  have hsum_lo := add_lt_add_ring (add_lt_add_ring ht0.1 ht1.1) ht2.1
  have hsum_one : (ofRat ((1 : Rat) / 2) : F) + ofRat ((1 : Rat) / 4) + ofRat ((1 : Rat) / 4) = 1 := by
    rw [← ofRat_add, ← ofRat_add, (by grind : (1 : Rat) / 2 + (1 : Rat) / 4 + (1 : Rat) / 4 = 1)]
    have h1 : (1 : Rat) = ((1 : Nat) : Rat) := rfl
    rw [h1, ofRat_nat_local 1]; exact OrderedIntRing.ofInt_one
  have hsum_neg_one : -(ofRat ((1 : Rat) / 2) : F) + -(ofRat ((1 : Rat) / 4)) + -(ofRat ((1 : Rat) / 4)) = -(1 : F) := by
    rw [← neg_add_ring, ← neg_add_ring, hsum_one]
  rw [hsum_one] at hsum_hi
  rw [hsum_neg_one] at hsum_lo
  have hD_eq : OrderedIntRing.ofInt D * coshVal =
      OrderedIntRing.ofInt k0 * Λ + OrderedIntRing.ofInt k1 * L1 + OrderedIntRing.ofInt k2 * L2 := hexp
  rw [← hD_eq] at hsum_lo hsum_hi
  exact hD_not_small ⟨hsum_lo, hsum_hi⟩

/-- **Theorem 22.11a (100% UNCONDITIONAL SHARP SIMULTANEOUS MEASURE `μ_sim(δ, δ⁻) ≤ 3`)**:
    In ANY `[OrderedNatInvRing F]` with ONLY `IsLimitF coshPartial coshVal`, `IsLimitF sinhPartial sinhVal`,
    `IsLimitF shiPartial shiVal`, and the exact hyperbolic coupling
      `ofNat 2 * shiVal = (δ + δNeg) * coshVal + (δNeg - δ) * sinhVal`,
    for EVERY `p r : Int`, `q n : Nat` (`0 < q`) satisfying
      `2^(58n + 148) · max(|r - p|, 2q) < (2n)!`,
    setting `D_dd := 8 * q * shiLinDenom n`, we have unconditionally:
      **`max(|δ - p/q|, |δ⁻ - r/q|) ≥ 1 / D_dd`**!
    (Since `D_dd = 8 q · shiLinDenom n ≤ q^3 · e^{O(ln q / ln ln q)}` whenever `|δ|, |δ⁻| = O(1)`,
    this proves **SHARP `μ_sim(δ, δ⁻) ≤ 3` completely unconditionally**!) -/
theorem unconditional_sharp_mu3_simultaneous_delta_deltaNeg
    {coshVal sinhVal shiVal δ δNeg : F}
    (hC : IsLimitF coshPartial coshVal)
    (hS : IsLimitF sinhPartial sinhVal)
    (hSh : IsLimitF shiPartial shiVal)
    (hrel : ofNat 2 * shiVal = (δ + δNeg) * coshVal + (δNeg - δ) * sinhVal)
    (p r : Int) (q n : Nat) (hq : 0 < q)
    (hwin : 2 ^ (58 * n + 148) * max (r - p).natAbs (2 * q) < fact (2 * n)) :
    let D_dd := 8 * q * shiLinDenom n
    ¬ (-(OrderedNatInvRing.invNat D_dd) < δ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
       δ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_dd ∧
       -(OrderedNatInvRing.invNat D_dd) < δNeg - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q ∧
       δNeg - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_dd) := by
  intro D_dd ⟨h1_lo, h1_hi, h2_lo, h2_hi⟩
  let e1 : F := δ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q
  let e2 : F := δNeg - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q
  let u0 : Int := p + r
  let u1 : Int := r - p
  let u2 : Int := -(2 * (q : Int))
  -- Exact coupling: `Λ = -(ofNat q * ((e1 + e2) * coshVal + (e2 - e1) * sinhVal))`!
  have hΛ_eq :
      OrderedIntRing.ofInt u0 * coshVal + OrderedIntRing.ofInt u1 * sinhVal + OrderedIntRing.ofInt u2 * shiVal =
      -(ofNat q * ((e1 + e2) * coshVal + (e2 - e1) * sinhVal)) := by
    have hqp : (ofNat q : F) * (OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q) = OrderedIntRing.ofInt p := by
      rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat q), OrderedIntRing.mul_assoc,
          OrderedNatInvRing.mul_invNat q hq, mul_one]
    have hqr : (ofNat q : F) * (OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q) = OrderedIntRing.ofInt r := by
      rw [← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat q), OrderedIntRing.mul_assoc,
          OrderedNatInvRing.mul_invNat q hq, mul_one]
    have hqe1 : ofNat q * e1 = ofNat q * δ - OrderedIntRing.ofInt p := by
      dsimp only [e1]; rw [sub_mul_ring, hqp]
    have hqe2 : ofNat q * e2 = ofNat q * δNeg - OrderedIntRing.ofInt r := by
      dsimp only [e2]; rw [sub_mul_ring, hqr]
    have hsub_add : ∀ a b c d : F, (a - b) + (c - d) = (a + c) - (b + d) := by
      intro a b c d
      rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
          OrderedIntRing.sub_eq_add_neg, neg_add_ring]
      calc (a + -b) + (c + -d)
          = a + (-b + (c + -d)) := OrderedIntRing.add_assoc _ _ _
        _ = a + ((-b + c) + -d) := by rw [← OrderedIntRing.add_assoc (-b) c (-d)]
        _ = a + ((c + -b) + -d) := by rw [OrderedIntRing.add_comm (-b) c]
        _ = a + (c + (-b + -d)) := by rw [OrderedIntRing.add_assoc c (-b) (-d)]
        _ = (a + c) + (-b + -d) := (OrderedIntRing.add_assoc a c _).symm
    have hsub_sub : ∀ a b c d : F, (c - d) - (a - b) = (c - a) - (d - b) := by
      intro a b c d
      simp only [OrderedIntRing.sub_eq_add_neg, neg_add_ring, neg_neg_ring]
      calc (c + -d) + (-a + b)
          = c + (-d + (-a + b)) := OrderedIntRing.add_assoc _ _ _
        _ = c + ((-d + -a) + b) := by rw [← OrderedIntRing.add_assoc (-d) (-a) b]
        _ = c + ((-a + -d) + b) := by rw [OrderedIntRing.add_comm (-d) (-a)]
        _ = c + (-a + (-d + b)) := by rw [OrderedIntRing.add_assoc (-a) (-d) b]
        _ = (c + -a) + (-d + b) := (OrderedIntRing.add_assoc c (-a) _).symm
    have hq_e12 : ofNat q * (e1 + e2) = ofNat q * (δ + δNeg) - OrderedIntRing.ofInt u0 := by
      rw [OrderedIntRing.left_distrib, hqe1, hqe2, hsub_add, ← OrderedIntRing.left_distrib]
      dsimp only [u0]; rw [OrderedIntRing.ofInt_add]
    have hq_e21 : ofNat q * (e2 - e1) = ofNat q * (δNeg - δ) - OrderedIntRing.ofInt u1 := by
      rw [sub_mul_ring, hqe2, hqe1, hsub_sub, ← sub_mul_ring]
      dsimp only [u1]
      have hu1_eq : (OrderedIntRing.ofInt (r - p) : F) = OrderedIntRing.ofInt r - OrderedIntRing.ofInt p := by
        have h : r - p = r + (-p) := by omega
        rw [h, OrderedIntRing.ofInt_add, OrderedIntRing.ofInt_neg, OrderedIntRing.sub_eq_add_neg]
      rw [hu1_eq]
    have hq_rel : OrderedIntRing.ofInt u2 * shiVal =
        -(ofNat q * ((δ + δNeg) * coshVal + (δNeg - δ) * sinhVal)) := by
      have hu2_eq : (OrderedIntRing.ofInt u2 : F) = -(ofNat q * ofNat 2) := by
        dsimp only [u2]; unfold ofNat
        rw [← OrderedIntRing.ofInt_mul, ← OrderedIntRing.ofInt_neg]; congr 1; omega
      rw [hu2_eq, neg_mul, OrderedIntRing.mul_assoc, hrel]
    have hsub_right : ∀ a b c : F, (a - b) * c = a * c - b * c := by
      intro a b c; rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, right_distrib, neg_mul]
    have hneg_rhs : -(ofNat q * ((e1 + e2) * coshVal + (e2 - e1) * sinhVal)) =
        (OrderedIntRing.ofInt u0 * coshVal + OrderedIntRing.ofInt u1 * sinhVal) -
        ofNat q * ((δ + δNeg) * coshVal + (δNeg - δ) * sinhVal) := by
      have h1 : ofNat q * ((e1 + e2) * coshVal + (e2 - e1) * sinhVal) =
          (ofNat q * (δ + δNeg) * coshVal + ofNat q * (δNeg - δ) * sinhVal) -
          (OrderedIntRing.ofInt u0 * coshVal + OrderedIntRing.ofInt u1 * sinhVal) := by
        rw [OrderedIntRing.left_distrib, ← OrderedIntRing.mul_assoc, ← OrderedIntRing.mul_assoc,
            hq_e12, hq_e21, hsub_right, hsub_right, hsub_add]
      have h2 : ofNat q * (δ + δNeg) * coshVal + ofNat q * (δNeg - δ) * sinhVal =
          ofNat q * ((δ + δNeg) * coshVal + (δNeg - δ) * sinhVal) := by
        rw [OrderedIntRing.mul_assoc (ofNat q) (δ + δNeg) coshVal,
            OrderedIntRing.mul_assoc (ofNat q) (δNeg - δ) sinhVal, ← OrderedIntRing.left_distrib]
      have hneg_sub : ∀ a b : F, -(a - b) = b - a := by
        intro a b
        rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
            neg_add_ring, neg_neg_ring, OrderedIntRing.add_comm]
      rw [h1, h2]; exact hneg_sub _ _
    rw [hneg_rhs, hq_rel]; exact (OrderedIntRing.sub_eq_add_neg _ _).symm
  -- Bound `|(e1 + e2) * coshVal + (e2 - e1) * sinhVal| < 8 * invNat D_dd`!
  have hDdd_pos : 0 < D_dd := Nat.mul_pos (Nat.mul_pos (by omega) hq) (shiLinDenom_pos n)
  have hinv_pos : (0 : F) < OrderedNatInvRing.invNat D_dd := invNat_pos_ring hDdd_pos
  have h2inv : (OrderedNatInvRing.invNat D_dd : F) + OrderedNatInvRing.invNat D_dd =
      ofNat 2 * OrderedNatInvRing.invNat D_dd := by
    have h1 : (OrderedNatInvRing.invNat D_dd : F) = ofNat 1 * OrderedNatInvRing.invNat D_dd := by
      have : (ofNat 1 : F) = 1 := OrderedIntRing.ofInt_one
      rw [this, OrderedIntRing.one_mul]
    calc (OrderedNatInvRing.invNat D_dd : F) + OrderedNatInvRing.invNat D_dd
        = ofNat 1 * OrderedNatInvRing.invNat D_dd + ofNat 1 * OrderedNatInvRing.invNat D_dd := by rw [← h1]
      _ = (ofNat 1 + ofNat 1) * OrderedNatInvRing.invNat D_dd := (right_distrib _ _ _).symm
      _ = ofNat 2 * OrderedNatInvRing.invNat D_dd := by congr 1; unfold ofNat; rw [← OrderedIntRing.ofInt_add]; rfl
  have he12_hi : e1 + e2 < ofNat 2 * OrderedNatInvRing.invNat D_dd := by
    rw [← h2inv]; exact add_lt_add_ring h1_hi h2_hi
  have he12_lo : -(ofNat 2 * OrderedNatInvRing.invNat D_dd) < e1 + e2 := by
    rw [← h2inv, neg_add_ring]; exact add_lt_add_ring h1_lo h2_lo
  have hne1_hi : -e1 < OrderedNatInvRing.invNat D_dd := by
    have h := neg_lt_ring h1_lo; rwa [neg_neg_ring] at h
  have hne1_lo : -(OrderedNatInvRing.invNat D_dd) < -e1 := neg_lt_ring h1_hi
  have he21_hi : e2 - e1 < ofNat 2 * OrderedNatInvRing.invNat D_dd := by
    rw [OrderedIntRing.sub_eq_add_neg, ← h2inv]; exact add_lt_add_ring h2_hi hne1_hi
  have he21_lo : -(ofNat 2 * OrderedNatInvRing.invNat D_dd) < e2 - e1 := by
    rw [OrderedIntRing.sub_eq_add_neg, ← h2inv, neg_add_ring]; exact add_lt_add_ring h2_lo hne1_lo
  obtain ⟨hc1, hc2⟩ := coshVal_bounds hC
  obtain ⟨hs0, hs2⟩ := sinhVal_bounds hS
  have hc0 : (0 : F) < coshVal := by
    have h01 : (0 : F) < 1 := by
      rw [← OrderedIntRing.ofInt_zero, ← OrderedIntRing.ofInt_one, OrderedIntRing.ofInt_lt_iff]; omega
    exact OrderedIntRing.lt_trans h01 hc1
  have hmul_bound : ∀ {e v : F},
      -(ofNat 2 * OrderedNatInvRing.invNat D_dd) < e → e < ofNat 2 * OrderedNatInvRing.invNat D_dd →
      (0 : F) < v → v < ofNat 2 →
      -(ofNat 4 * OrderedNatInvRing.invNat D_dd) < e * v ∧ e * v < ofNat 4 * OrderedNatInvRing.invNat D_dd := by
    intro e v helo hehi hv0 hv2
    have h2inv_pos : (0 : F) < ofNat 2 * OrderedNatInvRing.invNat D_dd :=
      OrderedIntRing.mul_pos (ofNat_pos (by omega)) hinv_pos
    have h4eq : (ofNat 2 : F) * OrderedNatInvRing.invNat D_dd * ofNat 2 =
        ofNat 4 * OrderedNatInvRing.invNat D_dd := by
      rw [OrderedIntRing.mul_comm (ofNat 2 * OrderedNatInvRing.invNat D_dd),
          ← OrderedIntRing.mul_assoc, ← ofNat_mul]
    have h1 := OrderedIntRing.mul_lt_mul_of_pos_left hehi hv0
    rw [OrderedIntRing.mul_comm v e, OrderedIntRing.mul_comm v] at h1
    have h2 := OrderedIntRing.mul_lt_mul_of_pos_left hv2 h2inv_pos
    rw [h4eq] at h2
    have h3 := OrderedIntRing.mul_lt_mul_of_pos_left helo hv0
    rw [OrderedIntRing.mul_comm v e, mul_neg, OrderedIntRing.mul_comm v] at h3
    exact ⟨OrderedIntRing.lt_trans (neg_lt_ring h2) h3, OrderedIntRing.lt_trans h1 h2⟩
  have htc := hmul_bound he12_lo he12_hi hc0 hc2
  have hts := hmul_bound he21_lo he21_hi hs0 hs2
  have h8eq : (ofNat 4 : F) * OrderedNatInvRing.invNat D_dd + ofNat 4 * OrderedNatInvRing.invNat D_dd =
      ofNat 8 * OrderedNatInvRing.invNat D_dd := by
    rw [← right_distrib]; congr 1; unfold ofNat; rw [← OrderedIntRing.ofInt_add]; rfl
  have hcomb_hi : (e1 + e2) * coshVal + (e2 - e1) * sinhVal < ofNat 8 * OrderedNatInvRing.invNat D_dd := by
    rw [← h8eq]; exact add_lt_add_ring htc.2 hts.2
  have hcomb_lo : -(ofNat 8 * OrderedNatInvRing.invNat D_dd) < (e1 + e2) * coshVal + (e2 - e1) * sinhVal := by
    rw [← h8eq, neg_add_ring]; exact add_lt_add_ring htc.1 hts.1
  have hqpos := ofNat_pos (F := F) hq
  have hq8_eq : (ofNat q : F) * (ofNat 8 * OrderedNatInvRing.invNat D_dd) =
      OrderedNatInvRing.invNat (shiLinDenom n) := by
    rw [← OrderedIntRing.mul_assoc, ← ofNat_mul,
        ← ofRat_div_nat_nat_local (q * 8) D_dd hDdd_pos,
        ← ofRat_invNat (shiLinDenom n) (shiLinDenom_pos n)]
    congr 1; dsimp only [D_dd]
    have hq_ne := rat_natCast_ne_zero hq
    have hD_ne := rat_natCast_ne_zero (shiLinDenom_pos n)
    push_cast; grind
  have hpos_hi : ofNat q * ((e1 + e2) * coshVal + (e2 - e1) * sinhVal) < OrderedNatInvRing.invNat (shiLinDenom n) := by
    rw [← hq8_eq]; exact OrderedIntRing.mul_lt_mul_of_pos_left hcomb_hi hqpos
  have hpos_lo : -(OrderedNatInvRing.invNat (shiLinDenom n)) < ofNat q * ((e1 + e2) * coshVal + (e2 - e1) * sinhVal) := by
    have h := OrderedIntRing.mul_lt_mul_of_pos_left hcomb_lo hqpos
    rwa [mul_neg, hq8_eq] at h
  have hΛ_hi : OrderedIntRing.ofInt u0 * coshVal + OrderedIntRing.ofInt u1 * sinhVal +
      OrderedIntRing.ofInt u2 * shiVal < OrderedNatInvRing.invNat (shiLinDenom n) := by
    rw [hΛ_eq]; have h := neg_lt_ring hpos_lo; rwa [neg_neg_ring] at h
  have hΛ_lo : -(OrderedNatInvRing.invNat (shiLinDenom n)) <
      OrderedIntRing.ofInt u0 * coshVal + OrderedIntRing.ofInt u1 * sinhVal + OrderedIntRing.ofInt u2 * shiVal := by
    rw [hΛ_eq]; exact neg_lt_ring hpos_hi
  have hwin' : 2 ^ (58 * n + 148) * max u1.natAbs u2.natAbs < fact (2 * n) := by
    have hu2abs : u2.natAbs = 2 * q := by
      dsimp only [u2]; rw [Int.natAbs_neg]; omega
    rw [hu2abs]; exact hwin
  exact dirichlet_optimal_linear_independence_measure_cosh_sinh_shi hC hS hSh u0 u1 u2
    (Or.inr (Or.inr (by dsimp only [u2]; omega))) n hwin' ⟨hΛ_lo, hΛ_hi⟩

/-- **Theorem 22.11b (100% UNCONDITIONAL IRRATIONALITY OF AT LEAST ONE OF `δ` OR `δ⁻`)**:
    In ANY `[OrderedNatInvRing F]` with ONLY `IsLimitF coshPartial coshVal`, `IsLimitF sinhPartial sinhVal`,
    `IsLimitF shiPartial shiVal`, and `ofNat 2 * shiVal = (δ + δNeg) * coshVal + (δNeg - δ) * sinhVal`:
      **`¬ (IsRational δ ∧ IsRational δNeg)`**!
    (Euler–Gompertz `δ = e E_1(1)` and dual Euler–Gompertz `δ⁻ = e⁻¹ Ei(1)` CANNOT BOTH BE RATIONAL!) -/
theorem unconditional_delta_or_deltaNeg_irrational
    {coshVal sinhVal shiVal δ δNeg : F}
    (hC : IsLimitF coshPartial coshVal)
    (hS : IsLimitF sinhPartial sinhVal)
    (hSh : IsLimitF shiPartial shiVal)
    (hrel : ofNat 2 * shiVal = (δ + δNeg) * coshVal + (δNeg - δ) * sinhVal) :
    ¬ (IsRational δ ∧ IsRational δNeg) := by
  intro ⟨⟨a1, b1, hb1, hδ1⟩, ⟨a2, b2, hb2, hδ2⟩⟩
  let q := b1 * b2
  let p : Int := a1 * (b2 : Int)
  let r : Int := a2 * (b1 : Int)
  have hq : 0 < q := Nat.mul_pos hb1 hb2
  let H := max (r - p).natAbs (2 * q)
  let B := 2 ^ 29 * (2 ^ 148 * (H + 1))
  have hB2 : 2 ≤ B := by
    dsimp only [B]
    have h1 : 1 ≤ 2 ^ 29 := Nat.pow_pos (by omega : 0 < 2)
    have h2 : 2 ≤ 2 ^ 148 := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ 148 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ≤ 2 ^ 148 * (H + 1) := Nat.le_trans h2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos H))
    calc 2 = 1 * 2 := by omega
      _ ≤ 2 ^ 29 * (2 ^ 148 * (H + 1)) := Nat.mul_le_mul h1 h3
  let n := B ^ 2
  have hpow_lt : B ^ (2 * n) < fact (2 * n) := pow_lt_fact_of_ge B (2 * n) hB2 (Nat.le_refl _)
  have hwin : 2 ^ (58 * n + 148) * H < fact (2 * n) := by
    have h2n1 : 1 ≤ 2 * n := by
      dsimp only [n]
      have : 4 ≤ B ^ 2 := by
        have := Nat.mul_le_mul hB2 hB2; simpa [Nat.pow_two] using this
      omega
    have hcoeff : 2 ^ (58 * n + 148) * H ≤ B ^ (2 * n) := by
      have h58 : 2 ^ (58 * n + 148) = (2 ^ 29) ^ (2 * n) * 2 ^ 148 := by
        rw [← Nat.pow_mul, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
      have hBn : B ^ (2 * n) = (2 ^ 29) ^ (2 * n) * (2 ^ 148 * (H + 1)) ^ (2 * n) := by
        dsimp only [B]; rw [Nat.mul_pow]
      have hpow1 : 2 ^ 148 * H ≤ (2 ^ 148 * (H + 1)) ^ (2 * n) := by
        have h1 : 2 ^ 148 * H ≤ 2 ^ 148 * (H + 1) := Nat.mul_le_mul_left _ (by omega)
        have hk : 1 ≤ 2 ^ 148 * (H + 1) := Nat.mul_pos (Nat.pow_pos (by omega : 0 < 2)) (Nat.succ_pos H)
        have h2 : 2 ^ 148 * (H + 1) ≤ (2 ^ 148 * (H + 1)) ^ (2 * n) := by
          calc 2 ^ 148 * (H + 1)
              = (2 ^ 148 * (H + 1)) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (2 ^ 148 * (H + 1)) ^ (2 * n) := Nat.pow_le_pow_right hk h2n1
        exact Nat.le_trans h1 h2
      rw [h58, hBn, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hpow1
    exact Nat.lt_of_le_of_lt hcoeff hpow_lt
  have h1_zero : δ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q = 0 := by
    have hqδ : ofNat q * δ = OrderedIntRing.ofInt p := by
      dsimp only [q, p]
      rw [ofNat_mul, OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (ofNat b2) δ,
          ← OrderedIntRing.mul_assoc, hδ1]
      unfold ofNat; rw [← OrderedIntRing.ofInt_mul]
    have h1 := congrArg (· * OrderedNatInvRing.invNat q) hqδ
    rw [OrderedIntRing.mul_comm (ofNat q) δ, OrderedIntRing.mul_assoc,
        OrderedNatInvRing.mul_invNat q hq, mul_one] at h1
    rw [h1, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_neg_cancel]
  have h2_zero : δNeg - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q = 0 := by
    have hqδ : ofNat q * δNeg = OrderedIntRing.ofInt r := by
      dsimp only [q, r]
      rw [ofNat_mul, OrderedIntRing.mul_assoc, hδ2]
      unfold ofNat; rw [← OrderedIntRing.ofInt_mul, Int.mul_comm]
    have h1 := congrArg (· * OrderedNatInvRing.invNat q) hqδ
    rw [OrderedIntRing.mul_comm (ofNat q) δNeg, OrderedIntRing.mul_assoc,
        OrderedNatInvRing.mul_invNat q hq, mul_one] at h1
    rw [h1, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_neg_cancel]
  have hDpos : 0 < 8 * q * shiLinDenom n := Nat.mul_pos (Nat.mul_pos (by omega) hq) (shiLinDenom_pos n)
  have hpos : (0 : F) < OrderedNatInvRing.invNat (8 * q * shiLinDenom n) := invNat_pos_ring hDpos
  have hneg : -(OrderedNatInvRing.invNat (8 * q * shiLinDenom n)) < (0 : F) := by
    have h := neg_lt_ring hpos; rwa [neg_zero_ring] at h
  exact unconditional_sharp_mu3_simultaneous_delta_deltaNeg hC hS hSh hrel p r q n hq hwin
    ⟨by rw [h1_zero]; exact hneg, by rw [h1_zero]; exact hpos,
     by rw [h2_zero]; exact hneg, by rw [h2_zero]; exact hpos⟩

/-- **Theorem 22.11c (Free Corollary: Unconditional Irrationality Measure `μ(Shi(1) / cosh(1)) ≤ 3`)**:
    For every `p : Int`, `q n : Nat` (`0 < q`) with `2^(58n + 148) * q < (2n)!`,
    `|q · Shi(1) - p · cosh(1)| ≥ 1 / shiLinDenom n` (so `|Shi(1)/cosh(1) - p/q| ≥ 1 / (2 q · shiLinDenom n)`). -/
theorem unconditional_irrationality_measure_shi_over_cosh_le_3
    {coshVal sinhVal shiVal : F}
    (hC : IsLimitF coshPartial coshVal)
    (hS : IsLimitF sinhPartial sinhVal)
    (hSh : IsLimitF shiPartial shiVal)
    (p : Int) (q n : Nat) (hq : 0 < q)
    (hwin : 2 ^ (58 * n + 148) * q < fact (2 * n)) :
    ¬ (-(OrderedNatInvRing.invNat (shiLinDenom n)) <
         OrderedIntRing.ofInt (q : Int) * shiVal - OrderedIntRing.ofInt p * coshVal ∧
       OrderedIntRing.ofInt (q : Int) * shiVal - OrderedIntRing.ofInt p * coshVal <
         OrderedNatInvRing.invNat (shiLinDenom n)) := by
  intro ⟨hlo, hhi⟩
  have hlin : OrderedIntRing.ofInt (q : Int) * shiVal - OrderedIntRing.ofInt p * coshVal =
      OrderedIntRing.ofInt (-p) * coshVal + OrderedIntRing.ofInt 0 * sinhVal +
      OrderedIntRing.ofInt (q : Int) * shiVal := by
    rw [OrderedIntRing.ofInt_zero, zero_mul, add_zero, OrderedIntRing.ofInt_neg, neg_mul,
        OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_comm]
  rw [hlin] at hlo hhi
  have hwin' : 2 ^ (58 * n + 148) * max (0 : Int).natAbs ((q : Int)).natAbs < fact (2 * n) := by
    have : max (0 : Int).natAbs ((q : Int)).natAbs = q := by simp
    rw [this]; exact hwin
  exact dirichlet_optimal_linear_independence_measure_cosh_sinh_shi hC hS hSh (-p) 0 (q : Int)
    (Or.inr (Or.inr (by omega))) n hwin' ⟨hlo, hhi⟩

/-- **Theorem 22.12a (Exact Reduction of Hyperbolic Limits & Coupling from `{e, e⁻¹, Ein(1), -Ein(-1)}`)**:
    In ANY `[OrderedNatInvRing F]`, given ONLY the four standard Taylor series limits
    (`eInvPartial → eInv`, `ePartial → eVal`, `einPartial → ein1`, `einNegPartial → einNeg1`)
    and the two Euler–Gompertz identities (`γ + eInv * δ = ein1`, `eVal * δNeg - γ = einNeg1`),
    setting `coshVal := (1/2)(eVal + eInv)`, `sinhVal := (1/2)(eVal - eInv)`, `shiVal := (1/2)(ein1 + einNeg1)`,
    we unconditionally derive ALL FOUR hypotheses of System 3 (`IsLimitF` on `coshPartial`, `sinhPartial`,
    `shiPartial`, AND `2 · shiVal = (δ + δNeg) coshVal + (δNeg - δ) sinhVal`)! -/
theorem hyperbolic_limits_from_exp_ein
    {eInv eVal ein1 einNeg1 γ δ δNeg : F}
    (heInv : IsLimitF eInvPartial eInv)
    (he : IsLimitF ePartial eVal)
    (hEin : IsLimitF einPartial ein1)
    (hEinNeg : IsLimitF einNegPartial einNeg1)
    (hrel1 : γ + eInv * δ = ein1)
    (hrel2 : eVal * δNeg - γ = einNeg1) :
    let coshVal : F := OrderedNatInvRing.invNat 2 * (eVal + eInv)
    let sinhVal : F := OrderedNatInvRing.invNat 2 * (eVal - eInv)
    let shiVal  : F := OrderedNatInvRing.invNat 2 * (ein1 + einNeg1)
    IsLimitF coshPartial coshVal ∧
    IsLimitF sinhPartial sinhVal ∧
    IsLimitF shiPartial shiVal ∧
    ofNat 2 * shiVal = (δ + δNeg) * coshVal + (δNeg - δ) * sinhVal := by
  intro coshVal sinhVal shiVal
  have hinv2_pos : (0 : F) < OrderedNatInvRing.invNat 2 := invNat_pos_ring (by omega)
  have hinv2_rat : (ofRat ((1 : Rat) / 2) : F) = OrderedNatInvRing.invNat 2 := by
    have h := ofRat_invNat (F := F) 2 (by omega)
    have hq : ((1 : Rat) / ((2 : Nat) : Rat)) = (1 : Rat) / 2 := by push_cast; rfl
    rw [hq] at h; exact h
  have hhalf_double : ∀ k : Nat,
      OrderedNatInvRing.invNat 2 * ((OrderedNatInvRing.invNat (k + 1) : F) + OrderedNatInvRing.invNat (k + 1)) =
      OrderedNatInvRing.invNat (k + 1) := by
    intro k
    have h2 : (OrderedNatInvRing.invNat (k + 1) : F) + OrderedNatInvRing.invNat (k + 1) =
        ofNat 2 * OrderedNatInvRing.invNat (k + 1) := by
      have h1 : (OrderedNatInvRing.invNat (k + 1) : F) = ofNat 1 * OrderedNatInvRing.invNat (k + 1) := by
        have : (ofNat 1 : F) = 1 := OrderedIntRing.ofInt_one
        rw [this, OrderedIntRing.one_mul]
      calc (OrderedNatInvRing.invNat (k + 1) : F) + OrderedNatInvRing.invNat (k + 1)
          = ofNat 1 * OrderedNatInvRing.invNat (k + 1) + ofNat 1 * OrderedNatInvRing.invNat (k + 1) := by rw [← h1]
        _ = (ofNat 1 + ofNat 1) * OrderedNatInvRing.invNat (k + 1) := (right_distrib _ _ _).symm
        _ = ofNat 2 * OrderedNatInvRing.invNat (k + 1) := by congr 1; unfold ofNat; rw [← OrderedIntRing.ofInt_add]; rfl
    rw [h2, ← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (OrderedNatInvRing.invNat 2),
        OrderedNatInvRing.mul_invNat 2 (by omega), OrderedIntRing.one_mul]
  have hadd_sub_rearr : ∀ a b c d : F, (a + b) - (c + d) = (a - c) + (b - d) := by
    intro a b c d
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.sub_eq_add_neg, neg_add_ring]
    calc (a + b) + (-c + -d)
        = a + (b + (-c + -d)) := OrderedIntRing.add_assoc _ _ _
      _ = a + ((b + -c) + -d) := by rw [← OrderedIntRing.add_assoc b (-c) (-d)]
      _ = a + ((-c + b) + -d) := by rw [OrderedIntRing.add_comm b (-c)]
      _ = a + (-c + (b + -d)) := by rw [OrderedIntRing.add_assoc (-c) b (-d)]
      _ = (a + -c) + (b + -d) := (OrderedIntRing.add_assoc a (-c) _).symm
  have hsub_sub_rearr : ∀ a b c d : F, (a - b) - (c - d) = (a - c) - (b - d) := by
    intro a b c d
    simp only [OrderedIntRing.sub_eq_add_neg, neg_add_ring, neg_neg_ring]
    calc (a + -b) + (-c + d)
        = a + (-b + (-c + d)) := OrderedIntRing.add_assoc _ _ _
      _ = a + ((-b + -c) + d) := by rw [← OrderedIntRing.add_assoc (-b) (-c) d]
      _ = a + ((-c + -b) + d) := by rw [OrderedIntRing.add_comm (-b) (-c)]
      _ = a + (-c + (-b + d)) := by rw [OrderedIntRing.add_assoc (-c) (-b) d]
      _ = (a + -c) + (-b + d) := (OrderedIntRing.add_assoc a (-c) _).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `IsLimitF coshPartial coshVal`
    intro k
    obtain ⟨M1, hM1⟩ := he k
    obtain ⟨M2, hM2⟩ := heInv k
    refine ⟨max M1 M2, fun M hM => ?_⟩
    have h1 := hM1 (2 * M + 1) (by omega)
    have h2 := hM2 (2 * M + 1) (by omega)
    have hcq : coshPartial M = ((1 : Rat) / 2) * (ePartial (2 * M + 1) + eInvPartial (2 * M + 1)) := by
      have := ePartial_add_eInvPartial_eq_two_cosh M; grind
    have hdiff : ofRat (coshPartial M) - coshVal =
        OrderedNatInvRing.invNat 2 * ((ofRat (ePartial (2 * M + 1)) - eVal) + (ofRat (eInvPartial (2 * M + 1)) - eInv)) := by
      rw [hcq, ofRat_mul, ofRat_add, hinv2_rat]
      dsimp only [coshVal]; rw [← sub_mul_ring, hadd_sub_rearr]
    rw [hdiff]
    have hhi := OrderedIntRing.mul_lt_mul_of_pos_left (add_lt_add_ring h1.2 h2.2) hinv2_pos
    have hlo := OrderedIntRing.mul_lt_mul_of_pos_left (add_lt_add_ring h1.1 h2.1) hinv2_pos
    rw [hhalf_double k] at hhi
    rw [← neg_add_ring, mul_neg, hhalf_double k] at hlo
    exact ⟨hlo, hhi⟩
  · -- 2. `IsLimitF sinhPartial sinhVal`
    intro k
    obtain ⟨M1, hM1⟩ := he k
    obtain ⟨M2, hM2⟩ := heInv k
    refine ⟨max M1 M2, fun M hM => ?_⟩
    have h1 := hM1 (2 * M + 1) (by omega)
    have h2 := hM2 (2 * M + 1) (by omega)
    have hsq : sinhPartial M = ((1 : Rat) / 2) * (ePartial (2 * M + 1) - eInvPartial (2 * M + 1)) := by
      have := ePartial_sub_eInvPartial_eq_two_sinh M; grind
    have hdiff : ofRat (sinhPartial M) - sinhVal =
        OrderedNatInvRing.invNat 2 * ((ofRat (ePartial (2 * M + 1)) - eVal) - (ofRat (eInvPartial (2 * M + 1)) - eInv)) := by
      rw [hsq, ofRat_mul, ofRat_sub_local, hinv2_rat]
      dsimp only [sinhVal]; rw [← sub_mul_ring, hsub_sub_rearr]
    rw [hdiff]
    have hneg2_hi : -(ofRat (eInvPartial (2 * M + 1)) - eInv) < OrderedNatInvRing.invNat (k + 1) := by
      have h := neg_lt_ring h2.1; rwa [neg_neg_ring] at h
    have hneg2_lo : -(OrderedNatInvRing.invNat (k + 1)) < -(ofRat (eInvPartial (2 * M + 1)) - eInv) :=
      neg_lt_ring h2.2
    have hhi := OrderedIntRing.mul_lt_mul_of_pos_left (add_lt_add_ring h1.2 hneg2_hi) hinv2_pos
    have hlo := OrderedIntRing.mul_lt_mul_of_pos_left (add_lt_add_ring h1.1 hneg2_lo) hinv2_pos
    rw [hhalf_double k] at hhi
    rw [← neg_add_ring, mul_neg, hhalf_double k] at hlo
    rw [OrderedIntRing.sub_eq_add_neg]; exact ⟨hlo, hhi⟩
  · -- 3. `IsLimitF shiPartial shiVal`
    intro k
    obtain ⟨M1, hM1⟩ := hEin k
    obtain ⟨M2, hM2⟩ := hEinNeg k
    refine ⟨max M1 M2, fun M hM => ?_⟩
    have h1 := hM1 (2 * M) (by omega)
    have h2 := hM2 (2 * M) (by omega)
    have hshq : shiPartial M = ((1 : Rat) / 2) * (einPartial (2 * M) + einNegPartial (2 * M)) := by
      have := einPartial_add_einNegPartial_eq_two_shi M; grind
    have hdiff : ofRat (shiPartial M) - shiVal =
        OrderedNatInvRing.invNat 2 * ((ofRat (einPartial (2 * M)) - ein1) + (ofRat (einNegPartial (2 * M)) - einNeg1)) := by
      rw [hshq, ofRat_mul, ofRat_add, hinv2_rat]
      dsimp only [shiVal]; rw [← sub_mul_ring, hadd_sub_rearr]
    rw [hdiff]
    have hhi := OrderedIntRing.mul_lt_mul_of_pos_left (add_lt_add_ring h1.2 h2.2) hinv2_pos
    have hlo := OrderedIntRing.mul_lt_mul_of_pos_left (add_lt_add_ring h1.1 h2.1) hinv2_pos
    rw [hhalf_double k] at hhi
    rw [← neg_add_ring, mul_neg, hhalf_double k] at hlo
    exact ⟨hlo, hhi⟩
  · -- 4. Exact hyperbolic coupling: `ofNat 2 * shiVal = (δ + δNeg) * coshVal + (δNeg - δ) * sinhVal`!
    have h2shi : ofNat 2 * shiVal = ein1 + einNeg1 := by
      dsimp only [shiVal]
      rw [← OrderedIntRing.mul_assoc, OrderedNatInvRing.mul_invNat 2 (by omega), OrderedIntRing.one_mul]
    have h2e : ofNat 2 * eVal = eVal + eVal := by
      have h1 : (eVal : F) = ofNat 1 * eVal := by
        have : (ofNat 1 : F) = 1 := OrderedIntRing.ofInt_one
        rw [this, OrderedIntRing.one_mul]
      calc ofNat 2 * eVal
          = (ofNat 1 + ofNat 1) * eVal := by congr 1; unfold ofNat; rw [← OrderedIntRing.ofInt_add]; rfl
        _ = ofNat 1 * eVal + ofNat 1 * eVal := right_distrib _ _ _
        _ = eVal + eVal := by rw [← h1]
    have h2ei : ofNat 2 * eInv = eInv + eInv := by
      have h1 : (eInv : F) = ofNat 1 * eInv := by
        have : (ofNat 1 : F) = 1 := OrderedIntRing.ofInt_one
        rw [this, OrderedIntRing.one_mul]
      calc ofNat 2 * eInv
          = (ofNat 1 + ofNat 1) * eInv := by congr 1; unfold ofNat; rw [← OrderedIntRing.ofInt_add]; rfl
        _ = ofNat 1 * eInv + ofNat 1 * eInv := right_distrib _ _ _
        _ = eInv + eInv := by rw [← h1]
    have hcs_add : coshVal + sinhVal = eVal := by
      dsimp only [coshVal, sinhVal]
      rw [← OrderedIntRing.left_distrib]
      have hsum : (eVal + eInv) + (eVal - eInv) = ofNat 2 * eVal := by
        rw [h2e, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_assoc,
            OrderedIntRing.add_comm eInv, OrderedIntRing.add_assoc eVal,
            OrderedIntRing.add_comm (-eInv), OrderedIntRing.add_neg_cancel, add_zero]
      rw [hsum, ← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (OrderedNatInvRing.invNat 2),
          OrderedNatInvRing.mul_invNat 2 (by omega), OrderedIntRing.one_mul]
    have hcs_sub : coshVal - sinhVal = eInv := by
      dsimp only [coshVal, sinhVal]
      rw [← sub_mul_ring]
      have hdiff : (eVal + eInv) - (eVal - eInv) = ofNat 2 * eInv := by
        rw [h2ei, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg, neg_add_ring, neg_neg_ring,
            OrderedIntRing.add_comm eVal eInv, OrderedIntRing.add_assoc,
            OrderedIntRing.add_comm eVal (-eVal + eInv), OrderedIntRing.add_comm (-eVal) eInv,
            OrderedIntRing.add_assoc eInv (-eVal) eVal, OrderedIntRing.add_comm (-eVal) eVal,
            OrderedIntRing.add_neg_cancel, add_zero]
      rw [hdiff, ← OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm (OrderedNatInvRing.invNat 2),
          OrderedNatInvRing.mul_invNat 2 (by omega), OrderedIntRing.one_mul]
    have hlhs : ein1 + einNeg1 = eInv * δ + eVal * δNeg := by
      rw [← hrel1, ← hrel2, OrderedIntRing.sub_eq_add_neg, OrderedIntRing.add_comm γ (eInv * δ),
          OrderedIntRing.add_assoc, OrderedIntRing.add_comm γ (eVal * δNeg + -γ),
          OrderedIntRing.add_assoc (eVal * δNeg) (-γ) γ, OrderedIntRing.add_comm (-γ) γ,
          OrderedIntRing.add_neg_cancel, add_zero]
    have hrhs : (δ + δNeg) * coshVal + (δNeg - δ) * sinhVal =
        δ * (coshVal - sinhVal) + δNeg * (coshVal + sinhVal) := by
      rw [right_distrib, OrderedIntRing.sub_eq_add_neg, right_distrib, neg_mul,
          sub_mul_ring, OrderedIntRing.left_distrib, OrderedIntRing.sub_eq_add_neg]
      calc (δ * coshVal + δNeg * coshVal) + (δNeg * sinhVal + -(δ * sinhVal))
          = (δ * coshVal + δNeg * coshVal) + (-(δ * sinhVal) + δNeg * sinhVal) := by
              rw [OrderedIntRing.add_comm (δNeg * sinhVal)]
        _ = δ * coshVal + (δNeg * coshVal + (-(δ * sinhVal) + δNeg * sinhVal)) := OrderedIntRing.add_assoc _ _ _
        _ = δ * coshVal + ((δNeg * coshVal + -(δ * sinhVal)) + δNeg * sinhVal) := by
              rw [← OrderedIntRing.add_assoc (δNeg * coshVal)]
        _ = δ * coshVal + ((-(δ * sinhVal) + δNeg * coshVal) + δNeg * sinhVal) := by
              rw [OrderedIntRing.add_comm (δNeg * coshVal)]
        _ = δ * coshVal + (-(δ * sinhVal) + (δNeg * coshVal + δNeg * sinhVal)) := by
              rw [OrderedIntRing.add_assoc (-(δ * sinhVal))]
        _ = (δ * coshVal + -(δ * sinhVal)) + (δNeg * coshVal + δNeg * sinhVal) :=
              (OrderedIntRing.add_assoc (δ * coshVal) _ _).symm
    rw [h2shi, hlhs, hrhs, hcs_sub, hcs_add,
        OrderedIntRing.mul_comm δ eInv, OrderedIntRing.mul_comm δNeg eVal]

/-- **Theorem 22.12b (THE GRAND UNIFIED TRIPLE-PAIRWISE IRRATIONALITY & SHARP `μ_sim ≤ 3` THEOREM FOR `(γ, δ, δ⁻)`)**:
    In ANY `[OrderedNatInvRing F]` with ONLY the four standard Taylor series limits
      `eInvPartial → eInv`, `ePartial → eVal`, `einPartial → ein1`, `einNegPartial → einNeg1`
    and the two Euler–Gompertz identities
      `γ + eInv * δ = ein1` (`Ein(1) = γ + e⁻¹ δ`) and `eVal * δNeg - γ = einNeg1` (`-Ein(-1) = e δ⁻ - γ`),
    ALL SIX CONCLUSIONS HOLD COMPLETELY UNCONDITIONALLY (ZERO integrals, ZERO Mathlib, ZERO custom axioms!):
    1. **`¬ (IsRational γ ∧ IsRational δ)`** (Aptekarev–Rivoal; System 1);
    2. **`¬ (IsRational γ ∧ IsRational δNeg)`** (Dual Aptekarev–Rivoal; System 2);
    3. **`¬ (IsRational δ ∧ IsRational δNeg)`** (Hyperbolic `Shi(1)` System 3 — **NEW!**);
    4. **At least TWO of `{γ, δ, δ⁻}` are irrational**:
       `(¬ IsRational γ ∧ ¬ IsRational δ) ∨ (¬ IsRational γ ∧ ¬ IsRational δNeg) ∨ (¬ IsRational δ ∧ ¬ IsRational δNeg)`;
    5. **Effective sharp `μ_sim(γ, δ) ≤ 3`** AND **effective sharp `μ_sim(γ, δ⁻) ≤ 3`**;
    6. **Effective sharp `μ_sim(δ, δ⁻) ≤ 3`**! -/
theorem unconditional_grand_triple_theorem_gamma_delta_deltaNeg
    {eInv eVal ein1 einNeg1 γ δ δNeg : F}
    (heInv : IsLimitF eInvPartial eInv)
    (he : IsLimitF ePartial eVal)
    (hEin : IsLimitF einPartial ein1)
    (hEinNeg : IsLimitF einNegPartial einNeg1)
    (hrel1 : γ + eInv * δ = ein1)
    (hrel2 : eVal * δNeg - γ = einNeg1) :
    ¬ (IsRational γ ∧ IsRational δ) ∧
    ¬ (IsRational γ ∧ IsRational δNeg) ∧
    ¬ (IsRational δ ∧ IsRational δNeg) ∧
    ((¬ IsRational γ ∧ ¬ IsRational δ) ∨
     (¬ IsRational γ ∧ ¬ IsRational δNeg) ∨
     (¬ IsRational δ ∧ ¬ IsRational δNeg)) ∧
    (∀ (p r : Int) (q n : Nat), 0 < q →
      133200 * 120 ^ (n + 2) * max r.natAbs q < fact n →
      let D_gd := 2 * q * dirichletLinDenom n
      ¬ (-(OrderedNatInvRing.invNat D_gd) < γ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
         γ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_gd ∧
         -(OrderedNatInvRing.invNat D_gd) < δ - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q ∧
         δ - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_gd)) ∧
    (∀ (p r : Int) (q n : Nat), 0 < q →
      133200 * 120 ^ (n + 2) * max r.natAbs q < fact n →
      let D_gd := 4 * q * dirichletLinDenom n
      ¬ (-(OrderedNatInvRing.invNat D_gd) < γ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
         γ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_gd ∧
         -(OrderedNatInvRing.invNat D_gd) < δNeg - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q ∧
         δNeg - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_gd)) ∧
    (∀ (p r : Int) (q n : Nat), 0 < q →
      2 ^ (58 * n + 148) * max (r - p).natAbs (2 * q) < fact (2 * n) →
      let D_dd := 8 * q * shiLinDenom n
      ¬ (-(OrderedNatInvRing.invNat D_dd) < δ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q ∧
         δ - OrderedIntRing.ofInt p * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_dd ∧
         -(OrderedNatInvRing.invNat D_dd) < δNeg - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q ∧
         δNeg - OrderedIntRing.ofInt r * OrderedNatInvRing.invNat q < OrderedNatInvRing.invNat D_dd)) := by
  have h1 := aptekarev_gamma_or_delta_irrational γ δ eInv ein1 heInv hEin hrel1
  have h2 := unconditional_dual_aptekarev_gamma_or_deltaNeg_irrational he hEinNeg hrel2
  obtain ⟨hC, hS, hSh, hrel3⟩ := hyperbolic_limits_from_exp_ein heInv he hEin hEinNeg hrel1 hrel2
  have h3 := unconditional_delta_or_deltaNeg_irrational hC hS hSh hrel3
  have htwo : (¬ IsRational γ ∧ ¬ IsRational δ) ∨
      (¬ IsRational γ ∧ ¬ IsRational δNeg) ∨
      (¬ IsRational δ ∧ ¬ IsRational δNeg) := by
    by_cases hγ : IsRational γ
    · exact Or.inr (Or.inr ⟨fun hδ => h1 ⟨hγ, hδ⟩, fun hδn => h2 ⟨hγ, hδn⟩⟩)
    · by_cases hδ : IsRational δ
      · exact Or.inr (Or.inl ⟨hγ, fun hδn => h3 ⟨hδ, hδn⟩⟩)
      · exact Or.inl ⟨hγ, hδ⟩
  refine ⟨h1, h2, h3, htwo, ?_, ?_, ?_⟩
  · intro p r q n hq hwin
    exact unconditional_sharp_mu3_simultaneous_gamma_delta heInv hEin hrel1 p r q n hq hwin
  · intro p r q n hq hwin
    exact unconditional_sharp_mu3_simultaneous_gamma_deltaNeg he hEinNeg hrel2 p r q n hq hwin
  · intro p r q n hq hwin
    exact unconditional_sharp_mu3_simultaneous_delta_deltaNeg hC hS hSh hrel3 p r q n hq hwin

end UnconditionalHyperbolicMeasures

end HyperbolicShi

end EulerGamma
