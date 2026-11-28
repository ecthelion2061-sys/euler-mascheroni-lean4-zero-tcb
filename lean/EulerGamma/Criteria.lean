/-!
# EulerGamma.Criteria

Self-contained, zero-`sorry`, zero-axiom Lean 4 formalization of the abstract
Diophantine irrationality and obstruction criteria used in our attack on the
Euler–Mascheroni constant `γ`:

1. `irrational_of_small_linear_forms`: Classical linear-form criterion (`0 < q γ - p < 1/B`).
2. `irrational_of_small_int_poly`: 2026 Fauzan / Litsey / Brown determinantal polynomial
   criterion (`0 < P(γ)` and `b^D * P(γ) < 1` for integer polynomials `P ∈ ℤ[X]`).
3. `irrational_or_irrational_of_aptekarev_forms`: Aptekarev's simultaneous `(γ, δ)`
   criterion (`0 < u δ - v γ + w < 1/B` implies `¬ (IsRational γ ∧ IsRational δ)`).
4. `positive_cone_lattice_width_obstruction`: Formal proof of our Phase-2
   Positive-Cone Lattice-Width Obstruction Theorem (if `γ = a / b`, then no integer
   polynomial `A ∈ ℤ^{n+1}` can produce a linear form `I(A) = A(1)γ - ∑ a_k H_k` with
   `0 < I(A)` and `(b * d_n) * I(A) < 1`).

All theorems are proved over an arbitrary ordered commutative ring `F` with an
order-preserving integer embedding `ofInt : Int → F` (which includes `ℚ` and `ℝ`).
A concrete instance for `Int` is included to certify non-vacuity.
-/

namespace EulerGamma

/-- Minimal ordered commutative ring interface with an order-preserving homomorphism from `ℤ`.
Every ordered field of characteristic 0 (in particular `ℚ` and `ℝ`) is an instance. -/
class OrderedIntRing (F : Type u) extends Add F, Sub F, Mul F, Neg F, Zero F, One F, LT F, LE F where
  ofInt : Int → F
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : F, a + b = b + a
  zero_add : ∀ a : F, 0 + a = a
  add_neg_cancel : ∀ a : F, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : F, a - b = a + (-b)
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : F, a * b = b * a
  one_mul : ∀ a : F, 1 * a = a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  ofInt_zero : ofInt 0 = 0
  ofInt_one : ofInt 1 = 1
  ofInt_add : ∀ m n : Int, ofInt (m + n) = ofInt m + ofInt n
  ofInt_neg : ∀ m : Int, ofInt (-m) = -ofInt m
  ofInt_mul : ∀ m n : Int, ofInt (m * n) = ofInt m * ofInt n
  ofInt_lt_iff : ∀ m n : Int, ofInt m < ofInt n ↔ m < n
  lt_trans : ∀ {a b c : F}, a < b → b < c → a < c
  lt_irrefl : ∀ a : F, ¬ (a < a)
  add_lt_add_left : ∀ {a b c : F}, b < c → a + b < a + c
  mul_pos : ∀ {a b : F}, 0 < a → 0 < b → 0 < a * b
  mul_lt_mul_of_pos_left : ∀ {a b c : F}, b < c → 0 < a → a * b < a * c
  neg_pos_of_neg : ∀ {a : F}, a < 0 → 0 < -a
  lt_trichotomy : ∀ a b : F, a < b ∨ a = b ∨ b < a

/-- Concrete non-vacuity check: `ℤ` itself satisfies `OrderedIntRing`. -/
instance : OrderedIntRing Int where
  ofInt := id
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun _ _ => rfl
  ofInt_neg := fun _ => rfl
  ofInt_mul := fun _ _ => rfl
  ofInt_lt_iff := fun _ _ => Iff.rfl
  lt_trans := Int.lt_trans
  lt_irrefl := Int.lt_irrefl
  add_lt_add_left := fun {a _ _} h => Int.add_lt_add_left h a
  mul_pos := fun ha hb => Int.mul_pos ha hb
  mul_lt_mul_of_pos_left := fun hbc ha => Int.mul_lt_mul_of_pos_left hbc ha
  neg_pos_of_neg := fun h => by omega
  lt_trichotomy := Int.lt_trichotomy

section Algebra

variable {F : Type u} [OrderedIntRing F]

def ofNat (n : Nat) : F := OrderedIntRing.ofInt (n : Int)

theorem add_zero (a : F) : a + 0 = a := by
  rw [OrderedIntRing.add_comm, OrderedIntRing.zero_add]

theorem mul_one (a : F) : a * 1 = a := by
  rw [OrderedIntRing.mul_comm, OrderedIntRing.one_mul]

theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [OrderedIntRing.mul_comm, OrderedIntRing.left_distrib,
      OrderedIntRing.mul_comm c a, OrderedIntRing.mul_comm c b]

theorem mul_zero (a : F) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 := by
    rw [← OrderedIntRing.left_distrib, OrderedIntRing.zero_add]
  have h2 : (a * 0 + a * 0) + -(a * 0) = a * 0 + -(a * 0) := congrArg (· + -(a * 0)) h
  rw [OrderedIntRing.add_assoc, OrderedIntRing.add_neg_cancel, add_zero] at h2
  exact h2

theorem zero_mul (a : F) : 0 * a = 0 := by
  rw [OrderedIntRing.mul_comm, mul_zero]

theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← right_distrib, OrderedIntRing.add_neg_cancel, zero_mul]
  have h2 : -(a * b) + (a * b + (-a) * b) = -(a * b) + 0 := congrArg (-(a * b) + ·) h
  rw [← OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-(a * b)) (a * b),
      OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add, add_zero] at h2
  exact h2

theorem mul_neg (a b : F) : a * (-b) = -(a * b) := by
  rw [OrderedIntRing.mul_comm, neg_mul, OrderedIntRing.mul_comm]

theorem ofInt_sub (m n : Int) :
    (OrderedIntRing.ofInt (m - n) : F) = OrderedIntRing.ofInt m - OrderedIntRing.ofInt n := by
  rw [Int.sub_eq_add_neg, OrderedIntRing.ofInt_add, OrderedIntRing.ofInt_neg,
      OrderedIntRing.sub_eq_add_neg]

/-- Natural power in `F`. -/
def powF (a : F) : Nat → F
  | 0 => 1
  | n + 1 => powF a n * a

theorem powF_add (a : F) (m n : Nat) : powF a (m + n) = powF a m * powF a n := by
  induction n with
  | zero => simp [powF, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, powF, powF, ih, OrderedIntRing.mul_assoc]

theorem ofInt_pow (m : Int) (n : Nat) :
    (OrderedIntRing.ofInt (m ^ n) : F) = powF (OrderedIntRing.ofInt m) n := by
  induction n with
  | zero => simp [powF, OrderedIntRing.ofInt_one]
  | succ k ih =>
    rw [Int.pow_succ, OrderedIntRing.ofInt_mul, powF, ih]

theorem powF_pos {a : F} (ha : 0 < a) (n : Nat) : 0 < powF a n := by
  induction n with
  | zero =>
    change (0 : F) < (1 : F)
    rw [← OrderedIntRing.ofInt_zero, ← OrderedIntRing.ofInt_one, OrderedIntRing.ofInt_lt_iff]
    omega
  | succ k ih =>
    exact OrderedIntRing.mul_pos ih ha

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : F) < ofNat n := by
  unfold ofNat
  rw [← OrderedIntRing.ofInt_zero]
  exact (OrderedIntRing.ofInt_lt_iff 0 (n : Int)).mpr (by omega)

theorem ofNat_mul (m n : Nat) : (ofNat (m * n) : F) = ofNat m * ofNat n := by
  unfold ofNat
  rw [Int.natCast_mul, OrderedIntRing.ofInt_mul]

/-- Fundamental discreteness lemma: no integer lies strictly between `0` and `1`. -/
theorem int_not_between_zero_and_one (z : Int) :
    ¬ ((0 : F) < OrderedIntRing.ofInt z ∧ OrderedIntRing.ofInt z < (1 : F)) := by
  intro ⟨h0, h1⟩
  rw [← OrderedIntRing.ofInt_zero, OrderedIntRing.ofInt_lt_iff] at h0
  rw [← OrderedIntRing.ofInt_one, OrderedIntRing.ofInt_lt_iff] at h1
  omega

/-- An element `x : F` is rational if `b * x = a` for some `a : ℤ` and `b : ℕ` with `b > 0`. -/
def IsRational (x : F) : Prop :=
  ∃ (a : Int) (b : Nat), 0 < b ∧ ofNat b * x = OrderedIntRing.ofInt a

/-! ### Criterion 1: Classical Small Linear Forms Criterion -/

/-- If for every positive denominator bound `B : ℕ`, there exist integers `p, q`
such that `0 < q * ξ - p` and `B * (q * ξ - p) < 1`, then `ξ` is irrational. -/
theorem irrational_of_small_linear_forms (ξ : F)
    (H : ∀ B : Nat, 0 < B →
      ∃ p q : Int,
        0 < OrderedIntRing.ofInt q * ξ - OrderedIntRing.ofInt p ∧
        ofNat B * (OrderedIntRing.ofInt q * ξ - OrderedIntRing.ofInt p) < 1) :
    ¬ IsRational ξ := by
  intro ⟨a, b, hb, hba⟩
  obtain ⟨p, q, hpos, hlt⟩ := H b hb
  have hb_pos : (0 : F) < ofNat b := ofNat_pos hb
  have hval : ofNat b * (OrderedIntRing.ofInt q * ξ - OrderedIntRing.ofInt p) =
      OrderedIntRing.ofInt (q * a - (b : Int) * p) := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.left_distrib,
        mul_neg, ← OrderedIntRing.mul_assoc,
        OrderedIntRing.mul_comm (ofNat b) (OrderedIntRing.ofInt q), OrderedIntRing.mul_assoc,
        hba]
    unfold ofNat
    rw [← OrderedIntRing.ofInt_mul, ← OrderedIntRing.ofInt_mul,
        ← OrderedIntRing.sub_eq_add_neg, ← ofInt_sub]
  have h0 : (0 : F) < OrderedIntRing.ofInt (q * a - (b : Int) * p) := by
    rw [← hval]
    exact OrderedIntRing.mul_pos hb_pos hpos
  have h1 : OrderedIntRing.ofInt (q * a - (b : Int) * p) < (1 : F) := by
    rw [← hval]
    exact hlt
  exact int_not_between_zero_and_one (F := F) (q * a - (b : Int) * p) ⟨h0, h1⟩

/-! ### Criterion 2: 2026 Fauzan / Litsey / Brown Integer Polynomial Criterion -/

/-- Evaluate a polynomial `P = [c_0, c_1, ..., c_{d-1}]` (ascending powers) at `x : F`. -/
def evalPoly (cs : List Int) (x : F) : F :=
  match cs with
  | [] => 0
  | c :: rest => OrderedIntRing.ofInt c + x * evalPoly rest x

/-- Homogenized integer value `b^{cs.length} * P(a / b) ∈ ℤ`. -/
def homogPolyInt (cs : List Int) (a b : Int) : Int :=
  match cs with
  | [] => 0
  | c :: rest => c * b ^ (rest.length + 1) + a * homogPolyInt rest a b

/-- Clearing-of-denominators identity: if `b * x = a`, then
`b^{cs.length} * evalPoly cs x = ofInt (homogPolyInt cs a b)`. -/
theorem clear_denom_evalPoly (cs : List Int) (a : Int) (b : Nat) (x : F)
    (hbx : ofNat b * x = OrderedIntRing.ofInt a) :
    powF (ofNat b) cs.length * evalPoly cs x =
      OrderedIntRing.ofInt (homogPolyInt cs a (b : Int)) := by
  induction cs with
  | nil =>
    simp [evalPoly, homogPolyInt, mul_zero, OrderedIntRing.ofInt_zero]
  | cons c rest ih =>
    simp only [List.length_cons, evalPoly, homogPolyInt]
    rw [OrderedIntRing.left_distrib]
    have h1 : powF (ofNat b : F) (rest.length + 1) * OrderedIntRing.ofInt c =
        OrderedIntRing.ofInt (c * (b : Int) ^ (rest.length + 1)) := by
      unfold ofNat
      rw [OrderedIntRing.mul_comm, OrderedIntRing.ofInt_mul, ofInt_pow]
    have h2 : powF (ofNat b : F) (rest.length + 1) * (x * evalPoly rest x) =
        OrderedIntRing.ofInt (a * homogPolyInt rest a (b : Int)) := by
      change (powF (ofNat b) rest.length * ofNat b) * (x * evalPoly rest x) = _
      calc (powF (ofNat b) rest.length * ofNat b) * (x * evalPoly rest x)
          = (ofNat b * x) * (powF (ofNat b) rest.length * evalPoly rest x) := by
              rw [OrderedIntRing.mul_assoc,
                  ← OrderedIntRing.mul_assoc (ofNat b) x (evalPoly rest x),
                  OrderedIntRing.mul_comm (powF (ofNat b) rest.length),
                  OrderedIntRing.mul_assoc (ofNat b * x),
                  OrderedIntRing.mul_comm (evalPoly rest x)]
        _ = OrderedIntRing.ofInt a * OrderedIntRing.ofInt (homogPolyInt rest a (b : Int)) := by
              rw [hbx, ih]
        _ = OrderedIntRing.ofInt (a * homogPolyInt rest a (b : Int)) := by
              rw [← OrderedIntRing.ofInt_mul]
    rw [h1, h2, ← OrderedIntRing.ofInt_add]

/-- **2026 Determinantal / Polynomial Irrationality Criterion** (generalizing Fauzan / Litsey / Brown):
If for every positive integer `b`, there exists an integer polynomial `P` (represented by its
coefficient list `cs : List Int`) such that `0 < P(ξ)` and `b^{cs.length} * P(ξ) < 1`,
then `ξ` is irrational. -/
theorem irrational_of_small_int_poly (ξ : F)
    (H : ∀ b : Nat, 0 < b →
      ∃ cs : List Int, 0 < evalPoly cs ξ ∧ powF (ofNat b) cs.length * evalPoly cs ξ < 1) :
    ¬ IsRational ξ := by
  intro ⟨a, b, hb, hba⟩
  obtain ⟨cs, hpos, hlt⟩ := H b hb
  have hb_pow_pos : (0 : F) < powF (ofNat b) cs.length := powF_pos (ofNat_pos hb) cs.length
  have hclear := clear_denom_evalPoly cs a b ξ hba
  have h0 : (0 : F) < OrderedIntRing.ofInt (homogPolyInt cs a (b : Int)) := by
    rw [← hclear]
    exact OrderedIntRing.mul_pos hb_pow_pos hpos
  have h1 : OrderedIntRing.ofInt (homogPolyInt cs a (b : Int)) < (1 : F) := by
    rw [← hclear]
    exact hlt
  exact int_not_between_zero_and_one (F := F) (homogPolyInt cs a (b : Int)) ⟨h0, h1⟩

/-! ### Criterion 3: Aptekarev Simultaneous `(γ, δ)` Irrationality Criterion -/

/-- **Aptekarev's Criterion (arXiv:0902.1768)**:
If for every `B > 0` there exist integers `u, v, w` such that
`0 < u * δ - v * γ + w` and `B * (u * δ - v * γ + w) < 1`,
then at least one of `γ` or `δ` is irrational (`¬ (IsRational γ ∧ IsRational δ)`). -/
theorem irrational_or_irrational_of_aptekarev_forms (γ δ : F)
    (H : ∀ B : Nat, 0 < B →
      ∃ u v w : Int,
        0 < OrderedIntRing.ofInt u * δ - OrderedIntRing.ofInt v * γ + OrderedIntRing.ofInt w ∧
        ofNat B * (OrderedIntRing.ofInt u * δ - OrderedIntRing.ofInt v * γ + OrderedIntRing.ofInt w) < 1) :
    ¬ (IsRational γ ∧ IsRational δ) := by
  intro ⟨⟨a1, b1, hb1, h1⟩, ⟨a2, b2, hb2, h2⟩⟩
  have hb12 : 0 < b1 * b2 := Nat.mul_pos hb1 hb2
  obtain ⟨u, v, w, hpos, hlt⟩ := H (b1 * b2) hb12
  have hb12_pos : (0 : F) < ofNat (b1 * b2) := ofNat_pos hb12
  have hprod : (ofNat (b1 * b2) : F) = ofNat b1 * ofNat b2 := ofNat_mul b1 b2
  have hterm1 : ofNat (b1 * b2) * (OrderedIntRing.ofInt u * δ) =
      OrderedIntRing.ofInt (u * (b1 : Int) * a2) := by
    rw [hprod]
    calc (ofNat b1 * ofNat b2) * (OrderedIntRing.ofInt u * δ)
        = (OrderedIntRing.ofInt u * ofNat b1) * (ofNat b2 * δ) := by
            rw [OrderedIntRing.mul_assoc,
                ← OrderedIntRing.mul_assoc (ofNat b2) (OrderedIntRing.ofInt u) δ,
                OrderedIntRing.mul_comm (ofNat b2) (OrderedIntRing.ofInt u),
                OrderedIntRing.mul_assoc (OrderedIntRing.ofInt u) (ofNat b2) δ,
                ← OrderedIntRing.mul_assoc (ofNat b1) (OrderedIntRing.ofInt u),
                OrderedIntRing.mul_comm (ofNat b1) (OrderedIntRing.ofInt u)]
      _ = (OrderedIntRing.ofInt u * ofNat b1) * OrderedIntRing.ofInt a2 := by rw [h2]
      _ = OrderedIntRing.ofInt (u * (b1 : Int) * a2) := by
            unfold ofNat
            rw [← OrderedIntRing.ofInt_mul, ← OrderedIntRing.ofInt_mul]
  have hterm2 : ofNat (b1 * b2) * (OrderedIntRing.ofInt v * γ) =
      OrderedIntRing.ofInt (v * (b2 : Int) * a1) := by
    rw [hprod]
    calc (ofNat b1 * ofNat b2) * (OrderedIntRing.ofInt v * γ)
        = (OrderedIntRing.ofInt v * ofNat b2) * (ofNat b1 * γ) := by
            rw [OrderedIntRing.mul_comm (ofNat b1) (ofNat b2),
                OrderedIntRing.mul_assoc,
                ← OrderedIntRing.mul_assoc (ofNat b1) (OrderedIntRing.ofInt v) γ,
                OrderedIntRing.mul_comm (ofNat b1) (OrderedIntRing.ofInt v),
                OrderedIntRing.mul_assoc (OrderedIntRing.ofInt v) (ofNat b1) γ,
                ← OrderedIntRing.mul_assoc (ofNat b2) (OrderedIntRing.ofInt v),
                OrderedIntRing.mul_comm (ofNat b2) (OrderedIntRing.ofInt v)]
      _ = (OrderedIntRing.ofInt v * ofNat b2) * OrderedIntRing.ofInt a1 := by rw [h1]
      _ = OrderedIntRing.ofInt (v * (b2 : Int) * a1) := by
            unfold ofNat
            rw [← OrderedIntRing.ofInt_mul, ← OrderedIntRing.ofInt_mul]
  have hterm3 : (ofNat (b1 * b2) : F) * OrderedIntRing.ofInt w =
      OrderedIntRing.ofInt (((b1 * b2 : Nat) : Int) * w) := by
    unfold ofNat
    rw [← OrderedIntRing.ofInt_mul]
  let Z : Int := u * (b1 : Int) * a2 - v * (b2 : Int) * a1 + ((b1 * b2 : Nat) : Int) * w
  have hval : ofNat (b1 * b2) *
      (OrderedIntRing.ofInt u * δ - OrderedIntRing.ofInt v * γ + OrderedIntRing.ofInt w) =
      OrderedIntRing.ofInt Z := by
    rw [OrderedIntRing.left_distrib, OrderedIntRing.sub_eq_add_neg,
        OrderedIntRing.left_distrib, mul_neg, hterm1, hterm2, hterm3,
        ← OrderedIntRing.sub_eq_add_neg, ← ofInt_sub, ← OrderedIntRing.ofInt_add]
  have hz0 : (0 : F) < OrderedIntRing.ofInt Z := by
    rw [← hval]
    exact OrderedIntRing.mul_pos hb12_pos hpos
  have hz1 : OrderedIntRing.ofInt Z < (1 : F) := by
    rw [← hval]
    exact hlt
  exact int_not_between_zero_and_one (F := F) Z ⟨hz0, hz1⟩

/-! ### Criterion 4: Positive-Cone Lattice-Width Obstruction Theorem (Phase 2 Discovery) -/

/-- **Positive-Cone Lattice-Width Obstruction Theorem**:
Suppose `γ = a / b` is rational (`b > 0`) and `d > 0` clears the denominators of the
harmonic part of a linear form `I = q * γ - r` (meaning `d * r = ofInt p` for some `p : ℤ`).
Then `(b * d) * I` is an integer, so NO choice of integer coefficients can make
`0 < I` AND `(b * d) * I < 1`.

In geometric terms, for our 1D Unbalanced `(A, C)` and Prime-Free Mahler cones,
the entire strictly positive slice `Ω_+(n, D; 1/(b d_n))` lies strictly between the two
consecutive integer hyperplanes `⟨w_γ, A⟩ = 0` and `⟨w_γ, A⟩ = 1` (lattice width `< 1`),
so `Ω_+ ∩ ℤ^{n+1} = ∅` regardless of its `(n+1)`-dimensional Euclidean volume. -/
theorem positive_cone_lattice_width_obstruction (γ r : F) (q p a : Int) (b d : Nat)
    (hb : 0 < b) (hd : 0 < d)
    (hγ : ofNat b * γ = OrderedIntRing.ofInt a)
    (hr : ofNat d * r = OrderedIntRing.ofInt p) :
    ¬ (0 < OrderedIntRing.ofInt q * γ - r ∧
       ofNat (b * d) * (OrderedIntRing.ofInt q * γ - r) < 1) := by
  intro ⟨hpos, hlt⟩
  have hbd : 0 < b * d := Nat.mul_pos hb hd
  have hbd_pos : (0 : F) < ofNat (b * d) := ofNat_pos hbd
  have hprod : (ofNat (b * d) : F) = ofNat b * ofNat d := ofNat_mul b d
  have ht1 : ofNat (b * d) * (OrderedIntRing.ofInt q * γ) =
      OrderedIntRing.ofInt (q * (d : Int) * a) := by
    rw [hprod]
    calc (ofNat b * ofNat d) * (OrderedIntRing.ofInt q * γ)
        = (OrderedIntRing.ofInt q * ofNat d) * (ofNat b * γ) := by
            rw [OrderedIntRing.mul_comm (ofNat b) (ofNat d),
                OrderedIntRing.mul_assoc,
                ← OrderedIntRing.mul_assoc (ofNat b) (OrderedIntRing.ofInt q) γ,
                OrderedIntRing.mul_comm (ofNat b) (OrderedIntRing.ofInt q),
                OrderedIntRing.mul_assoc (OrderedIntRing.ofInt q) (ofNat b) γ,
                ← OrderedIntRing.mul_assoc (ofNat d) (OrderedIntRing.ofInt q),
                OrderedIntRing.mul_comm (ofNat d) (OrderedIntRing.ofInt q)]
      _ = (OrderedIntRing.ofInt q * ofNat d) * OrderedIntRing.ofInt a := by rw [hγ]
      _ = OrderedIntRing.ofInt (q * (d : Int) * a) := by
            unfold ofNat
            rw [← OrderedIntRing.ofInt_mul, ← OrderedIntRing.ofInt_mul]
  have ht2 : ofNat (b * d) * r = OrderedIntRing.ofInt ((b : Int) * p) := by
    rw [hprod, OrderedIntRing.mul_assoc, hr]
    unfold ofNat
    rw [← OrderedIntRing.ofInt_mul]
  let Z : Int := q * (d : Int) * a - (b : Int) * p
  have hval : ofNat (b * d) * (OrderedIntRing.ofInt q * γ - r) = OrderedIntRing.ofInt Z := by
    rw [OrderedIntRing.sub_eq_add_neg, OrderedIntRing.left_distrib, mul_neg,
        ht1, ht2, ← OrderedIntRing.sub_eq_add_neg, ← ofInt_sub]
  have hz0 : (0 : F) < OrderedIntRing.ofInt Z := by
    rw [← hval]
    exact OrderedIntRing.mul_pos hbd_pos hpos
  have hz1 : OrderedIntRing.ofInt Z < (1 : F) := by
    rw [← hval]
    exact hlt
  exact int_not_between_zero_and_one (F := F) Z ⟨hz0, hz1⟩

end Algebra

end EulerGamma
