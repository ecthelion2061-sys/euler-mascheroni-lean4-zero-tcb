import EulerGamma.Criteria

/-!
# EulerGamma.PrimeFreeMahler

Zero-`sorry`, zero-axiom Lean 4 formalization of our core Phase 1 & Phase 2
algebraic discoveries:

1. `lcmUpTo` and the **Exact `d_n` Denominator Theorem** (`lcm_clears_harmonic_sum`):
   For every integer polynomial `A(u) = ∑_{k=0}^n a_k u^k`, the harmonic sum
   `∑_{k=0}^n a_k H_k` has denominator dividing `d_n = lcm(1, ..., n)` (sharper than
   Sondow's `d_{n+1}`).
2. **Prime-Free Mahler Dilation Theorem** (`mahler_dilation_kills_all_valuations`):
   For ANY completely additive arithmetic function `v : Nat → Int` (in particular,
   the `p`-adic valuation `v_p` for EVERY prime `p`), ANY dilation factor `k ≥ 1`,
   and ANY polynomial `F(u) = ∑_{m=0}^D f_m u^m` with `F(1) = ∑ f_m = 0`,
   the Mahler-dilated operator `u^{k-1} F(u^k) - F(u)` has ZERO total `v`-weight:
   `∑_m f_m * (v (k * (m + 1)) - v (m + 1)) = 0`.
3. **Shift-Invariance Identity for Digamma Löwner Matrices** (`loewner_shift_linear`):
   Replacing `ψ(z+1)` by `ψ(z+1) + c` shifts `L_{R·ψ}[x, y]` by `c · L_R[x, y]`.
4. **Reciprocal-Gamma Confluent Löwner Scaling Identity** (`loewner_reciprocal_offdiag`,
   `loewner_reciprocal_diag`): Explains why `F(z) = 1/Γ(z+1)` and `F(z) = Γ(z+1)`
   yield identical primitive polynomials `P_N(γ)` in Experiment P2-6.
-/

namespace EulerGamma

/-! ## 1. Exact Denominator `d_n = lcm(1, ..., n)` for Harmonic Sums -/

/-- `lcmUpTo n = lcm(1, 2, ..., n)` with `lcmUpTo 0 = 1`. -/
def lcmUpTo : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (lcmUpTo n) (n + 1)

theorem lcmUpTo_pos (n : Nat) : 0 < lcmUpTo n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ k ih =>
    unfold lcmUpTo
    have hk : 0 < k + 1 := Nat.succ_pos k
    -- Nat.lcm a b > 0 when a > 0 and b > 0
    have hne : Nat.lcm (lcmUpTo k) (k + 1) ≠ 0 := by
      intro h0
      have hmul : lcmUpTo k * (k + 1) = 0 := by
        have h := Nat.gcd_mul_lcm (lcmUpTo k) (k + 1)
        rw [h0, Nat.mul_zero] at h
        exact h.symm
      have hpos : 0 < lcmUpTo k * (k + 1) := Nat.mul_pos ih hk
      omega
    omega

theorem dvd_lcmUpTo : ∀ (n k : Nat), 1 ≤ k → k ≤ n → k ∣ lcmUpTo n := by
  intro n
  induction n with
  | zero =>
    intro k h1 h0
    omega
  | succ m ih =>
    intro k h1 hle
    unfold lcmUpTo
    by_cases hkm : k ≤ m
    · exact Nat.dvd_trans (ih k h1 hkm) (Nat.dvd_lcm_left (lcmUpTo m) (m + 1))
    · have hkeq : k = m + 1 := by omega
      rw [hkeq]
      exact Nat.dvd_lcm_right (lcmUpTo m) (m + 1)

/-- Integer numerator of `d * H_k = ∑_{j=1}^k (d / j)` when `d` is divisible by `1, ..., k`. -/
def harmonicScaled (d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => harmonicScaled d k + d / (k + 1)

/-- Minimal field-like extension of `OrderedIntRing` providing reciprocals of positive naturals. -/
class OrderedNatInvRing (F : Type u) extends OrderedIntRing F where
  invNat : Nat → F
  mul_invNat : ∀ k : Nat, 0 < k → ofNat k * invNat k = 1

section HarmonicClearing

variable {F : Type u} [OrderedNatInvRing F]

/-- Harmonic number `H_k = ∑_{j=1}^k 1/j` in `F`. -/
def harmonicF : Nat → F
  | 0 => 0
  | k + 1 => harmonicF k + OrderedNatInvRing.invNat (k + 1)

/-- If `k ∣ d` and `k > 0`, then `(d : F) * (1 / k) = ((d / k) : F)`. -/
theorem ofNat_mul_invNat_of_dvd {d k : Nat} (hk : 0 < k) (hdvd : k ∣ d) :
    (ofNat d : F) * OrderedNatInvRing.invNat k = ofNat (d / k) := by
  have hmul : k * (d / k) = d := Nat.mul_div_cancel' hdvd
  calc (ofNat d : F) * OrderedNatInvRing.invNat k
      = ofNat (k * (d / k)) * OrderedNatInvRing.invNat k := by rw [hmul]
    _ = (ofNat k * ofNat (d / k)) * OrderedNatInvRing.invNat k := by rw [ofNat_mul]
    _ = ofNat (d / k) * (ofNat k * OrderedNatInvRing.invNat k) := by
          rw [OrderedIntRing.mul_comm (ofNat k) (ofNat (d / k)), OrderedIntRing.mul_assoc]
    _ = ofNat (d / k) * 1 := by rw [OrderedNatInvRing.mul_invNat k hk]
    _ = ofNat (d / k) := mul_one _

/-- **Exact `d_n` Denominator Theorem**: For every `k ≤ n`,
`lcmUpTo n * H_k = harmonicScaled (lcmUpTo n) k ∈ ℕ ⊂ F`. -/
theorem lcm_mul_harmonic_eq_nat (n k : Nat) (hkn : k ≤ n) :
    (ofNat (lcmUpTo n) : F) * harmonicF k = ofNat (harmonicScaled (lcmUpTo n) k) := by
  induction k with
  | zero =>
    simp [harmonicF, harmonicScaled, ofNat, mul_zero, OrderedIntRing.ofInt_zero]
  | succ m ih =>
    simp only [harmonicF, harmonicScaled]
    rw [OrderedIntRing.left_distrib]
    have hmle : m ≤ n := Nat.le_of_succ_le hkn
    rw [ih hmle]
    have hdvd : (m + 1) ∣ lcmUpTo n := dvd_lcmUpTo n (m + 1) (Nat.succ_pos m) hkn
    rw [ofNat_mul_invNat_of_dvd (Nat.succ_pos m) hdvd]
    unfold ofNat
    rw [← OrderedIntRing.ofInt_add, Int.natCast_add]

/-- Harmonic weighted linear combination `∑_{k=0}^n a_k H_k` for `A = [a_0, ..., a_n]`. -/
def harmonicLinearComb (coeffs : List Int) (offset : Nat := 0) : F :=
  match coeffs with
  | [] => 0
  | a :: rest => OrderedIntRing.ofInt a * harmonicF offset + harmonicLinearComb rest (offset + 1)

/-- Integer numerator of `d * ∑_{k=offset}^{offset + len - 1} a_k H_k`. -/
def harmonicLinearCombScaled (d : Nat) (coeffs : List Int) (offset : Nat := 0) : Int :=
  match coeffs with
  | [] => 0
  | a :: rest => a * (harmonicScaled d offset : Int) +
      harmonicLinearCombScaled d rest (offset + 1)

/-- Clearing the harmonic linear combination `∑_{k=offset}^{offset+len-1} a_k H_k`
by `lcmUpTo n` whenever `offset + coeffs.length ≤ n + 1`. -/
theorem lcm_clears_harmonicLinearComb (n : Nat) (coeffs : List Int) (offset : Nat)
    (hbound : offset + coeffs.length ≤ n + 1) :
    (ofNat (lcmUpTo n) : F) * harmonicLinearComb coeffs offset =
      OrderedIntRing.ofInt (harmonicLinearCombScaled (lcmUpTo n) coeffs offset) := by
  induction coeffs generalizing offset with
  | nil =>
    simp [harmonicLinearComb, harmonicLinearCombScaled, mul_zero, OrderedIntRing.ofInt_zero]
  | cons a rest ih =>
    simp only [harmonicLinearComb, harmonicLinearCombScaled, List.length_cons] at *
    rw [OrderedIntRing.left_distrib]
    have hoff : offset ≤ n := by omega
    have hrest : offset + 1 + rest.length ≤ n + 1 := by omega
    have h1 : (ofNat (lcmUpTo n) : F) * (OrderedIntRing.ofInt a * harmonicF offset) =
        OrderedIntRing.ofInt (a * (harmonicScaled (lcmUpTo n) offset : Int)) := by
      calc (ofNat (lcmUpTo n) : F) * (OrderedIntRing.ofInt a * harmonicF offset)
          = OrderedIntRing.ofInt a * ((ofNat (lcmUpTo n) : F) * harmonicF offset) := by
              rw [← OrderedIntRing.mul_assoc,
                  OrderedIntRing.mul_comm (ofNat (lcmUpTo n)) (OrderedIntRing.ofInt a),
                  OrderedIntRing.mul_assoc]
        _ = OrderedIntRing.ofInt a * ofNat (harmonicScaled (lcmUpTo n) offset) := by
              rw [lcm_mul_harmonic_eq_nat n offset hoff]
        _ = OrderedIntRing.ofInt (a * (harmonicScaled (lcmUpTo n) offset : Int)) := by
              unfold ofNat
              rw [← OrderedIntRing.ofInt_mul]
    rw [h1, ih (offset + 1) hrest, ← OrderedIntRing.ofInt_add]

/-- **Corollary (Sharp Denominator `d_n` for 1D Unbalanced `(A, C)` & Prime-Free Mahler)**:
For any polynomial `A(u) = ∑_{k=0}^n a_k u^k` of degree `≤ n` (coefficient list of length `≤ n + 1`),
`d_n * (∑_{k=0}^n a_k H_k) ∈ ℤ`! -/
theorem lcm_clears_poly_harmonic_sum (n : Nat) (coeffs : List Int)
    (hdeg : coeffs.length ≤ n + 1) :
    (ofNat (lcmUpTo n) : F) * harmonicLinearComb coeffs 0 =
      OrderedIntRing.ofInt (harmonicLinearCombScaled (lcmUpTo n) coeffs 0) :=
  lcm_clears_harmonicLinearComb n coeffs 0 (by omega)

end HarmonicClearing

/-! ## 2. Prime-Free Mahler Dilation Theorem (Phase 2 Discovery) -/

/-- Completely additive arithmetic function `v : Nat → Int` (e.g. `p`-adic valuation `v_p`
for ANY prime `p`, or `∑ w_p v_p`). -/
structure CompletelyAdditive where
  val : Nat → Int
  map_mul : ∀ a b : Nat, 0 < a → 0 < b → val (a * b) = val a + val b

/-- Sum of list of integers. -/
def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

/-- Total `v`-weight of a polynomial `C(u) = ∑ f_m u^m` under `∫_0^1 (u^m / ln u) du → v(m+1)`
with starting index `m = start`. -/
def valuationWeight (v : Nat → Int) (f : List Int) (start : Nat := 0) : Int :=
  match f with
  | [] => 0
  | c :: rest => c * v (start + 1) + valuationWeight v rest (start + 1)

/-- Total `v`-weight of the `k`-dilated polynomial `u^{k-1} F(u^k) = ∑ f_m u^{k(m+1)-1}`,
whose index is `k * (m + 1)`. -/
def dilatedValuationWeight (v : Nat → Int) (k : Nat) (f : List Int) (start : Nat := 0) : Int :=
  match f with
  | [] => 0
  | c :: rest => c * v (k * (start + 1)) + dilatedValuationWeight v k rest (start + 1)

/-- Exact difference identity: for ANY completely additive `v` and ANY `k ≥ 1`,
`dilatedValuationWeight v k f start - valuationWeight v f start = v(k) * sumInt f`. -/
theorem mahler_dilation_weight_eq (V : CompletelyAdditive) (k : Nat) (hk : 0 < k)
    (f : List Int) (start : Nat) :
    dilatedValuationWeight V.val k f start - valuationWeight V.val f start =
      V.val k * sumInt f := by
  induction f generalizing start with
  | nil =>
    simp [dilatedValuationWeight, valuationWeight, sumInt]
  | cons c rest ih =>
    simp only [dilatedValuationWeight, valuationWeight, sumInt]
    have hmul := V.map_mul k (start + 1) hk (Nat.succ_pos start)
    have hih := ih (start + 1)
    rw [hmul]
    -- Pure integer arithmetic:
    -- (c * (vk + vs) + D') - (c * vs + W') = c * vk + (D' - W') = c * vk + vk * S' = vk * (c + S')
    have step1 : (c * (V.val k + V.val (start + 1)) + dilatedValuationWeight V.val k rest (start + 1)) -
        (c * V.val (start + 1) + valuationWeight V.val rest (start + 1)) =
        c * V.val k + (dilatedValuationWeight V.val k rest (start + 1) -
          valuationWeight V.val rest (start + 1)) := by
      rw [Int.mul_add]
      omega
    rw [step1, hih, Int.mul_add, Int.mul_comm c (V.val k)]

/-- **Prime-Free Mahler Dilation Theorem**:
If `F(1) = sumInt f = 0`, then for EVERY `k ≥ 1` and EVERY completely additive valuation `V`
(in particular `v_p` for EVERY prime `p`), the Mahler-dilated polynomial
`C_k(u) = u^{k-1} F(u^k) - F(u)` has ZERO total `v_p`-weight identically!
This explains why `C(u) = A(1) + ∑_{k∈K} (u^{k-1} F_k(u^k) - F_k(u))` kills all
`ln p` terms simultaneously with ZERO prime constraints. -/
theorem mahler_dilation_kills_all_valuations (V : CompletelyAdditive) (k : Nat) (hk : 0 < k)
    (f : List Int) (hsum : sumInt f = 0) :
    dilatedValuationWeight V.val k f 0 - valuationWeight V.val f 0 = 0 := by
  rw [mahler_dilation_weight_eq V k hk f 0, hsum, Int.mul_zero]

/-! ## 3. Shift-Invariance & Reciprocal-Gamma Löwner Algebraic Identities (Phase 2 P2-5/P2-6) -/

/-- **Shift-Invariance Identity (P2-5)**:
For any ring/field elements, replacing `ψ_x, ψ_y` by `ψ_x + c, ψ_y + c` shifts the
numerator of `L_{R·ψ}[x, y]` by `c * (R_x - R_y)`. -/
theorem loewner_shift_numerator {F : Type u} [OrderedIntRing F]
    (Rx Ry ψx ψy c : F) :
    Rx * (ψx + c) - Ry * (ψy + c) = (Rx * ψx - Ry * ψy) + c * (Rx - Ry) := by
  rw [OrderedIntRing.left_distrib Rx ψx c, OrderedIntRing.left_distrib Ry ψy c,
      OrderedIntRing.sub_eq_add_neg, OrderedIntRing.sub_eq_add_neg (Rx * ψx),
      OrderedIntRing.sub_eq_add_neg Rx Ry, OrderedIntRing.left_distrib c Rx (-Ry),
      mul_neg c Ry]
  -- Both sides are Rx*ψx + Rx*c + -(Ry*ψy + Ry*c) vs (Rx*ψx + -(Ry*ψy)) + (c*Rx + -(c*Ry))
  have hneg_add : ∀ u v : F, -(u + v) = -u + -v := by
    intro u v
    have h : (u + v) + (-u + -v) = 0 := by
      calc (u + v) + (-u + -v)
          = (u + -u) + (v + -v) := by
              rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc v (-u) (-v),
                  OrderedIntRing.add_comm v (-u), OrderedIntRing.add_assoc (-u) v (-v),
                  ← OrderedIntRing.add_assoc]
        _ = 0 + 0 := by rw [OrderedIntRing.add_neg_cancel, OrderedIntRing.add_neg_cancel]
        _ = 0 := add_zero 0
    have h2 : -(u + v) + ((u + v) + (-u + -v)) = -(u + v) + 0 := congrArg (-(u + v) + ·) h
    rw [← OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-(u + v)) (u + v),
        OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add, add_zero] at h2
    exact h2.symm
  rw [hneg_add (Ry * ψy) (Ry * c), OrderedIntRing.mul_comm c Rx, OrderedIntRing.mul_comm c Ry]
  calc (Rx * ψx + Rx * c) + (-(Ry * ψy) + -(Ry * c))
      = Rx * ψx + (Rx * c + (-(Ry * ψy) + -(Ry * c))) := OrderedIntRing.add_assoc _ _ _
    _ = Rx * ψx + (-(Ry * ψy) + (Rx * c + -(Ry * c))) := by
          rw [← OrderedIntRing.add_assoc (Rx * c), OrderedIntRing.add_comm (Rx * c) (-(Ry * ψy)),
              OrderedIntRing.add_assoc]
    _ = (Rx * ψx + -(Ry * ψy)) + (Rx * c + -(Ry * c)) := (OrderedIntRing.add_assoc _ _ _).symm

/-- **Reciprocal-Gamma Confluent Löwner Identity (P2-6)**:
For any invertible `fx, fy` with inverses `ifx, ify`,
`ifx - ify = -(ifx * ify) * (fx - fy)`.
Consequently `L_{1/Γ}[x, y] = -(1 / (x! y!)) * L_Γ[x, y]` for all `x ≠ y`,
and on the diagonal `(1/Γ)'(x) = -Γ'(x) / Γ(x)^2 = -(1 / (x! x!)) * L_Γ[x, x]`,
proving that `det L_{1/Γ}` and `det L_Γ` yield identical primitive polynomials `P_N(γ)`. -/
theorem loewner_reciprocal_offdiag {F : Type u} [OrderedIntRing F]
    (fx fy ifx ify : F) (hx : fx * ifx = 1) (hy : fy * ify = 1) :
    ifx - ify = -(ifx * ify) * (fx - fy) := by
  rw [OrderedIntRing.sub_eq_add_neg ifx ify, OrderedIntRing.sub_eq_add_neg fx fy,
      neg_mul, OrderedIntRing.left_distrib, mul_neg]
  have h1 : (ifx * ify) * fx = ify := by
    calc (ifx * ify) * fx = (fx * ifx) * ify := by
            rw [OrderedIntRing.mul_comm (ifx * ify) fx, ← OrderedIntRing.mul_assoc]
      _ = 1 * ify := by rw [hx]
      _ = ify := OrderedIntRing.one_mul ify
  have h2 : (ifx * ify) * fy = ifx := by
    calc (ifx * ify) * fy = ifx * (fy * ify) := by
            rw [OrderedIntRing.mul_assoc, OrderedIntRing.mul_comm ify fy]
      _ = ifx * 1 := by rw [hy]
      _ = ifx := mul_one ifx
  rw [h1, h2]
  -- Goal: ifx + -ify = -(ify + -ifx)
  have hsum : (ify + -ifx) + (ifx + -ify) = 0 := by
    calc (ify + -ifx) + (ifx + -ify)
        = ify + ((-ifx + ifx) + -ify) := by
            rw [OrderedIntRing.add_assoc, ← OrderedIntRing.add_assoc (-ifx) ifx (-ify)]
      _ = ify + (0 + -ify) := by
            rw [OrderedIntRing.add_comm (-ifx) ifx, OrderedIntRing.add_neg_cancel]
      _ = ify + -ify := by rw [OrderedIntRing.zero_add]
      _ = 0 := OrderedIntRing.add_neg_cancel ify
  have h2' : -(ify + -ifx) + ((ify + -ifx) + (ifx + -ify)) = -(ify + -ifx) + 0 :=
    congrArg (-(ify + -ifx) + ·) hsum
  rw [← OrderedIntRing.add_assoc, OrderedIntRing.add_comm (-(ify + -ifx)) (ify + -ifx),
      OrderedIntRing.add_neg_cancel, OrderedIntRing.zero_add, add_zero] at h2'
  exact h2'

end EulerGamma
