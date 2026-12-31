import KnotHolonomy.ProofExecution20261113.OriginalTheFourUnrotatedContractionsGiveExactlyTheNormalTarget

noncomputable section

open MeasureTheory Filter
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113.OriginalTheFourUnrotatedContractionsGiveExactlyTheNormalTarget
open scoped Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 8000000

local notation "H" => HilbertSU2

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualAdjointQuarterTurnFixesPreciselyTheHalfTurnKernel

universe u

private def k (j b : H) : H :=
  (1 / 2 : ℝ) • adjoint (toActual j) b

private def proj (j b : H) : H :=
  -k j (k j b)

private def rotate (j b : H) : H :=
  b - proj j b + k j b

private def leftFactor (j : H) : Matrix2 :=
  (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix j)

private def rightFactor (j : H) : Matrix2 :=
  (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix j)

private theorem matrix_ext {a b : H} (h : toMatrix a = toMatrix b) : a = b := by
  apply toActual.injective
  apply Subtype.val_injective
  exact h

private theorem k_sub (j a b : H) :
    k j (a - b) = k j a - k j b := by
  unfold k
  rw [map_sub, smul_sub]

private theorem k_add (j a b : H) :
    k j (a + b) = k j a + k j b := by
  unfold k
  rw [map_add, smul_add]

private theorem proj_sub (j a b : H) :
    proj j (a - b) = proj j a - proj j b := by
  unfold proj
  rw [k_sub, k_sub]
  abel

private theorem proj_add (j a b : H) :
    proj j (a + b) = proj j a + proj j b := by
  unfold proj
  rw [k_add, k_add, neg_add]

/-- The central part is recovered by vanishing of the actual commutator. -/
private theorem commutes_of_k_zero (T B : Matrix2)
    (hz : (1 / 2 : ℝ) • (T * B - B * T) = 0) :
    T * B = B * T := by
  apply sub_eq_zero.mp
  calc
    T * B - B * T =
        (2 : ℝ) • ((1 / 2 : ℝ) • (T * B - B * T)) := by
      rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    _ = 0 := by rw [hz, smul_zero]

private theorem conjugate_central (T B : Matrix2)
    (hT : T * T = -1) (hc : T * B = B * T) :
    ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) + T)) * B *
      ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) - T)) = B := by
  have hprod : (1 + T) * B * (1 - T) = B + B := by
    calc
      (1 + T) * B * (1 - T) = (B + B * T) * (1 - T) := by
        rw [add_mul, one_mul, hc]
      _ = B + B := by
        rw [mul_sub, mul_one, add_mul, mul_assoc, hT, mul_neg_one]
        abel
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, hprod]
  (module)

/-- Only the pointwise half of the contraction theorem is used. Its
matrix identity and its three projection rules refer to the very same
choice of orientation. -/
private theorem axis_data (j : H) (hj : toMatrix j * toMatrix j = -1) (b : H) :
    toMatrix (k j b) =
      (1 / 2 : ℝ) • (toMatrix j * toMatrix b - toMatrix b * toMatrix j) ∧
    leftFactor j * toMatrix (proj j b) * rightFactor j = toMatrix (k j b) ∧
    proj j (proj j b) = proj j b ∧
    k j (proj j b) = k j b ∧
    proj j (k j b) = k j b := by
  obtain ⟨hm, _, hrot, hpp, hkp, hpk⟩ :=
    (the_four_unrotated_contractions_give_exactly_the_normal_target j hj).1 b
  exact ⟨hm, hrot, hpp, hkp, hpk⟩

private theorem residual_commutes (j : H)
    (hj : toMatrix j * toMatrix j = -1) (b : H) :
    toMatrix j * toMatrix (b - proj j b) = toMatrix (b - proj j b) * toMatrix j := by
  have hkp : k j (proj j b) = k j b := (axis_data j hj b).2.2.2.1
  have hz : k j (b - proj j b) = 0 := by
    rw [k_sub, hkp, sub_self]
  have hm := (axis_data j hj (b - proj j b)).1
  apply commutes_of_k_zero
  rw [← hm, hz, map_zero]

private theorem matrix_rotate (j : H) (hj : toMatrix j * toMatrix j = -1) (b : H) :
    toMatrix (rotate j b) = leftFactor j * toMatrix b * rightFactor j := by
  have hn := (axis_data j hj b).2.1
  have hc := residual_commutes j hj b
  have hcenter : leftFactor j * toMatrix (b - proj j b) * rightFactor j =
      toMatrix (b - proj j b) :=
    conjugate_central _ _ hj hc
  have hsplit : toMatrix b = toMatrix (b - proj j b) + toMatrix (proj j b) := by
    rw [← map_add, sub_add_cancel]
  calc
    toMatrix (rotate j b) = toMatrix (b - proj j b) + toMatrix (k j b) :=
      map_add toMatrix (b - proj j b) (k j b)
    _ = leftFactor j * (toMatrix (b - proj j b) + toMatrix (proj j b)) *
        rightFactor j := by
      rw [mul_add, add_mul, hcenter, hn]
    _ = leftFactor j * toMatrix b * rightFactor j := by rw [← hsplit]

private theorem components_after_turn (j : H)
    (hj : toMatrix j * toMatrix j = -1) (b : H) :
    proj j (rotate j b) = k j b ∧ k j (rotate j b) = -proj j b := by
  obtain ⟨_, _, hpp, hkp, hpk⟩ := axis_data j hj b
  constructor
  · rw [rotate, proj_add, proj_sub, hpp, sub_self, zero_add, hpk]
  · rw [rotate, k_add, k_sub, hkp, sub_self, zero_add, proj, neg_neg]

private theorem square_rotate (j : H)
    (hj : toMatrix j * toMatrix j = -1) (b : H) :
    rotate j (rotate j b) = b - (2 : ℝ) • proj j b := by
  obtain ⟨hp, hk⟩ := components_after_turn j hj b
  change rotate j b - proj j (rotate j b) + k j (rotate j b) = _
  calc
    _ = rotate j b - k j b + -proj j b := by rw [hp, hk]
    _ = b - proj j b + -proj j b := by rw [rotate, add_sub_cancel_right]
    _ = b - (2 : ℝ) • proj j b := by
      rw [two_smul]
      abel

private theorem proj_half (j : H)
    (hj : toMatrix j * toMatrix j = -1) (b : H) :
    proj j (rotate j (rotate j b)) = -proj j b := by
  have hpp := (axis_data j hj b).2.2.1
  calc
    _ = proj j (b - (proj j b + proj j b)) := by
      rw [square_rotate j hj b, two_smul]
    _ = proj j b - (proj j (proj j b) + proj j (proj j b)) := by
      rw [proj_sub, proj_add]
    _ = -proj j b := by
      rw [hpp]
      abel

private theorem fourth_rotate (j : H)
    (hj : toMatrix j * toMatrix j = -1) (b : H) :
    rotate j (rotate j (rotate j (rotate j b))) = b := by
  have hneg := proj_half j hj b
  calc
    _ = rotate j (rotate j b) - (2 : ℝ) • proj j (rotate j (rotate j b)) :=
      square_rotate j hj _
    _ = b := by
      rw [hneg, square_rotate j hj b, smul_neg]
      abel

private theorem half_fixed (j : H)
    (hj : toMatrix j * toMatrix j = -1) (b : H) :
    rotate j (rotate j b) = b ↔ proj j b = 0 := by
  rw [square_rotate j hj b]
  constructor
  · intro h
    have hz : (2 : ℝ) • proj j b = 0 := by
      calc
        _ = b - (b - (2 : ℝ) • proj j b) := by abel
        _ = 0 := by rw [h, sub_self]
    calc
      proj j b = (1 / 2 : ℝ) • ((2 : ℝ) • proj j b) := by
        rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
      _ = 0 := by rw [hz, smul_zero]
  · intro hz
    rw [hz, smul_zero, sub_zero]

private theorem quarter_fixed (j : H)
    (hj : toMatrix j * toMatrix j = -1) (b : H) :
    rotate j b = b ↔ proj j b = 0 := by
  constructor
  · intro hb
    apply (half_fixed j hj b).mp
    rw [hb, hb]
  · intro hz
    have hk : k j b = 0 := by
      calc
        k j b = k j (proj j b) := (axis_data j hj b).2.2.2.1.symm
        _ = 0 := by rw [hz, k, map_zero, smul_zero]
    rw [rotate, hz, hk, sub_zero, add_zero]

private theorem same_fixed (j : H)
    (hj : toMatrix j * toMatrix j = -1) (b : H) :
    rotate j (rotate j b) = b ↔ rotate j b = b :=
  (half_fixed j hj b).trans (quarter_fixed j hj b).symm

section Readings

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I : Ω → Type} {read : X → ∀ q, I q → H} {j : Ω → H} {R : X →L[ℝ] X}

/-- Each input may have its own exceptional set. The entire family of
slots is read at once on the good set for this particular input. -/
private theorem read_turn
    (hj : ∀ᵐ q ∂μ, toMatrix (j q) * toMatrix (j q) = -1)
    (hrot : ∀ x, ∀ᵐ q ∂μ, ∀ i, toMatrix (read (R x) q i) =
      leftFactor (j q) * toMatrix (read x q i) * rightFactor (j q))
    (x : X) :
    ∀ᵐ q ∂μ, ∀ i, read (R x) q i = rotate (j q) (read x q i) := by
  filter_upwards [hj, hrot x] with q hq hx
  intro i
  apply matrix_ext
  calc
    toMatrix (read (R x) q i) =
        leftFactor (j q) * toMatrix (read x q i) * rightFactor (j q) := hx i
    _ = toMatrix (rotate (j q) (read x q i)) :=
      (matrix_rotate (j q) hq (read x q i)).symm

private theorem read_square
    (hturn : ∀ x, ∀ᵐ q ∂μ, ∀ i, read (R x) q i = rotate (j q) (read x q i))
    (x : X) :
    ∀ᵐ q ∂μ, ∀ i, read (R (R x)) q i = rotate (j q) (rotate (j q) (read x q i)) := by
  filter_upwards [hturn (R x), hturn x] with q hr hx
  intro i
  calc
    read (R (R x)) q i = rotate (j q) (read (R x) q i) := hr i
    _ = rotate (j q) (rotate (j q) (read x q i)) :=
      congrArg (rotate (j q)) (hx i)

private theorem fourth_from_readings
    (hext : ∀ x y, (∀ᵐ q ∂μ, ∀ i, read x q i = read y q i) → x = y)
    (hj : ∀ᵐ q ∂μ, toMatrix (j q) * toMatrix (j q) = -1)
    (hturn : ∀ x, ∀ᵐ q ∂μ, ∀ i, read (R x) q i = rotate (j q) (read x q i))
    (x : X) :
    R (R (R (R x))) = x := by
  apply hext
  have hs := read_square (R := R) (I := I) (read := read) (j := j) hturn
  filter_upwards [hj, hs (R (R x)), hs x] with q hq hr hx
  intro i
  calc
    read (R (R (R (R x)))) q i =
        rotate (j q) (rotate (j q) (read (R (R x)) q i)) := hr i
    _ = rotate (j q) (rotate (j q) (rotate (j q) (rotate (j q) (read x q i)))) :=
      congrArg (fun b => rotate (j q) (rotate (j q) b)) (hx i)
    _ = read x q i := fourth_rotate (j q) hq _

private theorem fixed_from_readings
    (hext : ∀ x y, (∀ᵐ q ∂μ, ∀ i, read x q i = read y q i) → x = y)
    (hj : ∀ᵐ q ∂μ, toMatrix (j q) * toMatrix (j q) = -1)
    (hturn : ∀ x, ∀ᵐ q ∂μ, ∀ i, read (R x) q i = rotate (j q) (read x q i))
    (x : X) (hx : R (R x) = x) :
    R x = x := by
  apply hext
  have htwo := read_square (R := R) (I := I) (read := read) (j := j) hturn x
  filter_upwards [hj, htwo, hturn x] with q hq hs hr
  intro i
  have hsq : rotate (j q) (rotate (j q) (read x q i)) = read x q i := by
    calc
      _ = read (R (R x)) q i := (hs i).symm
      _ = read x q i := congrArg (fun y => read y q i) hx
  exact (hr i).trans ((same_fixed (j q) hq _).mp hsq)

end Readings

/-- Conjugation by the two specified factors determines both the fibre
fixed space and the two operator identities, using only separation by
almost-everywhere readings on the ambient space. -/
theorem the_actual_adjoint_quarter_turn_fixes_precisely_the_half_turn_kernel :
    (∀ j : H, toMatrix j * toMatrix j = -1 →
      let C := fun (a b : H) => adjoint (toActual a) b
      let K := fun b : H => (1 / 2 : ℝ) • C j b
      let Q := fun b : H => -K (K b)
      let T := toMatrix j
      let w := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + T)
      let w' := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - T)
      let σ := fun b => b - Q b + K b
      ∀ b : H, toMatrix (σ b) = w * toMatrix b * w' ∧
        σ (σ b) = b - (2 : ℝ) • Q b ∧
        σ (σ (σ (σ b))) = b ∧
        (σ (σ b) = b ↔ σ b = b) ∧ (σ b = b ↔ Q b = 0)) ∧
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (R : X →L[ℝ] X),
      ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω)
        (I : Ω → Type) (read : X → ∀ q, I q → H),
      (∀ x y, (∀ᵐ q ∂ν, ∀ i, read x q i = read y q i) → x = y) →
      ∀ j : Ω → H, (∀ᵐ q ∂ν, toMatrix (j q) * toMatrix (j q) = -1) →
      let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (j q))
      let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (j q))
      (∀ x, ∀ᵐ q ∂ν, ∀ i, toMatrix (read (R x) q i) =
        w q * toMatrix (read x q i) * w' q) →
      (∀ x, R (R (R (R x))) = x) ∧ (∀ x, R (R x) = x → R x = x) := by
  constructor
  · intro j hj C K Q T w w' σ b
    exact ⟨matrix_rotate j hj b, square_rotate j hj b, fourth_rotate j hj b,
      same_fixed j hj b, quarter_fixed j hj b⟩
  · intro X _ _ R Ω _ ν I read hext j hj w w' hrot
    have ht : ∀ x, ∀ᵐ q ∂ν, ∀ i, read (R x) q i = rotate (j q) (read x q i) :=
      read_turn (R := R) (I := I) (read := read) (j := j) hj hrot
    constructor
    · exact fourth_from_readings (R := R) (I := I) (read := read) (j := j)
        hext hj ht
    · exact fixed_from_readings (R := R) (I := I) (read := read) (j := j)
        hext hj ht

private theorem checkedExpected :
  (∀ j : H, toMatrix j * toMatrix j = -1 →
      let C := fun (a b : H) => adjoint (toActual a) b
      let K := fun b : H => (1 / 2 : ℝ) • C j b
      let Q := fun b : H => -K (K b)
      let T := toMatrix j
      let w := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + T)
      let w' := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - T)
      let σ := fun b => b - Q b + K b
      ∀ b : H, toMatrix (σ b) = w * toMatrix b * w' ∧
        σ (σ b) = b - (2 : ℝ) • Q b ∧
        σ (σ (σ (σ b))) = b ∧
        (σ (σ b) = b ↔ σ b = b) ∧ (σ b = b ↔ Q b = 0)) ∧
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (R : X →L[ℝ] X),
      ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω)
        (I : Ω → Type) (read : X → ∀ q, I q → H),
      (∀ x y, (∀ᵐ q ∂ν, ∀ i, read x q i = read y q i) → x = y) →
      ∀ j : Ω → H, (∀ᵐ q ∂ν, toMatrix (j q) * toMatrix (j q) = -1) →
      let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (j q))
      let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (j q))
      (∀ x, ∀ᵐ q ∂ν, ∀ i, toMatrix (read (R x) q i) =
        w q * toMatrix (read x q i) * w' q) →
      (∀ x, R (R (R (R x))) = x) ∧ (∀ x, R (R x) = x → R x = x) := the_actual_adjoint_quarter_turn_fixes_precisely_the_half_turn_kernel.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualAdjointQuarterTurnFixesPreciselyTheHalfTurnKernel
