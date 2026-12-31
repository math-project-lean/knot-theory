import KnotHolonomy.ProofExecution20261113.OriginalTheActualAdjointQuarterTurnFixesPreciselyTheHalfTurnKernel

noncomputable section

open MeasureTheory Filter
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113.OriginalTheActualAdjointQuarterTurnFixesPreciselyTheHalfTurnKernel
open scoped Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 8000000

local notation "H" => HilbertSU2

namespace KnotHolonomy.ProofExecution20261113.OriginalTheHalfTurnProjectionVanishesOnAnyActualAxisReading

universe u

private def left (T : Matrix2) : Matrix2 :=
  (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + T)

private def right (T : Matrix2) : Matrix2 :=
  (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - T)

private theorem normalized_product (A B : Matrix2)
    (h : A * B = 1 + 1) :
    ((Real.sqrt 2)⁻¹ • A) * ((Real.sqrt 2)⁻¹ • B) = 1 := by
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, h,
    ← two_smul ℝ (1 : Matrix2), smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

private theorem right_left (T : Matrix2) (hT : T * T = -1) :
    right T * left T = 1 := by
  apply normalized_product
  rw [sub_mul, one_mul, mul_add, mul_one, hT]
  abel

private theorem left_right (T : Matrix2) (hT : T * T = -1) :
    left T * right T = 1 := by
  apply normalized_product
  rw [add_mul, one_mul, mul_sub, mul_one, hT]
  abel

/-- Cancel the right factor on the right. No cyclic permutation
of the three matrices is needed. -/
private theorem fixed_iff_left_commutes (T B : Matrix2)
    (hT : T * T = -1) :
    left T * B * right T = B ↔ left T * B = B * left T := by
  constructor
  · intro h
    calc
      left T * B = (left T * B) * (right T * left T) := by
        rw [right_left T hT, mul_one]
      _ = left T * B * right T * left T := (mul_assoc _ _ _).symm
      _ = B * left T := by rw [h]
  · intro h
    calc
      left T * B * right T = B * left T * right T := by rw [h]
      _ = B * (left T * right T) := mul_assoc _ _ _
      _ = B := by rw [left_right T hT, mul_one]

private theorem left_commutes_iff (T B : Matrix2) :
    left T * B = B * left T ↔ T * B = B * T := by
  unfold left
  rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, one_mul, mul_add, mul_one]
  constructor
  · intro h
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    have he := congrArg (fun A : Matrix2 => Real.sqrt 2 • A) h
    change Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • (B + T * B)) =
      Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • (B + B * T)) at he
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hs, one_smul, one_smul] at he
    exact add_left_cancel he
  · intro h
    rw [h]

private theorem matrix_ext {a b : H} (h : toMatrix a = toMatrix b) : a = b := by
  apply toActual.injective
  apply Subtype.val_injective
  exact h

private def quarter (j b : H) : H :=
  let K := fun v : H => (1 / 2 : ℝ) • adjoint (toActual j) v
  b - (-K (K b)) + K b

private theorem quarter_matrix (j b : H) (hj : toMatrix j * toMatrix j = -1) :
    toMatrix (quarter j b) =
      left (toMatrix j) * toMatrix b * right (toMatrix j) :=
  ((the_actual_adjoint_quarter_turn_fixes_precisely_the_half_turn_kernel.{0}).1
    j hj b).1

private theorem quarter_fixed_iff (j b : H) (hj : toMatrix j * toMatrix j = -1) :
    quarter j b = b ↔ toMatrix j * toMatrix b = toMatrix b * toMatrix j := by
  rw [← left_commutes_iff, ← fixed_iff_left_commutes _ _ hj, ← quarter_matrix j b hj]
  exact ⟨fun h => congrArg (fun v => toMatrix v) h, matrix_ext⟩

private theorem axis_commutes (j b : H) (hb : ∃ r : ℝ, b = r • j) :
    toMatrix j * toMatrix b = toMatrix b * toMatrix j := by
  obtain ⟨r, rfl⟩ := hb
  rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]

section Readings

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I : Ω → Type} {read : X → ∀ q, I q → H} {j : Ω → H} {R : X →L[ℝ] X}

/-- The null set can depend on the input, but the equality on its
complement is simultaneous in all the slots at the given point. -/
private theorem reading_fixed_iff
    (hj : ∀ᵐ q ∂μ, toMatrix (j q) * toMatrix (j q) = -1)
    (x : X)
    (hrot : ∀ᵐ q ∂μ, ∀ i, toMatrix (read (R x) q i) =
      left (toMatrix (j q)) * toMatrix (read x q i) * right (toMatrix (j q))) :
    ∀ᵐ q ∂μ, ∀ i, read (R x) q i = read x q i ↔
      toMatrix (j q) * toMatrix (read x q i) =
        toMatrix (read x q i) * toMatrix (j q) := by
  filter_upwards [hj, hrot] with q hq hr
  intro i
  have ht : read (R x) q i = quarter (j q) (read x q i) :=
    matrix_ext ((hr i).trans (quarter_matrix _ _ hq).symm)
  rw [ht]
  exact quarter_fixed_iff _ _ hq

private theorem fixed_iff_commuting_readings
    (hsep : ∀ x y, (∀ᵐ q ∂μ, ∀ i, read x q i = read y q i) → x = y)
    (hj : ∀ᵐ q ∂μ, toMatrix (j q) * toMatrix (j q) = -1)
    (hrot : ∀ x, ∀ᵐ q ∂μ, ∀ i, toMatrix (read (R x) q i) =
      left (toMatrix (j q)) * toMatrix (read x q i) * right (toMatrix (j q)))
    (x : X) :
    R x = x ↔ ∀ᵐ q ∂μ, ∀ i,
      toMatrix (j q) * toMatrix (read x q i) =
        toMatrix (read x q i) * toMatrix (j q) := by
  have ht := reading_fixed_iff (R := R) (I := I) (read := read) (j := j)
    hj x (hrot x)
  constructor
  · intro hx
    filter_upwards [ht] with q hq
    intro i
    exact (hq i).mp (congrArg (fun y => read y q i) hx)
  · intro hc
    apply hsep
    filter_upwards [ht, hc] with q hq hm
    intro i
    exact (hq i).mpr (hm i)

private theorem half_zero_iff_fixed
    (hfix : ∀ x, R (R x) = x → R x = x) (x : X) :
    ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R)) x = 0 ↔
      R x = x := by
  change (1 / 2 : ℝ) • (x - R (R x)) = 0 ↔ R x = x
  constructor
  · intro hx
    have hz : x - R (R x) = 0 := by
      calc
        _ = (2 : ℝ) • ((1 / 2 : ℝ) • (x - R (R x))) := by
          rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
        _ = 0 := by rw [hx, smul_zero]
    exact hfix x (sub_eq_zero.mp hz).symm
  · intro hx
    rw [hx, hx, sub_self, smul_zero]

end Readings

/-- A single simultaneous rotation law now suffices for every bilinear
row whose first input has vanishing half-turn projection. -/
theorem the_half_turn_projection_vanishes_on_any_actual_axis_reading :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (R : X →L[ℝ] X),
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
        (I : Ω → Type) (read : X → ∀ q, I q → H),
      (∀ x y, (∀ᵐ q ∂μ, ∀ i, read x q i = read y q i) → x = y) →
      ∀ j : Ω → H, (∀ᵐ q ∂μ, toMatrix (j q) * toMatrix (j q) = -1) →
      let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (j q))
      let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (j q))
      (∀ x, ∀ᵐ q ∂μ, ∀ i, toMatrix (read (R x) q i) =
        w q * toMatrix (read x q i) * w' q) →
      let P₁ : X →L[ℝ] X := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R)
      (∀ x, P₁ x = 0 ↔ R x = x) ∧
      (∀ x, P₁ x = 0 ↔ ∀ᵐ q ∂μ, ∀ i,
        toMatrix (j q) * toMatrix (read x q i) =
          toMatrix (read x q i) * toMatrix (j q)) ∧
      (∀ x, (∀ᵐ q ∂μ, ∀ i, ∃ r : ℝ, read x q i = r • j q) → P₁ x = 0) ∧
      ∀ (Y Z : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        [AddCommGroup Z] [Module ℝ Z] (U : Z →ₗ[ℝ] Z) (ι : Y →ₗ[ℝ] Z)
        (B : X →L[ℝ] X →L[ℝ] Y),
      (∀ x y, ι (B (R x) (R y)) = U (ι (B x y))) →
      ∀ p z, P₁ p = 0 → ι (B p (R z)) = U (ι (B p z)) := by
  intro X _ _ R Ω _ μ I read hsep j hj w w' hrot P₁
  have hfix :=
    ((the_actual_adjoint_quarter_turn_fixes_precisely_the_half_turn_kernel.{u}).2
      X R Ω μ I read hsep j hj hrot).2
  have hzero : ∀ x, P₁ x = 0 ↔ R x = x :=
    half_zero_iff_fixed (R := R) hfix
  have hcomm : ∀ x, P₁ x = 0 ↔ ∀ᵐ q ∂μ, ∀ i,
      toMatrix (j q) * toMatrix (read x q i) =
        toMatrix (read x q i) * toMatrix (j q) :=
    fun x => (hzero x).trans (fixed_iff_commuting_readings
      (R := R) (I := I) (read := read) (j := j) hsep hj hrot x)
  refine ⟨hzero, hcomm, ?_, ?_⟩
  · intro x hx
    apply (hcomm x).mpr
    filter_upwards [hx] with q hq
    intro i
    exact axis_commutes _ _ (hq i)
  · intro Y Z _ _ _ _ U ι B hB p z hp
    have h := hB p z
    rw [(hzero p).mp hp] at h
    exact h

private theorem checkedExpected :
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (R : X →L[ℝ] X),
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
        (I : Ω → Type) (read : X → ∀ q, I q → H),
      (∀ x y, (∀ᵐ q ∂μ, ∀ i, read x q i = read y q i) → x = y) →
      ∀ j : Ω → H, (∀ᵐ q ∂μ, toMatrix (j q) * toMatrix (j q) = -1) →
      let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (j q))
      let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (j q))
      (∀ x, ∀ᵐ q ∂μ, ∀ i, toMatrix (read (R x) q i) =
        w q * toMatrix (read x q i) * w' q) →
      let P₁ : X →L[ℝ] X := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R)
      (∀ x, P₁ x = 0 ↔ R x = x) ∧
      (∀ x, P₁ x = 0 ↔ ∀ᵐ q ∂μ, ∀ i,
        toMatrix (j q) * toMatrix (read x q i) =
          toMatrix (read x q i) * toMatrix (j q)) ∧
      (∀ x, (∀ᵐ q ∂μ, ∀ i, ∃ r : ℝ, read x q i = r • j q) → P₁ x = 0) ∧
      ∀ (Y Z : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        [AddCommGroup Z] [Module ℝ Z] (U : Z →ₗ[ℝ] Z) (ι : Y →ₗ[ℝ] Z)
        (B : X →L[ℝ] X →L[ℝ] Y),
      (∀ x y, ι (B (R x) (R y)) = U (ι (B x y))) →
      ∀ p z, P₁ p = 0 → ι (B p (R z)) = U (ι (B p z)) := the_half_turn_projection_vanishes_on_any_actual_axis_reading.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheHalfTurnProjectionVanishesOnAnyActualAxisReading
