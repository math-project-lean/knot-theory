import KnotHolonomy.ProofExecution20261113.OriginalTheActualAdjointQuarterTurnFixesPreciselyTheHalfTurnKernel

noncomputable section

open MeasureTheory Filter
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 8000000

local notation "H" => HilbertSU2

open private matrix_rotate matrix_ext rotate leftFactor rightFactor from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualAdjointQuarterTurnFixesPreciselyTheHalfTurnKernel

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSingleQuaternionAxisTurnsEveryUnprojectedPhysicalProduct

universe u

private def comm (a b : H) : H := adjoint (toActual a) b

private theorem matrix_comm (a b : H) :
    toMatrix (comm a b) = toMatrix a * toMatrix b - toMatrix b * toMatrix a := by
  unfold comm
  rw [adjoint_eq_bracketCoordinates, toMatrix_bracketCoordinates]

/-- The inner factors in both ordered matrix products cancel in this order. -/
private theorem inner_factors (j : H) (hj : toMatrix j * toMatrix j = -1) :
    rightFactor j * leftFactor j = 1 := by
  have hprod : (1 - toMatrix j) * (1 + toMatrix j) = 1 + 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, hj]
    abel
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  unfold rightFactor leftFactor
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, hprod]
  (module)

private theorem ordered_product (j : H) (hj : toMatrix j * toMatrix j = -1)
    (A B : Matrix2) :
    leftFactor j * A * rightFactor j * (leftFactor j * B * rightFactor j) =
      leftFactor j * (A * B) * rightFactor j := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc (leftFactor j * A), inner_factors j hj,
    mul_one, mul_assoc (leftFactor j) A B]

private theorem turn_comm (j : H) (hj : toMatrix j * toMatrix j = -1)
    (a b : H) :
    comm (rotate j a) (rotate j b) = rotate j (comm a b) := by
  apply matrix_ext
  rw [matrix_comm, matrix_rotate j hj, matrix_rotate j hj, matrix_rotate j hj,
    matrix_comm, ordered_product j hj, ordered_product j hj, mul_sub, sub_mul]

private theorem turn_add (j : H) (hj : toMatrix j * toMatrix j = -1)
    (a b : H) :
    rotate j (a + b) = rotate j a + rotate j b := by
  apply matrix_ext
  rw [matrix_rotate j hj, map_add, map_add, matrix_rotate j hj,
    matrix_rotate j hj, mul_add, add_mul]

private theorem turn_sub (j : H) (hj : toMatrix j * toMatrix j = -1)
    (a b : H) :
    rotate j (a - b) = rotate j a - rotate j b := by
  apply matrix_ext
  rw [matrix_rotate j hj, map_sub, map_sub, matrix_rotate j hj,
    matrix_rotate j hj, mul_sub, sub_mul]

private theorem turn_scalar (j : H) (hj : toMatrix j * toMatrix j = -1)
    (t : ℝ) (a : H) :
    rotate j (t • a) = t • rotate j a := by
  apply matrix_ext
  rw [matrix_rotate j hj, map_smul, map_smul, matrix_rotate j hj,
    Matrix.mul_smul, Matrix.smul_mul]

private theorem identify_read (j : H) (hj : toMatrix j * toMatrix j = -1)
    (a a' : H) (ha : toMatrix a' = leftFactor j * toMatrix a * rightFactor j) :
    a' = rotate j a :=
  matrix_ext (ha.trans (matrix_rotate j hj a).symm)

/-- Both ordered terms are transported before the alternating difference. -/
private theorem physical_product (j : H) (hj : toMatrix j * toMatrix j = -1)
    (V : Type) (p z p' z' : V → H) (φ : ℝ)
    (hp : ∀ x, toMatrix (p' x) = leftFactor j * toMatrix (p x) * rightFactor j)
    (hz : ∀ x, toMatrix (z' x) = leftFactor j * toMatrix (z x) * rightFactor j)
    (x y : V) :
    φ • (comm (p' x) (z' y) - comm (p' y) (z' x)) =
      rotate j (φ • (comm (p x) (z y) - comm (p y) (z x))) := by
  have h₁ (v : V) := identify_read j hj (p v) (p' v) (hp v)
  have h₂ (v : V) := identify_read j hj (z v) (z' v) (hz v)
  rw [h₁ x, h₁ y, h₂ x, h₂ y, turn_comm j hj, turn_comm j hj,
    turn_scalar j hj, turn_sub j hj]

/-- For each source pair the exceptional set is independent of both directions. -/
theorem the_single_quaternion_axis_turns_every_unprojected_physical_product :
    (∀ j : H, toMatrix j * toMatrix j = -1 →
      let C := fun (a b : H) => adjoint (toActual a) b
      let K := fun b : H => (1 / 2 : ℝ) • C j b
      let Q := fun b : H => -K (K b)
      let T := toMatrix j
      let w := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + T)
      let w' := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - T)
      let σ := fun b => b - Q b + K b
      (∀ a b : H, C (σ a) (σ b) = σ (C a b)) ∧
      (∀ a b : H, σ (a + b) = σ a + σ b) ∧
      (∀ (t : ℝ) (a : H), σ (t • a) = t • σ a) ∧
      ∀ (V : Type) (p z p' z' : V → H) (φ : ℝ),
        (∀ x, toMatrix (p' x) = w * toMatrix (p x) * w') →
        (∀ x, toMatrix (z' x) = w * toMatrix (z x) * w') →
        ∀ x y, φ • (C (p' x) (z' y) - C (p' y) (z' x)) =
          σ (φ • (C (p x) (z y) - C (p y) (z x)))) ∧
    ∀ (X : Type u) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      (V : Ω → Type) (R : X → X) (readX : X → ∀ q, V q → H)
      (φ : Ω → ℝ) (j : Ω → H),
      (∀ᵐ q ∂μ, toMatrix (j q) * toMatrix (j q) = -1) →
      let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (j q))
      let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (j q))
      (∀ p, ∀ᵐ q ∂μ, ∀ x, toMatrix (readX (R p) q x) =
        w q * toMatrix (readX p q x) * w' q) →
      ∀ p z : X, ∀ᵐ q ∂μ,
        let C := fun (a b : H) => adjoint (toActual a) b
        let K := fun b : H => (1 / 2 : ℝ) • C (j q) b
        let Q := fun b : H => -K (K b)
        let σ := fun b => b - Q b + K b
        ∀ x y, φ q • (C (readX (R p) q x) (readX (R z) q y) -
          C (readX (R p) q y) (readX (R z) q x)) =
          σ (φ q • (C (readX p q x) (readX z q y) -
            C (readX p q y) (readX z q x))) := by
  constructor
  · intro j hj
    exact ⟨turn_comm j hj, turn_add j hj, turn_scalar j hj, physical_product j hj⟩
  · intro X Ω _ μ V R readX φ j hj _w _w' hturn p z
    filter_upwards [hj, hturn p, hturn z] with q hq hp hz
    exact physical_product (j q) hq (V q) (readX p q) (readX z q)
      (readX (R p) q) (readX (R z) q) (φ q) hp hz

private theorem checkedExpected :
  (∀ j : H, toMatrix j * toMatrix j = -1 →
      let C := fun (a b : H) => adjoint (toActual a) b
      let K := fun b : H => (1 / 2 : ℝ) • C j b
      let Q := fun b : H => -K (K b)
      let T := toMatrix j
      let w := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + T)
      let w' := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - T)
      let σ := fun b => b - Q b + K b
      (∀ a b : H, C (σ a) (σ b) = σ (C a b)) ∧
      (∀ a b : H, σ (a + b) = σ a + σ b) ∧
      (∀ (t : ℝ) (a : H), σ (t • a) = t • σ a) ∧
      ∀ (V : Type) (p z p' z' : V → H) (φ : ℝ),
        (∀ x, toMatrix (p' x) = w * toMatrix (p x) * w') →
        (∀ x, toMatrix (z' x) = w * toMatrix (z x) * w') →
        ∀ x y, φ • (C (p' x) (z' y) - C (p' y) (z' x)) =
          σ (φ • (C (p x) (z y) - C (p y) (z x)))) ∧
    ∀ (X : Type u) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      (V : Ω → Type) (R : X → X) (readX : X → ∀ q, V q → H)
      (φ : Ω → ℝ) (j : Ω → H),
      (∀ᵐ q ∂μ, toMatrix (j q) * toMatrix (j q) = -1) →
      let w := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (j q))
      let w' := fun q => (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (j q))
      (∀ p, ∀ᵐ q ∂μ, ∀ x, toMatrix (readX (R p) q x) =
        w q * toMatrix (readX p q x) * w' q) →
      ∀ p z : X, ∀ᵐ q ∂μ,
        let C := fun (a b : H) => adjoint (toActual a) b
        let K := fun b : H => (1 / 2 : ℝ) • C (j q) b
        let Q := fun b : H => -K (K b)
        let σ := fun b => b - Q b + K b
        ∀ x y, φ q • (C (readX (R p) q x) (readX (R z) q y) -
          C (readX (R p) q y) (readX (R z) q x)) =
          σ (φ q • (C (readX p q x) (readX z q y) -
            C (readX p q y) (readX z q x))) := the_single_quaternion_axis_turns_every_unprojected_physical_product.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSingleQuaternionAxisTurnsEveryUnprojectedPhysicalProduct
