import KnotHolonomy.ContractRevision20261020.PositiveWeightAxisBumps

/-!
Literal radial identities for the original coneTensor.

They hold for the same arbitrary surface metric and connection appearing in
MetricData.  In particular the radial covector is the ordinary normal dot
product; no inverse metric, replacement cone model, or angular calculation
is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

def actualNormalPart (z : Model 4) : Model 4 :=
  ASDGeometry.normalInclusion (ASDGeometry.normalProjection z)

theorem actualNormalPart_coordinates (z : Model 4) :
    actualNormalPart z = z 2 • EuclideanSpace.basisFun (Fin 4) ℝ 2 +
      z 3 • EuclideanSpace.basisFun (Fin 4) ℝ 3 := by
  ext i
  fin_cases i <;>
    simp [actualNormalPart, ASDGeometry.normalProjection, ASDGeometry.normalInclusion,
      innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_succ]

theorem actualNormalPart_baseCoordinates (z : Model 4) :
    ASDGeometry.baseCoordinates (actualNormalPart z) = 0 := by
  simp [actualNormalPart_coordinates, ASDGeometry.baseCoordinates]

theorem actualNormalRadius_sq (z : Model 4) :
    ASDGeometry.normalRadius z ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem actualNormalRadius_eq_zero_iff (z : Model 4) :
    ASDGeometry.normalRadius z = 0 ↔ z 2 = 0 ∧ z 3 = 0 := by
  constructor
  · intro hr
    have hs := actualNormalRadius_sq z
    rw [hr, zero_pow (by decide : 2 ≠ 0)] at hs
    constructor <;> nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
  · rintro ⟨hz2, hz3⟩
    simp [ASDGeometry.normalRadius, hz2, hz3]

theorem actualNormalPart_angularCoefficient (z : Model 4) :
    ASDGeometry.angularCoefficient z (actualNormalPart z) = 0 := by
  simp [ASDGeometry.angularCoefficient, actualNormalPart_coordinates, mul_comm]

theorem actualNormalPart_radialCoefficient (z : Model 4) :
    ASDGeometry.radialCoefficient z (actualNormalPart z) = ASDGeometry.normalRadius z := by
  have hn : z 2 * (actualNormalPart z) 2 + z 3 * (actualNormalPart z) 3 =
      ASDGeometry.normalRadius z ^ 2 := by
    rw [actualNormalRadius_sq]
    simp [actualNormalPart_coordinates, pow_two]
  rw [ASDGeometry.radialCoefficient, hn]
  by_cases hr : ASDGeometry.normalRadius z = 0
  · simp [hr]
  · simp [pow_two, hr]

/-- The same radial tensor/covector equality, including its totalized axis.
The geometric use will take place off-axis where the original metric form
is asserted. -/
theorem actualConeTensor_radial
    (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z v : Model 4) :
    ASDGeometry.coneTensor nu b a z v (actualNormalPart z) =
      z 2 * v 2 + z 3 * v 3 := by
  simp only [ASDGeometry.coneTensor, actualNormalPart_baseCoordinates, map_zero,
    ContinuousLinearMap.zero_apply, actualNormalPart_radialCoefficient,
    actualNormalPart_angularCoefficient, add_zero, mul_zero, zero_add]
  change ((z 2 * v 2 + z 3 * v 3) / ASDGeometry.normalRadius z) *
    ASDGeometry.normalRadius z = _
  by_cases hr : ASDGeometry.normalRadius z = 0
  · obtain ⟨hz2, hz3⟩ := (actualNormalRadius_eq_zero_iff z).mp hr
    simp [hz2, hz3, hr]
  · exact div_mul_cancel₀ _ hr

theorem actualConeTensor_radial_diagonal
    (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    ASDGeometry.coneTensor nu b a z (actualNormalPart z) (actualNormalPart z) =
      ASDGeometry.normalRadius z ^ 2 := by
  rw [actualConeTensor_radial, actualNormalRadius_sq]
  simp [actualNormalPart_coordinates, pow_two]

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
