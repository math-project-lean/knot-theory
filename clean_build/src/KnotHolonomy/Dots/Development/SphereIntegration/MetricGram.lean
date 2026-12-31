import KnotHolonomy.Dots.Development.SphereIntegration.RotatedOrientation

/-! The actual round-metric Gram identity of the supplied signed sphere chart.
The Pi-coordinate source has the max norm: its Euclidean pairing is therefore
written as an explicit coordinate sum, rather than installed as an incompatible
inner-product instance. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped InnerProductSpace ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType

/-- Actual derivative Gram identity, derived from the already-proved rational
map differential in the fixed four-dimensional Euclidean ambient space. -/
theorem orientedChart_derivative_inner (x u v : R3) :
    ⟪fderiv ℝ OrientedSphereChart.ambientMap x u,
      fderiv ℝ OrientedSphereChart.ambientMap x v⟫_ℝ =
      (4 / (OrientedSphereChart.squaredRadius x + 4)) ^ 2 * ∑ i : Fin 3, u i * v i := by
  have hd := (OrientedSphereChart.denominator_pos x).ne'
  rw [Fin.sum_univ_three]
  simp only [OrientedSphereChart.fderiv_ambientMap, OrientedSphereChart.ambientDerivative_apply,
    EuclideanSpace.inner_toLp_toLp, dotProduct, Pi.star_apply, star_trivial,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  field_simp
  simp only [OrientedSphereChart.radiusDerivative, add_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    OrientedSphereChart.squaredRadius]
  ring

/-- The actual SO(4) rotation preserves the same round-metric Gram form. -/
theorem rotatedChart_derivative_inner (p : S3) (x u v : R3) :
    ⟪fderiv ℝ (rotatedAmbientMap p) x u,
      fderiv ℝ (rotatedAmbientMap p) x v⟫_ℝ =
      (4 / (OrientedSphereChart.squaredRadius x + 4)) ^ 2 * ∑ i : Fin 3, u i * v i := by
  rw [rotatedAmbientMap_fderiv]
  change ⟪poleRotation p (fderiv ℝ OrientedSphereChart.ambientMap x u),
    poleRotation p (fderiv ℝ OrientedSphereChart.ambientMap x v)⟫_ℝ = _
  rw [(poleRotation p).inner_map_map]
  exact orientedChart_derivative_inner x u v

end KnotHolonomy.Dots.Development.SphereIntegration
