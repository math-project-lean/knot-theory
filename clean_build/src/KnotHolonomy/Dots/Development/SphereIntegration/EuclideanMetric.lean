import KnotHolonomy.Dots.Development.SphereIntegration.MetricGram

/-! Exact conversion from the actual max-norm coordinate source to the existing
Euclidean three-space, with its own L² inner product and Lebesgue normalization.
This is a continuous-linear and volume-preserving conversion, not an asserted
isometry between incompatible source norms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric MeasureTheory
open scoped InnerProductSpace ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting

/-- The existing Euclidean source model, not the max-norm Pi source. -/
abbrev E3 := SphereChart.E3

theorem sourceEuclideanCoordinates_measurePreserving :
    MeasurePreserving SphereChart.euclideanCoordinates := PiLp.volume_preserving_toLp (Fin 3)

theorem sourceEuclideanCoordinates_symm_measurePreserving :
    MeasurePreserving SphereChart.euclideanCoordinates.symm := PiLp.volume_preserving_ofLp (Fin 3)

/-- The actual coordinate sum is the Euclidean inner product only after this
explicit source-space conversion. -/
theorem sourceEuclideanCoordinates_pairing (u v : E3) :
    (∑ i : Fin 3, SphereChart.euclideanCoordinates.symm u i *
      SphereChart.euclideanCoordinates.symm v i) = ⟪u, v⟫_ℝ := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change u i * v i = v i * u i
  exact mul_comm _ _

theorem rotatedAmbientMap_contDiff (p : S3) : ContDiff ℝ ∞ (rotatedAmbientMap p) :=
  (poleRotation p).contDiff.comp OrientedSphereChart.ambientMap_contDiff

/-- The same actual sphere parametrization on the explicit Euclidean source. -/
def rotatedEuclideanMap (p : S3) (y : E3) : E4 :=
  rotatedAmbientMap p (SphereChart.euclideanCoordinates.symm y)

theorem rotatedEuclideanMap_fderiv (p : S3) (y : E3) :
    fderiv ℝ (rotatedEuclideanMap p) y =
      (fderiv ℝ (rotatedAmbientMap p) (SphereChart.euclideanCoordinates.symm y)).comp
        SphereChart.euclideanCoordinates.symm.toContinuousLinearMap := by
  exact (((rotatedAmbientMap_contDiff p).differentiable (by simp) _).hasFDerivAt.comp y
    SphereChart.euclideanCoordinates.symm.hasFDerivAt).fderiv

/-- The actual round metric is conformal to the actual Euclidean source metric. -/
theorem rotatedEuclideanMap_derivative_inner (p : S3) (y u v : E3) :
    ⟪fderiv ℝ (rotatedEuclideanMap p) y u, fderiv ℝ (rotatedEuclideanMap p) y v⟫_ℝ =
      (4 / (OrientedSphereChart.squaredRadius (SphereChart.euclideanCoordinates.symm y) + 4)) ^ 2 *
        ⟪u, v⟫_ℝ := by
  rw [rotatedEuclideanMap_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [rotatedChart_derivative_inner, sourceEuclideanCoordinates_pairing]

/-- Norm-squared scaling is a consequence of the genuine derivative inner
product identity, and is not imported from the matrix norm bridge. -/
theorem rotatedEuclideanMap_derivative_norm_sq (p : S3) (y u : E3) :
    ‖fderiv ℝ (rotatedEuclideanMap p) y u‖ ^ 2 =
      (4 / (OrientedSphereChart.squaredRadius (SphereChart.euclideanCoordinates.symm y) + 4)) ^ 2 *
        ‖u‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using rotatedEuclideanMap_derivative_inner p y u u

end KnotHolonomy.Dots.Development.SphereIntegration
