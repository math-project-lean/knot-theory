import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthSourceChart
import KnotHolonomy.Dots.Development.SphereIntegration.RadialFubini

/-! Literal Euclidean three-space coordinates for arclength times the genuine normal plane. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold MeasureTheory
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap

/-- A continuous linear coordinate equivalence, without identifying the source max norm with a Hilbert norm. -/
def arclengthSpatialCoordinates : (ℝ × E2) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (show (ℝ × E2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from
    { toFun := fun q => WithLp.toLp 2 ![q.1, q.2 0, q.2 1]
      invFun := fun v => (v 0, WithLp.toLp 2 ![v 1, v 2])
      left_inv := by
        intro q
        apply Prod.ext
        · rfl
        · apply PiLp.ext
          intro i
          fin_cases i <;> rfl
      right_inv := by
        intro v
        apply PiLp.ext
        intro i
        fin_cases i <;> rfl
      map_add' := by
        intro q r
        apply PiLp.ext
        intro i
        fin_cases i <;> rfl
      map_smul' := by
        intro a q
        apply PiLp.ext
        intro i
        fin_cases i <;> rfl }).toContinuousLinearEquiv

theorem arclengthSpatialCoordinates_apply (q : ℝ × E2) :
    arclengthSpatialCoordinates q = WithLp.toLp 2 ![q.1, q.2 0, q.2 1] := rfl

theorem arclengthSpatialCoordinates_symm_apply (v : EuclideanSpace ℝ (Fin 3)) :
    arclengthSpatialCoordinates.symm v = (v 0, WithLp.toLp 2 ![v 1, v 2]) := rfl

/-- The actual target Hilbert norm is the sum of the arclength square and normal Euclidean square. -/
theorem arclengthSpatialCoordinates_norm_sq (q : ℝ × E2) :
    ‖arclengthSpatialCoordinates q‖ ^ 2 = q.1 ^ 2 + ‖q.2‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two]
  change q.1 ^ 2 + q.2 0 ^ 2 + q.2 1 ^ 2 = q.1 ^ 2 + (q.2 0 ^ 2 + q.2 1 ^ 2)
  ring

/-- Ordinary Euclidean three-volume is exactly ordinary arclength times ordinary normal-plane volume. -/
theorem arclengthSpatialCoordinates_measurePreserving : MeasurePreserving arclengthSpatialCoordinates := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × E2 :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))
  have hm : MeasurePreserving e :=
    (((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 2))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).comp
      (PiLp.volume_preserving_ofLp (Fin 3))
  have he (v : EuclideanSpace ℝ (Fin 3)) : e v = arclengthSpatialCoordinates.symm v := by
    apply Prod.ext
    · rfl
    · apply PiLp.ext
      intro i
      fin_cases i <;> rfl
  have hi : (e.symm : (ℝ × E2) → EuclideanSpace ℝ (Fin 3)) = arclengthSpatialCoordinates := by
    funext q
    apply e.injective
    rw [e.apply_symm_apply, he, ContinuousLinearEquiv.symm_apply_apply]
  rw [← hi]
  exact hm.symm e

/-- The three product coordinate vectors have exactly the root Spatial coordinate order. -/
theorem arclengthSpatialCoordinates_basis (i : Fin 3) :
    arclengthSpatialCoordinates
      (![((1 : ℝ), (0 : E2)), (0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1)] i) =
      EuclideanSpace.single i 1 := by
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;> simp [arclengthSpatialCoordinates_apply]

end KnotHolonomy.Dots.Development.SphereIntegration
