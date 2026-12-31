import KnotHolonomy.Dots.Development.SphereIntegration.RadialFubini
import KnotHolonomy.Dots.Development.SingularAnalysis.SingularEuclideanReference

/-!
# Literal Euclidean four-space split into time, longitude and normal two-plane

The target is the ordinary right-associated product R x (R x E2), with E2
retaining its genuine Euclidean L2 norm. Measure preservation is proved from
the existing coordinate-volume equivalence and actual Pi/product volume laws.
No equality of the E4 Euclidean norm with the target product/max norm is asserted.
This flat coordinate split is distinct from any curved tube-volume pullback.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory

namespace KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanTubeCoordinates
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration

/-- The last three coordinate functions split into the actual second coordinate and Euclidean normal plane. -/
def tailSplit : R3 ≃ᵐ ℝ × E2 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

theorem tailSplit_measurePreserving : MeasurePreserving tailSplit := by
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 2))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

/-- The actual max-coordinate source split, reusing the existing first-coordinate split. -/
def coordinateSplit : R4 ≃ᵐ ℝ × (ℝ × E2) :=
  radialSplit.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) tailSplit)

theorem coordinateSplit_measurePreserving : MeasurePreserving coordinateSplit :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod tailSplit_measurePreserving).comp
    radialSplit_measurePreserving

/-- The genuine Euclidean E4 measure equivalence, with the same literal coordinate order. -/
def euclideanSplit : SharedGeometry.E4 ≃ᵐ ℝ × (ℝ × E2) :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans coordinateSplit

theorem euclideanSplit_measurePreserving : MeasurePreserving euclideanSplit :=
  coordinateSplit_measurePreserving.comp ambientCoordinates_measurePreserving

@[simp] theorem coordinateSplit_apply (p : R4) :
    coordinateSplit p = (p 0, (p 1, WithLp.toLp 2 ![p 2, p 3])) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply PiLp.ext
      intro j
      fin_cases j <;> rfl

@[simp] theorem euclideanSplit_apply (p : SharedGeometry.E4) :
    euclideanSplit p = (p 0, (p 1, WithLp.toLp 2 ![p 2, p 3])) :=
  coordinateSplit_apply (ambientCoordinates p)

theorem euclideanSplit_eq_coordinateSplit (p : SharedGeometry.E4) :
    euclideanSplit p = coordinateSplit (ambientCoordinates p) := rfl

@[simp] theorem euclideanSplit_symm_apply (q : ℝ × (ℝ × E2)) :
    euclideanSplit.symm q = WithLp.toLp 2 ![q.1, q.2.1, q.2.2 0, q.2.2 1] := by
  apply euclideanSplit.injective
  rw [euclideanSplit.apply_symm_apply, euclideanSplit_apply]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply PiLp.ext
      intro j
      fin_cases j <;> rfl

/-- The normal coordinate in the singular reference is exactly the actual Euclidean E2 factor. -/
theorem normalProjection_symm (q : ℝ × (ℝ × E2)) :
    SingularReference.normalProjection (euclideanSplit.symm q) = q.2.2 := by
  rw [euclideanSplit_symm_apply, SingularReference.normalProjection_apply]
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl

theorem radius_symm (q : ℝ × (ℝ × E2)) :
    SingularReference.radius (euclideanSplit.symm q) = ‖q.2.2‖ := by
  rw [SingularReference.radius, SingularReference.normalCoordinate_norm, normalProjection_symm]

end KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanTubeCoordinates
