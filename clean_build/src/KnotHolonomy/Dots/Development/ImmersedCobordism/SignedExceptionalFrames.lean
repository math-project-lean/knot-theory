import KnotHolonomy.Dots.Development.ImmersedCobordism.SignedBlowupSheets
import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupChartOrientation

/-! # Actual surface/exceptional frame signs in the two blow-up charts

The chart convention is (Re base, Im base, Re fiber, Im fiber). The exceptional
orientation is the complex base orientation. The surface frame comes first in
the determinant. These are local transverse frame signs, not global intersection
numbers or an Euler-class computation.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- Actual northern exceptional patch inside the previously constructed manifold. -/
def northExceptionalPatch (z : ℂ) : LocalBlowup := northBlowupFrom (z, 0)

def southExceptionalPatch (z : ℂ) : LocalBlowup := southBlowupFrom (z, 0)

theorem northExceptionalPatch_eq (z : ℂ) :
    northExceptionalPatch z = exceptionalPoint (northSphere z) := by
  apply Subtype.ext
  simp [northExceptionalPatch, northBlowupFrom, exceptionalPoint]

theorem southExceptionalPatch_eq (z : ℂ) :
    southExceptionalPatch z = exceptionalPoint (southSphere z) := by
  apply Subtype.ext
  simp [southExceptionalPatch, southBlowupFrom, exceptionalPoint]

theorem northExceptionalPatch_mem (z : ℂ) : northExceptionalPatch z ∈ exceptionalFiber := by
  rw [northExceptionalPatch_eq]
  rfl

theorem southExceptionalPatch_mem (z : ℂ) : southExceptionalPatch z ∈ exceptionalFiber := by
  rw [southExceptionalPatch_eq]
  rfl

theorem northExceptionalPatch_mem_chart (z : ℂ) : northExceptionalPatch z ∈ northBlowupChart.source :=
  northSphere_height_ne_neg_one z

theorem southExceptionalPatch_mem_chart (z : ℂ) : southExceptionalPatch z ∈ southBlowupChart.source :=
  southSphere_height_ne_one z

theorem normalizedFirstAxisLift_mem_chart {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (u : ℂ) : normalizedFirstAxisLift s u ∈ northBlowupChart.source :=
  northSphere_height_ne_neg_one 0

theorem normalizedSecondAxisLift_mem_chart {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (u : ℂ) : normalizedSecondAxisLift s u ∈ southBlowupChart.source :=
  southSphere_height_ne_one 0

theorem normalizedFirstAxisLift_zero {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) : normalizedFirstAxisLift s 0 = northExceptionalPatch 0 := rfl

theorem normalizedSecondAxisLift_zero {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) : normalizedSecondAxisLift s 0 = southExceptionalPatch 0 := by
  simp [normalizedSecondAxisLift, secondAxisLift, southExceptionalPatch]

theorem northExceptionalPatch_smooth :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ northExceptionalPatch :=
  northBlowupFrom_smooth.comp (ContinuousLinearMap.inl ℝ ℂ ℂ).contDiff.contMDiff

theorem southExceptionalPatch_smooth :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ southExceptionalPatch :=
  southBlowupFrom_smooth.comp (ContinuousLinearMap.inl ℝ ℂ ℂ).contDiff.contMDiff

@[simp] theorem northExceptionalPatch_chart (z : ℂ) :
    northBlowupChart (northExceptionalPatch z) = (z, 0) := northBlowupTo_from (z, 0)

@[simp] theorem southExceptionalPatch_chart (z : ℂ) :
    southBlowupChart (southExceptionalPatch z) = (z, 0) := southBlowupTo_from (z, 0)

@[simp] theorem normalizedFirstAxisLift_chart {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (u : ℂ) :
    northBlowupChart (normalizedFirstAxisLift s u) = (0, u) := northBlowupTo_from (0, u)

@[simp] theorem normalizedSecondAxisLift_chart {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (u : ℂ) :
    southBlowupChart (normalizedSecondAxisLift s u) = (0, siteSecondParameter s u) :=
  southBlowupTo_from (0, siteSecondParameter s u)

theorem northExceptionalPatch_chart_fderiv (z : ℂ) :
    fderiv ℝ (fun u => northBlowupChart (northExceptionalPatch u)) z = ContinuousLinearMap.inl ℝ ℂ ℂ := by
  have heq : (fun u => northBlowupChart (northExceptionalPatch u)) = ContinuousLinearMap.inl ℝ ℂ ℂ := by
    funext u
    simp
  rw [heq, ContinuousLinearMap.fderiv]

theorem southExceptionalPatch_chart_fderiv (z : ℂ) :
    fderiv ℝ (fun u => southBlowupChart (southExceptionalPatch u)) z = ContinuousLinearMap.inl ℝ ℂ ℂ := by
  have heq : (fun u => southBlowupChart (southExceptionalPatch u)) = ContinuousLinearMap.inl ℝ ℂ ℂ := by
    funext u
    simp
  rw [heq, ContinuousLinearMap.fderiv]

theorem normalizedFirstAxisLift_chart_fderiv {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (z : ℂ) :
    fderiv ℝ (fun u => northBlowupChart (normalizedFirstAxisLift s u)) z = ContinuousLinearMap.inr ℝ ℂ ℂ := by
  have heq : (fun u => northBlowupChart (normalizedFirstAxisLift s u)) = ContinuousLinearMap.inr ℝ ℂ ℂ := by
    funext u
    simp
  rw [heq, ContinuousLinearMap.fderiv]

theorem normalizedSecondAxisLift_chart_fderiv {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (z : ℂ) :
    fderiv ℝ (fun u => southBlowupChart (normalizedSecondAxisLift s u)) z =
      (ContinuousLinearMap.inr ℝ ℂ ℂ).comp (siteSecondParameter s).toContinuousLinearMap := by
  have heq : (fun u => southBlowupChart (normalizedSecondAxisLift s u)) =
      (ContinuousLinearMap.inr ℝ ℂ ℂ).comp (siteSecondParameter s).toContinuousLinearMap := by
    funext u
    simp
  rw [heq, ContinuousLinearMap.fderiv]

/-- Evaluate the surface frame first and exceptional frame second, both in their
actual complex real/imaginary source order and the fixed ambient chart order. -/
def surfaceExceptionalFrameDet (S E : ℂ →L[ℝ] (ℂ × ℂ)) : ℝ :=
  ambientFrameDet (fun i : Fin 4 => complexFour (![S 1, S Complex.I, E 1, E Complex.I] i))

theorem surfaceExceptionalFrameDet_standard :
    surfaceExceptionalFrameDet (ContinuousLinearMap.inr ℝ ℂ ℂ) (ContinuousLinearMap.inl ℝ ℂ ℂ) = 1 := by
  simp [surfaceExceptionalFrameDet, ambientFrameDet, Module.Basis.det_apply, Module.Basis.toMatrix_apply,
    Matrix.det_succ_row_zero, Fin.sum_univ_succ, complexFour_coordinates]
  rfl

theorem surfaceExceptionalFrameDet_conjugated :
    surfaceExceptionalFrameDet ((ContinuousLinearMap.inr ℝ ℂ ℂ).comp Complex.conjCLE.toContinuousLinearMap)
      (ContinuousLinearMap.inl ℝ ℂ ℂ) = -1 := by
  simp [surfaceExceptionalFrameDet, ambientFrameDet, Module.Basis.det_apply, Module.Basis.toMatrix_apply,
    Matrix.det_succ_row_zero, Fin.sum_univ_succ, complexFour_coordinates]
  rfl

/-- The first actual source sheet has local surface/exceptional frame sign +1. -/
theorem normalized_first_surface_exceptional_frame {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) :
    surfaceExceptionalFrameDet
      (fderiv ℝ (fun u => northBlowupChart (normalizedFirstAxisLift s u)) 0)
      (fderiv ℝ (fun u => northBlowupChart (northExceptionalPatch u)) 0) = 1 := by
  rw [normalizedFirstAxisLift_chart_fderiv, northExceptionalPatch_chart_fderiv,
    surfaceExceptionalFrameDet_standard]

/-- At an original positive double point, the second actual source sheet also has sign +1. -/
theorem normalized_second_surface_exceptional_frame_positive {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (hp : y.val ∈ positiveDoubleImages d.map) :
    surfaceExceptionalFrameDet
      (fderiv ℝ (fun u => southBlowupChart (normalizedSecondAxisLift s u)) 0)
      (fderiv ℝ (fun u => southBlowupChart (southExceptionalPatch u)) 0) = 1 := by
  have hn : y.val ∉ negativeDoubleImages d.map := fun hn =>
    Set.disjoint_left.mp (signedDoubleImages_disjoint d) hp hn
  rw [normalizedSecondAxisLift_chart_fderiv, southExceptionalPatch_chart_fderiv]
  simpa [siteSecondParameter, hn] using surfaceExceptionalFrameDet_standard

/-- At an original negative double point, the conjugated second source lift has sign -1. -/
theorem normalized_second_surface_exceptional_frame_negative {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (hn : y.val ∈ negativeDoubleImages d.map) :
    surfaceExceptionalFrameDet
      (fderiv ℝ (fun u => southBlowupChart (normalizedSecondAxisLift s u)) 0)
      (fderiv ℝ (fun u => southBlowupChart (southExceptionalPatch u)) 0) = -1 := by
  rw [normalizedSecondAxisLift_chart_fderiv, southExceptionalPatch_chart_fderiv]
  simpa [siteSecondParameter, hn] using surfaceExceptionalFrameDet_conjugated

end KnotHolonomy.Dots.Development.ImmersedCobordism
