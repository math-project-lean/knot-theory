import P040OriginalXPhysicalOrientation
import P040OriginalXPositiveCoefficient

/-! The original CT04 positive smooth four-charts, exposed for the
independent PD05 product support construction on the original closed X. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000
open Set Function Filter Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040FourOrientation
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open CT04ActualRetainedSmoothMarkWindows CT04ActualOriginalAmbientSmoothMarks
open CT04CanonicalActualReflectedCollar PD05 PD06 GC11
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E4 Y]
variable [IsManifold 𝓘(ℝ,E4) ∞ Y] [T2Space Y]

abbrev fourReferenceReflection : E4 ≃L[ℝ] E4 := actualCollarCorrectionLinearEquiv true

theorem fourReferenceReflection_det : fourReferenceReflection.toContinuousLinearMap.det = -1 :=
  actualCollarCorrectionLinearEquiv_det true

abbrev physicalFourChartCoefficient (O : SmoothOrientation (n:=4) Y) (p y : Y) :=
  actualSmoothFourCoefficient O p y

abbrev fourPointCorrection (O : SmoothOrientation (n:=4) Y) (p : Y) :=
  actualSmoothFourCorrection fourReferenceReflection O p

abbrev fourPointChart (O : SmoothOrientation (n:=4) Y) (p : Y) :=
  actualPositiveSmoothPointChart fourReferenceReflection O p

theorem fourPointChart_source (O : SmoothOrientation (n:=4) Y) (p : Y) :
    p ∈ (fourPointChart O p).source := actualPositiveSmoothPointChart_source _ _ _

theorem fourPointCorrection_pos (O : SmoothOrientation (n:=4) Y) (p : Y) :
    0 < (fourPointCorrection O p).toContinuousLinearMap.det * physicalFourChartCoefficient O p p :=
  actualSmoothFourCorrection_pos fourReferenceReflection fourReferenceReflection_det O p

theorem actualOrientationCoefficientWindow (O : SmoothOrientation (n:=4) Y) (p : Y) :
    ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧ U ⊆ (chartAt E4 p).source ∧
      ∃ R : E4 →L[ℝ] E4, True ∧ ∀ y ∈ U, 0 < R.det * physicalFourChartCoefficient O p y := by
  obtain ⟨U,uo,up,us,cal⟩ := actualSmoothFourCorrection_window
    fourReferenceReflection fourReferenceReflection_det O p
  exact ⟨U,uo,up,us,(fourPointCorrection O p).toContinuousLinearMap,trivial,cal⟩

theorem typed_four_positive_overlap (O : SmoothOrientation (n:=4) Y) (j p : Y)
    (Φ : PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) Y E4 ∞)
    (jp : p ∈ (chartAt E4 j).source) (cp : p ∈ Φ.source)
    (H : E4 → E4) (hH : ∀ y,Φ y = H (chartAt E4 j y))
    (pos : 0 < (fderiv ℝ H (chartAt E4 j p)).det * physicalFourChartCoefficient O j p) :
    DifferentiableAt ℝ (actualRelativeChartOverlap Φ.toOpenPartialHomeomorph (fourPointChart O p)) (Φ p) ∧
    0 < (fderiv ℝ (actualRelativeChartOverlap Φ.toOpenPartialHomeomorph (fourPointChart O p)) (Φ p)).det := by
  let R := fourPointCorrection O p
  have dv := R.differentiableAt (x:=chartAt E4 p p)
  have sk : ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (fourPointChart O p) (fourPointChart O p).source := by
    apply R.contDiff.contMDiff.comp_contMDiffOn
    exact (contMDiffOn_chart (I:=𝓘(ℝ,E4)) (n:=∞) (x:=p)).mono inter_subset_left
  have dc := smooth_actual_coordinate_overlap Φ.toOpenPartialHomeomorph (fourPointChart O p)
    p cp (fourPointChart_source O p) Φ.contMDiffOn_invFun sk
  have du : DifferentiableAt ℝ H (chartAt E4 j p) := by
    by_contra bad
    rw [fderiv_zero_of_not_differentiableAt bad] at pos
    simp [ContinuousLinearMap.det] at pos
  refine ⟨dc,form_calibrated_overlap_positive (chartAt E4 j) (chartAt E4 p)
    Φ.toOpenPartialHomeomorph (fourPointChart O p) p jp (mem_chart_source _ _)
    cp (fourPointChart_source O p) H R hH (fun _ => rfl) du dv
    (canonical_native_chart_overlap_differentiable j p p jp (mem_chart_source _ _))
    dc _ _ pos ?_ (actualSmoothFourJacobian O j p p jp (mem_chart_source _ _))⟩
  change 0 < (fderiv ℝ (⇑R.toContinuousLinearMap) (chartAt E4 p p)).det * _
  rw [R.toContinuousLinearMap.fderiv]
  exact fourPointCorrection_pos O p

#print axioms fourPointChart_source
#print axioms actualOrientationCoefficientWindow
#print axioms typed_four_positive_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040FourOrientation
