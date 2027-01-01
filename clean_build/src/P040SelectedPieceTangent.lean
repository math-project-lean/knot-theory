import P040FourOrientation
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold CategoryTheory Topology
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GP02
local notation "I4" => 𝓘(ℝ,E4)
section
variable {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
variable [ChartedSpace E4 N] [ChartedSpace E4 X] [IsManifold I4 ∞ N] [IsManifold I4 ∞ X]
variable {f : N → X} (hf : IsOpenEmbedding f) (hs : ContMDiff I4 I4 ∞ f)

include hs in
/-- In the quotient's selected lifted chart, the actual piece inclusion
has the identity tangent map. -/
theorem selectedPiece_mfderiv (p : N)
    (selected : chartAt E4 (f p) = (chartAt E4 p).lift_openEmbedding hf) :
    mfderiv I4 I4 f p = ContinuousLinearMap.id ℝ E4 := by
  have he : (fun q => chartAt E4 (f p) (f q)) = (chartAt E4 p : N → E4) := by
    funext q
    rw [selected,OpenPartialHomeomorph.lift_openEmbedding_apply]
  have ht : MDifferentiableAt I4 I4 (chartAt E4 (f p)) (f p) := by
    simpa [extChartAt,OpenPartialHomeomorph.extend,ModelWithCorners.toPartialEquiv] using!
      (mdifferentiableAt_extChartAt (I := I4) (mem_chart_source E4 (f p)))
  have htD : mfderiv I4 I4 (chartAt E4 (f p)) (f p) = ContinuousLinearMap.id ℝ E4 := by
    simpa [extChartAt,OpenPartialHomeomorph.extend,ModelWithCorners.toPartialEquiv] using!
      (mfderiv_extChartAt_self (I := I4) (x := f p))
  have hsD : mfderiv I4 I4 (chartAt E4 p) p = ContinuousLinearMap.id ℝ E4 := by
    simpa [extChartAt,OpenPartialHomeomorph.extend,ModelWithCorners.toPartialEquiv] using!
      (mfderiv_extChartAt_self (I := I4) (x := p))
  have h := mfderiv_comp p ht ((hs p).mdifferentiableAt (by simp))
  change mfderiv I4 I4 (fun q => chartAt E4 (f p) (f q)) p = _ at h
  rw [he,htD,hsD] at h
  simpa using! h.symm

end
#print axioms selectedPiece_mfderiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
