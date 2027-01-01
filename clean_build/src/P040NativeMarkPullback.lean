import P040NativeMarkGerm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.Dots.SharedGeometry
open DifferentialGeometry.Topology
open CT04ActualGP02MarkPatchGlue CT04ExactActualXChartPropagation CT04ActualExtendedRetainedMarkPatch
variable {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]

lemma nativeCoordinate_apply (e : OpenPartialHomeomorph Y E4) (p : Y) (hp : p ∈ e.source)
    (z : integralLocalHomology 4 p) :
    actualNativeChartAtPointEquiv e p hp z = actualMarkedChartFourCoordinate e p hp z := by
  exact LinearMap.congr_fun (actualPointToNativeZeroEquiv_readback (e p))
    ((integralLocalHomologyOpenPartialHomeomorphIso 4 e p hp).toLinearEquiv z)

/-- Pulling an existing native point mark through the actual retained open
projection agrees with the literal composite chart, including recentering. -/
theorem pullNativeMark_eq_composite (e : OpenPartialHomeomorph Y Z) (f : OpenPartialHomeomorph Z E4)
    (m : (z : Z) → integralLocalHomology 4 z) (p : Y) (hp : p ∈ e.source)
    (hf : e p ∈ f.source) (z : integralLocalHomology 4 (0 : E4))
    (hm : m (e p) = (actualNativeChartAtPointEquiv f (e p) hf).symm z) :
    pullNativePointMark e m p hp =
      (actualNativeChartAtPointEquiv (e.trans f) p ⟨hp,hf⟩).symm z := by
  apply (actualNativeChartAtPointEquiv (e.trans f) p ⟨hp,hf⟩).injective
  rw [LinearEquiv.apply_symm_apply,nativeCoordinate_apply,
    pullNativePointMark_coordinate e f m p hp hf,hm,←nativeCoordinate_apply,
    LinearEquiv.apply_symm_apply]

#print axioms nativeCoordinate_apply
#print axioms pullNativeMark_eq_composite
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
