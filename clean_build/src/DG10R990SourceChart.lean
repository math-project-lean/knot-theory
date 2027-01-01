import DG10R990Frame
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R990
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987
open KnotHolonomy.Dots.SharedGeometry

def sourcePairChart (a b:Sphere2) : OpenPartialHomeomorph (Sphere2×Sphere2) E4 :=
 ((chartAt E2 a).prod (chartAt E2 b)).trans sourcePairFrame.symm.toHomeomorph.toOpenPartialHomeomorph

theorem sourcePairChart_source (a b:Sphere2) :
 (sourcePairChart a b).source=(chartAt E2 a).source×ˢ(chartAt E2 b).source := by
 simp [sourcePairChart]

theorem sourcePairChart_original_product_source (a b:Sphere2) :
 (sourcePairChart a b).source=(chartAt (ModelProd E2 E2) (a,b)).source := by
 rw [sourcePairChart_source]
 rfl

theorem sourcePairChart_inverse (a b:Sphere2) (z:E4) :
 (sourcePairChart a b).symm z=
 ((chartAt E2 a).symm (sourcePairFrame z).1,(chartAt E2 b).symm (sourcePairFrame z).2) := rfl

theorem sourcePairChart_inverse_smooth (a b:Sphere2) :
 ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun z=>(sourcePairChart a b).symm z |>.1) (sourcePairChart a b).target ∧
 ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun z=>(sourcePairChart a b).symm z |>.2) (sourcePairChart a b).target := by
 have hc:ContDiff ℝ ∞ sourcePairFrame:=sourcePairFrame.contDiff
 constructor
 · exact (contMDiffOn_extChartAt_symm (I := 𝓡 2) (x := a)).comp
     hc.fst.contMDiff.contMDiffOn (by intro z hz; simpa [extChartAt_target] using hz.2.1)
 · exact (contMDiffOn_extChartAt_symm (I := 𝓡 2) (x := b)).comp
     hc.snd.contMDiff.contMDiffOn (by intro z hz; simpa [extChartAt_target] using hz.2.2)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R990
