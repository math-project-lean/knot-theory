import DG11R1025InteriorReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1025
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R991
open KnotHolonomy.Dots.SharedGeometry

open DG10C993 DG10R992
theorem actual_pair_first_copy_regular
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn)) :
 letI := capFilledChartedSpace x d n hn
 ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val) →
 ContMDiff (𝓡 2) IC ∞ (fun a=>(g a).val) →
 ActualPairRegular x d n hn f g →
 ∀z:Sphere2×Sphere2,(f z.1).val=(g z.2).val →
 let e:=DG10R990.sourcePairChart z.1 z.2
 z∈e.source ∧ ∃Q:CapFilledCarrier x d n,
 inclusion (actualBoundary x d n hn) true (f z.1).val∈
   (actualDoubleInteriorChart x d n hn true Q).source ∧
 inclusion (actualBoundary x d n hn) true (g z.2).val∈
   (actualDoubleInteriorChart x d n hn true Q).source ∧
 Function.Bijective (fderiv ℝ (fun y=>
   tangentNormalSplit4.symm (actualDoubleInteriorChart x d n hn true Q
     (inclusion (actualBoundary x d n hn) true (f (e.symm y).1).val))-
   tangentNormalSplit4.symm (actualDoubleInteriorChart x d n hn true Q
     (inclusion (actualBoundary x d n hn) true (g (e.symm y).2).val))) (e z)) := by
 letI := capFilledChartedSpace x d n hn
 intro hf hg hr z hz
 obtain ⟨he,Q,hqf,hqg,hbij⟩:=DG11R1021.actual_pair_native_source_regular x d n hn f g hf hg hr z hz
 let e:=DG10R990.sourcePairChart z.1 z.2
 have hread:e.symm (e z)=z:=e.left_inv he
 have hf':ContinuousAt (fun y=>f (e.symm y).1) (e z):=
   f.continuous.continuousAt.comp ((e.continuousAt_symm (e.map_source he)).fst)
 have hg':ContinuousAt (fun y=>g (e.symm y).2) (e z):=
   g.continuous.continuousAt.comp ((e.continuousAt_symm (e.map_source he)).snd)
 have hfq:(f (e.symm (e z)).1).val∈(extChartAt IC Q).source:=by simpa only [hread] using hqf
 have hgq:(g (e.symm (e z)).2).val∈(extChartAt IC Q).source:=by simpa only [hread] using hqg
 have eq:=interior_normal_readback x d n hn Q
   (fun y=>f (e.symm y).1) (fun y=>g (e.symm y).2) (e z) hf' hg' hfq hgq
 refine ⟨he,Q,?_,?_,?_⟩
 · rw [actualDoubleInteriorChart_source]
   exact ⟨(f z.1).val,⟨by simpa only [extChartAt_source] using hqf,(f z.1).property⟩,rfl⟩
 · rw [actualDoubleInteriorChart_source]
   exact ⟨(g z.2).val,⟨by simpa only [extChartAt_source] using hqg,(g z.2).property⟩,rfl⟩
 · rw [eq.fderiv_eq]
   exact hbij
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1025
