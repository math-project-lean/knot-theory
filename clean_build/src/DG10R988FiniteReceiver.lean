import DG10R988CompactReceiver
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R988
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open KnotHolonomy.Dots.SharedGeometry

theorem actual_finite_cross_chart_stability
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn)) (m:ℕ)
 (g:Fin m→C(Sphere2,ActualCapInterior x d n hn))
 (F:E4→C(Sphere2,ActualCapInterior x d n hn)) (hbase:F 0=f)
 (V:Set E4) (hV:IsOpen V) (h0:(0:E4)∈V)
 (α β:Fin m→E4→Sphere2) (W C:Fin m→Set E4)
 (hW:∀k,IsOpen (W k)) (hC:∀k,IsCompact (C k)) (hCW:∀k,C k⊆W k)
 (hα:∀k,ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (α k) (W k))
 (hβ:∀k,ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (β k) (W k)) :
 letI := capFilledChartedSpace x d n hn
 let IC:=modelWithCornersEuclideanHalfSpace 4
 ContMDiffOn ((𝓘(ℝ,E4)).prod (𝓡 2)) IC ∞ (fun t:E4×Sphere2=>(F t.1 t.2).val) (V×ˢuniv) →
 (∀k,ContMDiff (𝓡 2) IC ∞ (fun a=>(g k a).val)) →
 (∀k z,z∈C k→(f (α k z)).val=(g k (β k z)).val→∃Q:CapFilledCarrier x d n,
   (f (α k z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
   (g k (β k z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
   (fderiv ℝ (fun y=>extChartAt IC Q (f (α k y)).val-extChartAt IC Q (g k (β k y)).val) z).det≠0) →
 ∃η:ℝ,0<η ∧ ∀v,‖v‖<η→∀k z,z∈C k→(F v (α k z)).val=(g k (β k z)).val→
 ∃Q:CapFilledCarrier x d n,
   (F v (α k z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
   (g k (β k z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
   (fderiv ℝ (fun y=>extChartAt IC Q (F v (α k y)).val-extChartAt IC Q (g k (β k y)).val) z).det≠0 := by
 classical
 letI := capFilledChartedSpace x d n hn
 dsimp only
 intro hF hg hreg
 have all:=fun k=>actual_cross_chart_compact_stability x d n hn f (g k) F hbase V hV h0
   (α k) (β k) (W k) (C k) (hW k) (hC k) (hCW k) (hα k) (hβ k) hF (hg k) (hreg k)
 choose η hη hs using all
 obtain ⟨δ,hδ,hδη⟩:=finitePatch_common_buffer Finset.univ η hη
 refine ⟨δ,hδ,?_⟩
 intro v hv k
 exact hs k v (hv.trans_le (hδη k (Finset.mem_univ k)))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R988
