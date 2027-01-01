import RecoveredDG10ActualPairConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R979
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01

theorem actualSphere_finite_robust_cover
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn)) :
 letI := capMetric x d n hn
 letI := capFilledChartedSpace x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 ∃r h:Sphere2→ℝ, ∃T:Finset Sphere2, ∃δ:ℝ,
  0<δ ∧ (∀p,0<r p ∧ 0<h p) ∧
  univ ⊆ ⋃p∈T, ball p (h p) ∧
  ∀p∈T,
   closedBall (extChartAt IC (f p).val (f p).val) (r p) ⊆ (extChartAt IC (f p).val).target ∧
   (∀z∈closedBall (extChartAt IC (f p).val (f p).val) (r p),
      (extChartAt IC (f p).val).symm z ∉ actualBoundary x d n hn) ∧
   ∀a∈ball p (4*h p),∀z:CapFilledCarrier x d n,dist z (f a).val<δ →
     z∈(extChartAt IC (f p).val).source ∧
     extChartAt IC (f p).val z ∈ ball (extChartAt IC (f p).val (f p).val) (r p/2) := by
 classical
 letI := capMetric x d n hn
 letI := capFilledChartedSpace x d n hn
 choose r ρ h hr hρ hh htar hint hrob using (fun p=>originalCap_robust_patchSeed x d n hn f p)
 obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover (fun p=>ball p (h p))
   (fun _=>isOpen_ball) (fun p _=>mem_iUnion.mpr ⟨p,mem_ball_self (hh p)⟩)
 obtain ⟨δ,hδ,hδρ⟩ := finitePatch_common_buffer T ρ hρ
 exact ⟨r,h,T,δ,hδ,fun p=>⟨hr p,hh p⟩,hT,fun p hp=>⟨htar p,hint p,
   fun a ha z hz=>hrob p a ha z (hz.trans_le (hδρ p hp))⟩⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R979
