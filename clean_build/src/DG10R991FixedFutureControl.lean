import DG10R991SupportMargin
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R991
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987
open KnotHolonomy.Dots.SharedGeometry

theorem fixed_centers_future_support_control
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn)) (T:Finset Sphere2) (r h:Sphere2→ℝ) (P:T→CapFilledCarrier x d n)
 (hf:∀p:T,∀a∈closedBall p.val (7*h p.val/2),(f a).val∈chartMargin x d n hn (P p) (r p))
 (F:E4→C(Sphere2,ActualCapInterior x d n hn)) (hbase:F 0=f)
 (V:Set E4) (hV:IsOpen V) (h0:(0:E4)∈V) :
 letI := capFilledChartedSpace x d n hn
 ContMDiffOn ((𝓘(ℝ,E4)).prod (𝓡 2)) (modelWithCornersEuclideanHalfSpace 4) ∞
   (fun z:E4×Sphere2=>(F z.1 z.2).val) (V×ˢ univ) →
 ∃η:ℝ,0<η ∧ ∀v,‖v‖<η→∀p:T,∀a∈closedBall p.val (7*h p.val/2),
   (F v a).val∈chartMargin x d n hn (P p) (r p) := by
 classical
 letI := capFilledChartedSpace x d n hn
 intro hjoint
 have htube (p:T):∃η:ℝ,0<η ∧ ∀v,‖v‖<η→∀a∈closedBall p.val (7*h p.val/2),
   (F v a).val∈chartMargin x d n hn (P p) (r p) := by
   apply DG10R989.compact_image_open_parameter_tube
     (fun z:E4×Sphere2=>(F z.1 z.2).val) V hV h0 hjoint.continuousOn
     _ isClosed_closedBall.isCompact _ (chartMargin_open x d n hn (P p) (r p))
   simpa only [hbase] using hf p
 choose η hη hs using htube
 obtain ⟨ε,hε,hεη⟩:=finitePatch_common_buffer Finset.univ η hη
 refine ⟨ε,hε,?_⟩
 intro v hv p
 exact hs p v (hv.trans_le (hεη p (Finset.mem_univ p)))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R991
