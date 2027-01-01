import DG10R990ActualWindows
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

def chartMargin
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (P:CapFilledCarrier x d n) (r:ℝ) : Set (CapFilledCarrier x d n) :=
 letI := capFilledChartedSpace x d n hn
 let e:=extChartAt (modelWithCornersEuclideanHalfSpace 4) P
 e.source ∩ e ⁻¹' ball (e P) (r/2)

theorem chartMargin_open
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (P:CapFilledCarrier x d n) (r:ℝ) : IsOpen (chartMargin x d n hn P r) := by
 letI := capFilledChartedSpace x d n hn
 let e:=extChartAt (modelWithCornersEuclideanHalfSpace 4) P
 have hs:IsOpen e.source:=by simpa only [e,extChartAt_source] using (chartAt (EuclideanHalfSpace 4) P).open_source
 exact (continuousOn_extChartAt (I := modelWithCornersEuclideanHalfSpace 4) P).isOpen_inter_preimage hs isOpen_ball

theorem compact_support_seven_halves (p:Sphere2) (h:ℝ) (hh:0<h) :
 IsCompact (closedBall p (7*h/2)) ∧
 closedBall p (3*h)⊆ball p (7*h/2) ∧
 ball p (7*h/2)⊆closedBall p (7*h/2) ∧
 closedBall p (7*h/2)⊆ball p (4*h) := by
 refine ⟨isClosed_closedBall.isCompact,?_,ball_subset_closedBall,?_⟩
 · intro a ha
   exact mem_ball.mpr ((mem_closedBall.mp ha).trans_lt (by linarith))
 · intro a ha
   exact mem_ball.mpr ((mem_closedBall.mp ha).trans_lt (by linarith))

theorem actual_compact_support_margin
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn)) (p:Sphere2) (h r:ℝ) (hh:0<h)
 (hf:∀a∈ball p (4*h),(f a).val∈chartMargin x d n hn (f p).val r) :
 ∀a∈closedBall p (7*h/2),(f a).val∈chartMargin x d n hn (f p).val r := by
 intro a ha
 exact hf a ((compact_support_seven_halves p h hh).2.2.2 ha)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R991
