import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08OriginalCapRobustPatch
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ActualCapControlledSmoothingPatch

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [MetricSpace M] [ChartedSpace H M]
  [LocallyCompactSpace M] [SigmaCompactSpace M] [CompactSpace M]

/-- The edit on a seed has arbitrarily small displacement in the same cap
topology (not merely in a changing coordinate system). -/
theorem originalCap_smooth_small_patch
    (IM : ModelWithCorners ℝ E H) [IsManifold IM ∞ M]
    (x : TargetSpectralPoint) (d : SourceEndpointContracts.SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n)
    (g : C(M,ActualCapInterior x d n hn)) (P : CapFilledCarrier x d n)
    (a : M) (r h δ : ℝ) (hr : 0 < r) (hh : 0 < h) (hδ : 0 < δ)
    {S A : Set M} (hS : IsClosed S) (hSA : S ⊆ A) (hA : IsOpen A) :
    letI := capMetric x d n hn
    letI := capFilledChartedSpace x d n hn
    let IC := modelWithCornersEuclideanHalfSpace 4
    let e := extChartAt IC P
    (∀ p ∈ ball a (4*h), (g p).val ∈ e.source ∧ e (g p).val ∈ ball (e P) (r/2)) →
    (closedBall (e P) r ⊆ e.target) →
    (∀ z ∈ closedBall (e P) r, e.symm z ∉ actualBoundary x d n hn) →
    ContMDiffOn IM IC ∞ (fun p => (g p).val) A →
    ∃ (k : C(M,ActualCapInterior x d n hn)) (Q : g.Homotopy k),
      ContMDiffOn IM IC ∞ (fun p => (k p).val) (ball a h ∪ A) ∧
      (∀ t : I, ∀ p ∈ S, Q (t,p) = g p) ∧
      ∀ t : I, ∀ p, dist (Q (t,p)).val (g p).val < δ := by
  letI := capMetric x d n hn
  letI := capFilledChartedSpace x d n hn
  let IC := modelWithCornersEuclideanHalfSpace 4
  let e := extChartAt IC P
  dsimp only
  intro hcoords htar hint hsm
  let c := e P
  have hcon : ContinuousOn e.symm (closedBall c r) :=
    (continuousOn_extChartAt_symm («I» := IC) P).mono htar
  have huc : UniformContinuousOn e.symm (closedBall c r) :=
    (isCompact_closedBall c r).uniformContinuousOn_of_continuous hcon
  obtain ⟨ε,hε,hJ⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
  let ε' := min ε (r/2)
  have hpos : 0 < ε' := lt_min hε (half_pos hr)
  let D := ball a (4*h)
  let U := ball a (3*h)
  let K := closedBall a (2*h)
  let B := ball a h
  have hUD : closure U ⊆ D :=
    (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith))
  have hKU : K ⊆ U := closedBall_subset_ball (by linarith)
  have hBK : closure B ⊆ interior K := by
    apply (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
    exact (closedBall_subset_ball (by linarith : h < 2*h)).trans
      (interior_maximal ball_subset_closedBall isOpen_ball)
  obtain ⟨k,Q,hk,hfix,hsmall⟩ := actualCap_smooth_controlled_patch IM x d n hn P g
    (D:=D) (U:=U) (K:=K) (A:=A) (B:=B) (S:=S)
    isOpen_ball isOpen_ball isClosed_closure.isCompact hUD isClosed_closedBall hKU
    hA isOpen_ball hBK hS hSA c (r/2) r ε' hpos
    (by linarith [min_le_right ε (r/2)]) (half_pos hr)
    (fun y z => dist y z < δ) (fun y => by simpa only [dist_self] using hδ)
    hcoords (ball_subset_closedBall.trans htar) (fun z hz => hint z (ball_subset_closedBall hz))
    (fun y hy z hz hab => hJ y (ball_subset_closedBall hy) z (ball_subset_closedBall hz)
      (hab.trans_le (min_le_left _ _))) hsm
  refine ⟨k,Q,?_,fun t p hp => hfix t p (Or.inr hp),hsmall⟩
  simpa only [union_comm] using hk

#print axioms originalCap_smooth_small_patch
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
