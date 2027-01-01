import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08InteriorChartBalls
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08NativeMetrization

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01

variable (x : TargetSpectralPoint) (d : SourceEndpointContracts.SourceWorkingDisk x)
variable (n : ℕ) (hn : 0<n)

/-- Metrization is proof-local and has definitionally the original cap topology. -/
noncomputable def capMetric : MetricSpace (CapFilledCarrier x d n) :=
  letI := capFilled_metrizable x d n hn
  TopologicalSpace.metrizableSpaceMetric _

variable {M : Type*} [MetricSpace M]

/-- A robust chart seed from a point of the original continuous map. Its
source patch remains usable after any smaller uniform perturbation of
the map, which allows the finite cover to be chosen before editing. -/
theorem originalCap_robust_patchSeed (f : C(M,ActualCapInterior x d n hn)) (p : M) :
    letI := capMetric x d n hn
    letI := capFilledChartedSpace x d n hn
    let IC := modelWithCornersEuclideanHalfSpace 4
    let P := (f p).val
    let e := extChartAt IC P
    ∃ (r ρ h : ℝ), 0 < r ∧ 0 < ρ ∧ 0 < h ∧
      closedBall (e P) r ⊆ e.target ∧
      (∀ z ∈ closedBall (e P) r, e.symm z ∉ actualBoundary x d n hn) ∧
      ∀ a ∈ ball p (4*h), ∀ z : CapFilledCarrier x d n,
        dist z (f a).val < ρ →
        z ∈ e.source ∧ e z ∈ ball (e P) (r/2) := by
  letI := capMetric x d n hn
  letI := capFilledChartedSpace x d n hn
  let IC := modelWithCornersEuclideanHalfSpace 4
  let P := (f p).val
  let e := extChartAt IC P
  dsimp only
  obtain ⟨r,hr,htar,hint⟩ := actualInterior_extChart_ball x d n hn (f p)
  have hsource : e.source ∈ 𝓝 P := by
    rw [extChartAt_source]
    exact (chartAt _ P).open_source.mem_nhds (mem_chart_source _ _)
  have hec : ContinuousAt e P :=
    (continuousOn_extChartAt (I := IC) P).continuousAt hsource
  have hC : e ⁻¹' ball (e P) (r/2) ∈ 𝓝 P :=
    hec.preimage_mem_nhds (ball_mem_nhds _ (half_pos hr))
  obtain ⟨R,hR,hRsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hsource hC)
  have hfc : Continuous (fun z => (f z).val) := continuous_subtype_val.comp f.continuous
  obtain ⟨s,hs,hss⟩ := Metric.mem_nhds_iff.mp
    (hfc.continuousAt.preimage_mem_nhds (ball_mem_nhds P (half_pos hR)))
  refine ⟨r,R/2,s/4,hr,half_pos hR,by positivity,htar,hint,?_⟩
  intro a ha z hz
  have hs' : (4:ℝ)*(s/4) = s := by ring
  rw [hs'] at ha
  have hfa : dist (f a).val P < R/2 := mem_ball.mp (hss ha)
  have hzP : dist z P < R := (dist_triangle _ _ _).trans_lt
    ((add_lt_add hz hfa).trans_le (by linarith))
  exact hRsub (mem_ball.mpr hzP)

#print axioms originalCap_robust_patchSeed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
