import ExactR013Outgoing725GlobalNullClass
import Mathlib.Topology.MetricSpace.HausdorffDimension
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapNormalCharts SourceCapBranchedCarrier
open SourceCapHalfspaceModel SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFullDiskTransition SourceCapBranchedTopology SourceCornerChartMeasure
def outgoing727AxisPlane : Set E4 := range (fun v : E2=>nativeCapModelCoordinates (v,0))
theorem outgoing727_axis_plane_iff (w : E4) :
    w∈outgoing727AxisPlane ↔ (nativeCapModelCoordinates.symm w).2=0 := by
  constructor
  · rintro ⟨v,rfl⟩
    simp
  · intro h
    refine ⟨(nativeCapModelCoordinates.symm w).1,?_⟩
    apply nativeCapModelCoordinates.symm.injective
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact Prod.ext rfl h.symm
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
theorem outgoing727_actual_chart_axis_coordinates (hn : 0<n) (p : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ w∈cornerChartTarget (𝓡∂ 4) p,
      cornerChartPoint (𝓡∂ 4) p w∈range (capBranchInclusion x d n) → w∈outgoing727AxisPlane := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro w hw axis
  cases p with
  | inl e =>
    have src := cornerChartPoint_mem_source (𝓡∂ 4) (capCoverInclusion x d n e) hw
    change cornerChartPoint (𝓡∂ 4) (capCoverInclusion x d n e) w ∈
      capCoverInclusion x d n '' (capCoverLocalChart x d n e).source at src
    obtain ⟨u,_,hu⟩ := src
    obtain ⟨q,hq⟩ := axis
    exact False.elim (capCoverInclusion_ne_branch x d n u q (hu.trans hq.symm))
  | inr p =>
    obtain ⟨z,hz,rfl⟩ := hw
    have hz' : z∈(capFilledAxisChart x d n hn p).target := hz
    have ax : (capFilledAxisChart x d n hn p).symm z∈range (capBranchInclusion x d n) := by
      change (capFilledAxisChart x d n hn p).symm ((𝓡∂ 4).symm ((𝓡∂ 4) z))∈range (capBranchInclusion x d n) at axis
      simpa only [ModelWithCorners.left_inv] using axis
    have src := (capFilledAxisChart x d n hn p).map_target hz'
    rw [capFilledAxisChart_source] at src
    obtain ⟨a,ha⟩ := src
    have az : a.2.val=0 := (originalOutgoingFullChart_axis_iff x d n p a).mp (ha.symm ▸ ax)
    have coord : z=capFullModelEmbedding x d p a := by
      rw [←capFilledAxisChart_actual x d n hn p a,ha]
      exact ((capFilledAxisChart x d n hn p).right_inv hz').symm
    rw [coord]
    change nativeCapModelCoordinates (((capContractibleModelMap x d p) a.1).val,a.2.val)∈outgoing727AxisPlane
    exact ⟨((capContractibleModelMap x d p) a.1).val,by rw [az]⟩
#print axioms outgoing727_axis_plane_iff
#print axioms outgoing727_actual_chart_axis_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
