import OriginalOutgoingOrdinaryMetricLength
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFullDiskTransition
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapPuncturedProjection
open SourceActualCapEvenlyCovered SourceActualBallSmoothInclusion SourceActualSeifertCap
open KnotHolonomy.ContractRevision20261110
open SourceActualCapOrdinaryMetric001 SourceActualTwoCapComplement SourceActualCapAttachment

def originalOutgoingPuncturedOpen (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) :
    TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  ⟨range (capCoverInclusion x d n),capCoverInclusion_range_isOpen x d n⟩

def originalOutgoingOrdinaryUpstairsOpen (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) :
    TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  ⟨{z | z∈range (capCoverInclusion x d n) ∧ ‖(capBranchedProjection x d n z).val‖<1},
    (capCoverInclusion_range_isOpen x d n).inter
      (isOpen_lt ((continuous_subtype_val.comp (capBranchedProjection_continuous x d n)).norm) continuous_const)⟩

def originalOutgoingOrdinaryProjection (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) :
    originalOutgoingOrdinaryUpstairsOpen x d n → outgoingComplementOpen x d := fun z=>by
  have hm : (capBranchedProjection x d n z.val).val∈Metric.ball (0:E4) 1 := by
    simpa only [Metric.mem_ball,dist_zero_right] using z.property.2
  have off : (capBranchedProjection x d n z.val).val∉sourceCapDivisor x d := by
    have h := z.property.1
    rw [capCoverInclusion_range_eq_projection_complement] at h
    exact h
  exact ⟨⟨(capBranchedProjection x d n z.val).val,hm⟩,off⟩

theorem originalOutgoingOrdinaryProjection_readback
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) :
    actualOutgoingClosedBallPoint x d ∘ originalOutgoingOrdinaryProjection x d n =
      capBranchedProjection x d n ∘ (Subtype.val : originalOutgoingOrdinaryUpstairsOpen x d n → CapFilledCarrier x d n) := rfl

theorem originalOutgoingOrdinaryProjection_smooth
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (originalOutgoingOrdinaryProjection x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have sp : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞
      (capBranchedProjection x d n ∘ (Subtype.val : originalOutgoingOrdinaryUpstairsOpen x d n → CapFilledCarrier x d n)) := by
    intro z
    obtain ⟨e,he⟩ := z.property.1
    have h := capBranchedProjection_smoothAt_cover x d n hn e
    rw [he] at h
    exact h.comp z (contMDiff_subtype_val z)
  have ambient := actualBallSubtype_contMDiff.comp sp
  intro z
  apply (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1
  apply (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1
  exact ambient z
#print axioms originalOutgoingOrdinaryProjection_readback
#print axioms originalOutgoingOrdinaryProjection_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
