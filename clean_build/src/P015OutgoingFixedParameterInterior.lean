import P015OutgoingFixedParameter
import P015OutgoingAcceptedDiffeomorph
import P015OutgoingInteriorChartCover

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceInteriorEuclideanCharts
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (β : ℝ) (hβ : 0<β) (hβb : β ≤ capAttachmentWidth x d)
variable (i : OutgoingChartIndex x d n hn)

/-- Every point of the complete accepted fixed partial chart is an actual
original cap interior point. -/
theorem outgoingFixedCapParameter_mem_interior
    (w : E4) (hw : w∈(outgoingFixedCapParameter x d n hn β hβ hβb i).source) :
    outgoingFixedCapParameter x d n hn β hβ hβb i w ∈ capInteriorOpen x d n hn := by
  rw [outgoingFixedCapParameter_source] at hw
  let a : outgoingFixedParameterSource x d n hn β i := ⟨w,hw⟩
  have he := outgoingFixedCapParameter_apply x d n hn β hβ hβb i a
  change outgoingFixedCapParameter x d n hn β hβ hβb i w = _ at he
  rw [he]
  exact outgoingShiftCap_mem_interior x d n hn β hβb 0
    (outgoingAcceptedCapHomeomorph x d n hn β hβb
      (outgoingFixedParameterProduct x d n hn β i a))

/-- The full fixed partial chart has the actual interior chart coverage used
by the original corner-density measure law. -/
theorem outgoingFixedCapParameter_interior
    (w : E4) (hw : w∈(outgoingFixedCapParameter x d n hn β hβ hβb i).source) :
    letI := capFilledChartedSpace x d n hn
    ∃ p : CapFilledCarrier x d n,
      outgoingFixedCapParameter x d n hn β hβ hβb i w ∈
        (euclideanChart (modelWithCornersEuclideanHalfSpace 4) p).source := by
  letI := capFilledChartedSpace x d n hn
  exact outgoingInterior_exists_euclideanChart x d n hn _
    (outgoingFixedCapParameter_mem_interior x d n hn β hβ hβb i w hw)

#print axioms outgoingFixedCapParameter_interior
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
