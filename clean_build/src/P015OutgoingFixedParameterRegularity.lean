import P015OutgoingFixedParameter
import P015OutgoingFixedBoundaryPullback

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceActualSeifertCap
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open GG41Product GG41ProductMeasure
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- Exact regularity equivalence on the original full boundary graph. -/
theorem outgoingBoundary_cap_regular_iff (y : OutgoingBoundary x d n) :
    y.val.1∈range (capCoverInclusion x d n) ↔ y∈outgoingRegularBoundaryOpen x d n := by
  rw [outgoingCap_regular_iff]
  have hp : (capBranchedProjection x d n y.val.1).val=y.val.2.val := y.property
  rw [hp]
  exact not_congr (sourceCap_boundary_iff x d y.val.2)

/-- The actual full fixed partial chart preserves the original regular
stratum in both directions, on the complete accepted raw interval. -/
theorem outgoingFixedCapParameter_regular_iff
    (β : ℝ) (hβ : 0<β) (hβb : β≤capAttachmentWidth x d)
    (i : OutgoingChartIndex x d n hn) (w : E4)
    (hw : w∈(outgoingFixedCapParameter x d n hn β hβ hβb i).source) :
    outgoingFixedCapParameter x d n hn β hβ hβb i w∈range (capCoverInclusion x d n) ↔
      outgoingBoundaryParameter x d n hn i (originalProductCoordinates w).1∈range (capCoverInclusion x d n) := by
  rw [outgoingFixedCapParameter_source] at hw
  let a : outgoingFixedParameterSource x d n hn β i := ⟨w,hw⟩
  have hcap := outgoingFixedCapParameter_apply x d n hn β hβ hβb i a
  change outgoingFixedCapParameter x d n hn β hβ hβb i w = _ at hcap
  rw [hcap]
  change outgoingAcceptedProductCap x d n β hβb (outgoingFixedParameterProduct x d n hn β i a)∈_ ↔ _
  rw [outgoingAcceptedProductCap_regular_iff]
  have h := outgoingBoundary_cap_regular_iff x d n
    ((outgoingFixedBoundaryChart x d n hn i).symm (originalProductCoordinates w).1)
  have he := congrFun (outgoingFixedBoundary_cap_parameter x d n hn i) (originalProductCoordinates w).1
  rw [he] at h
  exact h.symm

#print axioms outgoingFixedCapParameter_regular_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
