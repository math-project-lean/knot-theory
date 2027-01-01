import GP031058RetainedToIncomingDisk
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)


open SourceActualCapAttachment

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open Manifold
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ,Plane)

local notation "I4" => 𝓘(ℝ,V4)

local notation "I2" => 𝓡 2

/-- Every point in the entire physical mixed overlap is on the original representative
at the same attachment time on both sides. -/
theorem outerSeam_everyPoint (v : outgoingMeetsRetained x d G) :
    ∃ θ : Circle, ∃ t : capAttachmentTimeOpen x d,
      (pushedOutgoing x d v.val).val = capAttachmentCapPoint x d (d.representative θ,t) ∧
      originalSurfacePointInPiece x d G (toRetainedOuter x d G v) =
        capAttachmentOriginalPoint x d G (d.representative θ,t) := by
  have e := (congrArg Subtype.val (toRetainedOuter_eq x d G v)).symm
  change leftInclusion (actualTwoCapOverlap x d G) (.inl (pushedOutgoing x d v.val).val) =
    rightInclusion _ (originalSurfacePointInPiece x d G (toRetainedOuter x d G v)) at e
  obtain ⟨hm,hh⟩ := (collarQuotient_eq_iff _ _ _).mp e
  obtain ⟨u,hu⟩ := (GP031043OverlapV2.physicalOutgoingOverlap_source_iff x d G _).mp hm
  obtain ⟨θ,hθ⟩ := (capInteriorCollar_divisor_iff x d (capAttachmentParameter x d u)).mp
    (by change (capAttachmentCapPoint x d u).val ∈ sourceCapDivisor x d; rw [hu]; exact (pushedOutgoing x d v.val).property)
  have hU : u = (d.representative θ,u.2) := Prod.ext hθ.symm rfl
  refine ⟨θ,u.2,?_,?_⟩
  · exact hu.symm.trans (congrArg (capAttachmentCapPoint x d) hU)
  · rw [← hu] at hh
    exact hh.symm.trans ((actualTwoCapOverlap_on x d G (.inl u)).trans (congrArg (capAttachmentOriginalPoint x d G) hU))
#print axioms outerSeam_everyPoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058
