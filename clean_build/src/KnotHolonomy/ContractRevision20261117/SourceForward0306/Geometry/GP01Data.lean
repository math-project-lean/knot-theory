import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01ActualOrientedOrdinaryOverlap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01OriginalOrdinaryQuotientConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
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

open Geometry.GP01 SourceActualTwoCapGluing001 SourceOpenCollarGluing

/-- Oriented ordinary diffeomorphisms on the literal full outgoing and incoming
collars of the original completion. The physical clock and charts are retained. -/
structure GP01Data (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Completion.Geometry d.disk) where
  outgoing :
    letI := G.ambientCharts; letI := G.ambientManifold
    Diffeomorph 𝓘(ℝ,V4) (𝓡 4) (actualOutgoingCapBand x d) (actualOriginalSideBand x d G true) ∞
  incoming :
    letI := G.ambientCharts; letI := G.ambientManifold
    Diffeomorph 𝓘(ℝ,V4) (𝓡 4) (actualIncomingCapBand x d) (actualOriginalSideBand x d G false) ∞
  outgoing_source (q : capAttachmentBall x d) :
    Sum.inl q ∈ (actualTwoCapOverlap x d G).source ↔ q ∈ (actualOutgoingCapBand x d : Set _)
  incoming_source (q : incomingCapBall) :
    Sum.inr q ∈ (actualTwoCapOverlap x d G).source ↔ q ∈ (actualIncomingCapBand x d : Set _)
  outgoing_forward (q : actualOutgoingCapBand x d) :
    (outgoing q).val = actualTwoCapOverlap x d G (Sum.inl q.val)
  incoming_forward (q : actualIncomingCapBand x d) :
    (incoming q).val = actualTwoCapOverlap x d G (Sum.inr q.val)
  outgoing_inverse (r : actualOriginalSideBand x d G true) :
    letI := G.ambientCharts; letI := G.ambientManifold
    Sum.inl (outgoing.symm r).val = (actualTwoCapOverlap x d G).symm r.val
  incoming_inverse (r : actualOriginalSideBand x d G false) :
    letI := G.ambientCharts; letI := G.ambientManifold
    Sum.inr (incoming.symm r).val = (actualTwoCapOverlap x d G).symm r.val
  outgoing_oriented (q : actualOutgoingCapBand x d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∃ c : ℝ, 0 < c ∧ ∀ w : Fin 4 → V4,
      physicalCalibratedVolume true (fun i => mvfderiv 𝓘(ℝ,V4)
        (fun z : actualOutgoingCapBand x d => z.val.val) q (w i)) =
      c * G.ambientOrientation.topForm (outgoing q).val.val (fun i => mfderiv 𝓘(ℝ,V4) (𝓡 4)
        (fun z => (outgoing z).val.val) q (w i))
  incoming_oriented (q : actualIncomingCapBand x d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∃ c : ℝ, 0 < c ∧ ∀ w : Fin 4 → V4,
      physicalCalibratedVolume false (fun i => mvfderiv 𝓘(ℝ,V4)
        (fun z : actualIncomingCapBand x d => z.val.val) q (w i)) =
      c * G.ambientOrientation.topForm (incoming q).val.val (fun i => mfderiv 𝓘(ℝ,V4) (𝓡 4)
        (fun z => (incoming z).val.val) q (w i))

def buildGP01 (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Completion.Geometry d.disk) : GP01Data x d G where
  outgoing := physicalOutgoingOverlapDiffeomorph x d G
  incoming := physicalIncomingOverlapDiffeomorph x d G
  outgoing_source := physicalOutgoingOverlap_source_iff x d G
  incoming_source := physicalIncomingOverlap_source_iff x d G
  outgoing_forward := physicalOutgoingOverlap_forward x d G
  incoming_forward := physicalIncomingOverlap_forward x d G
  outgoing_inverse := physicalOutgoingOverlap_inverse x d G
  incoming_inverse := physicalIncomingOverlap_inverse x d G
  outgoing_oriented := physicalOutgoingOverlap_oriented x d G
  incoming_oriented := physicalIncomingOverlap_oriented x d G

#print axioms buildGP01
end KnotHolonomy.ContractRevision20261117.SourceForward0306
