import CT01CurrentAmbientGeometryAtOneWitness
import CT01CurrentOutwardFirstAmbientSigns

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped unitInterval ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutwardSignedGeometryAtOneWitness
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingSuppliedClockCore
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingNativeRetraction
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentCapsAndCompactAtOneClock
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentRetainedSuppliedClockRetraction
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentCapsCompactRetainedAtOneClock
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentActualAmbientOpenCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOpenCoverAtOneWitness
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentFixedClockSeamHomeomorph
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientGeometryAtOneWitness
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutwardFirstAmbientSigns
attribute [local instance] quotientTopology
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralCompactQuotientCover

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "X" => ActualTwoCapAttachment x d G
local notation "Cps" => ct01CompactBothCapsInsertion x d G
local notation "Ret" => ct01CompactRetainedInsertion x d G
local notation "M" => capAttachmentOriginalPiece x d G

/-- Exactly the original positive raw sphere-frame implication at the
same physical witness t; no independent cutoff or frame is selected. -/
def CT01AmbientOutwardSignsAt (t : T) : Prop :=
  ∀ (side : Bool) (θ : UnitS3) (v : Fin 3 → EuclideanSpace ℝ (Fin 3)),
    0 < physicalFourVolume (Fin.cons (θ : _root_.KnotHolonomy.Dots.SharedGeometry.E4)
      (fun i => sphereAmbientTangent θ (v i))) →
    letI := G.ambientCharts; letI := G.ambientManifold
    let p : UnitS3 × T := (θ,t)
    let top := G.ambientOrientation.topForm (actualOriginalSidePoint x d G side p).val
    let L := mfderiv ambientEndModel (𝓡 4)
      (fun q => (actualOriginalSidePoint x d G side q).val) p
    let C := mvfderiv ambientEndModel (physicalAttachmentPoint x d side) p
    0 < (if side then (1 : ℝ) else -1) * top (fun i => L (ct01_retained_outward_first v i)) ∧
    0 < (if side then (-1 : ℝ) else 1) *
      physicalCalibratedVolume side (fun i => C (ct01_cap_outward_first v i))

/-- Attach the original ambient outward-first signs at the existing geometry witness. -/
theorem ct01_current_outward_signed_geometry_at_one_witness :
    ∃ t : T,
      (IsOpen (ambientRetainedOpen x d G) ∧ IsOpen (ambientCapsOpen x d G) ∧
        ambientRetainedOpen x d G ∪ ambientCapsOpen x d G = univ) ∧
      outgoingCappedCore x d t.val = closedBall (0:_root_.KnotHolonomy.Dots.SharedGeometry.E4) (Real.sqrt (1-t.val)) ∧
      CT01ExactBallRetracts (outgoingCappedCore x d t.val)
        (outgoingCappedCore_sub_ball x d t.val t.property.1) ∧
      CT01ExactBallRetracts (ct01IncomingClockCore x d t.val) (ct01IncomingClockCore_sub x d t) ∧
      range (Cps t) ∪ range (Ret t) = (univ : Set X) ∧
      range (Cps t) ∩ range (Ret t) = range (ct01OriginalCompactSeam x d G t) ∧
      (letI := actualAmbientTopology x d G
       let W := originalClosedTruncation x d (2+t.val)
       let i := ct01_sharedClockRetainedInclusion x d G t
       ∃ (r : C(M,W)) (H : C(unitInterval × M,M)), Function.LeftInverse r i ∧
         (∀ p,H (0,p) = p) ∧ (∀ p,H (1,p) = i (r p)) ∧ (∀ u p,H (u,i p) = i p)) ∧
      (∃ seam : (UnitS3 ⊕ UnitS3) ≃ₜ ↥(range (Cps t) ∩ range (Ret t)),
        ∀ p, (seam p).val = ct01OriginalCompactSeam x d G t p) ∧
      CT01AmbientOutwardSignsAt x d G t := by
  obtain ⟨t,hopen,hball,hout,hin,hcover,hseam,hret,hhomeo⟩ :=
    ct01_current_ambient_geometry_at_one_witness x d G
  refine ⟨t,hopen,hball,hout,hin,hcover,hseam,hret,hhomeo,?_⟩
  intro side θ v hv
  exact ct01_actual_ambient_outward_first_signs x d G side (θ,t) v hv

#print axioms ct01_current_outward_signed_geometry_at_one_witness

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutwardSignedGeometryAtOneWitness
