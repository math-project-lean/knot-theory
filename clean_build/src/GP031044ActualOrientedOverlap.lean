import GP031044OrientationTransport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

/-- The actual outgoing ordinary cap/completion map preserves the
orientation induced from the original completion, on every frame. -/
theorem physicalOutgoingOverlap_oriented (q : GP031043Outgoing.actualOutgoingCapBand x d) :
    let := G.ambientCharts; let := G.ambientManifold
    let D := GP031043OverlapV2.physicalOutgoingOverlapDiffeomorph x d G
    ∃ c : ℝ, 0 < c ∧ ∀ w : Fin 4 → V4,
      physicalCalibratedVolume true (fun i => mvfderiv 𝓘(ℝ,V4)
        (fun z : GP031043Outgoing.actualOutgoingCapBand x d => z.val.val) q (w i)) =
      c * G.ambientOrientation.topForm (D q).val.val (fun i => mfderiv 𝓘(ℝ,V4) (𝓡 4)
        (fun z => (D z).val.val) q (w i)) := by
  let := G.ambientCharts; let := G.ambientManifold
  let e := GP031043Outgoing.actualOutgoingCapBandDiffeomorph x d
  let a := physicalAttachmentPoint x d true
  let b := fun p => (actualOriginalSidePoint x d G true p).val
  have ha : ContMDiff ambientEndModel 𝓘(ℝ,V4) ∞ a :=
    (contMDiff_subtype_val (U := capAttachmentBall x d)).comp (actualOutgoingCapPoint_smooth x d)
  have hb : ContMDiff ambientEndModel (𝓡 4) ∞ b :=
    (contMDiff_subtype_val (U := capAttachmentOriginalPiece x d G)).comp (actualOutgoingOriginalPoint_smooth x d G)
  have h := orientation_reparametrize e (physicalCalibratedVolume true) G.ambientOrientation.topForm
    a b ha hb (actualAttachment_allFrame_orientation x d G true) q
  have heq : a ∘ e.symm = (fun z : GP031043Outgoing.actualOutgoingCapBand x d => z.val.val) := by
    funext z
    exact congrArg (fun t : GP031043Outgoing.actualOutgoingCapBand x d => t.val.val) (e.apply_symm_apply z)
  rw [heq] at h
  exact h

/-- The actual incoming ordinary cap/completion map preserves the
orientation induced from the original completion, on every frame. -/
theorem physicalIncomingOverlap_oriented (q : GP031042Band.actualIncomingCapBand x d) :
    let := G.ambientCharts; let := G.ambientManifold
    let D := GP031043OverlapV2.physicalIncomingOverlapDiffeomorph x d G
    ∃ c : ℝ, 0 < c ∧ ∀ w : Fin 4 → V4,
      physicalCalibratedVolume false (fun i => mvfderiv 𝓘(ℝ,V4)
        (fun z : GP031042Band.actualIncomingCapBand x d => z.val.val) q (w i)) =
      c * G.ambientOrientation.topForm (D q).val.val (fun i => mfderiv 𝓘(ℝ,V4) (𝓡 4)
        (fun z => (D z).val.val) q (w i)) := by
  let := G.ambientCharts; let := G.ambientManifold
  let e := GP031042Band.actualIncomingCapBandDiffeomorph x d
  let a := physicalAttachmentPoint x d false
  let b := fun p => (actualOriginalSidePoint x d G false p).val
  have ha : ContMDiff ambientEndModel 𝓘(ℝ,V4) ∞ a :=
    (contMDiff_subtype_val (U := incomingCapBall)).comp (actualIncomingCapPoint_smooth x d)
  have hb : ContMDiff ambientEndModel (𝓡 4) ∞ b :=
    (contMDiff_subtype_val (U := capAttachmentOriginalPiece x d G)).comp (actualIncomingOriginalPoint_smooth x d G)
  have h := orientation_reparametrize e (physicalCalibratedVolume false) G.ambientOrientation.topForm
    a b ha hb (actualAttachment_allFrame_orientation x d G false) q
  have heq : a ∘ e.symm = (fun z : GP031042Band.actualIncomingCapBand x d => z.val.val) := by
    funext z
    exact congrArg (fun t : GP031042Band.actualIncomingCapBand x d => t.val.val) (e.apply_symm_apply z)
  rw [heq] at h
  exact h

#print axioms physicalOutgoingOverlap_oriented
#print axioms physicalIncomingOverlap_oriented
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044
