import GP031043OutgoingBand
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 Completion

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

/-- The literal outgoing portion of the full topological attachment, with
smooth inverse in the original completion atlas and actual cap atlas. -/
def physicalOutgoingOverlapDiffeomorph :
    letI := G.ambientCharts; letI := G.ambientManifold
    Diffeomorph 𝓘(ℝ,E4) (𝓡 4) (GP031043Outgoing.actualOutgoingCapBand x d)
      (actualOriginalSideBand x d G true) ∞ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (GP031043Outgoing.actualOutgoingCapBandDiffeomorph x d).symm.trans (actualOriginalSideBandDiffeomorph x d G true)

/-- The literal incoming portion, including all points on the plane divisor. -/
def physicalIncomingOverlapDiffeomorph :
    letI := G.ambientCharts; letI := G.ambientManifold
    Diffeomorph 𝓘(ℝ,E4) (𝓡 4) (GP031042Band.actualIncomingCapBand x d)
      (actualOriginalSideBand x d G false) ∞ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (GP031042Band.actualIncomingCapBandDiffeomorph x d).symm.trans (actualOriginalSideBandDiffeomorph x d G false)

theorem physicalOutgoingOverlap_source_iff (q : capAttachmentBall x d) :
    Sum.inl q ∈ (actualTwoCapOverlap x d G).source ↔ q ∈ (GP031043Outgoing.actualOutgoingCapBand x d : Set _) := by
  rw [actualTwoCapOverlap_source]
  constructor
  · rintro ⟨p | p,hp⟩
    · exact ⟨p,Sum.inl.inj hp⟩
    · cases hp
  · rintro ⟨p,rfl⟩
    exact ⟨Sum.inl p,rfl⟩

theorem physicalIncomingOverlap_source_iff (q : incomingCapBall) :
    Sum.inr q ∈ (actualTwoCapOverlap x d G).source ↔ q ∈ (GP031042Band.actualIncomingCapBand x d : Set _) := by
  rw [actualTwoCapOverlap_source]
  constructor
  · rintro ⟨p | p,hp⟩
    · cases hp
    · exact ⟨p,Sum.inr.inj hp⟩
  · rintro ⟨p,rfl⟩
    exact ⟨Sum.inr p,rfl⟩

theorem physicalOutgoingOverlap_forward (q : GP031043Outgoing.actualOutgoingCapBand x d) :
    (physicalOutgoingOverlapDiffeomorph x d G q).val = actualTwoCapOverlap x d G (Sum.inl q.val) := by
  let := G.ambientCharts; let := G.ambientManifold
  obtain ⟨p,hp⟩ := q.property
  have he : GP031043Outgoing.actualOutgoingCapBandDiffeomorph x d p = q := Subtype.ext hp
  change ((actualOriginalSideBandDiffeomorph x d G true) ((GP031043Outgoing.actualOutgoingCapBandDiffeomorph x d).symm q)).val = _
  rw [← he,Diffeomorph.symm_apply_apply]
  exact (actualTwoCapOverlap_on x d G (Sum.inl p)).symm

theorem physicalIncomingOverlap_forward (q : GP031042Band.actualIncomingCapBand x d) :
    (physicalIncomingOverlapDiffeomorph x d G q).val = actualTwoCapOverlap x d G (Sum.inr q.val) := by
  let := G.ambientCharts; let := G.ambientManifold
  obtain ⟨p,hp⟩ := q.property
  have he : GP031042Band.actualIncomingCapBandDiffeomorph x d p = q := Subtype.ext hp
  change ((actualOriginalSideBandDiffeomorph x d G false) ((GP031042Band.actualIncomingCapBandDiffeomorph x d).symm q)).val = _
  rw [← he,Diffeomorph.symm_apply_apply]
  exact (actualTwoCapOverlap_on x d G (Sum.inr p)).symm

theorem physicalOutgoingOverlap_inverse (r : actualOriginalSideBand x d G true) :
    letI := G.ambientCharts; letI := G.ambientManifold
    Sum.inl ((physicalOutgoingOverlapDiffeomorph x d G).symm r).val =
      (actualTwoCapOverlap x d G).symm r.val := by
  let := G.ambientCharts; let := G.ambientManifold
  let D := physicalOutgoingOverlapDiffeomorph x d G
  let q := D.symm r
  have he : actualTwoCapOverlap x d G (Sum.inl q.val) = r.val :=
    (physicalOutgoingOverlap_forward x d G q).symm.trans
      (congrArg (fun u : actualOriginalSideBand x d G true => u.val) (D.apply_symm_apply r))
  have hsource := (physicalOutgoingOverlap_source_iff x d G q.val).mpr q.property
  calc
    Sum.inl q.val = (actualTwoCapOverlap x d G).symm (actualTwoCapOverlap x d G (Sum.inl q.val)) :=
      ((actualTwoCapOverlap x d G).left_inv hsource).symm
    _ = _ := congrArg (actualTwoCapOverlap x d G).symm he

theorem physicalIncomingOverlap_inverse (r : actualOriginalSideBand x d G false) :
    letI := G.ambientCharts; letI := G.ambientManifold
    Sum.inr ((physicalIncomingOverlapDiffeomorph x d G).symm r).val =
      (actualTwoCapOverlap x d G).symm r.val := by
  let := G.ambientCharts; let := G.ambientManifold
  let D := physicalIncomingOverlapDiffeomorph x d G
  let q := D.symm r
  have he : actualTwoCapOverlap x d G (Sum.inr q.val) = r.val :=
    (physicalIncomingOverlap_forward x d G q).symm.trans
      (congrArg (fun u : actualOriginalSideBand x d G false => u.val) (D.apply_symm_apply r))
  have hsource := (physicalIncomingOverlap_source_iff x d G q.val).mpr q.property
  calc
    Sum.inr q.val = (actualTwoCapOverlap x d G).symm (actualTwoCapOverlap x d G (Sum.inr q.val)) :=
      ((actualTwoCapOverlap x d G).left_inv hsource).symm
    _ = _ := congrArg (actualTwoCapOverlap x d G).symm he

#print axioms physicalOutgoingOverlapDiffeomorph
#print axioms physicalIncomingOverlapDiffeomorph
#print axioms physicalOutgoingOverlap_inverse
#print axioms physicalIncomingOverlap_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
