import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachmentSmooth001

/-! Smooth transitions for the SAME simultaneous two-cap quotient. On each
actual open end image the transition is the corresponding already proved
literal collar transition. Open sum inclusions and local equality supply
the smoothness of the combined transition; no global smooth extension of
an arbitrary partial map is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapSmooth001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing SourceSmoothCollarGluing
open SourceActualCapAttachment SourceActualCapAttachmentSmooth
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001 SourceActualTwoCapGluing001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def twoCapOutgoingRetraction : actualTwoCapPieces x d → capAttachmentBall x d :=
  Sum.elim id (fun _ => capAttachmentCapPoint x d (capAttachmentAnchor x d))

def twoCapIncomingRetraction : actualTwoCapPieces x d → incomingCapBall :=
  Sum.elim (fun _ => incomingAttachmentCapPoint x d (capAttachmentAnchor x d)) id

theorem twoCapOutgoingRetraction_smooth :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (twoCapOutgoingRetraction x d) :=
  contMDiff_id.sumElim contMDiff_const

theorem twoCapIncomingRetraction_smooth :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (twoCapIncomingRetraction x d) :=
  contMDiff_const.sumElim contMDiff_id

theorem actualTwoCapOverlap_target :
    (actualTwoCapOverlap x d G).target=range (actualTwoCapOriginalPoint x d G) := by
  simp only [actualTwoCapOverlap,OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target,IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target,preimage_univ,inter_univ]

theorem actualTwoCapOverlap_inverse_on (p : actualTwoCapParameters x d) :
    (actualTwoCapOverlap x d G).symm (actualTwoCapOriginalPoint x d G p)=
      actualTwoCapPoint x d p := by
  rw [←actualTwoCapOverlap_on]
  apply (actualTwoCapOverlap x d G).left_inv
  rw [actualTwoCapOverlap_source]
  exact mem_range_self p

theorem actualTwoCapOverlap_smoothOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (actualTwoCapOverlap x d G)
      (actualTwoCapOverlap x d G).source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro z hz
  rw [actualTwoCapOverlap_source] at hz
  obtain ⟨p,rfl⟩ := hz
  cases p with
  | inl p =>
      have ha : capAttachmentCapPoint x d p ∈ (actualCapOverlap x d G).source := by
        rw [actualCapOverlap_source]
        exact mem_range_self p
      have hs := (actualCapOverlap_smoothOn x d G _ ha).contMDiffAt
        ((actualCapOverlap x d G).open_source.mem_nhds ha)
      have hc := hs.comp (Sum.inl (capAttachmentCapPoint x d p) : actualTwoCapPieces x d)
        (twoCapOutgoingRetraction_smooth x d (.inl (capAttachmentCapPoint x d p)))
      have he : actualTwoCapOverlap x d G =ᶠ[𝓝 (Sum.inl (capAttachmentCapPoint x d p))]
          (fun z => actualCapOverlap x d G (twoCapOutgoingRetraction x d z)) := by
        filter_upwards [(isOpenMap_inl _ (actualCapOverlap x d G).open_source).mem_nhds
          ⟨capAttachmentCapPoint x d p,ha,rfl⟩] with z hz
        obtain ⟨a,ha,rfl⟩ := hz
        rw [actualCapOverlap_source] at ha
        obtain ⟨q,rfl⟩ := ha
        change actualTwoCapOverlap x d G (actualTwoCapPoint x d (.inl q))=
          actualCapOverlap x d G (capAttachmentCapPoint x d q)
        rw [actualTwoCapOverlap_on,actualCapOverlap_on]
        rfl
      exact (hc.congr_of_eventuallyEq he).contMDiffWithinAt
  | inr p =>
      have ha : incomingAttachmentCapPoint x d p ∈ (actualIncomingOverlap x d G).source := by
        rw [actualIncomingOverlap_source]
        exact mem_range_self p
      have hs := (actualIncomingOverlap_smoothOn x d G _ ha).contMDiffAt
        ((actualIncomingOverlap x d G).open_source.mem_nhds ha)
      have hc := hs.comp (Sum.inr (incomingAttachmentCapPoint x d p) : actualTwoCapPieces x d)
        (twoCapIncomingRetraction_smooth x d (.inr (incomingAttachmentCapPoint x d p)))
      have he : actualTwoCapOverlap x d G =ᶠ[𝓝 (Sum.inr (incomingAttachmentCapPoint x d p))]
          (fun z => actualIncomingOverlap x d G (twoCapIncomingRetraction x d z)) := by
        filter_upwards [(isOpenMap_inr _ (actualIncomingOverlap x d G).open_source).mem_nhds
          ⟨incomingAttachmentCapPoint x d p,ha,rfl⟩] with z hz
        obtain ⟨a,ha,rfl⟩ := hz
        rw [actualIncomingOverlap_source] at ha
        obtain ⟨q,rfl⟩ := ha
        change actualTwoCapOverlap x d G (actualTwoCapPoint x d (.inr q))=
          actualIncomingOverlap x d G (incomingAttachmentCapPoint x d q)
        rw [actualTwoCapOverlap_on,actualIncomingOverlap_on]
        rfl
      exact (hc.congr_of_eventuallyEq he).contMDiffWithinAt

theorem actualTwoCapOverlap_inverse_smoothOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (actualTwoCapOverlap x d G).symm
      (actualTwoCapOverlap x d G).target := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro z hz
  rw [actualTwoCapOverlap_target] at hz
  obtain ⟨p,rfl⟩ := hz
  cases p with
  | inl p =>
      have ha (q : UnitS3 × capAttachmentTimeOpen x d) :
          capAttachmentCapPoint x d q ∈ (actualCapOverlap x d G).source := by
        rw [actualCapOverlap_source]
        exact mem_range_self q
      have hq : capAttachmentOriginalPoint x d G p ∈ (actualCapOverlap x d G).target :=
        actualCapOverlap_on x d G p ▸ (actualCapOverlap x d G).map_source (ha p)
      have hs := (actualCapOverlap_inverse_smoothOn x d G _ hq).contMDiffAt
        ((actualCapOverlap x d G).open_target.mem_nhds hq)
      have hin : ContMDiff (𝓡 4) (𝓡 4) ∞
          (Sum.inl : capAttachmentBall x d → actualTwoCapPieces x d) := ContMDiff.inl
      have hc := hin.contMDiffAt.comp (capAttachmentOriginalPoint x d G p) hs
      have he : (actualTwoCapOverlap x d G).symm =ᶠ[𝓝 (capAttachmentOriginalPoint x d G p)]
          (fun z => Sum.inl ((actualCapOverlap x d G).symm z)) := by
        filter_upwards [(capAttachmentOriginalPoint_isOpenEmbedding x d G).isOpen_range.mem_nhds
          (mem_range_self p)] with z hz
        obtain ⟨q,rfl⟩ := hz
        have hi : (actualCapOverlap x d G).symm (capAttachmentOriginalPoint x d G q)=
            capAttachmentCapPoint x d q := by
          rw [←actualCapOverlap_on]
          exact (actualCapOverlap x d G).left_inv (ha q)
        change (actualTwoCapOverlap x d G).symm (actualTwoCapOriginalPoint x d G (.inl q))=_
        rw [actualTwoCapOverlap_inverse_on,hi]
        rfl
      exact (hc.congr_of_eventuallyEq he).contMDiffWithinAt
  | inr p =>
      have ha (q : UnitS3 × capAttachmentTimeOpen x d) :
          incomingAttachmentCapPoint x d q ∈ (actualIncomingOverlap x d G).source := by
        rw [actualIncomingOverlap_source]
        exact mem_range_self q
      have hq : incomingAttachmentOriginalPoint x d G p ∈ (actualIncomingOverlap x d G).target :=
        actualIncomingOverlap_on x d G p ▸ (actualIncomingOverlap x d G).map_source (ha p)
      have hs := (actualIncomingOverlap_inverse_smoothOn x d G _ hq).contMDiffAt
        ((actualIncomingOverlap x d G).open_target.mem_nhds hq)
      have hin : ContMDiff (𝓡 4) (𝓡 4) ∞
          (Sum.inr : incomingCapBall → actualTwoCapPieces x d) := ContMDiff.inr
      have hc := hin.contMDiffAt.comp (incomingAttachmentOriginalPoint x d G p) hs
      have he : (actualTwoCapOverlap x d G).symm =ᶠ[𝓝 (incomingAttachmentOriginalPoint x d G p)]
          (fun z => Sum.inr ((actualIncomingOverlap x d G).symm z)) := by
        filter_upwards [(incomingAttachmentOriginalPoint_isOpenEmbedding x d G).isOpen_range.mem_nhds
          (mem_range_self p)] with z hz
        obtain ⟨q,rfl⟩ := hz
        have hi : (actualIncomingOverlap x d G).symm (incomingAttachmentOriginalPoint x d G q)=
            incomingAttachmentCapPoint x d q := by
          rw [←actualIncomingOverlap_on]
          exact (actualIncomingOverlap x d G).left_inv (ha q)
        change (actualTwoCapOverlap x d G).symm (actualTwoCapOriginalPoint x d G (.inr q))=_
        rw [actualTwoCapOverlap_inverse_on,hi]
        rfl
      exact (hc.congr_of_eventuallyEq he).contMDiffWithinAt

theorem actualTwoCapAttachment_isManifold :
    letI := G.ambientCharts; letI := G.ambientManifold
    IsManifold (𝓡 4) ∞ (ActualTwoCapAttachment x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact gluedCollar_isManifold (𝓡 4) (actualTwoCapOverlap x d G)
    (actualTwoCapOverlap_smoothOn x d G) (actualTwoCapOverlap_inverse_smoothOn x d G)

#print axioms actualTwoCapOverlap_smoothOn
#print axioms actualTwoCapOverlap_inverse_smoothOn
#print axioms actualTwoCapAttachment_isManifold
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapSmooth001
