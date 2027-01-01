import CT01CurrentActualAmbientOpenCover
import CT01CurrentLiteralQuotientCompactSeam
import CT01CurrentRetainedSuppliedClockRetraction
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientRetainedOpenSDR
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentActualAmbientOpenCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentRetainedSuppliedClockRetraction
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "e" => actualTwoCapOverlap x d G
local notation "M" => capAttachmentOriginalPiece x d G
local notation "U" => ↥(ambientRetainedOpen x d G)

/-- The original quotient embedding, viewed as the exact retained open range. -/
def ct01CurrentRetainedOpenChart :
    letI := actualAmbientTopology x d G
    M ≃ₜ U := by
  letI := actualAmbientTopology x d G
  exact (rightInclusion_isOpenEmbedding e).isEmbedding.toHomeomorph

/-- The transported forward inclusion is the original native compact
insertion, with only the codomain restricted to its actual open range. -/
def ct01CurrentRetainedOpenCoreInclusion (t : T) :
    letI := actualAmbientTopology x d G
    C(originalClosedTruncation x d (2+t.val),U) := by
  letI := actualAmbientTopology x d G
  let E := ct01CurrentRetainedOpenChart x d G
  exact (⟨E,E.continuous⟩ : C(M,U)).comp (ct01_sharedClockRetainedInclusion x d G t)

theorem ct01_current_retained_open_core_inclusion_readback (t : T)
    (p : originalClosedTruncation x d (2+t.val)) :
    (ct01CurrentRetainedOpenCoreInclusion x d G t p).val =
      ct01CompactRetainedInsertion x d G t p := rfl

/-- Transport the same CP1218 homotopy into the actual retained quotient
range, with its insertion fixed and its original native target unchanged. -/
theorem ct01_current_retained_open_core_sdr (t : T) :
    letI := actualAmbientTopology x d G
    let W := originalClosedTruncation x d (2+t.val)
    let i := ct01CurrentRetainedOpenCoreInclusion x d G t
    ∃ (r : C(U,W)) (H : C(unitInterval × U,U)),
      Function.LeftInverse r i ∧
      (∀ p, H (0,p) = p) ∧ (∀ p, H (1,p) = i (r p)) ∧
      (∀ u p, H (u,i p) = i p) := by
  let := actualAmbientTopology x d G
  let W := originalClosedTruncation x d (2+t.val)
  let E := ct01CurrentRetainedOpenChart x d G
  let Em : C(M,U) := ⟨E,E.continuous⟩
  let En : C(U,M) := ⟨E.symm,E.symm.continuous⟩
  let J : C(unitInterval × U,unitInterval × M) :=
    ContinuousMap.fst.prodMk (En.comp ContinuousMap.snd)
  let i := ct01_sharedClockRetainedInclusion x d G t
  obtain ⟨r,H,hinv,hzero,hone,hfix⟩ := ct01_actual_retained_shared_clock_retraction x d G t
  refine ⟨r.comp En, Em.comp (H.comp J), ?_, ?_, ?_, ?_⟩
  · intro p
    change r (E.symm (E (i p))) = p
    rw [E.symm_apply_apply]
    exact hinv p
  · intro p
    change E (H (0,E.symm p)) = p
    rw [hzero,E.apply_symm_apply]
  · intro p
    change E (H (1,E.symm p)) = E (i (r (E.symm p)))
    rw [hone]
  · intro u p
    change E (H (u,E.symm (E (i p)))) = E (i p)
    rw [E.symm_apply_apply,hfix]

#print axioms ct01_current_retained_open_core_inclusion_readback
#print axioms ct01_current_retained_open_core_sdr
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientRetainedOpenSDR
