import CT01CurrentActualAmbientOpenCover
import CT01CurrentFixedClockSeamHomeomorph
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralAmbientOverlapV2
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism (UnitS3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentActualAmbientOpenCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentFixedClockSeamHomeomorph
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "e" => actualTwoCapOverlap x d G
local notation "X" => ActualTwoCapAttachment x d G

/-- Native outgoing and incoming S³ clocks are exactly the common
ambient overlap, with no comparison through physical surface coordinates. -/
def ct01_current_actual_ambient_overlap_homeomorph :
    actualTwoCapParameters x d ≃ₜ ↥(ambientCapsOpen x d G ∩ ambientRetainedOpen x d G) := by
  let f := leftInclusion e ∘ actualTwoCapPoint x d
  have embedding : IsOpenEmbedding f :=
    (leftInclusion_isOpenEmbedding e).comp (actualTwoCapPoint_isOpenEmbedding x d)
  have inside (p : actualTwoCapParameters x d) :
      f p ∈ ambientCapsOpen x d G ∩ ambientRetainedOpen x d G := by
    refine ⟨mem_range_self _,⟨actualTwoCapOriginalPoint x d G p,?_⟩⟩
    exact ((left_right_eq_iff e _ _).mpr
      ⟨actualTwoCapOverlap_source x d G ▸ mem_range_self p,actualTwoCapOverlap_on x d G p⟩).symm
  let F : actualTwoCapParameters x d → ↥(ambientCapsOpen x d G ∩ ambientRetainedOpen x d G) :=
    fun p => ⟨f p,inside p⟩
  have cF : Continuous F := embedding.continuous.subtype_mk _
  have iF : IsEmbedding F := IsEmbedding.of_comp cF continuous_subtype_val embedding.isEmbedding
  have surj : Surjective F := by
    rintro ⟨z,⟨⟨a,ha⟩,⟨b,hb⟩⟩⟩
    have t := ((left_right_eq_iff e a b).mp (ha.trans hb.symm)).1
    rw [actualTwoCapOverlap_source x d G] at t
    obtain ⟨p,hp⟩ := t
    exact ⟨p,Subtype.ext ((congrArg (leftInclusion e) hp).trans ha)⟩
  let E := Equiv.ofBijective F ⟨iF.injective,surj⟩
  refine ⟨E,cF,iF.isInducing.continuous_iff.mpr ?_⟩
  change Continuous (F ∘ E.symm)
  simpa only [show F ∘ E.symm = id from funext E.apply_symm_apply] using continuous_id


/-- Forward readback in the same quotient, with the original cap-side
inclusion and actual two-cap coordinate preserved. -/
theorem ct01_current_actual_ambient_overlap_homeomorph_readback
    (p : actualTwoCapParameters x d) :
    (ct01_current_actual_ambient_overlap_homeomorph x d G p).val =
      leftInclusion e (actualTwoCapPoint x d p) := rfl

/-- At one supplied native clock, the actual open-overlap slice and the
checked compact-seam chart give literally the same posted point of X. -/
theorem ct01_current_actual_ambient_overlap_slice
    (t : capAttachmentTimeOpen x d) (s : UnitS3 ⊕ UnitS3) :
    (ct01_current_actual_ambient_overlap_homeomorph x d G
      (Sum.map (fun u => (u,t)) (fun u => (u,t)) s)).val =
      (ct01_actual_compact_seam_homeomorph x d G t s).val :=
  (ct01_current_actual_ambient_overlap_homeomorph_readback x d G _).trans
    (ct01_actual_compact_seam_homeomorph_readback x d G t s).symm

#print axioms ct01_current_actual_ambient_overlap_homeomorph
#print axioms ct01_current_actual_ambient_overlap_homeomorph_readback
#print axioms ct01_current_actual_ambient_overlap_slice
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralAmbientOverlapV2
