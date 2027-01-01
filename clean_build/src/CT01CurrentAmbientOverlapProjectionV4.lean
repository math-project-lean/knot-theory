import CT01CurrentLiteralAmbientOverlapV2
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapProjectionV4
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralAmbientOverlapV2
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "e" => actualTwoCapOverlap x d G
local notation "X" => ActualTwoCapAttachment x d G


local notation "T" => capAttachmentTimeOpen x d
local notation "U" => Subtype (fun p : X => p ∈ ambientCapsOpen x d G ∧ p ∈ ambientRetainedOpen x d G)
local notation "S" => (UnitS3 ⊕ UnitS3)
local notation "K" => (fun t : T => (range (ct01CompactBothCapsInsertion x d G t) ∩
  range (ct01CompactRetainedInsertion x d G t)))

private def ct01SliceParams (t : T) : C(S,actualTwoCapParameters x d) :=
  ⟨Sum.map (fun θ => (θ,t)) (fun θ => (θ,t)),
   continuous_sum_dom.mpr
      ⟨continuous_inl.comp (continuous_id.prodMk continuous_const),
       continuous_inr.comp (continuous_id.prodMk continuous_const)⟩⟩

/-- The actual open intersection's original outgoing/incoming sphere labels.
Only the radial clock is discarded. -/
def ct01CurrentAmbientOverlapSphereProjection : C(U,S) := by
  let E := ct01_current_actual_ambient_overlap_homeomorph x d G
  let p : C(actualTwoCapParameters x d,S) :=
    ⟨Sum.map Prod.fst Prod.fst, continuous_sum_dom.mpr
       ⟨continuous_inl.comp continuous_fst, continuous_inr.comp continuous_fst⟩⟩
  exact p.comp ⟨E.symm,E.symm.continuous⟩

/-- Sphere labels at the supplied t in the literal open overlap. -/
def ct01CurrentAmbientOverlapSphereSlice (t : T) : C(S,U) :=
  let E := ct01_current_actual_ambient_overlap_homeomorph x d G
  (⟨E,E.continuous⟩ : C(actualTwoCapParameters x d,U)).comp (ct01SliceParams x d t)

theorem ct01_current_ambient_projection_left_inverse (t : T) :
    Function.LeftInverse (ct01CurrentAmbientOverlapSphereProjection x d G)
      (ct01CurrentAmbientOverlapSphereSlice x d G t) := by
  intro s
  let E := ct01_current_actual_ambient_overlap_homeomorph x d G
  change Sum.map Prod.fst Prod.fst (E.symm (E (ct01SliceParams x d t s))) = s
  rw [E.symm_apply_apply]
  cases s <;> rfl

/-- Project to the actual compact sphere intersection of the original
two posted cores, using its original CP1227 chart, not an abstract core. -/
def ct01CurrentAmbientOverlapCompactProjection (t : T) : C(U,↥(K t)) :=
  let E := ct01_actual_compact_seam_homeomorph x d G t
  (⟨E,E.continuous⟩ : C(S,↥(K t))).comp (ct01CurrentAmbientOverlapSphereProjection x d G)

/-- Include the actual compact core by its literal point of X. -/
def ct01CurrentAmbientCompactSeamIntoOverlap (t : T) : C(↥(K t),U) :=
  let E := ct01_actual_compact_seam_homeomorph x d G t
  (ct01CurrentAmbientOverlapSphereSlice x d G t).comp (⟨E.symm,E.symm.continuous⟩ : C(↥(K t),S))

theorem ct01_current_ambient_compact_seam_inclusion_readback (t : T) (p : ↥(K t)) :
    (ct01CurrentAmbientCompactSeamIntoOverlap x d G t p).val = p.val := by
  let E := ct01_actual_compact_seam_homeomorph x d G t
  exact (ct01_current_actual_ambient_overlap_slice x d G t (E.symm p)).trans
    (congrArg (fun q : ↥(K t) => q.val) (E.apply_symm_apply p))

theorem ct01_current_ambient_compact_projection_left_inverse (t : T) :
    Function.LeftInverse (ct01CurrentAmbientOverlapCompactProjection x d G t)
      (ct01CurrentAmbientCompactSeamIntoOverlap x d G t) := by
  intro p
  let E := ct01_actual_compact_seam_homeomorph x d G t
  change E (ct01CurrentAmbientOverlapSphereProjection x d G
    (ct01CurrentAmbientOverlapSphereSlice x d G t (E.symm p))) = p
  rw [ct01_current_ambient_projection_left_inverse x d G t (E.symm p)]
  exact E.apply_symm_apply p

#print axioms ct01_current_ambient_projection_left_inverse
#print axioms ct01_current_ambient_compact_seam_inclusion_readback
#print axioms ct01_current_ambient_compact_projection_left_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapProjectionV4
