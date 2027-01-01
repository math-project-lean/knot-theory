import CT01CurrentActualAmbientOpenCover
import CT01CurrentLiteralQuotientCompactSeam
import CT01CurrentPairedNativeBallRetracts
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientCapsOpenSDRV2
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open _root_.KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001 (incomingCapBall)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentActualAmbientOpenCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingSuppliedClockCore
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingNativeRetraction
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentPairedNativeBallRetracts
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "e" => actualTwoCapOverlap x d G
local notation "B" => actualTwoCapPieces x d
local notation "U" => ↥(ambientCapsOpen x d G)
local notation "K" => (fun t : T => (↥(outgoingCappedCore x d t.val) ⊕ ↥(ct01IncomingClockCore x d t.val)))

/-- The literal left quotient embedding onto the actual caps-side open set. -/
def ct01CurrentCapsOpenChart : B ≃ₜ U :=
  (leftInclusion_isOpenEmbedding e).isEmbedding.toHomeomorph

private def ct01CurrentCapsNativeCoreInclusion (t : T) : C(K t,B) := by
  let iₒ : C(outgoingCappedCore x d t.val,capAttachmentBall x d) :=
    ContinuousMap.inclusion (outgoingCappedCore_sub_ball x d t.val t.property.1)
  let iᵢ : C(ct01IncomingClockCore x d t.val,incomingCapBall) :=
    ContinuousMap.inclusion (ct01IncomingClockCore_sub x d t)
  exact ⟨Sum.map iₒ iᵢ, continuous_sum_dom.mpr
    ⟨continuous_inl.comp iₒ.continuous, continuous_inr.comp iᵢ.continuous⟩⟩

/-- The inclusion keeps the literal native cores and the original order:
outgoing on the left and incoming on the right. -/
def ct01CurrentCapsOpenCoreInclusion (t : T) : C(K t,U) :=
  let E := ct01CurrentCapsOpenChart x d G
  (⟨E,E.continuous⟩ : C(B,U)).comp (ct01CurrentCapsNativeCoreInclusion x d t)

theorem ct01_current_caps_open_core_inclusion_readback (t : T) (p : K t) :
    (ct01CurrentCapsOpenCoreInclusion x d G t p).val =
      ct01CompactBothCapsInsertion x d G t p := by
  cases p <;> rfl

private theorem ct01_caps_native_sum_sdr (t : T)
    (hout : CT01ExactBallRetracts (outgoingCappedCore x d t.val)
        (outgoingCappedCore_sub_ball x d t.val t.property.1))
    (hin : CT01ExactBallRetracts (ct01IncomingClockCore x d t.val)
        (ct01IncomingClockCore_sub x d t)) :
    let i := ct01CurrentCapsNativeCoreInclusion x d t
    ∃ (r : C(B,K t)) (H : C(unitInterval × B,B)),
      Function.LeftInverse r i ∧
      (∀ p, H (0,p) = p) ∧ (∀ p, H (1,p) = i (r p)) ∧
      (∀ u p, H (u,i p) = i p) := by
  obtain ⟨ro,Ho,lo,zo,oo,fo⟩ := hout
  obtain ⟨ri,Hi,li,zi,oi,fi⟩ := hin
  let r : C(B,K t) := ⟨Sum.map ro ri, continuous_sum_dom.mpr
    ⟨continuous_inl.comp ro.continuous, continuous_inr.comp ri.continuous⟩⟩
  let h : C((unitInterval × capAttachmentBall x d) ⊕
      (unitInterval × incomingCapBall),B) :=
    ⟨Sum.map Ho Hi, continuous_sum_dom.mpr
      ⟨continuous_inl.comp Ho.continuous, continuous_inr.comp Hi.continuous⟩⟩
  let J : (unitInterval × B) ≃ₜ
      (unitInterval × capAttachmentBall x d) ⊕ (unitInterval × incomingCapBall) :=
    Homeomorph.prodSumDistrib
  let H : C(unitInterval × B,B) := h.comp ⟨J,J.continuous⟩
  refine ⟨r,H,?_,?_,?_,?_⟩
  · intro p
    cases p with
    | inl p => exact congrArg Sum.inl (lo p)
    | inr p => exact congrArg Sum.inr (li p)
  · intro p
    cases p with
    | inl p => exact congrArg Sum.inl (zo p)
    | inr p => exact congrArg Sum.inr (zi p)
  · intro p
    cases p with
    | inl p => exact congrArg Sum.inl (oo p)
    | inr p => exact congrArg Sum.inr (oi p)
  · intro u p
    cases p with
    | inl p => exact congrArg Sum.inl (fo u p)
    | inr p => exact congrArg Sum.inr (fi u p)

/-- At the actual supplied common clock with its exact native cap
witnesses, conjugate the native sum SDR into the original quotient range. -/
theorem ct01_current_caps_open_core_sdr (t : T)
    (hout : CT01ExactBallRetracts (outgoingCappedCore x d t.val)
        (outgoingCappedCore_sub_ball x d t.val t.property.1))
    (hin : CT01ExactBallRetracts (ct01IncomingClockCore x d t.val)
        (ct01IncomingClockCore_sub x d t)) :
    let i := ct01CurrentCapsOpenCoreInclusion x d G t
    ∃ (r : C(U,K t)) (H : C(unitInterval × U,U)),
      Function.LeftInverse r i ∧
      (∀ p, H (0,p) = p) ∧ (∀ p, H (1,p) = i (r p)) ∧
      (∀ u p, H (u,i p) = i p) := by
  let E := ct01CurrentCapsOpenChart x d G
  let Em : C(B,U) := ⟨E,E.continuous⟩
  let En : C(U,B) := ⟨E.symm,E.symm.continuous⟩
  let J : C(unitInterval × U,unitInterval × B) :=
    ContinuousMap.fst.prodMk (En.comp ContinuousMap.snd)
  let i := ct01CurrentCapsNativeCoreInclusion x d t
  obtain ⟨r,H,hinv,hzero,hone,hfix⟩ := ct01_caps_native_sum_sdr x d t hout hin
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

#print axioms ct01_current_caps_open_core_inclusion_readback
#print axioms ct01_current_caps_open_core_sdr
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientCapsOpenSDRV2
