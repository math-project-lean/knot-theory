import CT01SourceIncomingCapCoreSDR
import CT01SourceOutgoingIntrinsicClock
import CT01FullActualSourceOverlapSDR
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01PostedSourceCapsSDR
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualIncomingUnknotCollar001
open GP031045V2 GP031045Divisor GP031048 GP031049 GP031050
open SourceActualSeifertCap SourceActualCapIntrinsicCollar
open CT01CurrentLiteralQuotientCompactSeam CT01CurrentSurfaceCompactCoverPullback
open CT01SourceIncomingCapCoreSDR CT01SourceOutgoingIntrinsicClock
open Geometry.GP03.OriginalEulerCover Geometry.GP03.FullActualSourceOverlapSDR
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "Caps" => ct01ActualIncoming x d G ∪ ct01ActualOutgoing x d G
local notation "K" => ct01SourceCapsCompact x d G
local notation "CapPar" => (physicalIncomingDisk ⊕ outgoingParameterOpen x d)
local notation "V2" => EuclideanSpace ℝ (Fin 2)

theorem actual_source_compact_caps_in_open (t : T) : K t ⊆ Caps := by
  intro y hy
  obtain ⟨p,hp⟩ := hy
  let := actualAmbientTopology x d G
  rcases p with a|b
  · let q : capAttachmentBall x d :=
      ⟨a.val,GP031053.outgoingCappedCore_sub_ball x d _ t.property.1 a.property⟩
    have hq : Sum.inl (Sum.inl q) ∈ physicalSource x d G := by
      change leftInclusion (actualTwoCapOverlap x d G) (Sum.inl q) ∈ quotientPhysicalDivisor x d G
      rw [show leftInclusion (actualTwoCapOverlap x d G) (Sum.inl q) = y.val from hp]
      exact y.property
    let z : outgoingSurfaceSet x d := ⟨q,(physicalSource_exact x d G _).mp hq⟩
    refine Or.inr ⟨(outgoingSurfaceHomeomorph x d).symm z,?_⟩
    change outgoingSurfaceToDivisor x d G ((outgoingSurfaceHomeomorph x d) ((outgoingSurfaceHomeomorph x d).symm z)) = y
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext hp
  · let q : incomingCapBall :=
      ⟨b.val,CT01CurrentIncomingSuppliedClockCore.ct01IncomingClockCore_sub x d t b.property⟩
    have hq : Sum.inl (Sum.inr q) ∈ physicalSource x d G := by
      change leftInclusion (actualTwoCapOverlap x d G) (Sum.inr q) ∈ quotientPhysicalDivisor x d G
      rw [show leftInclusion (actualTwoCapOverlap x d G) (Sum.inr q) = y.val from hp]
      exact y.property
    let z : incomingCapDivisor := ⟨q,(physicalSource_exact x d G _).mp hq⟩
    refine Or.inl ⟨incomingPlaneDiskHomeomorph.symm z,Subtype.ext ?_⟩
    change incomingInclusion x d G (incomingPlaneDiskHomeomorph (incomingPlaneDiskHomeomorph.symm z)).val = _
    rw [Homeomorph.apply_symm_apply]
    exact hp

def actual_source_posted_caps_core_inclusion (t : T) : C(↥(K t),↥Caps) :=
  ContinuousMap.inclusion (actual_source_compact_caps_in_open x d G t)

def actualSourceCapsOpenHomeo : CapPar ≃ₜ ↥Caps :=
  (Homeomorph.sumCongr
      (incomingDiskInDivisor_isOpenEmbedding x d G).isEmbedding.toHomeomorph
      (pushedOutgoingToFull_isOpenEmbedding x d G).isEmbedding.toHomeomorph).trans
    (disjointOpenSumHomeo _ _ (ct01_actual_sigma_open_cover x d G).2.1
      (ct01_actual_sigma_open_cover x d G).2.2.1 (ct01_actual_sigma_open_cover x d G).2.2.2.1)

theorem actualSourceCapsOpenHomeo_incoming (p : physicalIncomingDisk) :
    (actualSourceCapsOpenHomeo x d G (.inl p)).val = incomingDiskInDivisor x d G p := rfl
theorem actualSourceCapsOpenHomeo_outgoing (p : outgoingParameterOpen x d) :
    (actualSourceCapsOpenHomeo x d G (.inr p)).val = pushedOutgoingToFull x d G p := rfl

/-- The disjoint union of the actual source U and F open pieces is deformed
onto its literal compact preimage inside original Sigma at that same clock.
The outgoing orientation is supplied by the signed source seam package. -/
theorem actual_CT01_posted_source_caps_strong_retraction (t : T) (ht : t.val < capCollarWidth x d) :
    let j := actual_source_posted_caps_core_inclusion x d G t
    ∃ (r : C(↥Caps,↥(K t))) (H : C(unitInterval × ↥Caps,↥Caps)),
      Function.LeftInverse r j ∧ (∀ p,H (0,p) = p) ∧
      (∀ p,H (1,p) = j (r p)) ∧ (∀ u p,H (u,j p) = j p) := by
  let E := actualSourceCapsOpenHomeo x d G
  let j := actual_source_posted_caps_core_inclusion x d G t
  obtain ⟨_,rI,HI,_,zI,oI,fI⟩ := actual_CT01_incoming_source_disk_coreSDR x d t
  obtain ⟨rO,HO,_,zO,oO,fO⟩ := actual_CT01_outgoing_source_coreSDR x d G t ht
  let split : (unitInterval × CapPar) ≃ₜ
      ((unitInterval × physicalIncomingDisk) ⊕ (unitInterval × outgoingParameterOpen x d)) :=
    Homeomorph.prodSumDistrib
  let N : C(unitInterval × CapPar,CapPar) :=
    ⟨Sum.elim (Sum.inl ∘ HI) (Sum.inr ∘ HO) ∘ split,
      ((continuous_inl.comp HI.continuous).sumElim (continuous_inr.comp HO.continuous)).comp split.continuous⟩
  have zero (p : CapPar) : N (0,p) = p := by
    rcases p with p|p
    · exact congrArg Sum.inl (zI p)
    · exact congrArg Sum.inr (zO p)
  have one (p : CapPar) : (E (N (1,p))).val ∈ K t := by
    rcases p with p|p
    · change incomingDiskInDivisor x d G (HI (1,p)) ∈ K t
      exact (actual_CT01_incoming_posted_core_is_literal_disk x d G t (HI (1,p))).2
        (congrArg Subtype.val (oI p) ▸ (rI p).property)
    · change pushedOutgoingToFull x d G (HO (1,p)) ∈ K t
      exact (oO p).symm ▸ (rO p).property
  have fix (u : unitInterval) (p : CapPar) (hp : (E p).val ∈ K t) : N (u,p) = p := by
    rcases p with p|p
    · have hc := (actual_CT01_incoming_posted_core_is_literal_disk x d G t p).1 hp
      exact congrArg Sum.inl (fI u ⟨p.val,hc⟩)
    · exact congrArg Sum.inr (fO u ⟨p,hp⟩)
  let H : C(unitInterval × ↥Caps,↥Caps) :=
    ⟨fun p => E (N (p.1,E.symm p.2)),E.continuous.comp
      (N.continuous.comp (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)))⟩
  let r : C(↥Caps,↥(K t)) :=
    ⟨fun p => ⟨(H (1,p)).val,one (E.symm p)⟩,
      (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have oncore (u : unitInterval) (p : ↥(K t)) : H (u,j p) = j p := by
    have he := E.apply_symm_apply (j p)
    have hc : (E (E.symm (j p))).val ∈ K t := he.symm ▸ p.property
    exact (congrArg E (fix u (E.symm (j p)) hc)).trans he
  refine ⟨r,H,?_,fun p => (congrArg E (zero (E.symm p))).trans (E.apply_symm_apply p),fun _ => rfl,oncore⟩
  intro p
  apply Subtype.ext
  change (H (1,j p)).val = p.val
  exact congrArg (fun q : ↥Caps => q.val) (oncore 1 p)

#print axioms actual_source_compact_caps_in_open
#print axioms actual_CT01_posted_source_caps_strong_retraction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01PostedSourceCapsSDR
