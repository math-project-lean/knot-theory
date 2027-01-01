import CT01ActualSourceRetainedClockSDR
import CT01OriginalSigmaEulerCurrentCover
import CT01CurrentSurfaceCompactCoverPullback
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01PostedSourceRetainedSDR
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceTruncatedCollarGluing
open GP031053 GP031045V2 GP031047 GP031050 CT01CurrentLiteralQuotientCompactSeam
open CT01ActualSourceRetainedClockSDR CT01CurrentSurfaceCompactCoverPullback
open Geometry.GP03.OriginalEulerCover
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
variable (τ : capAttachmentTimeOpen x d)
local notation "Y" => OriginalSigma x d G
local notation "B" => ct01ActualRetained x d G
local notation "K" => ct01SourceRetainedCompact x d G τ
local notation "L" => ↥(sourceClosedAtSameAmbientClock x d τ)
local notation "i" => ct01_source_sharedClockRetainedInclusion x d G τ

theorem actual_source_native_core_membership (p : originalSurfacePortion x d G) :
    retainedInDivisor x d G p ∈ K ↔ p.val ∈ sourceClosedAtSameAmbientClock x d τ := by
  constructor
  · rintro ⟨a,ha⟩
    have hb : (ct01CompactRetainedInsertion x d G τ a) =
        rightInclusion (actualTwoCapOverlap x d G) (originalSurfacePointInPiece x d G p) := ha
    have hal := (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).injective hb
    have hav : a.val = surfaceMap d.disk p.val := congrArg Subtype.val hal
    change actualAttachedTime d.disk (surfaceMap d.disk p.val) ≤ 2+τ.val
    rw [← hav]
    exact a.property
  · intro hp
    let a : originalClosedTruncation x d (2+τ.val) := ⟨surfaceMap d.disk p.val,hp⟩
    exact ⟨a,congrArg (rightInclusion (actualTwoCapOverlap x d G)) (Subtype.ext rfl)⟩

theorem actual_source_compact_retained_in_open : K ⊆ B := by
  intro p hp
  rw [ct01ActualRetained,retainedInDivisor_range]
  obtain ⟨a,ha⟩ := hp
  exact ⟨⟨a.val,by
    change actualAttachedTime d.disk a.val < (1+capAttachmentWidth x d)+1
    have hh : actualAttachedTime d.disk a.val ≤ 2+τ.val := a.property
    linarith [τ.property.2]⟩,ha⟩

def actual_source_posted_retained_core_inclusion : C(↥K,↥B) :=
  ContinuousMap.inclusion (actual_source_compact_retained_in_open x d G τ)

def sourceRetainedOpenHomeo : originalSurfacePortion x d G ≃ₜ ↥B :=
  (retainedInDivisor_open x d G).isEmbedding.toHomeomorph

private def sourcePostedCompactMap : C(L,↥K) :=
  ⟨fun p => ⟨retainedInDivisor x d G (i p),
    (actual_source_native_core_membership x d G τ (i p)).2 p.property⟩,
      ((retainedInDivisor_open x d G).continuous.comp (i).continuous).subtype_mk _⟩

def sourceRetainedCompactHomeo : L ≃ₜ ↥K := by
  let b := sourceRetainedOpenHomeo x d G
  let j := actual_source_posted_retained_core_inclusion x d G τ
  let v : C(↥K,originalSurfacePortion x d G) := ⟨fun p => b.symm (j p), b.symm.continuous.comp j.continuous⟩
  have ev (p : ↥K) : retainedInDivisor x d G (v p) = p.val :=
    congrArg Subtype.val (b.apply_symm_apply (j p))
  have hv (p : ↥K) : (v p).val ∈ sourceClosedAtSameAmbientClock x d τ :=
    (actual_source_native_core_membership x d G τ (v p)).1 ((ev p).symm ▸ p.property)
  refine ⟨⟨sourcePostedCompactMap x d G τ,fun p => ⟨(v p).val,hv p⟩,?_,?_⟩,
    (sourcePostedCompactMap x d G τ).continuous,(continuous_subtype_val.comp v.continuous).subtype_mk _⟩
  · intro p
    apply Subtype.ext
    change (b.symm (b (i p))).val = p.val
    exact congrArg Subtype.val (b.symm_apply_apply (i p))
  · intro p
    exact Subtype.ext (ev p)

theorem actual_CT01_posted_source_retained_strong_retraction :
    let j := actual_source_posted_retained_core_inclusion x d G τ
    ∃ (r : C(↥B,↥K)) (H : C(unitInterval × ↥B,↥B)),
      Function.LeftInverse r j ∧ (∀ p,H (0,p) = p) ∧
      (∀ p,H (1,p) = j (r p)) ∧ (∀ u p,H (u,j p) = j p) := by
  let b := sourceRetainedOpenHomeo x d G
  let a := sourceRetainedCompactHomeo x d G τ
  let j := actual_source_posted_retained_core_inclusion x d G τ
  obtain ⟨r,H,hr,h0,h1,hFix⟩ := ct01_actual_source_retained_shared_clock_retraction x d G τ
  have hc (p : L) : j (a p) = b (i p) := rfl
  have hcs (p : ↥K) : b.symm (j p) = i (a.symm p) :=
    b.symm_apply_eq.mpr (by simpa only [a.apply_symm_apply] using (hc (a.symm p)))
  refine ⟨⟨fun p => a (r (b.symm p)),a.continuous.comp (r.continuous.comp b.symm.continuous)⟩,
    ⟨fun p => b (H (p.1,b.symm p.2)),
      b.continuous.comp (H.continuous.comp (continuous_fst.prodMk (b.symm.continuous.comp continuous_snd)))⟩,?_,?_,?_,?_⟩
  · intro p
    change a (r (b.symm (j p))) = p
    rw [hcs,hr,a.apply_symm_apply]
  · intro p
    exact (congrArg b (h0 (b.symm p))).trans (b.apply_symm_apply p)
  · intro p
    exact (congrArg b (h1 (b.symm p))).trans (hc (r (b.symm p))).symm
  · intro u p
    change b (H (u,b.symm (j p))) = j p
    rw [hcs,hFix]
    exact (hc (a.symm p)).symm.trans (congrArg j (a.apply_symm_apply p))

#print axioms actual_source_native_core_membership
#print axioms actual_CT01_posted_source_retained_strong_retraction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01PostedSourceRetainedSDR
