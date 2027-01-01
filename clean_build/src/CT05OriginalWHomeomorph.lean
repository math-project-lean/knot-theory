import CT05OriginalWScalarInverse
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05OriginalWHomeomorph
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open GP031045V2 GP031053 CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01CurrentFixedClockSeamHomeomorph CT01CurrentAmbientOverlapInclusionsV4
open CT05CompactCutPair CT05OriginalInwardPadding CT05OriginalWPositiveSeam
open CT05OriginalWPaddingReadback CT05OriginalWScalarInverse
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local notation "Clock" => capAttachmentTimeOpen x d
local notation "T" => CollarTime (globalCollarWidth d.disk)
local notation "Dom" => (UnitS3 × T)
local notation "W" => GlobalBlowup d.disk
local notation "B" => AmbientBoundary d.disk
local notation "ρ" => inwardRadius x d

private abbrev eI := globalInnerCollar_isOpenEmbedding d.disk
private abbrev eO := globalOuterCollar_isOpenEmbedding d.disk
private theorem disj : Disjoint (range (globalOuterCollar d.disk)) (range (globalInnerCollar d.disk)) :=
  global_collar_ranges_disjoint d.disk

private def fromLabel (s : Bool × UnitS3) : B := originalBoundaryLabel x d s.1 s.2
private theorem label_bijective : Bijective (fromLabel x d) := by
  refine ⟨?_,?_⟩
  · rintro ⟨a,p⟩ ⟨b,q⟩ he
    have h := congrArg Subtype.val he
    cases a <;> cases b
    · exact Prod.ext rfl (congrArg Prod.fst ((eI x d).injective h))
    · change globalInnerCollar d.disk (p,globalCollarTimeZero d.disk) =
        globalOuterCollar d.disk (q,globalCollarTimeZero d.disk) at h
      have hh : globalOuterCollar d.disk (q,globalCollarTimeZero d.disk) ∈ range (globalInnerCollar d.disk) :=
        ⟨(p,globalCollarTimeZero d.disk),h⟩
      exact (disjoint_left.mp (disj x d) (mem_range_self (q,globalCollarTimeZero d.disk)) hh).elim
    · change globalOuterCollar d.disk (p,globalCollarTimeZero d.disk) =
        globalInnerCollar d.disk (q,globalCollarTimeZero d.disk) at h
      have hh : globalOuterCollar d.disk (p,globalCollarTimeZero d.disk) ∈ range (globalInnerCollar d.disk) :=
        ⟨(q,globalCollarTimeZero d.disk),h.symm⟩
      exact (disjoint_left.mp (disj x d) (mem_range_self (p,globalCollarTimeZero d.disk)) hh).elim
    · exact Prod.ext rfl (congrArg Prod.fst ((eO x d).injective h))
  · intro p
    have hm := p.property
    change p.val ∈ ModelWithCorners.boundary (GlobalBlowup d.disk) at hm
    rw [global_boundary_collar_ends] at hm
    rcases hm with ⟨θ,h⟩|⟨θ,h⟩
    · exact ⟨(true,θ),Subtype.ext h⟩
    · exact ⟨(false,θ),Subtype.ext h⟩

private def labels : (Bool × UnitS3) ≃ B := Equiv.ofBijective (fromLabel x d) (label_bijective x d)

private def restoreCore (w : W) : W := by
  classical
  exact if h : w ∈ range (globalInnerCollar d.disk) then
    let p := (eI x d).isEmbedding.toHomeomorph.symm ⟨w,h⟩
    globalInnerCollar d.disk (p.1,restoreIn x d p.2)
  else if h : w ∈ range (globalOuterCollar d.disk) then
    let p := (eO x d).isEmbedding.toHomeomorph.symm ⟨w,h⟩
    globalOuterCollar d.disk (p.1,restoreIn x d p.2)
  else w

private theorem restoreCore_collar (b : Bool) (p : Dom) :
    restoreCore x d (originalInwardCollar x d b p) =
      originalInwardCollar x d b (p.1,restoreIn x d p.2) := by
  classical
  cases b
  · change restoreCore x d (globalInnerCollar d.disk p) = globalInnerCollar d.disk _
    unfold restoreCore
    rw [dite_eq_left (mem_range_self p)]
    exact congrArg (fun q : Dom => globalInnerCollar d.disk (q.1,restoreIn x d q.2))
      ((eI x d).isEmbedding.toHomeomorph.symm_apply_apply p)
  · change restoreCore x d (globalOuterCollar d.disk p) = globalOuterCollar d.disk _
    unfold restoreCore
    have h : globalOuterCollar d.disk p ∉ range (globalInnerCollar d.disk) :=
      fun h => disjoint_left.mp (disj x d) (mem_range_self p) h
    rw [dite_eq_right h,dite_eq_left (mem_range_self p)]
    exact congrArg (fun q : Dom => globalOuterCollar d.disk (q.1,restoreIn x d q.2))
      ((eO x d).isEmbedding.toHomeomorph.symm_apply_apply p)

private theorem restoreCore_off (w : W) (hi : w ∉ range (globalInnerCollar d.disk))
    (ho : w ∉ range (globalOuterCollar d.disk)) : restoreCore x d w = w := by
  classical
  unfold restoreCore
  rw [dite_eq_right hi,dite_eq_right ho]

private def restoreEnd (t : Clock) (p : B × EndTime) : W :=
  let a := (labels x d).symm p.1
  originalInwardCollar x d a.1 (a.2,restoreOut x d t p.2)

private theorem restoreEnd_label (t : Clock) (b : Bool) (θ : UnitS3) (s : EndTime) :
    restoreEnd x d t (originalBoundaryLabel x d b θ,s) =
      originalInwardCollar x d b (θ,restoreOut x d t s) := by
  have h : (labels x d) (b,θ) = originalBoundaryLabel x d b θ := rfl
  unfold restoreEnd
  rw [← h,(labels x d).symm_apply_apply]

private theorem boundary_is_coreZero (b : Bool) (θ : UnitS3) :
    (originalBoundaryLabel x d b θ).val = originalInwardCollar x d b (θ,globalCollarTimeZero d.disk) := by
  cases b <;> rfl

private theorem restoreEnd_zero (t : Clock) (p : B) :
    restoreEnd x d t (p,endTimeZero) = restoreCore x d p.val := by
  obtain ⟨⟨b,θ⟩,rfl⟩ := (labels x d).surjective p
  change restoreEnd x d t (originalBoundaryLabel x d b θ,endTimeZero) =
    restoreCore x d (originalBoundaryLabel x d b θ).val
  rw [restoreEnd_label,boundary_is_coreZero,restoreCore_collar,restoreOut_zero]

private def restoreRep (t : Clock) : W ⊕ (B × EndTime) → W :=
  Sum.elim (restoreCore x d) (restoreEnd x d t)

private def restoreAmbient (t : Clock) : Ambient d.disk → W :=
  Quotient.lift (restoreRep x d t) (by
    intro p q h
    induction h with
    | rel p q hh =>
      obtain ⟨z,rfl,rfl⟩ := hh
      exact (restoreEnd_zero x d t z).symm
    | refl p => rfl
    | symm p q h ih => exact ih.symm
    | trans a b c h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂)

private theorem restoreAmbient_core (t : Clock) (w : W) :
    restoreAmbient x d t (ambientCore d.disk w) = restoreCore x d w := rfl
private theorem restoreAmbient_end (t : Clock) (p : B × EndTime) :
    restoreAmbient x d t (ambientEnd d.disk p) = restoreEnd x d t p := rfl

private theorem collar_cases (w : W) :
    (∃ b : Bool, ∃ p : Dom, w = originalInwardCollar x d b p) ∨
      (w ∉ range (globalInnerCollar d.disk) ∧ w ∉ range (globalOuterCollar d.disk)) := by
  by_cases h₀ : w ∈ range (globalInnerCollar d.disk)
  · obtain ⟨p,rfl⟩ := h₀
    exact .inl ⟨false,p,rfl⟩
  · by_cases h₁ : w ∈ range (globalOuterCollar d.disk)
    · obtain ⟨p,rfl⟩ := h₁
      exact .inl ⟨true,p,rfl⟩
    · exact .inr ⟨h₀,h₁⟩

private theorem originalW_padding_ambient_left (t : Clock) :
    LeftInverse (fun p : CT05Cut x d t => restoreAmbient x d t p.val) (originalWToPositiveCut x d t) := by
  intro w
  change restoreAmbient x d t (originalWToPositiveCut x d t w).val = w
  rcases collar_cases x d w with ⟨b,p,rfl⟩|⟨hi,ho⟩
  · rw [originalW_padding_apply_collar]
    by_cases h : p.2.val ≤ ρ/2
    · rw [padding_apply_outward x d t b p h, restoreAmbient_end,restoreEnd_label,
        restoreOut_left x d t p.2 h]
    · rw [padding_apply_inward x d t b p (lt_of_not_ge h), restoreAmbient_core,restoreCore_collar,
        restoreIn_left x d p.2 (le_of_lt (lt_of_not_ge h))]
  · rw [originalW_padding_apply_outside x d t w hi ho,restoreAmbient_core,restoreCore_off x d w hi ho]

private theorem padding_inward_restored (t : Clock) (b : Bool) (p : Dom) :
    (actualInwardPad x d b t (p.1,restoreIn x d p.2)).val =
      ambientCore d.disk (originalInwardCollar x d b p) := by
  by_cases hz : p.2.val = 0
  · have hm := (restoreIn_edge_iff x d p.2).2 hz
    have he := (outward_zero_iff_edge x d t (restoreIn x d p.2) hm.le).2 hm
    have hzero : outwardBranchTime x d t (restoreIn x d p.2) = endTimeZero := Subtype.ext he
    have hz' : p.2 = globalCollarTimeZero d.disk := Subtype.ext hz
    rw [padding_apply_outward x d t b _ hm.le,hzero]
    calc
      _ = ambientCore d.disk (originalBoundaryLabel x d b p.1).val :=
        (core_eq_end_zero _ (originalBoundaryLabel x d b p.1)).symm
      _ = _ := by
        rw [boundary_is_coreZero]
        exact congrArg (fun s => ambientCore d.disk (originalInwardCollar x d b (p.1,s))) hz'.symm
  · have hm := lt_of_le_of_ne (restoreIn_le_edge x d p.2)
      (fun h => hz ((restoreIn_edge_iff x d p.2).1 h.symm))
    rw [padding_apply_inward x d t b _ hm,restoreIn_right]

private theorem padding_core_restored (t : Clock) (w : W) :
    (originalWToPositiveCut x d t (restoreCore x d w)).val = ambientCore d.disk w := by
  rcases collar_cases x d w with ⟨b,p,rfl⟩|⟨hi,ho⟩
  · rw [restoreCore_collar,originalW_padding_apply_collar]
    exact padding_inward_restored x d t b p
  · rw [restoreCore_off x d w hi ho]
    exact originalW_padding_apply_outside x d t w hi ho

private theorem padding_end_restored (t : Clock) (p : B) (s : EndTime) (hs : s.val ≤ 2+t.val) :
    (originalWToPositiveCut x d t (restoreEnd x d t (p,s))).val = ambientEnd d.disk (p,s) := by
  obtain ⟨⟨b,θ⟩,rfl⟩ := (labels x d).surjective p
  change (originalWToPositiveCut x d t (restoreEnd x d t (originalBoundaryLabel x d b θ,s))).val = _
  rw [restoreEnd_label,originalW_padding_apply_collar,
    padding_apply_outward x d t b _ (restoreOut_le_edge x d t s),restoreOut_right x d t s hs]
  rfl

private theorem originalW_padding_ambient_right (t : Clock) :
    RightInverse (fun p : CT05Cut x d t => restoreAmbient x d t p.val) (originalWToPositiveCut x d t) := by
  rintro ⟨p,hp⟩
  apply Subtype.ext
  change (originalWToPositiveCut x d t (restoreAmbient x d t p)).val = p
  induction p using Quotient.inductionOn with
  | h a =>
    rcases a with w|⟨b,s⟩
    · change (originalWToPositiveCut x d t (restoreAmbient x d t (ambientCore d.disk w))).val = _
      rw [restoreAmbient_core]
      exact padding_core_restored x d t w
    · change (originalWToPositiveCut x d t (restoreAmbient x d t (ambientEnd d.disk (b,s)))).val = _
      rw [restoreAmbient_end]
      exact padding_end_restored x d t b s hp

theorem originalW_padding_bijective (t : Clock) : Bijective (originalWToPositiveCut x d t) :=
  ⟨(originalW_padding_ambient_left x d t).injective,(originalW_padding_ambient_right x d t).surjective⟩

#print axioms originalW_padding_bijective
#print axioms originalW_padding_ambient_right
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05OriginalWHomeomorph
