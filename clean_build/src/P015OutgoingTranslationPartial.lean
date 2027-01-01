import P015OutgoingRawTranslationRegular

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (β : ℝ) (hβb : β ≤ capAttachmentWidth x d) (c : ℝ)
variable (a₀ : outgoingShiftCapOpen x d n hn β hβb c)

/-- A genuine partial homeomorphism of the original cap underlying the exact
raw-time translation. The anchor only totalizes the map outside its source. -/
def outgoingCapRawTranslationPartial :
    OpenPartialHomeomorph (CapFilledCarrier x d n) (CapFilledCarrier x d n) :=
  ((outgoingShiftCapOpen x d n hn β hβb c).openPartialHomeomorphSubtypeCoe ⟨a₀⟩).symm.trans
    ((outgoingCapRawTranslation x d n hn β hβb c).toOpenPartialHomeomorph.trans
      ((outgoingShiftCapOpen x d n hn β hβb (-c)).openPartialHomeomorphSubtypeCoe
        ⟨outgoingCapRawTranslation x d n hn β hβb c a₀⟩))

@[simp] theorem outgoingCapRawTranslationPartial_source :
    (outgoingCapRawTranslationPartial x d n hn β hβb c a₀).source =
      outgoingShiftCapOpen x d n hn β hβb c := by
  simp [outgoingCapRawTranslationPartial,OpenPartialHomeomorph.trans_source]

@[simp] theorem outgoingCapRawTranslationPartial_target :
    (outgoingCapRawTranslationPartial x d n hn β hβb c a₀).target =
      outgoingShiftCapOpen x d n hn β hβb (-c) := by
  simp [outgoingCapRawTranslationPartial,OpenPartialHomeomorph.trans_target]

theorem outgoingCapRawTranslationPartial_apply
    (a : outgoingShiftCapOpen x d n hn β hβb c) :
    outgoingCapRawTranslationPartial x d n hn β hβb c a₀ a.val =
      (outgoingCapRawTranslation x d n hn β hβb c a).val := by
  let i := (outgoingShiftCapOpen x d n hn β hβb c).openPartialHomeomorphSubtypeCoe ⟨a₀⟩
  have h : i.symm a.val = a := i.left_inv (by trivial)
  change (outgoingCapRawTranslation x d n hn β hβb c (i.symm a.val)).val = _
  rw [h]

theorem outgoingCapRawTranslationPartial_symm_apply
    (a : outgoingShiftCapOpen x d n hn β hβb (-c)) :
    (outgoingCapRawTranslationPartial x d n hn β hβb c a₀).symm a.val =
      ((outgoingCapRawTranslation x d n hn β hβb c).symm a).val := by
  let i := (outgoingShiftCapOpen x d n hn β hβb (-c)).openPartialHomeomorphSubtypeCoe
    ⟨outgoingCapRawTranslation x d n hn β hβb c a₀⟩
  have h : i.symm a.val = a := i.left_inv (by trivial)
  change ((outgoingCapRawTranslation x d n hn β hβb c).symm (i.symm a.val)).val = _
  rw [h]

theorem outgoingCapRawTranslationPartial_regular_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun a : outgoingShiftRegularCapOpen x d n hn β hβb c =>
        outgoingCapRawTranslationPartial x d n hn β hβb c a₀ a.val) := by
  letI := capFilledChartedSpace x d n hn
  have he : (fun a : outgoingShiftRegularCapOpen x d n hn β hβb c =>
      outgoingCapRawTranslationPartial x d n hn β hβb c a₀ a.val) =
      (fun a => (outgoingCapRawTranslation x d n hn β hβb c
        (outgoingShiftRegularToShift x d n hn β hβb c a)).val) :=
    funext (fun a => outgoingCapRawTranslationPartial_apply x d n hn β hβb c a₀
      (outgoingShiftRegularToShift x d n hn β hβb c a))
  rw [he]
  exact outgoingCapRawTranslation_regular_smooth x d n hn β hβb c

#print axioms outgoingCapRawTranslationPartial_regular_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
