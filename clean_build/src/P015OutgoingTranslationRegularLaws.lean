import P015OutgoingTranslationPartial
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDenseSignExtension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceActualCapInteriorCollar SourceActualSeifertCap
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (β : ℝ) (hβb : β ≤ capAttachmentWidth x d) (c : ℝ)

/-- The original cap regular cover is exactly the complement of its original branch locus. -/
theorem outgoingCap_regular_iff (a : CapFilledCarrier x d n) :
    a ∈ range (capCoverInclusion x d n) ↔
      (capBranchedProjection x d n a).val ∉ sourceCapDivisor x d := by
  constructor
  · rintro ⟨e,rfl⟩ h
    obtain ⟨p,hp⟩ := (capBranchedProjection_divisor_iff x d n _).1 h
    change Sum.inr p = Sum.inl e at hp
    cases hp
  · exact capRegular_has_cover x d n a

theorem outgoingCap_regular_eq_branch_compl :
    range (capCoverInclusion x d n) = (range (capBranchInclusion x d n))ᶜ := by
  ext a
  rw [outgoingCap_regular_iff]
  exact not_congr (capBranchedProjection_divisor_iff x d n a)

theorem outgoingCap_regular_dense :
    Dense (range (capCoverInclusion x d n)) := GC01.actualOriginalCover_dense x d n

theorem outgoingShiftCapMap_regular_iff
    (z : OutgoingBoundary x d n × outgoingShiftTimeOpen β c) :
    outgoingShiftCapMap x d n hn β hβb c z ∈ range (capCoverInclusion x d n) ↔
      z.1.val.2 ∉ range d.representative := by
  rw [outgoingCap_regular_iff,outgoingShiftCapMap_physical]
  exact not_congr (capInteriorCollar_divisor_iff x d
    (capAttachmentParameter x d (z.1.val.2,(outgoingShiftParameter x d n β hβb c z).2)))

theorem outgoingCapRawTranslation_regular_iff
    (a : outgoingShiftCapOpen x d n hn β hβb c) :
    (outgoingCapRawTranslation x d n hn β hβb c a).val ∈ range (capCoverInclusion x d n) ↔
      a.val ∈ range (capCoverInclusion x d n) := by
  obtain ⟨z,rfl⟩ := (outgoingShiftCapHomeomorph x d n hn β hβb c).surjective a
  rw [outgoingCapRawTranslation_apply]
  exact (outgoingShiftCapMap_regular_iff x d n hn β hβb (-c) _).trans
    (outgoingShiftCapMap_regular_iff x d n hn β hβb c z).symm

theorem outgoingCapRawTranslationPartial_regular_iff
    (a₀ : outgoingShiftCapOpen x d n hn β hβb c)
    (a : CapFilledCarrier x d n)
    (ha : a ∈ (outgoingCapRawTranslationPartial x d n hn β hβb c a₀).source) :
    outgoingCapRawTranslationPartial x d n hn β hβb c a₀ a ∈ range (capCoverInclusion x d n) ↔
      a ∈ range (capCoverInclusion x d n) := by
  have h : a ∈ outgoingShiftCapOpen x d n hn β hβb c := by
    rw [outgoingCapRawTranslationPartial_source] at ha
    exact ha
  rw [outgoingCapRawTranslationPartial_apply x d n hn β hβb c a₀ ⟨a,h⟩]
  exact outgoingCapRawTranslation_regular_iff x d n hn β hβb c ⟨a,h⟩

theorem outgoingCapRawTranslationPartial_symm_regular_iff
    (a₀ : outgoingShiftCapOpen x d n hn β hβb c)
    (a : CapFilledCarrier x d n)
    (ha : a ∈ (outgoingCapRawTranslationPartial x d n hn β hβb c a₀).target) :
    (outgoingCapRawTranslationPartial x d n hn β hβb c a₀).symm a ∈ range (capCoverInclusion x d n) ↔
      a ∈ range (capCoverInclusion x d n) := by
  let e := outgoingCapRawTranslationPartial x d n hn β hβb c a₀
  have h := outgoingCapRawTranslationPartial_regular_iff x d n hn β hβb c a₀
    (e.symm a) (e.map_target ha)
  rw [show e (e.symm a) = a from e.right_inv ha] at h
  exact h.symm

theorem outgoingCapRawTranslation_symm_negative
    (a : outgoingShiftCapOpen x d n hn β hβb (-c)) :
    ((outgoingCapRawTranslation x d n hn β hβb c).symm a).val =
      (outgoingCapRawTranslation x d n hn β hβb (-c) a).val := by
  let z := (outgoingShiftCapHomeomorph x d n hn β hβb (-c)).symm a
  change outgoingShiftCapMap x d n hn β hβb c
      (z.1,(outgoingShiftTimeHomeomorph β c).symm z.2) =
    outgoingShiftCapMap x d n hn β hβb (-(-c))
      (z.1,outgoingShiftTime β (-c) z.2)
  rfl


theorem outgoingCapRawTranslationPartial_symm_eq_negative
    (a₀ : outgoingShiftCapOpen x d n hn β hβb c)
    (a : outgoingShiftCapOpen x d n hn β hβb (-c)) :
    (outgoingCapRawTranslationPartial x d n hn β hβb c a₀).symm a.val =
      outgoingCapRawTranslationPartial x d n hn β hβb (-c)
        (outgoingCapRawTranslation x d n hn β hβb c a₀) a.val := by
  rw [outgoingCapRawTranslationPartial_symm_apply,outgoingCapRawTranslationPartial_apply]
  exact outgoingCapRawTranslation_symm_negative x d n hn β hβb c a

#print axioms outgoingCapRawTranslationPartial_symm_eq_negative
#print axioms outgoingCap_regular_dense
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
