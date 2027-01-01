import P015OutgoingRawTranslationRegular
import P015OutgoingAcceptedRegularParameter

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG41OutgoingRegularMetric

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (β : ℝ) (hβb : β ≤ capAttachmentWidth x d) (c : ℝ)

def outgoingRawTranslationParameter₀
    (a : outgoingShiftRegularCapOpen x d n hn β hβb c) : UnitS3 × capAttachmentTimeOpen x d :=
  ((outgoingShiftRegularCoordinates x d n hn β hβb c a).1.val.2,
    (outgoingShiftParameter x d n β hβb c (outgoingShiftRegularCoordinates x d n hn β hβb c a)).2)

def outgoingRawTranslationParameter₁
    (a : outgoingShiftRegularCapOpen x d n hn β hβb c) : UnitS3 × capAttachmentTimeOpen x d :=
  ((outgoingShiftRegularTranslatedParameter x d n hn β hβb c a).1.val.val.2,
    (outgoingShiftRegularTranslatedParameter x d n hn β hβb c a).2)

theorem outgoingRawTranslationParameter₀_regular
    (a : outgoingShiftRegularCapOpen x d n hn β hβb c) :
    (outgoingRawTranslationParameter₀ x d n hn β hβb c a).1 ∉ range d.representative :=
  outgoingShiftRegularCoordinates_boundary_regular x d n hn β hβb c a

theorem outgoingRawTranslationParameter₁_regular
    (a : outgoingShiftRegularCapOpen x d n hn β hβb c) :
    (outgoingRawTranslationParameter₁ x d n hn β hβb c a).1 ∉ range d.representative :=
  outgoingShiftRegularCoordinates_boundary_regular x d n hn β hβb c a

theorem outgoingRawTranslationParameter₀_lt
    (a : outgoingShiftRegularCapOpen x d n hn β hβb c) :
    (outgoingRawTranslationParameter₀ x d n hn β hβb c a).2.val < β :=
  (outgoingShiftRegularCoordinates x d n hn β hβb c a).2.property.1.2

theorem outgoingRawTranslationParameter₁_lt
    (a : outgoingShiftRegularCapOpen x d n hn β hβb c) :
    (outgoingRawTranslationParameter₁ x d n hn β hβb c a).2.val < β :=
  (outgoingShiftRegularCoordinates x d n hn β hβb c a).2.property.2.2

theorem outgoingRawTranslationParameter₀_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞
      (outgoingRawTranslationParameter₀ x d n hn β hβb c) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  let b : outgoingShiftRegularCapOpen x d n hn β hβb c → outgoingRegularBoundaryOpen x d n :=
    fun a => ⟨(outgoingShiftRegularCoordinates x d n hn β hβb c a).1,
      outgoingShiftRegularCoordinates_boundary_regular x d n hn β hβb c a⟩
  have hc := outgoingShiftRegularCoordinates_smooth x d n hn β hβb c
  have hb : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞ b := by
    apply (ContMDiff.subtypeVal_comp_iff (outgoingRegularBoundaryOpen x d n) _).mp
    exact hc.fst
  have hq := (outgoingRegularBoundaryPhysical_smooth x d n hn).comp hb
  have ht : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
      (fun a => (outgoingRawTranslationParameter₀ x d n hn β hβb c a).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (capAttachmentTimeOpen x d) _).mp
    have h := (contMDiff_subtype_val (I := modelWithCornersSelf ℝ ℝ)
      (U := outgoingShiftTimeOpen β c) (n := ∞)).comp hc.snd
    exact h
  exact hq.prodMk ht

theorem outgoingRawTranslationParameter₁_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞
      (outgoingRawTranslationParameter₁ x d n hn β hβb c) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  exact ((outgoingRegularBoundaryPhysical_smooth x d n hn).prodMap contMDiff_id).comp
    (outgoingShiftRegularTranslatedParameter_smooth x d n hn β hβb c)

theorem outgoingRawTranslationParameter_boundary
    (a : outgoingShiftRegularCapOpen x d n hn β hβb c) :
    (outgoingRawTranslationParameter₁ x d n hn β hβb c a).1 =
      (outgoingRawTranslationParameter₀ x d n hn β hβb c a).1 := rfl

theorem outgoingRawTranslationParameter_time
    (a : outgoingShiftRegularCapOpen x d n hn β hβb c) :
    (outgoingRawTranslationParameter₁ x d n hn β hβb c a).2.val =
      (outgoingRawTranslationParameter₀ x d n hn β hβb c a).2.val+c := rfl

theorem outgoingRawTranslationParameter₀_physical
    (a : outgoingShiftRegularCapOpen x d n hn β hβb c) :
    capBranchedProjection x d n a.val =
      actualOutgoingClosedBallPoint x d
        (outgoingAcceptedOrdinaryPoint x d (outgoingRawTranslationParameter₀ x d n hn β hβb c)
          (outgoingRawTranslationParameter₀_regular x d n hn β hβb c) a) := by
  apply Subtype.ext
  change (capBranchedProjection x d n a.val).val =
    (capAttachmentCapPoint x d (outgoingRawTranslationParameter₀ x d n hn β hβb c a)).val
  have hv := congrArg Subtype.val ((outgoingShiftCapHomeomorph x d n hn β hβb c).apply_symm_apply
    (outgoingShiftRegularToShift x d n hn β hβb c a))
  change outgoingShiftCapMap x d n hn β hβb c
    (outgoingShiftRegularCoordinates x d n hn β hβb c a) = a.val at hv
  rw [← hv]
  exact outgoingShiftCapMap_physical x d n hn β hβb c _

theorem outgoingRawTranslationParameter₁_physical
    (a : outgoingShiftRegularCapOpen x d n hn β hβb c) :
    capBranchedProjection x d n
      (outgoingCapRawTranslation x d n hn β hβb c
        (outgoingShiftRegularToShift x d n hn β hβb c a)).val =
      actualOutgoingClosedBallPoint x d
        (outgoingAcceptedOrdinaryPoint x d (outgoingRawTranslationParameter₁ x d n hn β hβb c)
          (outgoingRawTranslationParameter₁_regular x d n hn β hβb c) a) := by
  apply Subtype.ext
  have ht := outgoingCapRawTranslation_apply x d n hn β hβb c
    (outgoingShiftRegularCoordinates x d n hn β hβb c a)
  change outgoingCapRawTranslation x d n hn β hβb c
    ((outgoingShiftCapHomeomorph x d n hn β hβb c)
      ((outgoingShiftCapHomeomorph x d n hn β hβb c).symm
        (outgoingShiftRegularToShift x d n hn β hβb c a))) = _ at ht
  rw [Homeomorph.apply_symm_apply] at ht
  rw [ht,outgoingShiftCapHomeomorph_apply]
  exact outgoingShiftCapMap_physical x d n hn β hβb (-c) _

#print axioms outgoingRawTranslationParameter₀_physical
#print axioms outgoingRawTranslationParameter₁_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
