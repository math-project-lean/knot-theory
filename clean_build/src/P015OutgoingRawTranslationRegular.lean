import P015OutgoingRawTranslation
import P015OutgoingRegularInverse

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
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (β : ℝ) (hβb : β ≤ capAttachmentWidth x d) (c : ℝ)

def outgoingShiftRegularCapOpen : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  outgoingShiftCapOpen x d n hn β hβb c ⊓ outgoingRegularFilledCollarOpen x d n

def outgoingShiftRegularToShift (a : outgoingShiftRegularCapOpen x d n hn β hβb c) :
    outgoingShiftCapOpen x d n hn β hβb c := ⟨a.val,a.property.1⟩

def outgoingShiftRegularToRegular (a : outgoingShiftRegularCapOpen x d n hn β hβb c) :
    outgoingRegularFilledCollarOpen x d n := ⟨a.val,a.property.2⟩

def outgoingShiftRegularCoordinates (a : outgoingShiftRegularCapOpen x d n hn β hβb c) :
    OutgoingBoundary x d n × outgoingShiftTimeOpen β c :=
  (outgoingShiftCapHomeomorph x d n hn β hβb c).symm
    (outgoingShiftRegularToShift x d n hn β hβb c a)

theorem outgoingShiftRegularCoordinates_value
    (a : outgoingShiftRegularCapOpen x d n hn β hβb c) :
    outgoingShiftParameter x d n β hβb c (outgoingShiftRegularCoordinates x d n hn β hβb c a) =
      outgoingRegularProductInverse x d n hn (outgoingShiftRegularToRegular x d n hn β hβb c a) :=
  outgoingShiftCapHomeomorph_inverse_parameter x d n hn β hβb c _

theorem outgoingShiftRegularCoordinates_smooth :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) OutgoingNativeProductModel ∞
      (outgoingShiftRegularCoordinates x d n hn β hβb c) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  have hr : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingShiftRegularToRegular x d n hn β hβb c) := by
    apply (ContMDiff.subtypeVal_comp_iff (outgoingRegularFilledCollarOpen x d n) _).mp
    exact contMDiff_subtype_val
  have hi := (outgoingRegularProductInverse_smooth x d n hn).comp hr
  have hy : (fun a => (outgoingShiftRegularCoordinates x d n hn β hβb c a).1) =
      (fun a => (outgoingRegularProductInverse x d n hn (outgoingShiftRegularToRegular x d n hn β hβb c a)).1) :=
    funext (fun a => congrArg Prod.fst (outgoingShiftRegularCoordinates_value x d n hn β hβb c a))
  have ht : (fun a => (outgoingShiftRegularCoordinates x d n hn β hβb c a).2.val) =
      (fun a => (outgoingRegularProductInverse x d n hn (outgoingShiftRegularToRegular x d n hn β hβb c a)).2.val) :=
    funext (fun a => congrArg (fun z : OutgoingProductCollar x d n => z.2.val)
      (outgoingShiftRegularCoordinates_value x d n hn β hβb c a))
  have hys : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞
      (fun a => (outgoingShiftRegularCoordinates x d n hn β hβb c a).1) := hy.symm ▸ hi.fst
  have hts : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
      (fun a => (outgoingShiftRegularCoordinates x d n hn β hβb c a).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (outgoingShiftTimeOpen β c) _).mp
    change ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
      (fun a => (outgoingShiftRegularCoordinates x d n hn β hβb c a).2.val)
    rw [ht]
    exact contMDiff_subtype_val.comp hi.snd
  exact hys.prodMk hts

theorem outgoingShiftRegularCoordinates_boundary_regular
    (a : outgoingShiftRegularCapOpen x d n hn β hβb c) :
    (outgoingShiftRegularCoordinates x d n hn β hβb c a).1 ∈ outgoingRegularBoundaryOpen x d n := by
  have he := congrArg Prod.fst (outgoingShiftRegularCoordinates_value x d n hn β hβb c a)
  change (outgoingShiftRegularCoordinates x d n hn β hβb c a).1 = _ at he
  rw [he]
  exact outgoingRegularProductInverse_boundary_regular x d n hn _

def outgoingShiftRegularTranslatedParameter
    (a : outgoingShiftRegularCapOpen x d n hn β hβb c) :
    outgoingRegularBoundaryOpen x d n × capAttachmentTimeOpen x d :=
  (⟨(outgoingShiftRegularCoordinates x d n hn β hβb c a).1,
      outgoingShiftRegularCoordinates_boundary_regular x d n hn β hβb c a⟩,
    ⟨(outgoingShiftRegularCoordinates x d n hn β hβb c a).2.val+c,
      (outgoingShiftRegularCoordinates x d n hn β hβb c a).2.property.2.1,
      (outgoingShiftRegularCoordinates x d n hn β hβb c a).2.property.2.2.trans_le hβb⟩)

theorem outgoingShiftRegularTranslatedParameter_smooth :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) OutgoingNativeProductModel ∞
      (outgoingShiftRegularTranslatedParameter x d n hn β hβb c) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  have h := outgoingShiftRegularCoordinates_smooth x d n hn β hβb c
  have hy : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞
      (fun a => (outgoingShiftRegularTranslatedParameter x d n hn β hβb c a).1) := by
    apply (ContMDiff.subtypeVal_comp_iff (outgoingRegularBoundaryOpen x d n) _).mp
    exact h.fst
  have ht : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
      (fun a => (outgoingShiftRegularTranslatedParameter x d n hn β hβb c a).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (capAttachmentTimeOpen x d) _).mp
    exact (contMDiff_subtype_val.comp h.snd).add contMDiff_const
  exact hy.prodMk ht

theorem outgoingCapRawTranslation_regular_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun a : outgoingShiftRegularCapOpen x d n hn β hβb c =>
        (outgoingCapRawTranslation x d n hn β hβb c
          (outgoingShiftRegularToShift x d n hn β hβb c a)).val) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  have he : (fun a : outgoingShiftRegularCapOpen x d n hn β hβb c =>
      (outgoingCapRawTranslation x d n hn β hβb c (outgoingShiftRegularToShift x d n hn β hβb c a)).val) =
      (fun a => (outgoingFullProductMap x d n
        ((outgoingShiftRegularTranslatedParameter x d n hn β hβb c a).1.val,
         (outgoingShiftRegularTranslatedParameter x d n hn β hβb c a).2)).val.2) := by
    funext a
    have h := outgoingCapRawTranslation_apply x d n hn β hβb c
      (outgoingShiftRegularCoordinates x d n hn β hβb c a)
    change outgoingCapRawTranslation x d n hn β hβb c
      ((outgoingShiftCapHomeomorph x d n hn β hβb c)
        ((outgoingShiftCapHomeomorph x d n hn β hβb c).symm
          (outgoingShiftRegularToShift x d n hn β hβb c a))) = _ at h
    rw [Homeomorph.apply_symm_apply] at h
    have hv := congrArg Subtype.val h
    exact hv
  rw [he]
  exact (outgoingFullProductCap_regular_smooth x d n hn).comp
    (outgoingShiftRegularTranslatedParameter_smooth x d n hn β hβb c)

#print axioms outgoingCapRawTranslation_regular_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
