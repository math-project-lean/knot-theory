import P015OutgoingTranslationPartial
import P015CapIntrinsicIsometrySmooth
import P015OutgoingAcceptedSmoothTransfer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open GG02

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
variable (B : GG41OriginalSelection x d n S hn anchor)
variable (β : ℝ) (hβb : β ≤ capAttachmentWidth x d)

/-- The precise local metric identity consumed by the smoothing engine.
Its metric is the unchanged selected original g, and its map is the literal
all-sheet raw-time cap translation on the accepted interval. -/
def OutgoingRawTranslationLocalIsometry : Prop :=
  letI := capFilledChartedSpace x d n hn
  ∀ (c : ℝ) (a₀ : outgoingShiftCapOpen x d n hn β hβb c),
    ∃ W : Set (CapFilledCarrier x d n), IsOpen W ∧ a₀.val∈W ∧
      ∀ a∈W, ∀ b∈W,
        ambientIntrinsic (modelWithCornersEuclideanHalfSpace 4) B.g univ
          (outgoingCapRawTranslationPartial x d n hn β hβb c a₀ a)
          (outgoingCapRawTranslationPartial x d n hn β hβb c a₀ b) =
        ambientIntrinsic (modelWithCornersEuclideanHalfSpace 4) B.g univ a b

theorem outgoingShiftCap_mem_interior (c : ℝ)
    (a : outgoingShiftCapOpen x d n hn β hβb c) :
    a.val∈capInteriorOpen x d n hn := by
  obtain ⟨z,hz⟩ := a.property
  rw [← hz]
  exact outgoing865_full_seam_actual_interior x d n hn
    (outgoingFullProductMap x d n (outgoingShiftParameter x d n β hβb c z))

theorem outgoingRawTranslation_smooth_of_localIsometry
    (hiso : OutgoingRawTranslationLocalIsometry x d n S hn anchor B β hβb) :
    letI := capFilledChartedSpace x d n hn
    ∀ c : ℝ, ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun a : outgoingShiftCapOpen x d n hn β hβb c =>
        (outgoingCapRawTranslation x d n hn β hβb c a).val) := by
  letI := capFilledChartedSpace x d n hn
  intro c a₀
  obtain ⟨W,oW,aW,law⟩ := hiso c a₀
  let f := outgoingCapRawTranslationPartial x d n hn β hβb c a₀
  have hs : a₀.val∈f.source := by
    rw [outgoingCapRawTranslationPartial_source]
    exact a₀.property
  have ht : f a₀.val∈capInteriorOpen x d n hn := by
    rw [outgoingCapRawTranslationPartial_apply]
    exact outgoingShiftCap_mem_interior x d n hn β hβb (-c) _
  have hf := outgoingCap_intrinsic_isometry_native_smoothAt x d n S hn anchor B f
    ⟨a₀.val,outgoingShiftCap_mem_interior x d n hn β hβb c a₀⟩ hs ht W oW aW law
  have hi := (contMDiff_subtype_val (I := modelWithCornersEuclideanHalfSpace 4)
    (U := outgoingShiftCapOpen x d n hn β hβb c) (n := ∞)).contMDiffAt (x := a₀)
  apply (hf.comp a₀ hi).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun a =>
    (outgoingCapRawTranslationPartial_apply x d n hn β hβb c a₀ a).symm)

theorem outgoingAcceptedProductCap_smooth_of_localIsometry (hβ : 0<β)
    (hiso : OutgoingRawTranslationLocalIsometry x d n S hn anchor B β hβb) :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingAcceptedProductCap x d n β hβb) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  exact outgoingAcceptedProductCap_smooth_of_rawTranslations x d n hn β hβ hβb
    (outgoingRawTranslation_smooth_of_localIsometry x d n S hn anchor B β hβb hiso)

#print axioms outgoingAcceptedProductCap_smooth_of_localIsometry
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
