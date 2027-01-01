import P015OutgoingLocalMetricExtension
import P015OutgoingTranslationAmbientLaws
import P015OutgoingTranslationIsometryClosure
import P015OutgoingAcceptedInverseTransfer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
open Set Function Filter Manifold
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

include hS

/-- The actual raw-time translation is a local isometry of the unchanged cap
metric at every point, on every sheet and every axis, throughout the SAME
original accepted width. All prerequisites are discharged by the original tuple. -/
theorem sameOutgoingRawTranslation_localIsometry :
    OutgoingRawTranslationLocalIsometry x d n S hn anchor B B.gamma B.gamma_lt_width.le := by
  letI := capFilledChartedSpace x d n hn
  intro c a₀
  let e := outgoingCapRawTranslationPartial x d n hn B.gamma B.gamma_lt_width.le c a₀
  have hp : a₀.val∈e.source := by
    rw [outgoingCapRawTranslationPartial_source]
    exact a₀.property
  obtain ⟨W,oW,pW,_,law⟩ :=
    sameOutgoing_local_intrinsic_isometry_of_regular_tensor x d n S hn anchor B e
      (outgoingCapRawTranslationPartial_regular_contMDiffAt x d n hn
        B.gamma B.gamma_lt_width.le c a₀)
      (outgoingCapRawTranslationPartial_regular_ambient_metric x d n hn c S anchor B hS a₀)
      (outgoingCapRawTranslationPartial_symm_regular_contMDiffAt x d n hn
        B.gamma B.gamma_lt_width.le c a₀)
      (outgoingCapRawTranslationPartial_symm_regular_ambient_metric x d n hn c S anchor B hS a₀)
      (fun a ha hr => (outgoingCapRawTranslationPartial_regular_iff x d n hn
        B.gamma B.gamma_lt_width.le c a₀ a ha).mpr hr)
      a₀.val hp
  exact ⟨W,oW,pW,law⟩

theorem sameOutgoingRawTranslation_smooth :
    letI := capFilledChartedSpace x d n hn
    ∀ c : ℝ, ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun a : outgoingShiftCapOpen x d n hn B.gamma B.gamma_lt_width.le c =>
        (outgoingCapRawTranslation x d n hn B.gamma B.gamma_lt_width.le c a).val) :=
  outgoingRawTranslation_smooth_of_localIsometry x d n S hn anchor B B.gamma B.gamma_lt_width.le
    (sameOutgoingRawTranslation_localIsometry x d n S hn anchor B hS)

/-- Full forward native smoothness on all Y_out × (0, original beta). -/
theorem sameOutgoingAcceptedProductCap_smooth :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le) :=
  outgoingAcceptedProductCap_smooth_of_localIsometry x d n S hn anchor B B.gamma
    B.gamma_lt_width.le B.gamma_pos (sameOutgoingRawTranslation_localIsometry x d n S hn anchor B hS)

/-- The inverse is the original full cap product inverse and is native smooth
on that same accepted open collar, with unchanged raw time. -/
theorem sameOutgoingAcceptedProductInverse_smooth :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) OutgoingNativeProductModel ∞
      (outgoingAcceptedProductInverse x d n hn B.gamma B.gamma_lt_width.le) :=
  outgoingAcceptedProductInverse_smooth_of_rawTranslations x d n hn B.gamma
    B.gamma_lt_width.le B.gamma_pos (sameOutgoingRawTranslation_smooth x d n S hn anchor B hS)

#print axioms sameOutgoingRawTranslation_localIsometry
#print axioms sameOutgoingAcceptedProductCap_smooth
#print axioms sameOutgoingAcceptedProductInverse_smooth

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
