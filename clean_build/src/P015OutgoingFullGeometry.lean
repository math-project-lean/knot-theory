import P015OutgoingAcceptedDiffeomorph
import P015OutgoingAcceptedLocalIsometry
import P015OutgoingAcceptedTensorExtension
import P015OutgoingRegularNormalization
import P015OutgoingNativeProductSmooth

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceSmoothTensorPullback
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Geometry Completion
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open GG01 GG02 GG25Canonical

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

local instance (G : Completion.Geometry d.disk) : TopologicalSpace
    (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G

/-- The genuine all-axis, all-sheet accepted native product diffeomorphism,
with the literal full-cap homeomorphism and the SAME original accepted width. -/
def sameOutgoingAcceptedDiffeomorph :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    Diffeomorph OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4)
      (OutgoingBoundary x d n × outgoingSmallTime B.gamma)
      (outgoingShiftCapOpen x d n hn B.gamma B.gamma_lt_width.le 0) ∞ :=
  outgoingAcceptedCapDiffeomorph x d n hn B.gamma B.gamma_lt_width.le
    (sameOutgoingAcceptedProductCap_smooth x d n S hn anchor B hS)
    (sameOutgoingAcceptedProductInverse_smooth x d n S hn anchor B hS)

include hS

theorem sameOutgoingAcceptedDiffeomorph_cap
    (z : OutgoingBoundary x d n × outgoingSmallTime B.gamma) :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    (sameOutgoingAcceptedDiffeomorph x d n S hn anchor B hS z).val =
      outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le z := rfl

/-- The complete physical metric identity on every accepted point and every
native sheet, including the full ramification axis. -/
theorem sameOutgoingAccepted_product_metric :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    smoothTensorPullback OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4)
      (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le) B.g =
      (fun z : OutgoingBoundary x d n × outgoingSmallTime B.gamma =>
        GG41Product.productForm (outgoingBoundaryMetric x d n hn B.g z.1)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := outgoingBoundary_smoothAtlas x d n hn
  exact outgoingAcceptedProduct_pullback_of_regular x d n hn B.gamma B.gamma_lt_width.le B.g
    B.physical.1 B.physical.2.2.1
    (sameOutgoingAcceptedProductCap_smooth x d n S hn anchor B hS)
    (outgoingAcceptedRegular_product_metric x d n S hn anchor B hS)

theorem sameOutgoingAccepted_metric_both_slots
    (z : OutgoingBoundary x d n × outgoingSmallTime B.gamma) (u v : GG41Product.Model) :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    B.g (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le z)
      (mfderiv OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4)
        (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le) z u)
      (mfderiv OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4)
        (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le) z v) =
      outgoingBoundaryMetric x d n hn B.g z.1 u.1 v.1 + u.2*v.2 := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  exact congrArg (fun G => G z u v) (sameOutgoingAccepted_product_metric x d n S hn anchor B hS)

theorem sameOutgoingAccepted_raw_time_unit_mixed
    (z : OutgoingBoundary x d n × outgoingSmallTime B.gamma) (u : GG41Product.BoundaryCoord) (t : ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    let G := smoothTensorPullback OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4)
      (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le) B.g
    G z (0,1) (0,1) = 1 ∧ G z (u,0) (0,t) = 0 ∧ G z (0,t) (u,0) = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  intro G
  have h := sameOutgoingAccepted_product_metric x d n S hn anchor B hS
  change G = _ at h
  rw [h]
  exact ⟨GG41Product.productForm_dt_unit _, GG41Product.productForm_mixed_left _ u t,
    GG41Product.productForm_mixed_right _ u t⟩

omit hS in
theorem sameOutgoingD5_width : B.D.charts.beta ≤ capAttachmentWidth x d := by
  have he : B.D.charts.beta = B.gamma := B.same_beta
  exact he.le.trans B.gamma_lt_width.le

theorem sameOutgoingRawTranslation_D5_smooth :
    letI := capFilledChartedSpace x d n hn
    ∀ c : ℝ, ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun a : outgoingShiftCapOpen x d n hn B.D.charts.beta
          (sameOutgoingD5_width x d n S hn anchor B) c =>
        (outgoingCapRawTranslation x d n hn B.D.charts.beta
          (sameOutgoingD5_width x d n S hn anchor B) c a).val) := by
  letI := capFilledChartedSpace x d n hn
  have htransport : ∀ (β : ℝ) (hβb : β ≤ capAttachmentWidth x d), β = B.gamma →
      ∀ c : ℝ, ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
        (fun a : outgoingShiftCapOpen x d n hn β hβb c =>
          (outgoingCapRawTranslation x d n hn β hβb c a).val) := by
    intro β hβb he
    subst β
    exact sameOutgoingRawTranslation_smooth x d n S hn anchor B hS
  exact htransport B.D.charts.beta (sameOutgoingD5_width x d n S hn anchor B) B.same_beta

/-- Select the actual window from the already selected SAME original D5, once;
all later native products, jets and signed certificates retain this value. -/
def sameOutgoingD5Window
    (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (b : UnitS3 × capAttachmentTimeOpen x d)
    (hb : (S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true b)
    (below : b.2.val<B.D.charts.beta) :
    OriginalOutgoing933Window x d n S hn B.g B.D.charts.beta p a :=
  Classical.choice (originalOutgoingWindow_ofActualD5 x d n S hn B.g B.D.charts.beta B.sameD5 p a ha b hb below)

variable {p : Completion.Surface d.disk} {a : axisPlane}
  (N : OriginalOutgoing933Window x d n S hn B.g B.D.charts.beta p a) (q₀ : axisBox a N.radius)

/-- Genuine product-coordinate diffeomorphism of the same original native D5
map, now with the actual full accepted smoothing law discharged. -/
def sameOutgoingD5ProductDiffeomorph :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    Diffeomorph 𝓘(ℝ,Model 4) OutgoingNativeProductModel
      (outgoingD5SourceOpen N q₀) (outgoingD5ProductOpen N q₀) ∞ :=
  outgoingD5ProductDiffeomorph N q₀ (sameOutgoingD5_width x d n S hn anchor B)
    (sameOutgoingRawTranslation_D5_smooth x d n S hn anchor B hS)

theorem sameOutgoingD5Product_tangent_inverse (v : outgoingD5SourceOpen N q₀) :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    (mfderiv OutgoingNativeProductModel 𝓘(ℝ,Model 4) (outgoingD5ProductInverseOn N q₀)
        (outgoingD5ProductForwardOn N q₀ v)).comp
      (mfderiv 𝓘(ℝ,Model 4) OutgoingNativeProductModel (outgoingD5ProductForwardOn N q₀) v) =
        ContinuousLinearMap.id ℝ (Model 4) ∧
    (mfderiv 𝓘(ℝ,Model 4) OutgoingNativeProductModel (outgoingD5ProductForwardOn N q₀) v).comp
      (mfderiv OutgoingNativeProductModel 𝓘(ℝ,Model 4) (outgoingD5ProductInverseOn N q₀)
        (outgoingD5ProductForwardOn N q₀ v)) = ContinuousLinearMap.id ℝ GG41Product.Model :=
  outgoingD5Product_tangent_inverse_of_rawTranslations N q₀
    (sameOutgoingD5_width x d n S hn anchor B)
    (sameOutgoingRawTranslation_D5_smooth x d n S hn anchor B hS) v

#print axioms sameOutgoingAcceptedDiffeomorph
#print axioms sameOutgoingAccepted_product_metric
#print axioms sameOutgoingD5Window
#print axioms sameOutgoingD5ProductDiffeomorph
#print axioms sameOutgoingD5Product_tangent_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
