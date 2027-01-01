import P015OutgoingBoundaryOriginalMetric
import P015OutgoingAcceptedLiftMetric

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
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open KnotHolonomy.ContractRevision20261020 NativeProductEndSmoothOneForm
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG41OutgoingRegularMetric
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (β : ℝ) (hβ : β ≤ capAttachmentWidth x d)

def outgoingAcceptedRegularParameter
    (z : outgoingRegularBoundaryOpen x d n × outgoingSmallTime β) :
    UnitS3 × capAttachmentTimeOpen x d :=
  (z.1.val.val.2,outgoingSmallTimeToAttachment x d β hβ z.2)

def outgoingAcceptedRegularCap
    (z : outgoingRegularBoundaryOpen x d n × outgoingSmallTime β) : CapFilledCarrier x d n :=
  (outgoingFullProductMap x d n
    (z.1.val,outgoingSmallTimeToAttachment x d β hβ z.2)).val.2

theorem outgoingAcceptedRegularParameter_regular
    (z : outgoingRegularBoundaryOpen x d n × outgoingSmallTime β) :
    (outgoingAcceptedRegularParameter x d n β hβ z).1 ∉ range d.representative := z.1.property

theorem outgoingAcceptedRegularParameter_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞
      (outgoingAcceptedRegularParameter x d n β hβ) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact (outgoingRegularBoundaryPhysical_smooth x d n hn).prodMap
    (outgoingSmallTimeToAttachment_smooth x d β hβ)

theorem outgoingAcceptedRegularCap_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := capFilledChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel (𝓡∂ 4) ∞
      (outgoingAcceptedRegularCap x d n β hβ) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  exact (outgoingFullProductCap_regular_smooth x d n hn).comp
    (contMDiff_id.prodMap (outgoingSmallTimeToAttachment_smooth x d β hβ))

theorem outgoingAcceptedRegularCap_physical
    (z : outgoingRegularBoundaryOpen x d n × outgoingSmallTime β) :
    capBranchedProjection x d n (outgoingAcceptedRegularCap x d n β hβ z) =
      actualOutgoingClosedBallPoint x d
        (outgoingAcceptedOrdinaryPoint x d (outgoingAcceptedRegularParameter x d n β hβ)
          (outgoingAcceptedRegularParameter_regular x d n β hβ) z) := by
  apply Subtype.ext
  change (capBranchedProjection x d n
    (outgoingFullProductMap x d n (z.1.val,outgoingSmallTimeToAttachment x d β hβ z.2)).val.2).val = _
  rw [(outgoingFullProductMap x d n (z.1.val,outgoingSmallTimeToAttachment x d β hβ z.2)).property,
    outgoingFullProductMap_parameter]
  rfl

universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
variable (B : GG41OriginalSelection x d n S hn anchor)

/-- The actual all-sheet regular cap product has the unchanged original physical
metric on the entire accepted time interval. No auxiliary matching width occurs. -/
theorem outgoingAcceptedRegularCap_original_metric :
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := capFilledChartedSpace x d n hn
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    smoothTensorPullback OutgoingNativeProductModel (𝓡∂ 4)
      (outgoingAcceptedRegularCap x d n B.gamma B.gamma_lt_width.le) B.g =
      smoothTensorPullback OutgoingNativeProductModel (𝓡 4)
        (nativeProductEndPoint S.completion true ∘
          outgoingOriginalEndParameter x d
            (outgoingAcceptedRegularParameter x d n B.gamma B.gamma_lt_width.le)
            (outgoingAcceptedRegularParameter_regular x d n B.gamma B.gamma_lt_width.le))
        S.metricData.metric.tensor := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := outgoingAcceptedRegularParameter x d n B.gamma B.gamma_lt_width.le
  let hr := outgoingAcceptedRegularParameter_regular x d n B.gamma B.gamma_lt_width.le
  have hp := outgoingAcceptedRegularParameter_smooth x d n hn B.gamma B.gamma_lt_width.le
  have hb : ∀ z, (p z).2.val < B.gamma := fun z => z.2.property.2
  have hL := outgoingRegularLift_ordinary_metric x d n hn OutgoingNativeProductModel p hr B.g
    (outgoingAcceptedRegularCap x d n B.gamma B.gamma_lt_width.le)
    (outgoingAcceptedRegularCap_physical x d n B.gamma B.gamma_lt_width.le)
    hp (outgoingAcceptedRegularCap_smooth x d n hn B.gamma B.gamma_lt_width.le)
    B.physical.2.2.2.1
  have hO := outgoingAcceptedOrdinary_metric x d OutgoingNativeProductModel p hr S hn B.gamma B.g
    hb hp B.gX B.restrictions
  rw [outgoingAcceptedRetainedPoint_original x d p hr S B.gamma hb] at hO
  exact hL.trans hO

#print axioms outgoingAcceptedRegularCap_original_metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
