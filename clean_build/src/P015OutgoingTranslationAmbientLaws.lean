import P015OutgoingRawTranslationMetric
import P015OutgoingTranslationRegularLaws

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (β : ℝ) (hβb : β ≤ capAttachmentWidth x d) (c : ℝ)

def outgoingShiftRegularPoint (a : CapFilledCarrier x d n)
    (ha : a ∈ outgoingShiftCapOpen x d n hn β hβb c)
    (hr : a ∈ range (capCoverInclusion x d n)) :
    outgoingShiftRegularCapOpen x d n hn β hβb c :=
  ⟨a,ha,(outgoingShiftCapToFull x d n hn β hβb c ⟨a,ha⟩).property,
    (outgoingCap_regular_iff x d n a).mp hr⟩

theorem outgoingCapRawTranslationPartial_regular_contMDiffAt
    (a₀ : outgoingShiftCapOpen x d n hn β hβb c)
    (a : CapFilledCarrier x d n)
    (ha : a ∈ (outgoingCapRawTranslationPartial x d n hn β hβb c a₀).source)
    (hr : a ∈ range (capCoverInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffAt (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingCapRawTranslationPartial x d n hn β hβb c a₀) a := by
  letI := capFilledChartedSpace x d n hn
  rw [outgoingCapRawTranslationPartial_source] at ha
  let ar := outgoingShiftRegularPoint x d n hn β hβb c a ha hr
  exact contMDiffAt_subtype_iff.mp
    ((outgoingCapRawTranslationPartial_regular_smooth x d n hn β hβb c a₀) ar)

theorem outgoingCapRawTranslationPartial_symm_negative_germ
    (a₀ : outgoingShiftCapOpen x d n hn β hβb c)
    (a : CapFilledCarrier x d n)
    (ha : a ∈ (outgoingCapRawTranslationPartial x d n hn β hβb c a₀).target) :
    ((outgoingCapRawTranslationPartial x d n hn β hβb c a₀).symm :
      CapFilledCarrier x d n → CapFilledCarrier x d n) =ᶠ[𝓝 a]
    outgoingCapRawTranslationPartial x d n hn β hβb (-c)
      (outgoingCapRawTranslation x d n hn β hβb c a₀) := by
  rw [outgoingCapRawTranslationPartial_target] at ha
  filter_upwards [(outgoingShiftCapOpen x d n hn β hβb (-c)).isOpen.mem_nhds ha] with z hz
  exact outgoingCapRawTranslationPartial_symm_eq_negative x d n hn β hβb c a₀ ⟨z,hz⟩

theorem outgoingCapRawTranslationPartial_symm_regular_contMDiffAt
    (a₀ : outgoingShiftCapOpen x d n hn β hβb c)
    (a : CapFilledCarrier x d n)
    (ha : a ∈ (outgoingCapRawTranslationPartial x d n hn β hβb c a₀).target)
    (hr : a ∈ range (capCoverInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffAt (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingCapRawTranslationPartial x d n hn β hβb c a₀).symm a := by
  letI := capFilledChartedSpace x d n hn
  have ha' : a ∈ (outgoingCapRawTranslationPartial x d n hn β hβb (-c)
      (outgoingCapRawTranslation x d n hn β hβb c a₀)).source := by
    rw [outgoingCapRawTranslationPartial_source]
    rw [outgoingCapRawTranslationPartial_target] at ha
    exact ha
  exact (outgoingCapRawTranslationPartial_regular_contMDiffAt x d n hn β hβb (-c)
    (outgoingCapRawTranslation x d n hn β hβb c a₀) a ha' hr).congr_of_eventuallyEq
      (outgoingCapRawTranslationPartial_symm_negative_germ x d n hn β hβb c a₀ a ha)

/-- A literal local equality of cap maps preserves both actual derivative slots. -/
theorem outgoing_cap_metric_of_germ
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (f h : CapFilledCarrier x d n → CapFilledCarrier x d n)
    (a : CapFilledCarrier x d n) (u v : E4) (he : f =ᶠ[𝓝 a] h) :
    letI := capFilledChartedSpace x d n hn
    g (h a)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) h a u)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) h a v) = g a u v →
    g (f a)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) f a u)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) f a v) = g a u v := by
  letI := capFilledChartedSpace x d n hn
  intro hm
  have hD := he.mfderiv_eq (I := modelWithCornersEuclideanHalfSpace 4)
    (I' := modelWithCornersEuclideanHalfSpace 4)
  change mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) f a =
    mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) h a at hD
  have hp : (f a,mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) f a) =
      (h a,mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) h a) :=
    Prod.ext he.eq_of_nhds hD
  have hv := congrArg (fun p : CapFilledCarrier x d n × (E4 →L[ℝ] E4) =>
    g p.1 (p.2 u) (p.2 v)) hp
  exact hv.trans hm

variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
include hS

theorem outgoingCapRawTranslationPartial_regular_ambient_metric
    (a₀ : outgoingShiftCapOpen x d n hn B.gamma B.gamma_lt_width.le c)
    (a : CapFilledCarrier x d n)
    (ha : a ∈ (outgoingCapRawTranslationPartial x d n hn B.gamma B.gamma_lt_width.le c a₀).source)
    (hr : a ∈ range (capCoverInclusion x d n)) (u v : E4) :
    letI := capFilledChartedSpace x d n hn
    let e := outgoingCapRawTranslationPartial x d n hn B.gamma B.gamma_lt_width.le c a₀
    B.g (e a)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) e a u)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) e a v) =
      B.g a u v := by
  letI := capFilledChartedSpace x d n hn
  rw [outgoingCapRawTranslationPartial_source] at ha
  exact outgoingCapRawTranslationPartial_regular_metric_apply x d n S hn anchor B hS c a₀
    (outgoingShiftRegularPoint x d n hn B.gamma B.gamma_lt_width.le c a ha hr) u v

theorem outgoingCapRawTranslationPartial_symm_regular_ambient_metric
    (a₀ : outgoingShiftCapOpen x d n hn B.gamma B.gamma_lt_width.le c)
    (a : CapFilledCarrier x d n)
    (ha : a ∈ (outgoingCapRawTranslationPartial x d n hn B.gamma B.gamma_lt_width.le c a₀).target)
    (hr : a ∈ range (capCoverInclusion x d n)) (u v : E4) :
    letI := capFilledChartedSpace x d n hn
    let e := outgoingCapRawTranslationPartial x d n hn B.gamma B.gamma_lt_width.le c a₀
    B.g (e.symm a)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) e.symm a u)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) e.symm a v) =
      B.g a u v := by
  letI := capFilledChartedSpace x d n hn
  intro e
  have ha' : a ∈ (outgoingCapRawTranslationPartial x d n hn B.gamma B.gamma_lt_width.le (-c)
      (outgoingCapRawTranslation x d n hn B.gamma B.gamma_lt_width.le c a₀)).source := by
    rw [outgoingCapRawTranslationPartial_source]
    rw [outgoingCapRawTranslationPartial_target] at ha
    exact ha
  have hm := outgoingCapRawTranslationPartial_regular_ambient_metric x d n hn (-c) S anchor B hS
    (outgoingCapRawTranslation x d n hn B.gamma B.gamma_lt_width.le c a₀) a ha' hr u v
  have hg := outgoingCapRawTranslationPartial_symm_negative_germ x d n hn B.gamma B.gamma_lt_width.le c a₀ a ha
  exact outgoing_cap_metric_of_germ x d n hn B.g e.symm
    (outgoingCapRawTranslationPartial x d n hn B.gamma B.gamma_lt_width.le (-c)
      (outgoingCapRawTranslation x d n hn B.gamma B.gamma_lt_width.le c a₀)) a u v hg hm

#print axioms outgoingCapRawTranslationPartial_regular_ambient_metric
#print axioms outgoingCapRawTranslationPartial_symm_regular_ambient_metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
