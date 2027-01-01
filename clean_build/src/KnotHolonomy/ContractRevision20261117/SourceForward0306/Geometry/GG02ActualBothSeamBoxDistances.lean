import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02OriginalIntrinsicPiecewiseDistance
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02ActualOriginalPulledPath
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)

set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)


open GG25Canonical MeasureTheory

open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap
local notation "chart(" p ")" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001


theorem closedBall_inside_seamBox (a : axisPlane) {r : ℝ} (hr : 0<r) :
    ∃ e : ℝ,0<e ∧ Metric.closedBall a.val e ⊆ {z | boxFits a r z} := by
  obtain ⟨t,ht,h⟩ := Metric.mem_nhds_iff.mp ((boxFits_open a r).mem_nhds (boxFits_center a hr))
  exact ⟨t/2,half_pos ht,(Metric.closedBall_subset_ball (half_lt_self ht)).trans h⟩

theorem incomingActualBoxDistance (hn : 0<n) (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (p : Completion.Surface d.disk) (a : axisPlane) (ha : a.val∈(chart(p)).chart.source)
    (hp : (chart(p)).chart a.val∈range (originalCollarAmbient x d S.completion false)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,∃ e : ℝ,0<e ∧
    (∀ z∈Metric.closedBall a.val e,normalProjection z≠0 →
      ∃ w : punctBox (a:=a) (R:=r),origPunctPos w=z ∧
        originalCollarAmbient x d S.completion false (E w).val.val.1=uniformizingMap S.completion n (chart(p)) z) ∧
    ∀ z∈Metric.ball a.val e,∀ y∈Metric.ball a.val e,normalProjection z≠0 → normalProjection y≠0 →
      sInf (fullCosts a.val z y e (m(p)))=sInf (actualPuncturedCosts a.val z y e (m(p))) := by
  let D := GG01Data.ofActual x d n hn S hS hPositive
  obtain ⟨r,hr,U,hU,E,base,_,_,_⟩ := D.incoming p a ha hp
  obtain ⟨e,he,small⟩ := closedBall_inside_seamBox a hr
  refine ⟨r,hr,U,hU,E,e,he,?_,fun z _ y _ hz hy=>actualOriginalIntrinsicPiecewiseDistance x d S hS p hz hy⟩
  intro z hz off
  have h := small hz
  let w : punctBox (a:=a) (R:=r) := (⟨(boxSplit z).1,h.1⟩,⟨(boxSplit z).2,off,h.2⟩)
  have ew : origPunctPos w=z := boxJoin_split _
  exact ⟨w,ew,(base w).2.2.trans (congrArg _ ew)⟩

theorem outgoingActualBoxDistance (hn : 0<n) (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (p : Completion.Surface d.disk) (a : axisPlane) (ha : a.val∈(chart(p)).chart.source)
    (hp : (chart(p)).chart a.val∈range (originalCollarAmbient x d S.completion true)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,∃ e : ℝ,0<e ∧
    (∀ z∈Metric.closedBall a.val e,normalProjection z≠0 →
      ∃ w : punctBox (a:=a) (R:=r),origPunctPos w=z ∧
        originalCollarAmbient x d S.completion true (E w).val.val.1=uniformizingMap S.completion n (chart(p)) z) ∧
    ∀ z∈Metric.ball a.val e,∀ y∈Metric.ball a.val e,normalProjection z≠0 → normalProjection y≠0 →
      sInf (fullCosts a.val z y e (m(p)))=sInf (actualPuncturedCosts a.val z y e (m(p))) := by
  let D := GG01Data.ofActual x d n hn S hS hPositive
  obtain ⟨r,hr,U,hU,E,base,_,_,_⟩ := D.outgoing p a ha hp
  obtain ⟨e,he,small⟩ := closedBall_inside_seamBox a hr
  refine ⟨r,hr,U,hU,E,e,he,?_,fun z _ y _ hz hy=>actualOriginalIntrinsicPiecewiseDistance x d S hS p hz hy⟩
  intro z hz off
  have h := small hz
  let w : punctBox (a:=a) (R:=r) := (⟨(boxSplit z).1,h.1⟩,⟨(boxSplit z).2,off,h.2⟩)
  have ew : origPunctPos w=z := boxJoin_split _
  exact ⟨w,ew,(base w).2.2.trans (congrArg _ ew)⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.incomingActualBoxDistance
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.outgoingActualBoxDistance
