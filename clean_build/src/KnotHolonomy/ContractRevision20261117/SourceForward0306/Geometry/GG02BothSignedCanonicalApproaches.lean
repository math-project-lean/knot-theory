import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02SamePointUniformTails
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


theorem existsRegularApproach {a : Model 4} {e : ℝ} (he : 0<e) :
    ∃ u : ℕ→Model 4, (∀i,u i∈Metric.ball a e) ∧ (∀i,normalProjection (u i)≠0) ∧
      Tendsto u atTop (𝓝 a) := by
  obtain ⟨f,hf,lf⟩ := mem_closure_iff_seq_limit.mp (actualNormalComplement_dense a)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lf.eventually (Metric.ball_mem_nhds a he))
  refine ⟨fun i=>f (max N i),fun i=>hN _ (le_max_left ..),fun i=>hf _,?_⟩
  exact lf.comp (tendsto_atTop_mono (fun i=>le_max_right N i) tendsto_id)
theorem incomingActualBoxDistanceCanonicalApproach (hn : 0<n) (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (p : Completion.Surface d.disk) (a : axisPlane) (ha : a.val∈(chart(p)).chart.source)
    (hp : (chart(p)).chart a.val∈range (originalCollarAmbient x d S.completion false)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,∃ e : ℝ,0<e ∧
    ∃ w : ℕ→punctBox (a:=a) (R:=r), Tendsto (fun i=>origPunctPos (w i)) atTop (𝓝 a.val) ∧
    (∀i,originalCollarAmbient x d S.completion false (E (w i)).val.val.1=uniformizingMap S.completion n (chart(p)) (origPunctPos (w i))) ∧
    ∀ v : ℕ→Model 4,(∀i,v i∈Metric.ball a.val e) → (∀i,normalProjection (v i)≠0) →
      Tendsto v atTop (𝓝 a.val) → ∀ε : ℝ,0<ε → ∃N : ℕ,∀i≥N,∀j≥N,
        sInf (actualPuncturedCosts a.val (origPunctPos (w i)) (v j) e (m(p)))<ε := by
  obtain ⟨r,hr,U,hU,E,e,he,post,_⟩ := incomingActualBoxDistance x d S hn hS hPositive p a ha hp
  obtain ⟨u,hu,ou,lu⟩ := existsRegularApproach (a:=a.val) he
  choose w hw hpw using fun i=>post (u i) (Metric.ball_subset_closedBall (hu i)) (ou i)
  refine ⟨r,hr,U,hU,E,e,he,w,?_,?_,?_⟩
  · simpa only [hw] using lu
  · intro i; simpa only [hw] using hpw i
  · intro v hv ov lv; simpa only [hw] using samePoint_uniformTails x d S hS p
      (Metric.mem_closedBall_self he.le) u v hu hv ou ov lu lv
theorem outgoingActualBoxDistanceCanonicalApproach (hn : 0<n) (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (p : Completion.Surface d.disk) (a : axisPlane) (ha : a.val∈(chart(p)).chart.source)
    (hp : (chart(p)).chart a.val∈range (originalCollarAmbient x d S.completion true)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,∃ e : ℝ,0<e ∧
    ∃ w : ℕ→punctBox (a:=a) (R:=r), Tendsto (fun i=>origPunctPos (w i)) atTop (𝓝 a.val) ∧
    (∀i,originalCollarAmbient x d S.completion true (E (w i)).val.val.1=uniformizingMap S.completion n (chart(p)) (origPunctPos (w i))) ∧
    ∀ v : ℕ→Model 4,(∀i,v i∈Metric.ball a.val e) → (∀i,normalProjection (v i)≠0) →
      Tendsto v atTop (𝓝 a.val) → ∀ε : ℝ,0<ε → ∃N : ℕ,∀i≥N,∀j≥N,
        sInf (actualPuncturedCosts a.val (origPunctPos (w i)) (v j) e (m(p)))<ε := by
  obtain ⟨r,hr,U,hU,E,e,he,post,_⟩ := outgoingActualBoxDistance x d S hn hS hPositive p a ha hp
  obtain ⟨u,hu,ou,lu⟩ := existsRegularApproach (a:=a.val) he
  choose w hw hpw using fun i=>post (u i) (Metric.ball_subset_closedBall (hu i)) (ou i)
  refine ⟨r,hr,U,hU,E,e,he,w,?_,?_,?_⟩
  · simpa only [hw] using lu
  · intro i; simpa only [hw] using hpw i
  · intro v hv ov lv; simpa only [hw] using samePoint_uniformTails x d S hS p
      (Metric.mem_closedBall_self he.le) u v hu hv ou ov lu lv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.incomingActualBoxDistanceCanonicalApproach
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.outgoingActualBoxDistanceCanonicalApproach
