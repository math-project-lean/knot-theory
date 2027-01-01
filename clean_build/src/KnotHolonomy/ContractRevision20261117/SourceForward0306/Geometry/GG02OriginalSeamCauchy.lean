import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02ActualBothSeamBoxDistances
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


theorem puncturedCost_sandwich (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    {c y z : Model 4} {r : ℝ} (hy : y∈Metric.ball c r) (hz : z∈Metric.ball c r)
    (oy : normalProjection y≠0) (oz : normalProjection z≠0) :
    0 ≤ sInf (actualPuncturedCosts c y z r (m(p))) ∧
    sInf (actualPuncturedCosts c y z r (m(p))) ≤ segmentMetricLength (m(p)) y z := by
  rw [← actualOriginalIntrinsicPiecewiseDistance x d S hS p oy oz]
  have h : segmentMetricLength (m(p)) y z ∈ fullCosts c y z r (m(p)) := by
    have he : ∃ v : ActualPiecewiseCurve c r (nativeSegment y z 0) (nativeSegment y z 1),
        v.length (m(p))=segmentMetricLength (m(p)) y z :=
      ⟨.single (nativeSegment y z) (fun _=>z-y) (fun t _=>nativeSegment_hasDerivAt y z t)
        continuousOn_const (nativeSegment_mem_ball c y z r hy hz),rfl⟩
    rwa [nativeSegment_initial,nativeSegment_terminal] at he
  have lb : ∀ b∈fullCosts c y z r (m(p)),0≤b := by
    rintro _ ⟨a,rfl⟩; exact a.length_nonneg _
  exact ⟨le_csInf ⟨_,h⟩ lb,csInf_le ⟨0,lb⟩ h⟩

theorem approachingSameOriginalPoint (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    {c a : Model 4} {r : ℝ} (ha : a∈Metric.closedBall c r) (u v : ℕ→Model 4)
    (hu : ∀i,u i∈Metric.ball c r) (hv : ∀i,v i∈Metric.ball c r)
    (ou : ∀i,normalProjection (u i)≠0) (ov : ∀i,normalProjection (v i)≠0)
    (lu : Tendsto u atTop (𝓝 a)) (lv : Tendsto v atTop (𝓝 a)) :
    Tendsto (fun i=>sInf (actualPuncturedCosts c (u i) (v i) r (m(p)))) atTop (𝓝 0) := by
  have cm := (actualCoverMetricTensor_contDiff n (S.metricData.surfaceMetrics p)
    (S.metricData.normalConnections p) (hS.metric.2.1.2.1 p)).continuous
  have cg : Continuous (fun z : Model 4 × Model 4=>(m(p)) z.1 z.2 z.2) :=
    (((cm.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)
  have L := segmentMetricLength_tendsto (m(p)) c r cg.continuousOn a a u v ha ha
    (fun i=>Metric.ball_subset_closedBall (hu i)) (fun i=>Metric.ball_subset_closedBall (hv i)) lu lv
  have zero : segmentMetricLength (m(p)) a a=0 := by
    simp [segmentMetricLength,coordinateMetricLength,coordinateMetricSpeed]
  rw [zero] at L
  exact squeeze_zero (fun i=>(puncturedCost_sandwich x d S hS p (hu i) (hv i) (ou i) (ov i)).1)
    (fun i=>(puncturedCost_sandwich x d S hS p (hu i) (hv i) (ou i) (ov i)).2) L
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.approachingSameOriginalPoint
