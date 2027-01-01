import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02OriginalSeamCauchy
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


/-- Full two-index equivalence, not just simultaneous pointwise comparison. -/
theorem samePoint_uniformTails (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    {c a : Model 4} {r : ℝ} (ha : a∈Metric.closedBall c r) (u v : ℕ→Model 4)
    (hu : ∀i,u i∈Metric.ball c r) (hv : ∀i,v i∈Metric.ball c r)
    (ou : ∀i,normalProjection (u i)≠0) (ov : ∀i,normalProjection (v i)≠0)
    (lu : Tendsto u atTop (𝓝 a)) (lv : Tendsto v atTop (𝓝 a)) :
    ∀ε : ℝ, 0<ε → ∃N : ℕ, ∀i≥N,∀j≥N,
      sInf (actualPuncturedCosts c (u i) (v j) r (m(p)))<ε := by
  intro ε he
  by_contra! h
  choose I hi J hj bad using h
  have lI : Tendsto I atTop atTop := tendsto_atTop_mono hi tendsto_id
  have lJ : Tendsto J atTop atTop := tendsto_atTop_mono hj tendsto_id
  have lim := approachingSameOriginalPoint x d S hS p ha (u ∘ I) (v ∘ J)
    (fun k=>hu _) (fun k=>hv _) (fun k=>ou _) (fun k=>ov _) (lu.comp lI) (lv.comp lJ)
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds he)).exists
  exact (not_lt_of_ge (bad k)) hk
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.samePoint_uniformTails
