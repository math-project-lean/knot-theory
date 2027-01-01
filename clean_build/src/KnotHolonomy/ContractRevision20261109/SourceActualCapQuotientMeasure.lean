import KnotHolonomy.ContractRevision20261109.SourceActualCapDeckMeasure
import KnotHolonomy.ContractRevision20261109.SourceFiniteCoverQuotientMeasure

/-! Actual positive smooth chart densities of one and the SAME invariant
filled-cap metric, internally supplied from the original S geometry.
The complete projected boundary remains in one invariant matching open
set. The actual full half-space density integrals agree on every original chart overlap. The same metric now supplies an actual global Borel measure with exact chart restrictions. The identical measure is finite and is uniquely determined by all of these original chart restrictions. The SAME positive deck preserves this SAME metric measure by the actual full-corner density Jacobian. The literal normalized 1/n pushforward to the SAME ball is finite and has the exact integral normalization. Original-S measure readback and analytic cores remain separate. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapQuotientMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMatchedCollarMetric SourceCapMetricBoundaryCoverage
open SourceActualCapInvariantMetric SourceChartMetricDensity
open SourceActualCapMetricDensity SourceChartDensityTransition SourceMetricDensityPullback
open SourceActualCapDensityTransition SourceActualCapDensityIntegration
open SourceCornerChartOverlap SourceCornerDensityChangeVariables SourceCornerChartMeasure
open SourceCapFilledHausdorff SourceCapFilledCompact SourceGlobalMetricMeasureIsometry
open SourceActualCapFiniteMeasure SourceCapFilledDeckPeriod
open SourceActualCapGlobalMeasure SourceActualCapDeckMeasure
open SourceFiniteCoverQuotientMeasure SourceCapBranchedTopology
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega) (hS : S.GeometryConditions)

include hS in
theorem exists_capInvariantMatchedMetric_quotient_measure (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    letI : MeasurableSpace (CapFilledCarrier x d n) := borel (CapFilledCarrier x d n)
    letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
    let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    ∃ g : ∀ z : CapFilledCarrier x d n,
        TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ,
      (∀ z,∀ u v:TangentSpace (𝓡∂ 4) z,g z u v=g z v u) ∧
      (∀ z,∀ u:TangentSpace (𝓡∂ 4) z,u≠0→0<g z u u) ∧
      ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
        (fun z:TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) ∧
      (∀ z,∀ u v:TangentSpace (𝓡∂ 4) z,
        g (capFilledPositiveDeck x d n z)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z u)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z v)=g z u v) ∧
      (∀ p:CapFilledCarrier x d n,
        (∀ z∈(chartAt (EuclideanHalfSpace 4) p).target,0<chartMetricDensity (𝓡∂ 4) b g p z) ∧
        ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ (chartMetricDensity (𝓡∂ 4) b g p)
          (chartAt (EuclideanHalfSpace 4) p).target) ∧
      (∀ p q : CapFilledCarrier x d n, ∀ z : EuclideanHalfSpace 4,
        z∈(chartAt (EuclideanHalfSpace 4) p).target →
        (chartAt (EuclideanHalfSpace 4) p).symm z∈(chartAt (EuclideanHalfSpace 4) q).source →
        (chartMetricDensity (𝓡∂ 4) b g p z=
          |(metricBasisMatrix b (mfderiv (𝓡∂ 4) (𝓡∂ 4) (metricChartTransition p q) z)).det| *
            chartMetricDensity (𝓡∂ 4) b g q (metricChartTransition p q z)) ∧
        (metricBasisMatrix b (mfderiv (𝓡∂ 4) (𝓡∂ 4) (metricChartTransition p q) z)).det≠0) ∧
      (∀ p q : CapFilledCarrier x d n, ∀ f : CapFilledCarrier x d n → ℝ≥0∞,
        (∫⁻ w in cornerChartDomain (𝓡∂ 4) q p,
          ENNReal.ofReal (chartMetricDensity (𝓡∂ 4) b g q ((𝓡∂ 4).symm w)) *
            f ((chartAt (EuclideanHalfSpace 4) q).symm ((𝓡∂ 4).symm w)))=
        ∫⁻ w in cornerChartDomain (𝓡∂ 4) p q,
          ENNReal.ofReal (chartMetricDensity (𝓡∂ 4) b g p ((𝓡∂ 4).symm w)) *
            f ((chartAt (EuclideanHalfSpace 4) p).symm ((𝓡∂ 4).symm w))) ∧
      ∃ σ : Measure (CapFilledCarrier x d n),
        IsFiniteMeasure σ ∧
        (Measure.map (capFilledPositiveDeck x d n) σ=σ) ∧
        (∀ p : CapFilledCarrier x d n,
          σ.restrict (chartAt (EuclideanHalfSpace 4) p).source=
            cornerChartMeasure (𝓡∂ 4) volume b g p) ∧
        (∀ τ : Measure (CapFilledCarrier x d n),
          (∀ p : CapFilledCarrier x d n,
            τ.restrict (chartAt (EuclideanHalfSpace 4) p).source=
              cornerChartMeasure (𝓡∂ 4) volume b g p) → τ=σ) ∧
      ∃ ν : Measure ClosedBall4,
        ν=normalizedCoverMeasure n (capBranchedProjection x d n) σ ∧
        IsFiniteMeasure ν ∧
        (n : ℝ≥0∞) • ν=Measure.map (capBranchedProjection x d n) σ ∧
        (∀ f : ClosedBall4 → ℝ≥0∞, Measurable f →
          (n : ℝ≥0∞) * (∫⁻ y,f y ∂ν)=∫⁻ z,f (capBranchedProjection x d n z) ∂σ) ∧
      ∃ W : TopologicalSpace.Opens (CapFilledCarrier x d n),
        capProjectedBoundary x d n⊆W ∧ (W : Set (CapFilledCarrier x d n))⊆capMatchedCollarOpen x d n hn ∧
        (∀ z,capFilledPositiveDeck x d n z∈W↔z∈W) ∧
        (∀ z∈W,g z=capMatchedCollarTensor x d n hn S k z) ∧
        ∀ p:CapFilledCarrier x d n,∀ z∈(chartAt (EuclideanHalfSpace 4) p).target,
          (chartAt (EuclideanHalfSpace 4) p).symm z∈W→
          chartMetricDensity (𝓡∂ 4) b g p z=
          chartMetricDensity (𝓡∂ 4) b (capMatchedCollarTensor x d n hn S k) p z := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : MeasurableSpace (CapFilledCarrier x d n) := borel (CapFilledCarrier x d n)
  letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
  letI := capFilled_t2Space x d n
  letI := capFilled_compactSpace x d n hn
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  obtain ⟨g,hgs,hgp,hgq,hgd,hrho,htr,hInt,σ,hfinite,hdeck,hσ,hunique,W,hBW,hWU,hWD,hgW,hrhoW⟩ :=
    exists_capInvariantMatchedMetric_finite_deck_measure x d n hn S hS k
  letI := hfinite
  have hπ : Measurable (capBranchedProjection x d n) :=
    (capBranchedProjection_continuous x d n).measurable
  refine ⟨g,hgs,hgp,hgq,hgd,hrho,htr,hInt,σ,hfinite,hdeck,hσ,hunique,
    normalizedCoverMeasure n (capBranchedProjection x d n) σ,rfl,
    normalizedCoverMeasure_finite n hn _ σ,normalizedCoverMeasure_scale n hn _ σ,?_,
    W,hBW,hWU,hWD,hgW,hrhoW⟩
  intro f hf
  exact normalizedCoverMeasure_lintegral_scale n hn _ hπ σ f hf

#print axioms exists_capInvariantMatchedMetric_quotient_measure
end KnotHolonomy.ContractRevision20261109.SourceActualCapQuotientMeasure
