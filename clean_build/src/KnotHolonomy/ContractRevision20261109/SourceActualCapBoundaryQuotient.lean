import KnotHolonomy.ContractRevision20261109.SourceCapPhysicalBoundaryMeasure
import KnotHolonomy.ContractRevision20261109.SourceActualCapNullQuotient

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
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryQuotient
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
open SourceActualCapQuotientMeasure SourceCapProjectionMatchingNeighborhood
open SourceFiniteCoverQuotientMeasure SourceCapBranchedTopology
open SourceCapBranchMeasure SourceCapPhysicalBoundaryMeasure
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega) (hS : S.GeometryConditions)

include hS in
theorem exists_capInvariantMatchedMetric_boundary_quotient (k : Circle) :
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
        σ (range (capBranchInclusion x d n))=0 ∧
        σ (capProjectedBoundary x d n)=0 ∧
        (∀ᵐ z∂σ,‖(capBranchedProjection x d n z).val‖<1) ∧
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
        ν {y : ClosedBall4 | y.val∈sourceCapDivisor x d}=0 ∧
        ν {y : ClosedBall4 | ‖y.val‖=1}=0 ∧
        (n : ℝ≥0∞) • ν=Measure.map (capBranchedProjection x d n) σ ∧
        (∀ f : ClosedBall4 → ℝ≥0∞, Measurable f →
          (n : ℝ≥0∞) * (∫⁻ y,f y ∂ν)=∫⁻ z,f (capBranchedProjection x d n z) ∂σ) ∧
      ∃ W : TopologicalSpace.Opens (CapFilledCarrier x d n),
      ∃ V : TopologicalSpace.Opens ClosedBall4,
        capProjectedBoundary x d n⊆W ∧ (W : Set (CapFilledCarrier x d n))⊆capMatchedCollarOpen x d n hn ∧
        (∀ z,capFilledPositiveDeck x d n z∈W↔z∈W) ∧
        (∀ y : ClosedBall4,‖y.val‖=1→y∈V) ∧
        (capBranchedProjection x d n ⁻¹' (V : Set ClosedBall4)⊆W) ∧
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
  obtain ⟨g,hgs,hgp,hgq,hgd,hrho,htr,hInt,σ,hfinite,haxis,hdeck,hσ,hunique,
    ν,hν,hνfinite,hdivisor,hscale,hνInt,W,V,hBW,hWU,hWD,hBV,hVW,hgW,hrhoW⟩ :=
    SourceActualCapNullQuotient.exists_capInvariantMatchedMetric_null_quotient
      x d n hn S hS k
  have hboundary : σ (capProjectedBoundary x d n)=0 :=
    capProjectedBoundaryMeasure_zero x d n hn g σ hσ
  have hnuBoundary : ν {y : ClosedBall4 | ‖y.val‖=1}=0 := by
    rw [hν]
    exact normalizedCapMeasure_boundary_zero x d n σ hboundary
  exact ⟨g,hgs,hgp,hgq,hgd,hrho,htr,hInt,σ,hfinite,haxis,hboundary,
    capNorm_strict_ae_of_boundary_null x d n σ hboundary,hdeck,hσ,hunique,
    ν,hν,hνfinite,hdivisor,hnuBoundary,hscale,hνInt,W,V,hBW,hWU,hWD,hBV,hVW,hgW,hrhoW⟩

#print axioms exists_capInvariantMatchedMetric_boundary_quotient
end KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryQuotient
