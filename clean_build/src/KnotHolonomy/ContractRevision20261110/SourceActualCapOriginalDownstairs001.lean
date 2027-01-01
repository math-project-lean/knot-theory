import KnotHolonomy.ContractRevision20261110.SourceActualCapOriginalQuotient
import KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetricSmooth001

/-!
Extend the SAME original g/sigma/nu/W/V witness by its actual downstairs
metric and inverse-tangent pullback.  No second witness is chosen and all
original normalized measure and matching statements are retained.

This is an actual cap metric/measure output; global two-cap tensor glue,
physical H0 and the actual closed Dx remain subsequent constructions.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261110.SourceActualCapOriginalDownstairs001
open KnotHolonomy.ContractRevision20261109
open SourceActualCapBoundaryQuotient SourceActualCapGlobalOriginalMeasure
open SourceCapCommonCollarExtension SourceActualCapEvenlyCovered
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

open SourceActualCapCyclicCover SourceActualCapOriginalQuotient
open SourceActualCapProjectionMetric001 SourceActualCapProjectionMetricSmooth001

include hS in
theorem exists_original_same_tuple_downstairs_metric (k : Circle) :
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
      (∀ y : ClosedBall4, ∀ u v : TangentSpace (𝓡∂ 4) y,
        capDownstairsMetric x d n hn g y u v = capDownstairsMetric x d n hn g y v u) ∧
      (∀ y : ClosedBall4, y.val ∉ sourceCapDivisor x d →
        ∀ u : TangentSpace (𝓡∂ 4) y, u ≠ 0 → 0 < capDownstairsMetric x d n hn g y u u) ∧
      ContMDiffOn (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡∂ 4) ClosedBall4 => capDownstairsMetric x d n hn g z.proj z.2 z.2)
        {z | z.proj ∈ capPuncturedBallOpen x d} ∧
      (∀ e : CapCyclicComplementCover x d n,
        ∀ u v : TangentSpace (𝓡∂ 4) (capCoverInclusion x d n e),
        capDownstairsMetric x d n hn g (capBranchedProjection x d n (capCoverInclusion x d n e))
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) (capCoverInclusion x d n e) u)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) (capCoverInclusion x d n e) v) =
          g (capCoverInclusion x d n e) u v) ∧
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
        (∀ p:CapFilledCarrier x d n,∀ z∈(chartAt (EuclideanHalfSpace 4) p).target,
          (chartAt (EuclideanHalfSpace 4) p).symm z∈W→
          chartMetricDensity (𝓡∂ 4) b g p z=
          chartMetricDensity (𝓡∂ 4) b (capMatchedCollarTensor x d n hn S k) p z ) ∧
        ∀ B : Set ClosedBall4,MeasurableSet B →
          B⊆(V : Set ClosedBall4) →
          ν B=S.measure (capExtendedSpherePhysical x d n hn S k ''
            (capBranchedProjection x d n ⁻¹' (B∩capPuncturedBallOpen x d))) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : MeasurableSpace (CapFilledCarrier x d n) := borel (CapFilledCarrier x d n)
  letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
  obtain ⟨g,hgs,hgp,hgq,hgd,hrho,htr,hInt,σ,hfinite,haxis,hboundary,hstrict,hdeck,hσ,hunique,
    ν,hν,hνfinite,hdivisor,hnuBoundary,hscale,hνInt,W,V,hBW,hWU,hWD,hBV,hVW,hgW,hrhoW,hBorel⟩ :=
    exists_capInvariantMatchedMetric_original_quotient x d n hn S hS k
  exact ⟨g,hgs,hgp,hgq,hgd,
    capDownstairsMetric_symmetric x d n hn g hgs,
    capDownstairsMetric_positive x d n hn g hgp,
    capDownstairsMetric_quadratic_smooth x d n hn g hgd hgq,
    capDownstairsMetric_actual_pullback x d n hn g hgd,
    hrho,htr,hInt,σ,hfinite,haxis,hboundary,hstrict,hdeck,hσ,hunique,
    ν,hν,hνfinite,hdivisor,hnuBoundary,hscale,hνInt,W,V,hBW,hWU,hWD,hBV,hVW,hgW,hrhoW,hBorel⟩

#print axioms exists_original_same_tuple_downstairs_metric
end KnotHolonomy.ContractRevision20261110.SourceActualCapOriginalDownstairs001
