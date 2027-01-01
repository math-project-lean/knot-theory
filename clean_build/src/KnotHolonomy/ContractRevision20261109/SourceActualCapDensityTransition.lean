import KnotHolonomy.ContractRevision20261109.SourceActualCapMetricDensity
import KnotHolonomy.ContractRevision20261109.SourceChartDensityTransition

/-! Actual positive smooth chart densities of one and the SAME invariant
filled-cap metric, internally supplied from the original S geometry.
The complete projected boundary remains in one invariant matching open
set. The actual full half-space chart-transition Jacobian law and its nonzero determinant are supplied internally. A global measure remains separate. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapDensityTransition
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMatchedCollarMetric SourceCapMetricBoundaryCoverage
open SourceActualCapInvariantMetric SourceChartMetricDensity
open SourceActualCapMetricDensity SourceChartDensityTransition SourceMetricDensityPullback

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega) (hS : S.GeometryConditions)

include hS in
theorem exists_capInvariantMatchedMetric_density_transition (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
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
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  obtain ⟨g,hgs,hgp,hgq,hgd,hrho,W,hBW,hWU,hWD,hgW,hrhoW⟩ :=
    exists_capInvariantMatchedMetric_chart_densities x d n hn S hS k
  refine ⟨g,hgs,hgp,hgq,hgd,hrho,?_,W,hBW,hWU,hWD,hgW,hrhoW⟩
  intro p q z hp hq
  exact ⟨chartMetricDensity_transition (𝓡∂ 4) b g p q z hp hq,
    metricChartTransition_det_ne_zero (𝓡∂ 4) b g hgs hgp p q z hp hq⟩

#print axioms exists_capInvariantMatchedMetric_density_transition
end KnotHolonomy.ContractRevision20261109.SourceActualCapDensityTransition
