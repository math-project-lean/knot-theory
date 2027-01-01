import ExactR013Outgoing722SetMass
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff
open scoped ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hn : 0<n) (k : Circle)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
variable (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
    (tuple : ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)

open SourceCornerChartMeasure SourceChartMetricDensity SourceCornerChartImageMeasure SourceCornerChartNullMeasure
include tuple
theorem exactR013Outgoing725_smooth_density (p : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (∀ z∈(chartAt (EuclideanHalfSpace 4) p).target,0<chartMetricDensity (𝓡∂ 4) b g p z) ∧
    ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ (chartMetricDensity (𝓡∂ 4) b g p)
      (chartAt (EuclideanHalfSpace 4) p).target ∧
    (∀ f : CapFilledCarrier x d n→ℝ≥0∞,Measurable f →
      (∫⁻ z,f z ∂sigma.restrict (chartAt (EuclideanHalfSpace 4) p).source) =
      ∫⁻ w in cornerChartTarget (𝓡∂ 4) p,
        cornerChartDensity (𝓡∂ 4) b g p w * f (cornerChartPoint (𝓡∂ 4) p w) ∂volume) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have smooth := chartMetricDensity_smooth (𝓡∂ 4) b g tuple.1 tuple.2.1 tuple.2.2.1 p
  refine ⟨fun z hz=>chartMetricDensity_positive (𝓡∂ 4) b g tuple.1 tuple.2.1 p z hz,smooth,?_⟩
  intro f hf
  have localMeasure : sigma.restrict (chartAt (EuclideanHalfSpace 4) p).source =
      cornerChartMeasure (𝓡∂ 4) volume b g p := tuple.2.2.2.2.2.2.1 p
  rw [localMeasure]
  exact cornerChartMeasure_lintegral (𝓡∂ 4) volume b g p smooth.continuousOn f hf
#print axioms exactR013Outgoing725_smooth_density
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
