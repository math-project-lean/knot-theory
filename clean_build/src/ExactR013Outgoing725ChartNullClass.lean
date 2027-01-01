import Positive725DensityNull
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
theorem exactR013Outgoing725_chart_null_iff
    (p : CapFilledCarrier x d n) (B : Set (CapFilledCarrier x d n)) (hB : MeasurableSet B) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    sigma (B∩(chartAt (EuclideanHalfSpace 4) p).source)=0 ↔
      volume ((cornerChartPoint (𝓡∂ 4) p) ⁻¹' B ∩ cornerChartTarget (𝓡∂ 4) p)=0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let μ := (volume : Measure E4).restrict (cornerChartTarget (𝓡∂ 4) p)
  let f := cornerChartDensity (𝓡∂ 4) b g p
  have ht := cornerChartTarget_measurable (𝓡∂ 4) p
  have smooth := chartMetricDensity_smooth (𝓡∂ 4) b g tuple.1 tuple.2.1 tuple.2.2.1 p
  have hf : AEMeasurable f μ :=
    (cornerChartDensity_continuousOn (𝓡∂ 4) b g p smooth.continuousOn).aemeasurable ht
  have positive : ∀ᵐ w ∂μ,f w≠0 := by
    filter_upwards [ae_restrict_mem ht] with w hw
    rcases hw with ⟨z,hz,rfl⟩
    change ENNReal.ofReal (chartMetricDensity (𝓡∂ 4) b g p ((𝓡∂ 4).symm ((𝓡∂ 4) z)))≠0
    rw [ModelWithCorners.left_inv]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr
      (chartMetricDensity_positive (𝓡∂ 4) b g tuple.1 tuple.2.1 p z hz))
  have eq := congrArg (fun ν : Measure (CapFilledCarrier x d n)=>ν B) (tuple.2.2.2.2.2.2.1 p)
  have hi := (cornerChartPoint_aemeasurable (𝓡∂ 4) volume p).mono_ac
    (withDensity_absolutelyContinuous μ f)
  rw [Measure.restrict_apply hB,cornerChartMeasure,Measure.map_apply_of_aemeasurable hi hB] at eq
  rw [eq,positive725_density_null_iff μ f hf positive]
  rw [Measure.restrict_apply' ht]
#print axioms exactR013Outgoing725_chart_null_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
