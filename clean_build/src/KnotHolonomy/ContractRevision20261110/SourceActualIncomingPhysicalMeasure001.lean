import KnotHolonomy.ContractRevision20261110.SourceActualIncomingGlobalMetric001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallDensity001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallCover001

/-!
The actual incoming upstairs metric volume and its literal 1/nu normalized
pushforward, using the SAME internally constructed global incoming tensor.
Compact-preimage properness includes the axis and proves local finiteness
without treating the open ball as compact or assuming its total mass finite.
Physical matching and gluing to the same two-cap X are subsequent callers.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
open Set Function Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingPhysicalMeasure001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceChartMetricDensity
open KnotHolonomy.ContractRevision20261109.SourceCornerChartMeasure
open KnotHolonomy.ContractRevision20261109.SourceFiniteCoverQuotientMeasure
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingBallDensity001 SourceActualIncomingBallCover001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega)
  (hS : S.GeometryConditions) (hnu : 0 < nu)

local instance : LocallyCompactSpace incomingCapBall := incomingCapBall.isOpen.locallyCompactSpace

local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩

def incomingActualMetricVolume : Measure incomingCapBall :=
  incomingBallMetricVolume (incomingGlobalTensor x d S hnu)

def incomingActualPhysicalMeasure : Measure incomingCapBall :=
  normalizedCoverMeasure nu (incomingNativeBallMap nu) (incomingActualMetricVolume x d S hnu)

include hS in
theorem incomingActualMetricVolume_chart (p : incomingCapBall) :
    (incomingActualMetricVolume x d S hnu).restrict (chartAt E4 p).source =
      cornerChartMeasure (𝓡 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (incomingGlobalTensor x d S hnu) p :=
  incomingBallMetricVolume_chart_of_positive_smooth (incomingGlobalTensor x d S hnu)
    (incomingGlobalTensor_symmetric x d S hnu)
    (incomingGlobalTensor_positive x d S hnu)
    (incomingGlobalTensor_quadratic_smooth x d S hS hnu) p

include hS in
theorem incomingActualMetricVolume_compact_lt_top
    (K : Set incomingCapBall) (hK : IsCompact K) :
    incomingActualMetricVolume x d S hnu K < (⊤ : ℝ≥0∞) :=
  incomingBallMetricVolume_compact_lt_top (incomingGlobalTensor x d S hnu)
    ((chartMetricDensity_smooth (𝓡 4) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (incomingGlobalTensor x d S hnu) (incomingGlobalTensor_symmetric x d S hnu)
      (incomingGlobalTensor_positive x d S hnu)
      (incomingGlobalTensor_quadratic_smooth x d S hS hnu) incomingBallCenter).continuousOn) K hK

include hS in
theorem incomingActualMetricVolume_finiteOnCompacts :
    IsFiniteMeasureOnCompacts (incomingActualMetricVolume x d S hnu) := by
  constructor
  intro K hK
  exact incomingActualMetricVolume_compact_lt_top x d S hS hnu K hK

include hS in
theorem incomingActualMetricVolume_locallyFinite :
    IsLocallyFiniteMeasure (incomingActualMetricVolume x d S hnu) := by
  letI := incomingActualMetricVolume_finiteOnCompacts x d S hS hnu
  infer_instance

include hS in
theorem incomingActualMetricVolume_sigmaFinite :
    SigmaFinite (incomingActualMetricVolume x d S hnu) := by
  letI := incomingActualMetricVolume_locallyFinite x d S hS hnu
  infer_instance

include hS in
theorem incomingActualMetricVolume_deck (k : ℤ) :
    Measure.map (incomingMetricDeck nu k) (incomingActualMetricVolume x d S hnu) =
      incomingActualMetricVolume x d S hnu :=
  incomingBallMetricVolume_map_isometry (incomingGlobalTensor x d S hnu)
    (incomingMetricDeck nu k).toHomeomorph (incomingMetricDeck nu k).contMDiff
    (incomingGlobalTensor_deck_metric x d S hnu k)
    ((chartMetricDensity_smooth (𝓡 4) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (incomingGlobalTensor x d S hnu) (incomingGlobalTensor_symmetric x d S hnu)
      (incomingGlobalTensor_positive x d S hnu)
      (incomingGlobalTensor_quadratic_smooth x d S hS hnu) incomingBallCenter).continuousOn)

theorem incomingActualMetricVolume_divisor_zero :
    incomingActualMetricVolume x d S hnu incomingCapDivisor = 0 :=
  incomingBallMetricVolume_divisor_zero (incomingGlobalTensor x d S hnu)

theorem incomingActualPhysicalMeasure_divisor_zero :
    incomingActualPhysicalMeasure x d S hnu incomingCapDivisor = 0 :=
  incomingBallNormalizedMeasure_divisor_zero (incomingGlobalTensor x d S hnu) nu

theorem incomingActualPhysicalMeasure_scale :
    (nu : ℝ≥0∞) • incomingActualPhysicalMeasure x d S hnu =
      Measure.map (incomingNativeBallMap nu) (incomingActualMetricVolume x d S hnu) :=
  normalizedCoverMeasure_scale nu hnu (incomingNativeBallMap nu) (incomingActualMetricVolume x d S hnu)

theorem incomingActualPhysicalMeasure_lintegral_scale
    (f : incomingCapBall → ℝ≥0∞) (hf : Measurable f) :
    (nu : ℝ≥0∞) * (∫⁻ y, f y ∂incomingActualPhysicalMeasure x d S hnu) =
      ∫⁻ y, f (incomingNativeBallMap nu y) ∂incomingActualMetricVolume x d S hnu :=
  normalizedCoverMeasure_lintegral_scale nu hnu (incomingNativeBallMap nu)
    (incomingNativeBallMap nu).continuous.measurable (incomingActualMetricVolume x d S hnu) f hf

include hS in
theorem incomingActualPhysicalMeasure_compact_lt_top
    (K : Set incomingCapBall) (hK : IsCompact K) :
    incomingActualPhysicalMeasure x d S hnu K < (⊤ : ℝ≥0∞) := by
  rw [incomingActualPhysicalMeasure, normalizedCoverMeasure, Measure.smul_apply,
    Measure.map_apply (incomingNativeBallMap nu).continuous.measurable hK.isClosed.measurableSet]
  change (nu : ℝ≥0∞)⁻¹ * incomingActualMetricVolume x d S hnu
    (incomingNativeBallMap nu ⁻¹' K) < ⊤
  have hn0 : (nu : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hnu
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hn0))
    (incomingActualMetricVolume_compact_lt_top x d S hS hnu _
      (incomingNativeBallMap_preimage_isCompact nu K hK))

include hS in
theorem incomingActualPhysicalMeasure_finiteOnCompacts :
    IsFiniteMeasureOnCompacts (incomingActualPhysicalMeasure x d S hnu) := by
  constructor
  intro K hK
  exact incomingActualPhysicalMeasure_compact_lt_top x d S hS hnu K hK

include hS in
theorem incomingActualPhysicalMeasure_locallyFinite :
    IsLocallyFiniteMeasure (incomingActualPhysicalMeasure x d S hnu) := by
  letI := incomingActualPhysicalMeasure_finiteOnCompacts x d S hS hnu
  infer_instance

include hS in
theorem incomingActualPhysicalMeasure_sigmaFinite :
    SigmaFinite (incomingActualPhysicalMeasure x d S hnu) := by
  letI := incomingActualPhysicalMeasure_locallyFinite x d S hS hnu
  infer_instance

#print axioms incomingActualMetricVolume_chart
#print axioms incomingActualMetricVolume_deck
#print axioms incomingActualPhysicalMeasure_lintegral_scale
#print axioms incomingActualPhysicalMeasure_compact_lt_top
#print axioms incomingActualPhysicalMeasure_sigmaFinite
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingPhysicalMeasure001
