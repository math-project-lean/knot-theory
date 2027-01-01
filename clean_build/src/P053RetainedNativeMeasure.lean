import P053RetainedNormalMeasure
import P053RetainedRegularMeasure
import P053RetainedDensityReadback

/-! Full original retained chart measure, including singular axes. The
same original physical measure is exactly the pushforward of the SAME
native Gram density divided by the original finite covering order. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 100000
open Set Function MeasureTheory
open scoped Topology ENNReal Manifold
namespace P053.RetainedMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261029.ActualNormalCoverDensity
open KnotHolonomy.ContractRevision20261109.SourceActualNormalQuotientMeasure
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

theorem singular_coordinateMeasure (s : Completion.Surface d) :
    ((volume : Measure (Model 4)).restrict
      (ASDGeometry.uniformizingSource S.completion n (S.atlas.charts s).chart)).withDensity
        (fun z => ENNReal.ofReal ((n : ℝ)⁻¹ *
          NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl s) z)) =
      actualNormalBaseMeasure S s := by
  have hD : IsOpen (ASDGeometry.uniformizingSource S.completion n (S.atlas.charts s).chart) :=
    originalNativeDomain_open S (Sum.inl s)
  have hf : (fun z : Model 4 => ENNReal.ofReal ((n : ℝ)⁻¹ *
      NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl s) z)) =
      (fun z => ENNReal.ofReal (actualNormalSurfaceDensity n (S.metricData.surfaceMetrics s) z)) :=
    funext (fun z => congrArg ENNReal.ofReal (singular_normalizedDensity S hS s z))
  exact (congrArg (fun f : Model 4 → ℝ≥0∞ =>
    ((volume : Measure (Model 4)).restrict
      (ASDGeometry.uniformizingSource S.completion n (S.atlas.charts s).chart)).withDensity f) hf).trans
    (restrict_withDensity (μ := (volume : Measure (Model 4))) hD.measurableSet
      (fun z => ENNReal.ofReal (actualNormalSurfaceDensity n (S.metricData.surfaceMetrics s) z))).symm

theorem regular_coordinateMeasure (a : ASDGeometry.Complement S.completion) :
    ((volume : Measure (Model 4)).restrict (originalRegularDomain S a)).withDensity
        (fun z => ENNReal.ofReal ((1 : ℝ)⁻¹ *
          NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inr a) z)) =
      ((volume : Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (originalChartDensity S a z))).restrict (originalRegularDomain S a) := by
  have hf : (fun z : Model 4 => ENNReal.ofReal ((1 : ℝ)⁻¹ *
      NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inr a) z)) =
      (fun z => ENNReal.ofReal (originalChartDensity S a z)) := by
    funext z
    apply congrArg ENNReal.ofReal
    exact ((congrArg (fun r : ℝ => r *
      NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inr a) z)
      (inv_one : (1 : ℝ)⁻¹ = 1)).trans (one_mul _)).trans (regular_metricDensity S hS a z)
  exact (congrArg (fun f : Model 4 → ℝ≥0∞ =>
    ((volume : Measure (Model 4)).restrict (originalRegularDomain S a)).withDensity f) hf).trans
    (restrict_withDensity (μ := (volume : Measure (Model 4)))
      (originalRegularDomain_open S a).measurableSet
      (fun z => ENNReal.ofReal (originalChartDensity S a z))).symm

theorem originalNativeChart_measure (i : (originalNativeAtlas S).Chart) :
    Measure.map ((originalNativeAtlas S).projection i)
      (((volume : Measure (Model 4)).restrict ((originalNativeAtlas S).domain i)).withDensity
        (fun z => ENNReal.ofReal ((((originalNativeAtlas S).order i : ℕ) : ℝ)⁻¹ *
          NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) i z))) =
      (originalFullMeasure S).restrict
        ((originalNativeAtlas S).projection i '' (originalNativeAtlas S).domain i) := by
  cases i with
  | inl s =>
    exact (congrArg
      (Measure.map (ASDGeometry.uniformizingMap S.completion n (S.atlas.charts s).chart))
      (singular_coordinateMeasure S hS s)).trans (normalBase_full_footprint S hS s)
  | inr a =>
    have horder : (((originalNativeAtlas S).order (Sum.inr a) : ℕ) : ℝ) = 1 := by
      change ((1 : ℕ) : ℝ) = 1
      exact Nat.cast_one
    have hf : (fun z : Model 4 => ENNReal.ofReal
        (((((originalNativeAtlas S).order (Sum.inr a) : ℕ) : ℝ))⁻¹ *
          NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inr a) z)) =
        (fun z => ENNReal.ofReal ((1 : ℝ)⁻¹ *
          NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inr a) z)) :=
      funext (fun z => congrArg (fun r : ℝ => ENNReal.ofReal (r⁻¹ *
        NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inr a) z)) horder)
    exact (congrArg (fun f : Model 4 → ℝ≥0∞ => Measure.map (originalRegularProjection S a)
      (((volume : Measure (Model 4)).restrict (originalRegularDomain S a)).withDensity f)) hf).trans
      ((congrArg (Measure.map (originalRegularProjection S a))
        (regular_coordinateMeasure S hS a)).trans (regular_full_map S hS a))

end P053.RetainedMeasure
#print axioms P053.RetainedMeasure.originalNativeChart_measure
