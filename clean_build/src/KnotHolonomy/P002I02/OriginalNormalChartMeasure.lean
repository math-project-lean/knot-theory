import KnotHolonomy.P002I02.OriginalAxisMeasure

/-!
Exact transport of the ORIGINAL full physical measure through the ORIGINAL
adapted normal chart. These are readback identities, not an assumed density
formula or a claim of full-axis local finiteness.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory Manifold
open scoped Topology ENNReal Manifold

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace

/-- Coordinate transport of the literal original measure, with no density input. -/
def originalNormalCoordinateMeasure (s : Completion.Surface d) : Measure (Model 4) :=
  Measure.map (S.metricData.normalCharts s).chart.symm
    ((originalFullMeasure S).restrict (S.metricData.normalCharts s).chart.target)

theorem originalNormalInverse_aemeasurable (s : Completion.Surface d) :
    AEMeasurable (S.metricData.normalCharts s).chart.symm
      ((originalFullMeasure S).restrict (S.metricData.normalCharts s).chart.target) :=
  (S.metricData.normalCharts s).chart.continuousOn_symm.aemeasurable
    (S.metricData.normalCharts s).chart.open_target.measurableSet

theorem originalNormalCoordinateMeasure_apply (s : Completion.Surface d)
    (k : Set (Model 4)) (hk : MeasurableSet k) :
    originalNormalCoordinateMeasure S s k = originalFullMeasure S
      ((S.metricData.normalCharts s).chart.symm ⁻¹' k ∩
        (S.metricData.normalCharts s).chart.target) := by
  rw [originalNormalCoordinateMeasure,
    Measure.map_apply_of_aemeasurable (originalNormalInverse_aemeasurable S s) hk,
    Measure.restrict_apply' (S.metricData.normalCharts s).chart.open_target.measurableSet]

/-- Every coordinate-set mass is read back from the original ambient measure. -/
theorem originalNormalCoordinateMeasure_image (s : Completion.Surface d)
    (k : Set (Model 4)) (hk : MeasurableSet k)
    (hsub : k ⊆ (S.metricData.normalCharts s).chart.source) :
    originalNormalCoordinateMeasure S s k =
      originalFullMeasure S ((S.metricData.normalCharts s).chart '' k) := by
  rw [originalNormalCoordinateMeasure_apply S s k hk]
  congr 1
  ext q
  constructor
  · rintro ⟨hkq, htq⟩
    exact ⟨(S.metricData.normalCharts s).chart.symm q, hkq,
      (S.metricData.normalCharts s).chart.right_inv htq⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, (S.metricData.normalCharts s).chart.map_source (hsub hz)⟩
    change (S.metricData.normalCharts s).chart.symm ((S.metricData.normalCharts s).chart z) ∈ k
    rwa [(S.metricData.normalCharts s).chart.left_inv (hsub hz)]

theorem originalNormalCoordinateMeasure_ae_source (s : Completion.Surface d) :
    ∀ᵐ z ∂originalNormalCoordinateMeasure S s,
      z ∈ (S.metricData.normalCharts s).chart.source := by
  apply (ae_map_iff (originalNormalInverse_aemeasurable S s)
    (S.metricData.normalCharts s).chart.open_source.measurableSet).mpr
  filter_upwards [ae_restrict_mem (S.metricData.normalCharts s).chart.open_target.measurableSet]
    with q hq
  exact (S.metricData.normalCharts s).chart.map_target hq

theorem originalNormalChart_aemeasurable (s : Completion.Surface d) :
    AEMeasurable (S.metricData.normalCharts s).chart (originalNormalCoordinateMeasure S s) := by
  have h := (S.metricData.normalCharts s).chart.continuousOn.aemeasurable
    (μ := originalNormalCoordinateMeasure S s)
    (S.metricData.normalCharts s).chart.open_source.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem (originalNormalCoordinateMeasure_ae_source S s)] at h

/-- Returning through the SAME chart recovers the SAME original restricted measure. -/
theorem originalNormalCoordinateMeasure_readback (s : Completion.Surface d) :
    Measure.map (S.metricData.normalCharts s).chart (originalNormalCoordinateMeasure S s) =
      (originalFullMeasure S).restrict (S.metricData.normalCharts s).chart.target := by
  rw [originalNormalCoordinateMeasure,
    AEMeasurable.map_map_of_aemeasurable (originalNormalChart_aemeasurable S s)
      (originalNormalInverse_aemeasurable S s)]
  calc
    _ = Measure.map id ((originalFullMeasure S).restrict
        (S.metricData.normalCharts s).chart.target) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem (S.metricData.normalCharts s).chart.open_target.measurableSet]
        with q hq
      exact (S.metricData.normalCharts s).chart.right_inv hq
    _ = _ := Measure.map_id

theorem originalNormalCoordinateMeasure_lintegral_readback
    (s : Completion.Surface d) (f : Completion.Ambient d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f ((S.metricData.normalCharts s).chart z) ∂originalNormalCoordinateMeasure S s) =
      ∫⁻ q in (S.metricData.normalCharts s).chart.target, f q ∂originalFullMeasure S := by
  rw [← lintegral_map' hf.aemeasurable (originalNormalChart_aemeasurable S s),
    originalNormalCoordinateMeasure_readback]

/-- The original physical coordinate measure gives no mass to the coordinate axis. -/
theorem originalNormalCoordinateMeasure_axis_zero (s : Completion.Surface d) :
    originalNormalCoordinateMeasure S s {z : Model 4 | z 2 = 0 ∧ z 3 = 0} = 0 := by
  have haxis : MeasurableSet {z : Model 4 | z 2 = 0 ∧ z 3 = 0} :=
    ((isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2) continuous_const).inter
      (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3) continuous_const)).measurableSet
  rw [originalNormalCoordinateMeasure_apply S s _ haxis]
  apply measure_mono_null (t := Set.range (Completion.surfaceMap d))
  · intro q hq
    have hnormal := (S.metricData.normalCharts s).surface_iff
      ((S.metricData.normalCharts s).chart.symm q)
      ((S.metricData.normalCharts s).chart.map_target hq.2)
    rw [(S.metricData.normalCharts s).chart.right_inv hq.2] at hnormal
    exact hnormal.mpr hq.1
  · exact originalFullMeasure_axis_zero S

#print axioms originalNormalCoordinateMeasure_image
#print axioms originalNormalCoordinateMeasure_readback
#print axioms originalNormalCoordinateMeasure_lintegral_readback
#print axioms originalNormalCoordinateMeasure_axis_zero

end KnotHolonomy.P002I02
