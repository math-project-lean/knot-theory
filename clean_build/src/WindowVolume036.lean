import MetricCover036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 600000

namespace Knot036.Tail

open Set
open MeasureTheory
open Knot036.Chart
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.ContractRevision20261117.SourceForward0306

theorem scale_metricVolume (k : ℕ) (hk : 0 < k)
    (g : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ) (U : Set Plane) :
    (volume.restrict U).withDensity (fun z =>
      ENNReal.ofReal ((↑k : ℝ)⁻¹ * SourcePositiveMetricGram.metricDensity
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (g z))) =
      (↑k : ENNReal)⁻¹ • metricVolume g U := by
  let d : Plane → ℝ := fun z => SourcePositiveMetricGram.metricDensity
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (g z)
  have hkr : 0 < (↑k : ℝ) := Nat.cast_pos.mpr hk
  have hk₀ : (↑k : ENNReal) ≠ 0 := by
    simpa only [ENNReal.ofReal_natCast] using (ENNReal.ofReal_pos.mpr hkr).ne'
  have hfun :
      (fun z => ENNReal.ofReal ((↑k : ℝ)⁻¹ * d z)) =
        (↑k : ENNReal)⁻¹ • (fun z => ENNReal.ofReal (d z)) := by
    funext z
    change ENNReal.ofReal ((↑k : ℝ)⁻¹ * d z) = (↑k : ENNReal)⁻¹ * ENNReal.ofReal (d z)
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hkr.le), ENNReal.ofReal_inv_of_pos hkr,
      ENNReal.ofReal_natCast]
  change (volume.restrict U).withDensity (fun z => ENNReal.ofReal ((↑k : ℝ)⁻¹ * d z)) =
    (↑k : ENNReal)⁻¹ • (volume.restrict U).withDensity (fun z => ENNReal.ofReal (d z))
  rw [hfun]
  exact withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr hk₀)

theorem volume_push
    {M X : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : OpenPartialHomeomorph M Plane) (P : M → X) (hp : Continuous P)
    (μ : Measure M) (ν : Measure X) (k : ℕ) (hk : 0 < k)
    (g : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (hm : Measure.map e.symm (metricVolume g e.target) = μ.restrict e.source)
    (hP : Measure.map P ((↑k : ENNReal)⁻¹ • μ.restrict e.source) =
      ν.restrict (P '' e.source)) :
    Measure.map (fun z => P (e.symm z))
      ((volume.restrict e.target).withDensity (fun z =>
        ENNReal.ofReal ((↑k : ℝ)⁻¹ * SourcePositiveMetricGram.metricDensity
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (g z)))) =
      ν.restrict ((fun z => P (e.symm z)) '' e.target) := by
  rw [scale_metricVolume k hk g e.target]
  let c : ENNReal := (↑k : ENNReal)⁻¹
  have he₀ : AEMeasurable e.symm (volume.restrict e.target) :=
    e.continuousOn_symm.aemeasurable e.open_target.measurableSet
  have he : AEMeasurable e.symm (metricVolume g e.target) := by
    unfold metricVolume
    exact he₀.mono_ac (withDensity_absolutelyContinuous _ _)
  calc
    _ = Measure.map P (Measure.map e.symm (c • metricVolume g e.target)) :=
      (AEMeasurable.map_map_of_aemeasurable hp.measurable.aemeasurable
        (he.smul_measure c)).symm
    _ = Measure.map P (c • μ.restrict e.source) := by
      rw [Measure.map_smul c he, hm]
    _ = ν.restrict (P '' e.source) := hP
    _ = _ := by rw [← e.symm_image_target_eq_source, Set.image_image]

#print axioms scale_metricVolume
#print axioms volume_push

end Knot036.Tail
