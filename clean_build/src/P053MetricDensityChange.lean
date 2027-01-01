import Lean.Elab.Command
import P053PartialChartImageMeasure
import P053OpenSubtypeDiffeomorph
import KnotHolonomy.ContractRevision20261109.SourceMetricDensityPullback
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

run_cmd do
  IO.println "E29_PHASE=P053MetricDensityChange_imports_ready"
  (← IO.getStdout).flush

/-! Change of the actual Gram-density measure under a genuine four
dimensional partial diffeomorphism. Both slots are differentiated. The
only geometric input is the tensor pullback identity, so a later original
end caller supplies it from hS.metric and its actual coordinate square. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 40000
set_option maxRecDepth 4096
open Set Function MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
namespace P053.MetricDensityChange
open KnotHolonomy.ContractRevision20261109
open SourcePositiveMetricGram SourceMetricDensityPullback

abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev Tensor := E →L[ℝ] E →L[ℝ] ℝ
local notation "b" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

variable (e : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞)
  (gSource gTarget : E → Tensor)
  (hmetric : ∀ z ∈ e.source, ∀ u v,
    gTarget (e z) (fderiv ℝ e z u) (fderiv ℝ e z v) = gSource z u v)

include hmetric in
theorem density (z : E) (hz : z ∈ e.source) :
    metricDensity b (gSource z) =
      |(fderiv ℝ e z).det| * metricDensity b (gTarget (e z)) := by
  have hp : gSource z = metricLinearPullback (fderiv ℝ e z) (gTarget (e z)) := by
    ext u v
    exact (hmetric z hz u v).symm
  rw [hp,metricDensity_linearPullback]
  have hm : metricBasisMatrix b (fderiv ℝ e z) =
      LinearMap.toMatrix b b (fderiv ℝ e z).toLinearMap := by
    ext i j
    simp only [metricBasisMatrix,LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe]
  rw [hm,LinearMap.det_toMatrix]

include hmetric in
theorem image (Q : Set E) (hQ : MeasurableSet Q) (hsub : Q ⊆ e.source) :
    ((volume : Measure E).withDensity (fun z => ENNReal.ofReal (metricDensity b (gTarget z))))
      (e '' Q) =
    ((volume : Measure E).withDensity (fun z => ENNReal.ofReal (metricDensity b (gSource z)))) Q := by
  have hI : MeasurableSet (e '' Q) :=
    P053.PartialChartImageMeasure.measurable_image e.toOpenPartialHomeomorph Q hQ hsub
  have hd (z : E) (hz : z ∈ Q) : HasFDerivWithinAt e (fderiv ℝ e z) Q z :=
    ((e.mdifferentiableAt (by simp) (hsub hz)).differentiableAt.hasFDerivAt).hasFDerivWithinAt
  rw [withDensity_apply _ hI,withDensity_apply _ hQ,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hQ hd (e.injOn.mono hsub)]
  apply setLIntegral_congr_fun hQ
  intro z hz
  change ENNReal.ofReal |(fderiv ℝ e z).det| *
    ENNReal.ofReal (metricDensity b (gTarget (e z))) =
      ENNReal.ofReal (metricDensity b (gSource z))
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  exact congrArg ENNReal.ofReal (density e gSource gTarget hmetric z (hsub hz)).symm

include hmetric in
/-- This is a proved measure equality, not another measure assumption. -/
theorem pushforward :
    Measure.map e
      (((volume : Measure E).restrict e.source).withDensity
        (fun z => ENNReal.ofReal (metricDensity b (gSource z)))) =
      ((volume : Measure E).withDensity
        (fun z => ENNReal.ofReal (metricDensity b (gTarget z)))).restrict e.target := by
  have h := P053.PartialChartImageMeasure.inverse_map e.symm.toOpenPartialHomeomorph
    ((volume : Measure E).withDensity (fun z => ENNReal.ofReal (metricDensity b (gTarget z))))
    ((volume : Measure E).withDensity (fun z => ENNReal.ofReal (metricDensity b (gSource z))))
    (image e gSource gTarget hmetric)
  change Measure.map e
    (((volume : Measure E).withDensity (fun z => ENNReal.ofReal (metricDensity b (gSource z)))).restrict
      e.source) =
    ((volume : Measure E).withDensity (fun z => ENNReal.ofReal (metricDensity b (gTarget z)))).restrict
      e.target at h
  rw [restrict_withDensity e.open_source.measurableSet] at h
  exact h

include hmetric in
/-- A prescribed covering normalization passes through this coordinate
change unchanged and appears only once. -/
theorem pushforward_scaled (scale : ℝ≥0∞) :
    Measure.map e
      (scale • (((volume : Measure E).restrict e.source).withDensity
        (fun z => ENNReal.ofReal (metricDensity b (gSource z))))) =
      scale • ((volume : Measure E).withDensity
        (fun z => ENNReal.ofReal (metricDensity b (gTarget z)))).restrict e.target := by
  have he : AEMeasurable e
      (((volume : Measure E).restrict e.source).withDensity
        (fun z => ENNReal.ofReal (metricDensity b (gSource z)))) :=
    (e.toOpenPartialHomeomorph.continuousOn.aemeasurable e.open_source.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [Measure.map_smul _ he,pushforward e gSource gTarget hmetric]

#print axioms density
#print axioms image
#print axioms pushforward
#print axioms pushforward_scaled
end P053.MetricDensityChange
