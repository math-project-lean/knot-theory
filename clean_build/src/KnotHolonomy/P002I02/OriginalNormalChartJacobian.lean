import KnotHolonomy.P002I02.OriginalNormalChartMeasure
import Mathlib.MeasureTheory.Function.Jacobian

/-!
A general change-of-variables tool for the remaining preferred-chart to
normal-chart volume proof. This theorem does not assert that the original
metric transition identity has already been established.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped Topology ENNReal

namespace KnotHolonomy.P002I02
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

/-- The precise weighted Jacobian pushforward theorem used to identify two
coordinate expressions. Its hypotheses are differential data, not a supplied
Radon measure or a finite-on-compacts certificate. -/
theorem coordinateDensity_map_of_jacobian
    (U : Set (Model 4)) (hU : MeasurableSet U)
    (f : Model 4 → Model 4) (f' : Model 4 → Model 4 →L[ℝ] Model 4)
    (hf' : ∀ z ∈ U, HasFDerivWithinAt f (f' z) U z) (hfi : InjOn f U)
    (rho sigma : Model 4 → ℝ)
    (hrho : AEMeasurable rho (volume.restrict U))
    (hsigma : AEMeasurable sigma (volume.restrict (f '' U)))
    (hJac : ∀ z ∈ U, rho z = |(f' z).det| * sigma (f z)) :
    Measure.map f (((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))).restrict U) =
      (((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (sigma z))).restrict (f '' U)) := by
  have hf : AEMeasurable f (volume.restrict U) :=
    (show ContinuousOn f U from fun z hz => (hf' z hz).continuousWithinAt).aemeasurable hU
  have hfRho : AEMeasurable f
      (((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))).restrict U) := by
    rw [restrict_withDensity hU]
    exact hf.mono_ac (withDensity_absolutelyContinuous _ _)
  have hfU : MeasurableSet (f '' U) := measurable_image_of_fderivWithin hU hf' hfi
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map' hg.aemeasurable hfRho,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume hrho.ennreal_ofReal
      (fun z => g (f z)) hU (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume hsigma.ennreal_ofReal
      g hfU (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU hf' hfi]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hU] with z hz
  simp only [Pi.mul_apply, hJac z hz, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]

/-- Agreement on an arbitrary open coordinate cover glues without assuming
either measure is already finite, locally finite, or Radon. -/
theorem coordinateMeasure_restrict_eq_of_open_cover {ι : Type*}
    (mu eta : Measure (Model 4)) (U : Set (Model 4))
    (V : ι → Set (Model 4)) (hV : ∀ i, IsOpen (V i))
    (hcover : U ⊆ ⋃ i, V i)
    (hlocal : ∀ i, mu.restrict (V i) = eta.restrict (V i)) :
    mu.restrict U = eta.restrict U := by
  obtain ⟨r, hr, hsub⟩ :=
    (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover V hV hcover
  apply Measure.restrict_congr_mono hsub
  exact (Measure.restrict_biUnion_congr hr).mpr fun i _ => hlocal i

#print axioms coordinateDensity_map_of_jacobian
#print axioms coordinateMeasure_restrict_eq_of_open_cover
end KnotHolonomy.P002I02
