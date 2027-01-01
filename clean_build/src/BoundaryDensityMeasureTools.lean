import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Compactness.Lindelof
import Lean.Util.CollectAxioms

/-! Dimension-independent local change of variables used for the actual
three-dimensional boundary uniformizers. The input is the derivative of the
literal map, and the density identity is required on its exact source. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
open Set Function MeasureTheory
open scoped ENNReal NNReal Topology

namespace P038.BoundaryDensity

theorem density_map_of_jacobian
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
    [Measure.IsAddHaarMeasure (volume : Measure V)]
    (U : Set V) (hU : MeasurableSet U)
    (f : V → V) (f' : V → V →L[ℝ] V)
    (hf' : ∀ z ∈ U, HasFDerivWithinAt f (f' z) U z)
    (hfi : InjOn f U) (rho sigma : V → ℝ)
    (hrho : AEMeasurable rho (volume.restrict U))
    (hsigma : AEMeasurable sigma (volume.restrict (f '' U)))
    (hJac : ∀ z ∈ U, rho z = |(f' z).det| * sigma (f z)) :
    Measure.map f ((volume.withDensity (fun z => ENNReal.ofReal (rho z))).restrict U) =
      (volume.withDensity (fun z => ENNReal.ofReal (sigma z))).restrict (f '' U) := by
  have hf : AEMeasurable f (volume.restrict U) :=
    (show ContinuousOn f U from fun z hz => (hf' z hz).continuousWithinAt).aemeasurable hU
  have hfRho : AEMeasurable f
      ((volume.withDensity (fun z => ENNReal.ofReal (rho z))).restrict U) := by
    rw [restrict_withDensity hU]
    exact hf.mono_ac (withDensity_absolutelyContinuous _ _)
  have hfU := measurable_image_of_fderivWithin hU hf' hfi
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map' hg.aemeasurable hfRho]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume
    hrho.ennreal_ofReal _ hU (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume
    hsigma.ennreal_ofReal _ hfU (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU hf' hfi]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hU] with z hz
  change ENNReal.ofReal (rho z) * g (f z) =
    ENNReal.ofReal |(f' z).det| * (ENNReal.ofReal (sigma (f z)) * g (f z))
  rw [hJac z hz, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]

theorem measure_restrict_eq_of_open_cover
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] {ι : Type*} (mu eta : Measure X)
    (W : Set X) (V : ι → Set X) (hV : ∀ i, IsOpen (V i))
    (hcover : W ⊆ ⋃ i, V i)
    (hlocal : ∀ i, mu.restrict (V i) = eta.restrict (V i)) :
    mu.restrict W = eta.restrict W := by
  obtain ⟨s, hs, hsc⟩ :=
    (HereditarilyLindelofSpace.isLindelof W).elim_countable_subcover V hV hcover
  exact Measure.restrict_congr_mono hsc
    ((Measure.restrict_biUnion_congr hs).mpr (fun i _ => hlocal i))

theorem measure_eq_of_ae_open_cover
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] {ι : Type*} (mu eta : Measure X)
    (V : ι → Set X) (hV : ∀ i, IsOpen (V i))
    (hmu : ∀ᵐ z ∂mu, z ∈ ⋃ i, V i)
    (heta : ∀ᵐ z ∂eta, z ∈ ⋃ i, V i)
    (hlocal : ∀ i, mu.restrict (V i) = eta.restrict (V i)) : mu = eta := by
  have h := measure_restrict_eq_of_open_cover mu eta (⋃ i, V i) V hV
    Subset.rfl hlocal
  simpa only [Measure.restrict_eq_self_of_ae_mem hmu,
    Measure.restrict_eq_self_of_ae_mem heta] using h

#print axioms density_map_of_jacobian
#print axioms measure_eq_of_ae_open_cover

end P038.BoundaryDensity
