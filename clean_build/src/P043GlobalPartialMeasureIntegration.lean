import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Energy integration through the actual restricted posting measure.
The image measure is used only on its stated domain; input energy off
that image is nonnegative. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalPartialMeasureIntegration
universe u v
variable {M : Type u} {N : Type v} [MeasurableSpace M] [MeasurableSpace N]
  (F : N→M) (mu : Measure M) (nu : Measure N) (U : Set N) (V : Set M)
  (hU : MeasurableSet U) (hf : AEMeasurable F (nu.restrict U))
  (hmap : Measure.map F (nu.restrict U)=mu.restrict V)

include hU hf hmap in
theorem integral_bound (e : M→ℝ) (E : N→ℝ)
    (he : Integrable e mu) (hE : Integrable E nu) (he0 : ∀p,0≤e p)
    (hzero : ∀p,p∉U→E p=0) (C : ℝ)
    (hpoint : ∀p∈U,E p≤C^2*e (F p)) :
    (∫p,E p ∂nu)≤C^2*(∫p,e p ∂mu) := by
  have hemap : Integrable e (Measure.map F (nu.restrict U)) := by
    rw [hmap]
    exact he.mono_measure Measure.restrict_le_self
  have hep : Integrable (fun p=>e (F p)) (nu.restrict U) :=
    (integrable_map_measure hemap.aestronglyMeasurable hf).mp hemap
  have hrestrict : (∫p in U,E p ∂nu)=∫p,E p ∂nu := by
    rw [←setIntegral_univ (f:=E) (μ:=nu)]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
      (subset_univ _) (fun p hp=>hzero p hp.2)).symm
  rw [←hrestrict]
  calc
    _≤∫p in U,C^2*e (F p) ∂nu := by
      apply integral_mono_ae (hE.mono_measure Measure.restrict_le_self) (hep.const_mul _)
      filter_upwards [ae_restrict_mem hU] with p hp
      exact hpoint p hp
    _=C^2*(∫p in U,e (F p) ∂nu) := integral_const_mul _ _
    _=C^2*(∫p in V,e p ∂mu) := by
      rw [←integral_map hf hemap.aestronglyMeasurable,hmap]
    _≤C^2*(∫p,e p ∂mu) :=
      mul_le_mul_of_nonneg_left
        (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall he0) he)
        (sq_nonneg C)

#print axioms integral_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalPartialMeasureIntegration
