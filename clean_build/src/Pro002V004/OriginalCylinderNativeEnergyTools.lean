import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Pro002V004.OriginalCylinderNativeEnergyTools

/-- A fixed temporal cutoff returns the cylinder to the actual open end.
It is already one on every retained end cutoff support r >= 2. Its
derivative bound is a genuine bound on the fixed scalar function. -/
theorem one_original_end_cutoff_is_one_on_every_retained_tail :
    ∃ rho : ℝ → ℝ,
      ContDiff ℝ ∞ rho ∧
      (∀ t, 0 ≤ rho t ∧ rho t ≤ 1) ∧
      (∀ t, t ≤ 3/2 → rho t = 0) ∧
      (∀ t, 2 ≤ t → rho t = 1) ∧
      tsupport rho ⊆ Ici (3/2 : ℝ) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t, ‖deriv rho t‖ ≤ C := by
  let rho : ℝ → ℝ := fun t => Real.smoothTransition (2*t-3)
  have hSmooth : ContDiff ℝ ∞ rho :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hZero (t : ℝ) (ht : t ≤ 3/2) : rho t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hOne (t : ℝ) (ht : 2 ≤ t) : rho t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hSupport : tsupport rho ⊆ Ici (3/2 : ℝ) := by
    apply closure_minimal ?_ isClosed_Ici
    intro t ht
    by_contra hn
    have hlt : t < 3/2 := lt_of_not_ge hn
    exact ht (hZero t hlt.le)
  have hOutside (t : ℝ) (ht : t ∉ Icc (3/2 : ℝ) 2) : deriv rho t = 0 := by
    by_cases hl : t < 3/2
    · have hGerm : rho =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
        filter_upwards [eventually_lt_nhds hl] with s hs
        exact hZero s hs.le
      rw [hGerm.deriv_eq,deriv_const]
    · have hr : 2 < t := by
        have hLeft : 3/2 ≤ t := le_of_not_gt hl
        by_contra hn
        exact ht ⟨hLeft,le_of_not_gt hn⟩
      have hGerm : rho =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
        filter_upwards [eventually_gt_nhds hr] with s hs
        exact hOne s hs.le
      rw [hGerm.deriv_eq,deriv_const]
  have hContinuous := hSmooth.continuous_deriv (by simp)
  have hCompact : IsCompact ((fun t : ℝ => ‖deriv rho t‖) '' Icc (3/2 : ℝ) 2) :=
    isCompact_Icc.image hContinuous.norm
  obtain ⟨C,hC⟩ := hCompact.bddAbove
  refine ⟨rho,hSmooth,fun t => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
    hZero,hOne,hSupport,|C|+1,by positivity,?_⟩
  intro t
  by_cases ht : t ∈ Icc (3/2 : ℝ) 2
  · exact (hC ⟨t,ht,rfl⟩).trans (by linarith [le_abs_self C])
  · rw [hOutside t ht,norm_zero]
    positivity

/-- The original possibly spatially varying retained cutoff is unchanged
after the fixed temporal return. This allows the existing bounded source
multiplier to be used directly after returning to the same SourceSet. -/
theorem same_retained_cutoff_is_preserved_by_the_fixed_temporal_return
    {P : Type*} (rho : ℝ → ℝ) (hOne : ∀ t, 2 ≤ t → rho t = 1)
    (chi time : P → ℝ) (hStart : ∀ q, chi q ≠ 0 → 2 ≤ time q) :
    ∀ q, chi q * rho (time q) = chi q := by
  intro q
  by_cases hq : chi q = 0
  · rw [hq,zero_mul]
  · rw [hOne _ (hStart q hq),mul_one]

/-- The original finite tensor slots are projected by zeroing the specified
coordinates. Finite dimensional continuity supplies an actual operator
norm; no uniform bound for a measurable change of frame is introduced. -/
def sameFiniteSlotProjection
    {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (keep : I → Prop) [DecidablePred keep] :
    PiLp 2 (fun _ : I => E) →L[ℝ] PiLp 2 (fun _ : I => E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i => if keep i then x i else 0)
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        by_cases h : keep i <;> simp [h]
      map_smul' := by
        intro c x
        apply PiLp.ext
        intro i
        by_cases h : keep i <;> simp [h] }

theorem same_complementary_slot_projections_reconstruct_the_whole_tensor
    {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (keep : I → Prop) [DecidablePred keep]
    (x : PiLp 2 (fun _ : I => E)) :
    sameFiniteSlotProjection keep x + sameFiniteSlotProjection (fun i => ¬ keep i) x = x := by
  apply PiLp.ext
  intro i
  by_cases h : keep i <;> simp [sameFiniteSlotProjection,h]

/-- A bound for the full spatial core at every time integrates over the
same original product measure. Its constant is independent of the number
of terms in a tensor sum. -/
theorem same_whole_spatial_slice_bound_integrates_on_the_original_product
    {B T : Type*} [MeasurableSpace B] [MeasurableSpace T]
    (mu : Measure B) (tau : Measure T) [SFinite mu] [SFinite tau]
    (energy : B × T → ℝ≥0∞) (hEnergy : Measurable energy)
    (value hessian : T → ℝ≥0∞)
    (hValue : Measurable value) (hHessian : Measurable hessian)
    (C : ℝ≥0∞)
    (hSlice : ∀ t, (∫⁻ b, energy (b,t) ∂mu) ≤ C * (value t + hessian t)) :
    (∫⁻ p, energy p ∂mu.prod tau) ≤
      C * ((∫⁻ t, value t ∂tau) + ∫⁻ t, hessian t ∂tau) := by
  rw [lintegral_prod_symm _ hEnergy.aemeasurable]
  calc
    (∫⁻ t, ∫⁻ b, energy (b,t) ∂mu ∂tau) ≤
        ∫⁻ t, C * (value t + hessian t) ∂tau := lintegral_mono hSlice
    _ = C * ((∫⁻ t, value t ∂tau) + ∫⁻ t, hessian t ∂tau) := by
      have hSum : Measurable (fun t => value t + hessian t) := hValue.add hHessian
      rw [lintegral_const_mul C hSum,lintegral_add_left hValue]

end Pro002V004.OriginalCylinderNativeEnergyTools

end
