import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
open MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped ENNReal ContDiff BigOperators
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet coordinateDerivative)
open OriginalGoodBallCoulombHasItsSameHolderFields
set_option maxHeartbeats 54000000
set_option maxRecDepth 28000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheWeakPhysicalRowsAdmitTheirActualCutOffTranslatedDifferenceOnAllFourCoordinates

private theorem derivative_support
    {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (j : Fin 4) :
    Continuous (coordinateDerivative χ j) ∧
    HasCompactSupport (coordinateDerivative χ j) ∧
    tsupport (coordinateDerivative χ j) ⊆ tsupport χ := by
  have hs : tsupport (coordinateDerivative χ j) ⊆ tsupport χ :=
    tsupport_fderiv_apply_subset ℝ (f := χ) (S4StereographicMetric.basis j)
  have hk : IsCompact (tsupport χ) := hc
  refine ⟨?_, hk.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩
  unfold coordinateDerivative
  exact (hχ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Extend the data by zero only while estimating norms. The two copies of
the indicator disappear pointwise wherever the multiplier can be nonzero. -/
private theorem localized_difference
    {Ω : Set E4} (hΩ : IsOpen Ω) {a f : E4 → ℝ} {h : E4}
    (ha : Continuous a) (hc : HasCompactSupport a)
    (hs : tsupport a ⊆ Ω) (ht : ∀ x ∈ tsupport a, x + h ∈ Ω)
    (hf : MemLp f 6 ((volume : Measure E4).restrict Ω)) :
    ∀ p : ℝ≥0∞, p ≤ 6 →
      MemLp (fun x => a x * (f (x + h) - f x)) p volume := by
  let F := Ω.indicator f
  have hF : MemLp F 6 (volume : Measure E4) :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).2 hf
  have hT : MemLp (fun x => F (x + h)) 6 volume :=
    hF.comp_measurePreserving (measurePreserving_add_right volume h)
  have hΔ : MemLp (fun x => F (x + h) - F x) 6 volume :=
    hT.sub hF
  have ha' : MemLp a ∞ volume :=
    ha.memLp_top_of_hasCompactSupport hc volume
  have hcut : MemLp (fun x => a x * (F (x + h) - F x)) 6 volume :=
    ha'.mul hΔ
  have heq : (fun x => a x * (F (x + h) - F x)) =
      (fun x => a x * (f (x + h) - f x)) := by
    funext x
    by_cases hx : a x = 0
    · simp only [hx, zero_mul]
    have hx' : x ∈ tsupport a := subset_tsupport a hx
    simp only [F, Set.indicator_of_mem (hs hx'), Set.indicator_of_mem (ht x hx')]
  rw [heq] at hcut
  intro p hp
  have hk : IsCompact (tsupport a) := hc
  refine hcut.mono_exponent_of_measure_support_ne_top
    (s := tsupport a) ?_ hk.measure_lt_top.ne hp
  intro x hx
  have hz : a x = 0 := by
    by_contra hn
    exact hx (subset_tsupport a hn)
  exact mul_eq_zero_of_left hz _

/-- Testing the translated data uses the inverse translation of the test.
The derivative is taken on the test before the change of variables. -/
private theorem translated_test
    {Ω : Set E4} {u J : E4 → ℝ} {j : Fin 4}
    (hw : WholeWeakRow Ω j u J) (h : E4)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (ht : ∀ x ∈ tsupport φ, x + h ∈ Ω) :
    Integrable (fun x => J (x + h) * φ x) volume ∧
    Integrable (fun x => u (x + h) * coordinateDerivative φ j x) volume ∧
    (∫ x, J (x + h) * φ x) =
      -(∫ x, u (x + h) * coordinateDerivative φ j x) := by
  let ψ := fun y : E4 => φ (y - h)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.sub contDiff_const)
  let S := (fun x : E4 => x + h) '' tsupport φ
  have hk : IsCompact (tsupport φ) := hc
  have hS : IsCompact S := hk.image (continuous_id.add continuous_const)
  have hs : tsupport ψ ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro y hy
    have hn : φ (y - h) ≠ 0 := hy
    exact ⟨y - h, subset_tsupport φ hn, sub_add_cancel y h⟩
  have hcψ : HasCompactSupport ψ :=
    hS.of_isClosed_subset (isClosed_tsupport ψ) hs
  have hoψ : tsupport ψ ⊆ Ω := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hs hy
    exact ht x hx
  obtain ⟨h₁, h₂, he⟩ := hw ψ hψ hcψ hoψ
  let A := fun y => J y * ψ y
  let B := fun y => u y * coordinateDerivative ψ j y
  change Integrable A volume at h₁
  change Integrable B volume at h₂
  change (∫ y, A y) = -(∫ y, B y) at he
  have hmp := measurePreserving_add_right (volume : Measure E4) h
  have ha : Integrable (fun x => A (x + h)) volume :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr h₁).comp_measurePreserving hmp)
  have hb : Integrable (fun x => B (x + h)) volume :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr h₂).comp_measurePreserving hmp)
  have hi : (∫ x, A (x + h)) = -(∫ x, B (x + h)) := by
    rw [integral_add_right_eq_self A h, integral_add_right_eq_self B h]
    exact he
  have eA : ∀ x, A (x + h) = J (x + h) * φ x := by
    intro x
    simp only [A, ψ, add_sub_cancel_right]
  have eB : ∀ x, B (x + h) = u (x + h) * coordinateDerivative φ j x := by
    intro x
    simp only [B, coordinateDerivative, ψ, fderiv_comp_sub, add_sub_cancel_right]
  simp only [eA, eB] at ha hb hi
  exact ⟨ha, hb, hi⟩

private theorem difference_test
    {Ω : Set E4} {u J : E4 → ℝ} {j : Fin 4}
    (hw : WholeWeakRow Ω j u J) (h : E4)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (ht : ∀ x ∈ tsupport φ, x + h ∈ Ω) :
    (∫ x, (J (x + h) - J x) * φ x) =
      -(∫ x, (u (x + h) - u x) * coordinateDerivative φ j x) := by
  obtain ⟨a, b, e⟩ := translated_test hw h φ hφ hc ht
  obtain ⟨c, d, f⟩ := hw φ hφ hc hs
  change Integrable (fun x => u x * coordinateDerivative φ j x) volume at d
  change (∫ x, J x * φ x) = -(∫ x, u x * coordinateDerivative φ j x) at f
  simp only [sub_mul]
  rw [integral_sub a c, integral_sub b d, e, f]
  ring

/-- The two terms of the product derivative are separately integrable
against every test. The correction from differentiating χ cancels the
corresponding term from differentiating the product test. -/
private theorem product_row
    {Ω : Set E4} {χ u J : E4 → ℝ} {j : Fin 4} {h : E4}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ω) (ht : ∀ x ∈ tsupport χ, x + h ∈ Ω)
    (hw : WholeWeakRow Ω j u J)
    (hv : MemLp (fun x => χ x * (u (x + h) - u x)) 1 volume)
    (ha : MemLp (fun x => coordinateDerivative χ j x * (u (x + h) - u x)) 1 volume)
    (hb : MemLp (fun x => χ x * (J (x + h) - J x)) 1 volume) :
    WholeWeakRow Set.univ j
      (fun x => χ x * (u (x + h) - u x))
      (fun x => coordinateDerivative χ j x * (u (x + h) - u x) +
        χ x * (J (x + h) - J x)) := by
  intro φ hφ hcφ _
  let v := fun x => χ x * (u (x + h) - u x)
  let a := fun x => coordinateDerivative χ j x * (u (x + h) - u x)
  let b := fun x => χ x * (J (x + h) - J x)
  have hφTop := hφ.continuous.memLp_top_of_hasCompactSupport hcφ volume
  obtain ⟨hd, hdc, _⟩ := derivative_support hφ hcφ j
  have hdTop := hd.memLp_top_of_hasCompactSupport hdc volume
  have ia : Integrable (fun x => a x * φ x) volume :=
    memLp_one_iff_integrable.mp (ha.mul hφTop)
  have ib : Integrable (fun x => b x * φ x) volume :=
    memLp_one_iff_integrable.mp (hb.mul hφTop)
  have iv : Integrable (fun x => v x * coordinateDerivative φ j x) volume :=
    memLp_one_iff_integrable.mp (hv.mul hdTop)
  change Integrable (fun x => (a x + b x) * φ x) volume ∧
    Integrable (fun x => v x * coordinateDerivative φ j x) volume ∧
    (∫ x, (a x + b x) * φ x) = -(∫ x, v x * coordinateDerivative φ j x)
  simp only [add_mul]
  refine ⟨ia.add ib, iv, ?_⟩
  let ψ := χ * φ
  have hψ : ContDiff ℝ ∞ ψ := hχ.mul hφ
  have hcψ : HasCompactSupport ψ := hc.mul_right
  have hsub : tsupport ψ ⊆ tsupport χ :=
    tsupport_mul_subset_left (f := χ) (g := φ)
  have he := difference_test hw h ψ hψ hcψ (hsub.trans hs)
    (fun x hx => ht x (hsub hx))
  have dψ : ∀ x, coordinateDerivative ψ j x =
      χ x * coordinateDerivative φ j x + φ x * coordinateDerivative χ j x := by
    intro x
    have dx : DifferentiableAt ℝ χ x := hχ.differentiable (by simp) x
    have dy : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
    unfold coordinateDerivative ψ
    rw [fderiv_mul dx dy]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have e₁ : (fun x => (J (x + h) - J x) * ψ x) =
      (fun x => b x * φ x) := by
    funext x
    simp only [ψ, Pi.mul_apply, b]
    ring
  have e₂ : (fun x => (u (x + h) - u x) * coordinateDerivative ψ j x) =
      (fun x => v x * coordinateDerivative φ j x + a x * φ x) := by
    funext x
    rw [dψ]
    unfold v a
    ring
  rw [e₁, e₂, integral_add iv ia] at he
  rw [integral_add ia ib, he]
  ring

theorem the_same_local_sixth_power_weak_rows_have_the_literal_global_translated_product_derivatives :
  ∀ (Ω : Set E4), IsOpen Ω → ∀ (χ u : E4 → ℝ) (J : Fin 4 → E4 → ℝ) (h : E4),
    ContDiff ℝ ∞ χ → HasCompactSupport χ →
    tsupport χ ⊆ Ω → (∀ x ∈ tsupport χ, x + h ∈ Ω) →
    let μ : Measure E4 := volume
    MemLp u 6 (μ.restrict Ω) →
    (∀ j, MemLp (J j) 6 (μ.restrict Ω) ∧ lebesgueWeakJet Ω u (J j) j) →
    let v := fun x => χ x * (u (x + h) - u x)
    let K := fun (j : Fin 4) (x : E4) =>
      coordinateDerivative χ j x * (u (x + h) - u x) + χ x * (J j (x + h) - J j x)
    MemLp v 4 μ ∧ MemLp v 6 μ ∧
      ∀ j, MemLp (K j) 2 μ ∧ MemLp (K j) 6 μ ∧ lebesgueWeakJet Set.univ v (K j) j := by
  intro Ω hΩ χ u J h hχ hc hs ht
  dsimp only
  intro hu hJ
  have hv := localized_difference hΩ hχ.continuous hc hs ht hu
  refine ⟨hv 4 (by norm_num), hv 6 le_rfl, ?_⟩
  intro j
  obtain ⟨hJ₆, hweak⟩ := hJ j
  obtain ⟨hd, hdc, hds⟩ := derivative_support hχ hc j
  have ha := localized_difference hΩ hd hdc (hds.trans hs)
    (fun x hx => ht x (hds hx)) hu
  have hb := localized_difference hΩ hχ.continuous hc hs ht hJ₆
  refine ⟨(ha 2 (by norm_num)).add (hb 2 (by norm_num)),
    (ha 6 le_rfl).add (hb 6 le_rfl), ?_⟩
  have hw : WholeWeakRow Ω j u (J j) :=
    (the_actual_local_tests_are_the_same_whole_supported_tests Ω hΩ j u (J j)).mp hweak
  apply (the_actual_local_tests_are_the_same_whole_supported_tests
    Set.univ isOpen_univ j _ _).mpr
  exact product_row hχ hc hs ht hw
    (hv 1 (by norm_num)) (ha 1 (by norm_num)) (hb 1 (by norm_num))

end KnotHolonomy.ProofExecution20261113.OriginalTheWeakPhysicalRowsAdmitTheirActualCutOffTranslatedDifferenceOnAllFourCoordinates
