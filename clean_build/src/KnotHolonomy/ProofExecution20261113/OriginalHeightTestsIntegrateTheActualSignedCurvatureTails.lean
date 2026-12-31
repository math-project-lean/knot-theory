import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
set_option maxRecDepth 4096
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalHeightTestsIntegrateTheActualSignedCurvatureTails

universe u

private theorem integrable_test {P : Type u} [MeasurableSpace P] (μ : Measure P)
    [SigmaFinite μ] (h D : P → ℝ) (hh : Measurable h) (hD : Integrable D μ)
    (hzero : (∫ p, D p ∂μ) = 0) (g : ℝ → ℝ) (hg : Integrable g volume) :
    let tail := fun t : ℝ => ∫ p in {p | t ≤ h p}, D p ∂μ
    let φ := fun t : ℝ => ∫ s in Ioi t, g s
    Integrable (fun p => φ (h p) * D p) μ ∧ Integrable (fun t => g t * tail t) volume ∧
      (∫ p, φ (h p) * D p ∂μ) = -(∫ t, g t * tail t) := by
  intro tail φ
  let S := {z : ℝ × P | h z.2 < z.1}
  have hS : MeasurableSet S :=
    measurableSet_lt (hh.comp measurable_snd) measurable_fst
  let F := S.indicator (fun z : ℝ × P => g z.1 * D z.2)
  have hF : Integrable F (volume.prod μ) := (hg.mul_prod hD).indicator hS
  have hright : (fun p => ∫ t, F (t, p)) = fun p => φ (h p) * D p := by
    funext p
    have hslice : (fun t => F (t, p)) = (Ioi (h p)).indicator (fun t => g t * D p) := by
      funext t
      by_cases ht : h p < t <;> simp [F, S, Set.indicator, ht]
    rw [hslice, integral_indicator measurableSet_Ioi, integral_mul_const]
  have hleft : (fun t => ∫ p, F (t, p) ∂μ) = fun t => -(g t * tail t) := by
    funext t
    let B := {p | t ≤ h p}
    have hB : MeasurableSet B := measurableSet_le measurable_const hh
    have hslice : (fun p => F (t, p)) = (Bᶜ).indicator (fun p => g t * D p) := by
      funext p
      by_cases ht : h p < t
      · simp [F, S, B, Set.indicator, ht, not_le.mpr ht]
      · simp [F, S, B, Set.indicator, ht, le_of_not_gt ht]
    rw [hslice, integral_indicator hB.compl, integral_const_mul, setIntegral_compl hB hD,
      hzero, zero_sub, mul_neg]
  have hi := hF.integral_prod_right
  have hj := hF.integral_prod_left
  have he := (integral_prod_symm F hF).symm.trans (integral_prod F hF)
  rw [hright] at hi
  rw [hleft] at hj
  rw [hright, hleft, integral_neg] at he
  exact ⟨hi, by simpa only [Pi.neg_def, neg_neg] using hj.neg, he⟩

theorem the_same_height_test_integrates_the_true_signed_tails_with_the_complementary_sign :
  ∀ {P : Type u} [MeasurableSpace P] (μ : Measure P) [SigmaFinite μ]
    (h D : P → ℝ), Measurable h → Integrable D μ → (∫ p, D p ∂μ) = 0 →
    let tail := fun t : ℝ => ∫ p in {p | t ≤ h p}, D p ∂μ
    LocallyIntegrable tail volume ∧
    ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g →
      let φ := fun t : ℝ => ∫ s in Ioi t, g s
      Integrable (fun p => φ (h p) * D p) μ ∧ Integrable (fun t => g t * tail t) volume ∧
      (∫ p, φ (h p) * D p ∂μ) = -(∫ t, g t * tail t) := by
  intro P inst μ hμ h D hh hD hzero tail
  constructor
  · apply locallyIntegrable_iff.mpr
    intro K hK
    have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) K volume :=
      integrableOn_const hK.measure_lt_top.ne
    have hi := (integrable_test μ h D hh hD hzero _
      (hc.integrable_indicator hK.measurableSet)).2.1
    apply (integrable_indicator_iff hK.measurableSet).mp
    have he : K.indicator tail =
        fun t => K.indicator (fun _ : ℝ => (1 : ℝ)) t * tail t := by
      funext t
      by_cases ht : t ∈ K <;> simp [Set.indicator, ht]
    rw [he]
    exact hi
  · intro g hg hc
    exact integrable_test μ h D hh hD hzero g (hg.integrable_of_hasCompactSupport hc)

end KnotHolonomy.ProofExecution20261113.OriginalHeightTestsIntegrateTheActualSignedCurvatureTails
