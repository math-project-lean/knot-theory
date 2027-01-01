import BallPatch036
import BallControl036
import LocalPair

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

namespace Knot036.Tail

open Set MeasureTheory
open scoped ContDiff
open Knot036.Chart

private theorem complex_offset_sq (z : ℂ) (a b : ℝ) :
    ‖z - (⟨a, b⟩ : ℂ)‖ ^ 2 = |z.re - a| ^ 2 + |z.im - b| ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, sq_abs]
  simp only [pow_two]

private theorem complex_offset_integral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {S K : Set X} (hK : IsCompact K) (hSK : S ⊆ K) (f : X → ℂ) (hf : ContinuousOn f K)
    (a b : ℝ) :
    (∫ z in S, ‖f z - (⟨a, b⟩ : ℂ)‖ ^ 2 ∂μ) =
      (∫ z in S, |(f z).re - a| ^ 2 ∂μ) + (∫ z in S, |(f z).im - b| ^ 2 ∂μ) := by
  have hRe : IntegrableOn (fun z => ((f z).re - a) ^ 2) S μ :=
    (((Complex.continuous_re.comp_continuousOn hf).sub continuousOn_const).pow
      2 |>.integrableOn_compact hK).mono_set hSK
  have hIm : IntegrableOn (fun z => ((f z).im - b) ^ 2) S μ :=
    (((Complex.continuous_im.comp_continuousOn hf).sub continuousOn_const).pow
      2 |>.integrableOn_compact hK).mono_set hSK
  simp only [complex_offset_sq, sq_abs, integral_add hRe hIm]

theorem complex_ball (b : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : Plane → ℂ,
      (∀ z ∈ Metric.closedBall b r, ContDiffAt ℝ 1 f z) → ∃ c : ℂ,
        (∫ z in Metric.closedBall b r, ‖f z - c‖ ^ 2 ∂volume) ≤
          K * ∫ z in Metric.closedBall b r, ‖fderiv ℝ f z‖ ^ 2 ∂volume := by
  obtain ⟨K, hK, hPoincare⟩ := exists_closedBall_l2_poincare b hr
  refine ⟨K * (‖Complex.reCLM‖ ^ 2 + ‖Complex.imCLM‖ ^ 2),
    mul_nonneg hK (add_nonneg (sq_nonneg _) (sq_nonneg _)), ?_⟩
  intro f hf
  let S := Metric.closedBall b r
  let D := ∫ z in S, ‖fderiv ℝ f z‖ ^ 2 ∂volume
  have hS : IsCompact S := isCompact_closedBall b r
  have hfCont : ContinuousOn f S := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hDCont : ContinuousOn (fderiv ℝ f) S := fun z hz =>
    ((hf z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  have hDInt : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) S :=
    (hDCont.norm.pow 2).integrableOn_compact hS
  have hProject (L : ℂ →L[ℝ] ℝ) :
      ∃ c : ℝ, (∫ z in S, |L (f z) - c| ^ 2 ∂volume) ≤ K * (‖L‖ ^ 2 * D) := by
    have hLDiff (z : Plane) (hz : z ∈ S) : ContDiffAt ℝ 1 (L ∘ f) z :=
      L.contDiff.contDiffAt.comp z (hf z hz)
    obtain ⟨c, hc⟩ := hPoincare (L ∘ f) hLDiff
    have hLDeriv (z : Plane) (hz : z ∈ S) :
        fderiv ℝ (L ∘ f) z = L.comp (fderiv ℝ f z) :=
      (L.hasFDerivAt.comp z ((hf z hz).differentiableAt (by simp)).hasFDerivAt).fderiv
    have hLCont : ContinuousOn (fderiv ℝ (L ∘ f)) S := fun z hz =>
      ((hLDiff z hz).continuousAt_fderiv (by simp)).continuousWithinAt
    have hLInt : IntegrableOn (fun z => ‖fderiv ℝ (L ∘ f) z‖ ^ 2) S :=
      (hLCont.norm.pow 2).integrableOn_compact hS
    have hBound : (∫ z in S, ‖fderiv ℝ (L ∘ f) z‖ ^ 2 ∂volume) ≤ ‖L‖ ^ 2 * D := by
      calc
        _ ≤ ∫ z in S, ‖L‖ ^ 2 * ‖fderiv ℝ f z‖ ^ 2 ∂volume := by
          refine setIntegral_mono_on hLInt (hDInt.const_mul _) hS.measurableSet (fun z hz => ?_)
          rw [hLDeriv z hz, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (L.opNorm_comp_le _) 2
        _ = _ := integral_const_mul _ _
    exact ⟨c, hc.trans (mul_le_mul_of_nonneg_left hBound hK)⟩
  obtain ⟨a, ha⟩ := hProject Complex.reCLM
  obtain ⟨c, hc⟩ := hProject Complex.imCLM
  refine ⟨⟨a, c⟩, ?_⟩
  change (∫ z in S, ‖f z - (⟨a, c⟩ : ℂ)‖ ^ 2 ∂volume) ≤
    K * (‖Complex.reCLM‖ ^ 2 + ‖Complex.imCLM‖ ^ 2) * D
  rw [complex_offset_integral volume hS (Subset.rfl) f hfCont a c]
  exact (add_le_add ha hc).trans_eq (by ring)

theorem complex_patch {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] (μ : Measure X) [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] (K : Set X) (hc : IsCompact K) (hp : IsPreconnected K)
    {ι : Type*} (f : ι → X → ℂ) (E : ι → ℝ) (hE : ∀ i, 0 ≤ E i)
    (hf : ∀ i, Continuous (f i))
    (h : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsCompact (closure U) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ i, ∃ a : ℂ, (∫ z in U, ‖f i z - a‖ ^ 2 ∂μ) ≤ L * E i) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i, ∃ a : ℂ, (∫ z in K, ‖f i z - a‖ ^ 2 ∂μ) ≤ L * E i := by
  have hProject (D : ℂ →L[ℝ] ℝ) : ∀ x ∈ K,
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsCompact (closure U) ∧
        ∃ L : ℝ, 0 ≤ L ∧ ∀ i, ∃ a : ℝ, (∫ z in U, |D (f i z) - a| ^ 2 ∂μ) ≤ L * E i := by
    intro x hx
    obtain ⟨U, hU, hxU, hUc, L, hL, hUb⟩ := h x hx
    refine ⟨U, hU, hxU, hUc, ‖D‖ ^ 2 * L, mul_nonneg (sq_nonneg _) hL, ?_⟩
    intro i
    obtain ⟨a, ha⟩ := hUb i
    refine ⟨D a, ?_⟩
    simp only [sq_abs]
    have hG : IntegrableOn (fun z => ‖f i z - a‖ ^ 2) U μ :=
      (((hf i).sub continuous_const).norm.pow 2 |>.continuousOn.integrableOn_compact
        hUc).mono_set subset_closure
    have hD : IntegrableOn (fun z => (D (f i z) - D a) ^ 2) U μ :=
      (((D.continuous.comp (hf i)).sub continuous_const).pow 2
        |>.continuousOn.integrableOn_compact hUc).mono_set subset_closure
    calc
      _ ≤ ∫ z in U, ‖D‖ ^ 2 * ‖f i z - a‖ ^ 2 ∂μ := by
        refine setIntegral_mono_on hD (hG.const_mul _) hU.measurableSet (fun z _ => ?_)
        rw [← map_sub, ← mul_pow]
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm (f i z - a)) 2
      _ = ‖D‖ ^ 2 * (∫ z in U, ‖f i z - a‖ ^ 2 ∂μ) := integral_const_mul _ _
      _ ≤ ‖D‖ ^ 2 * (L * E i) := mul_le_mul_of_nonneg_left ha (sq_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  obtain ⟨Lr, hLr, hre⟩ := ball_patch_poincare μ K hc hp (fun i z => Complex.reCLM (f i z))
    E hE (fun i => Complex.reCLM.continuous.comp (hf i)) (hProject Complex.reCLM)
  obtain ⟨Li, hLi, him⟩ := ball_patch_poincare μ K hc hp (fun i z => Complex.imCLM (f i z))
    E hE (fun i => Complex.imCLM.continuous.comp (hf i)) (hProject Complex.imCLM)
  refine ⟨Lr + Li, add_nonneg hLr hLi, fun i => ?_⟩
  obtain ⟨a, ha⟩ := hre i
  obtain ⟨b, hb⟩ := him i
  refine ⟨⟨a, b⟩, ?_⟩
  rw [complex_offset_integral μ hc (Subset.rfl) (f i) (hf i).continuousOn a b, add_mul]
  exact add_le_add ha hb

#print axioms complex_ball
#print axioms complex_patch

end Knot036.Tail
end
