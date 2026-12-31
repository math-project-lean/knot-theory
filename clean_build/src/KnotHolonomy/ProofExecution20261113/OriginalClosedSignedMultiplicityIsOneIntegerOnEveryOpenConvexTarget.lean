import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13700000
set_option synthInstance.maxHeartbeats 510000
set_option maxRecDepth 10000

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedSignedMultiplicityIsOneIntegerOnEveryOpenConvexTarget

open scoped Convolution

private abbrev Space := Fin 3 → ℝ

private theorem flatAverage (V : Set Space) (f : Space → ℝ) (hf : Integrable f)
    (htest : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∀ v : Space, (∫ y, f y * fderiv ℝ φ y v) = 0)
    (ψ : ContDiffBump (0 : Space)) (z : Space) (hz : closedBall z ψ.rOut ⊆ V) :
    HasFDerivAt (ψ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
      (0 : Space →L[ℝ] ℝ) z := by
  let g : Space → ℝ := ψ.normed volume
  let φ := fun y => g (z - y)
  have hg : ContDiff ℝ ∞ g := ψ.contDiff_normed
  have hc : HasCompactSupport g := ψ.hasCompactSupport_normed
  have hφ : ContDiff ℝ ∞ φ := hg.comp (contDiff_const.sub contDiff_id)
  have hcφ : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft z)
  have hs : tsupport φ ⊆ V := by
    refine Set.Subset.trans ?_ hz
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hy' : z - y ∈ support (ψ.normed volume) := hy
    rw [ψ.support_normed_eq, mem_ball, dist_zero_right] at hy'
    rw [mem_closedBall, dist_comm, dist_eq_norm_sub]
    exact hy'.le
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hd := hc.hasFDerivAt_convolution_left L hg₁ hf.locallyIntegrable z
  have hzero : (fderiv ℝ g ⋆[L.precompL Space, volume] f) z = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [← convolution_flip]
    change (f ⋆[L.flip.precompR Space, volume] fderiv ℝ g) z v = 0
    rw [convolution_precompR_apply L.flip hf.locallyIntegrable (hc.fderiv ℝ)
      (hg₁.continuous_fderiv one_ne_zero), convolution_def]
    refine Eq.trans ?_ (htest φ hφ hcφ hs (-v))
    apply integral_congr_ae
    filter_upwards with y
    have hsub : HasFDerivAt (fun t : Space => z - t) (-ContinuousLinearMap.id ℝ Space) y :=
      (hasFDerivAt_id y).const_sub z
    have hchain := ((hg₁.differentiable one_ne_zero (z - y)).hasFDerivAt.comp y hsub).fderiv
    change fderiv ℝ φ y = _ at hchain
    rw [hchain]
    change fderiv ℝ g (z - y) v * f y = f y * fderiv ℝ g (z - y) (- -v)
    rw [neg_neg, mul_comm]
  rw [hzero] at hd
  exact hd

theorem an_integrable_integer_multiplicity_annihilating_all_first_derivatives_is_a_single_integer_on_each_open_convex_target :
  let E := Fin 3 → ℝ
    ∀ (V : Set E) (f : E → ℝ), IsOpen V → Convex ℝ V → V.Nonempty →
    Integrable f → (∀ᵐ y, ∃ n : ℤ, f y = (n : ℝ)) →
    (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∀ v : E, (∫ y, f y * fderiv ℝ φ y v) = 0) →
    ∃ n : ℤ, ∀ᵐ y ∂volume.restrict V, f y = (n : ℝ) := by
  intro E V f hV hv hne hf hint htest
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let ψ : ℕ → ContDiffBump (0 : Space) :=
    fun n => ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  have ht : Tendsto (fun n => (ψ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ n in atTop, (ψ n).rOut ≤ 2 * (ψ n).rIn := by
    filter_upwards with n
    change r n ≤ 2 * (r n / 2)
    exact (mul_div_cancel₀ (r n) (two_ne_zero : (2 : ℝ) ≠ 0)).symm.le
  let F : ℕ → Space → ℝ := fun n => (ψ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have htend : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := ψ) ht hratio hf.locallyIntegrable
  obtain ⟨x, hx, hxlim, k, hk⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hV.measure_pos volume hne).ne' (ae_restrict_of_ae (htend.and hint))
  refine ⟨k, ?_⟩
  filter_upwards [ae_restrict_mem hV.measurableSet, ae_restrict_of_ae htend] with y hy hylim
  refine Eq.trans (tendsto_nhds_unique_of_eventuallyEq hylim hxlim ?_) hk
  have hseg : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := hseg.exists_cthickening_subset_open hV (hv.segment_subset hx hy)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  have hd (z : Space) (hz : z ∈ segment ℝ x y) :
      HasFDerivWithinAt (F n) (0 : Space →L[ℝ] ℝ) (segment ℝ x y) z := by
    apply HasFDerivAt.hasFDerivWithinAt
    apply flatAverage V f hf htest (ψ n) z
    exact (closedBall_subset_closedBall hn.le).trans
      ((closedBall_subset_cthickening hz δ).trans hsub)
  have he := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun _ => (0 : Space →L[ℝ] ℝ)) (C := 0) hd (fun _ _ => (norm_zero).le)
    (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using he

end KnotHolonomy.ProofExecution20261113.OriginalClosedSignedMultiplicityIsOneIntegerOnEveryOpenConvexTarget
