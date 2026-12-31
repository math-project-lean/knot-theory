import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDerivativeSupportAndProduct
import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactWeakDerivativeFourier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Fourier.FourierTransform

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace FourierTransform

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalCodimensionTwoSobolevExtension

private theorem deriv_smoothTransition_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  have hdiff : DifferentiableAt ℝ Real.smoothTransition t :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero t
  have hagree : Set.EqOn Real.smoothTransition (fun _ => (0 : ℝ)) (Set.Iic 0) :=
    fun _ hs => Real.smoothTransition.zero_of_nonpos hs
  have h1 : HasDerivWithinAt Real.smoothTransition 0 (Set.Iic 0) t :=
    (hasDerivWithinAt_const t (Set.Iic 0) (0 : ℝ)).congr hagree
      (Real.smoothTransition.zero_of_nonpos ht)
  have h2 : HasDerivWithinAt Real.smoothTransition (deriv Real.smoothTransition t) (Set.Iic 0) t :=
    hdiff.hasDerivAt.hasDerivWithinAt
  exact (h2.derivWithin (uniqueDiffOn_Iic (0 : ℝ) t ht)).symm.trans
    (h1.derivWithin (uniqueDiffOn_Iic (0 : ℝ) t ht))

private theorem deriv_smoothTransition_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  have hdiff : DifferentiableAt ℝ Real.smoothTransition t :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero t
  have hagree : Set.EqOn Real.smoothTransition (fun _ => (1 : ℝ)) (Set.Ici 1) :=
    fun _ hs => Real.smoothTransition.one_of_one_le hs
  have h1 : HasDerivWithinAt Real.smoothTransition 0 (Set.Ici 1) t :=
    (hasDerivWithinAt_const t (Set.Ici 1) (1 : ℝ)).congr hagree
      (Real.smoothTransition.one_of_one_le ht)
  have h2 : HasDerivWithinAt Real.smoothTransition (deriv Real.smoothTransition t) (Set.Ici 1) t :=
    hdiff.hasDerivAt.hasDerivWithinAt
  exact (h2.derivWithin (uniqueDiffOn_Ici (1 : ℝ) t ht)).symm.trans
    (h1.derivWithin (uniqueDiffOn_Ici (1 : ℝ) t ht))

private theorem integral_inv_Ioo {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ r in Set.Ioo a b, r⁻¹) = Real.log b - Real.log a := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log) (fun x hx => ?_) ?_
  · rw [Set.uIcc_of_le hab] at hx
    exact Real.hasDerivAt_log (lt_of_lt_of_le ha hx.1).ne'
  · refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le ha hx.1).ne'

private theorem norm_fderiv_norm_le_one (z : ℂ) :
    ‖fderiv ℝ (norm : ℂ → ℝ) z‖ ≤ 1 := by
  have hlip : LipschitzWith 1 (norm : ℂ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa [one_mul, Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
  simpa using norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := z)

theorem normal_log_cutoff_has_vanishing_capacity_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        let L := Real.log (ε⁻¹);
        let η := fun z : ℂ => if z = 0 then 0 else
          Real.smoothTransition ((Real.log ‖z‖ - 2 * Real.log ε) / L);
        ContDiff ℝ ∞ η ∧ (∀ z : ℂ, 0 ≤ η z ∧ η z ≤ 1) ∧
          (∀ z : ℂ, ‖z‖ ≤ ε ^ 2 → η z = 0) ∧
          (∀ z : ℂ, ε ≤ ‖z‖ → η z = 1) ∧
          (∀ z : ℂ, z ∉ {z : ℂ | ε ^ 2 < ‖z‖ ∧ ‖z‖ < ε} → fderiv ℝ η z = 0) ∧
          (∀ z : ℂ, ε ^ 2 < ‖z‖ → ‖z‖ < ε →
            ‖fderiv ℝ η z‖ ≤ C / (‖z‖ * L)) ∧
          Integrable (fun z : ℂ => ‖fderiv ℝ η z‖ ^ 2) volume ∧
          (∫ z : ℂ, ‖fderiv ℝ η z‖ ^ 2) ≤ (2 * Real.pi * C ^ 2) / L := by
  have hst_deriv_cont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hst_deriv_cont.continuousOn (s := Set.Icc (0 : ℝ) 1))
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hC_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv Real.smoothTransition t| ≤ C := by
    intro t ht
    exact (by simpa [Real.norm_eq_abs] using hC₀ t ht : |deriv Real.smoothTransition t| ≤ C₀).trans
      (le_max_left C₀ 0)
  refine ⟨C, hC_nn, ?_⟩
  intro ε hε0 hε1 L η
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε2_lt : ε ^ 2 < ε := by nlinarith
  have hL_eq : L = -Real.log ε := Real.log_inv ε
  have hL_pos : 0 < L := Real.log_pos ((one_lt_inv₀ hε0).mpr hε1)
  have hL_ne : L ≠ 0 := hL_pos.ne'
  let u : ℂ → ℝ := fun z => (Real.log ‖z‖ - 2 * Real.log ε) / L
  let g : ℝ → ℝ := fun r => Real.smoothTransition ((Real.log r - 2 * Real.log ε) / L)
  have hu_le_zero : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ε ^ 2 → u z ≤ 0 := by
    intro z hz hle
    have hlog : Real.log ‖z‖ ≤ 2 * Real.log ε := by
      have h1 := Real.log_le_log (norm_pos_iff.mpr hz) hle
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog) hL_pos.le
  have hu_ge_one : ∀ z : ℂ, ε ≤ ‖z‖ → 1 ≤ u z := by
    intro z hge
    have hlog : Real.log ε ≤ Real.log ‖z‖ := Real.log_le_log hε0 hge
    rw [show u z = (Real.log ‖z‖ - 2 * Real.log ε) / L from rfl, one_le_div hL_pos]
    linarith [hL_eq]
  have hu_mem_Icc : ∀ z : ℂ, ε ^ 2 < ‖z‖ → ‖z‖ < ε → u z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z hgt hlt
    have hlog1 : 2 * Real.log ε < Real.log ‖z‖ := by
      have h1 := Real.log_lt_log hε2_pos hgt
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlog2 : Real.log ‖z‖ < Real.log ε := Real.log_lt_log (lt_trans hε2_pos hgt) hlt
    constructor
    · exact div_nonneg (sub_nonneg.mpr hlog1.le) hL_pos.le
    · rw [div_le_one hL_pos]
      linarith [hL_eq]
  have hη_bounds : ∀ z : ℂ, 0 ≤ η z ∧ η z ≤ 1 := by
    intro z
    dsimp only [η]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hη_zero : ∀ z : ℂ, ‖z‖ ≤ ε ^ 2 → η z = 0 := by
    intro z hle
    dsimp only [η]
    split_ifs with hz
    · rfl
    · exact Real.smoothTransition.zero_of_nonpos (hu_le_zero z hz hle)
  have hη_one : ∀ z : ℂ, ε ≤ ‖z‖ → η z = 1 := by
    intro z hge
    have hz : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε0 hge)
    dsimp only [η]
    simp only [hz, ↓reduceIte]
    exact Real.smoothTransition.one_of_one_le (hu_ge_one z hge)
  have hη_eq_g : ∀ z : ℂ, z ≠ 0 → η =ᶠ[𝓝 z] (g ∘ norm) := by
    intro z hz
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    dsimp only [η, Function.comp_apply, g]
    simp only [hw, ↓reduceIte]
  have hη_smooth : ContDiff ℝ ∞ η := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖z‖ < ε ^ 2
    · have hev : η =ᶠ[𝓝 z] fun _ : ℂ => (0 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hz :
            z ∈ Metric.ball (0 : ℂ) (ε ^ 2))] with w hw
        have hw' : ‖w‖ < ε ^ 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
        exact hη_zero w hw'.le
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε2_pos (not_lt.mp hz))
      have hnorm_cd : ContDiffAt ℝ ∞ (norm : ℂ → ℝ) z := contDiffAt_norm ℝ hz_ne
      have hlog_cd : ContDiffAt ℝ ∞ Real.log ‖z‖ :=
        Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hz_ne)
      have haff_cd : ContDiffAt ℝ ∞ (fun t : ℝ => (t - 2 * Real.log ε) / L) (Real.log ‖z‖) :=
        (contDiffAt_id.sub contDiffAt_const).div_const L
      have hg_cd : ContDiffAt ℝ ∞ g ‖z‖ :=
        Real.smoothTransition.contDiffAt.comp ‖z‖ (haff_cd.comp ‖z‖ hlog_cd)
      exact (hg_cd.comp z hnorm_cd).congr_of_eventuallyEq (hη_eq_g z hz_ne)
  have hfderiv_ne : ∀ z : ℂ, z ≠ 0 →
      fderiv ℝ η z =
        (deriv Real.smoothTransition (u z) / (‖z‖ * L)) • fderiv ℝ (norm : ℂ → ℝ) z := by
    intro z hz
    have hndiff : DifferentiableAt ℝ (norm : ℂ → ℝ) z :=
      (contDiffAt_norm (n := 1) ℝ hz).differentiableAt (by simp)
    have hlog : HasDerivAt Real.log (‖z‖⁻¹) ‖z‖ :=
      Real.hasDerivAt_log (norm_ne_zero_iff.mpr hz)
    have haff : HasDerivAt (fun t : ℝ => (t - 2 * Real.log ε) / L) (1 / L) (Real.log ‖z‖) :=
      ((hasDerivAt_id (Real.log ‖z‖)).sub_const (2 * Real.log ε)).div_const L
    have hu_d : HasDerivAt (fun r : ℝ => (Real.log r - 2 * Real.log ε) / L)
        ((1 / L) * ‖z‖⁻¹) ‖z‖ :=
      haff.comp ‖z‖ hlog
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u z)) (u z) :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero (u z)).hasDerivAt
    have hg_d0 := hst.comp ‖z‖ hu_d
    have hg_d : HasDerivAt g (deriv Real.smoothTransition (u z) * ((1 / L) * ‖z‖⁻¹)) ‖z‖ := hg_d0
    have hcomp := hg_d.comp_hasFDerivAt z hndiff.hasFDerivAt
    rw [(hη_eq_g z hz).fderiv_eq (𝕜 := ℝ), hcomp.fderiv]
    congr 1
    field_simp [norm_ne_zero_iff.mpr hz, hL_ne]
  have hfderiv_zero_outside :
      ∀ z : ℂ, z ∉ {z : ℂ | ε ^ 2 < ‖z‖ ∧ ‖z‖ < ε} → fderiv ℝ η z = 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have hev : η =ᶠ[𝓝 (0 : ℂ)] fun _ : ℂ => (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε2_pos] with w hw
        have hw' : ‖w‖ < ε ^ 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
        exact hη_zero w hw'.le
      rw [hev.fderiv_eq (𝕜 := ℝ), (hasFDerivAt_const (0 : ℝ) (0 : ℂ)).fderiv]
    · rw [hfderiv_ne z hz0]
      have hcases : ‖z‖ ≤ ε ^ 2 ∨ ε ≤ ‖z‖ := by
        simp only [Set.mem_ofPred_eq, not_and_or, not_lt] at hz
        exact hz
      rcases hcases with hle | hge
      · rw [deriv_smoothTransition_zero_of_nonpos (hu_le_zero z hz0 hle), zero_div, zero_smul]
      · rw [deriv_smoothTransition_zero_of_one_le (hu_ge_one z hge), zero_div, zero_smul]
  have hfderiv_annulus :
      ∀ z : ℂ, ε ^ 2 < ‖z‖ → ‖z‖ < ε → ‖fderiv ℝ η z‖ ≤ C / (‖z‖ * L) := by
    intro z hgt hlt
    have hz_pos : 0 < ‖z‖ := lt_trans hε2_pos hgt
    have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
    rw [hfderiv_ne z hz0, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos hz_pos hL_pos)]
    calc
      |deriv Real.smoothTransition (u z)| / (‖z‖ * L) * ‖fderiv ℝ (norm : ℂ → ℝ) z‖
          ≤ (C / (‖z‖ * L)) * 1 := by
            refine mul_le_mul ?_ (norm_fderiv_norm_le_one z) (norm_nonneg _)
              (div_nonneg hC_nn (mul_pos hz_pos hL_pos).le)
            exact div_le_div_of_nonneg_right (hC_bound (u z) (hu_mem_Icc z hgt hlt))
              (mul_pos hz_pos hL_pos).le
      _ = C / (‖z‖ * L) := mul_one _
  have hint_lhs : Integrable (fun z : ℂ => ‖fderiv ℝ η z‖ ^ 2) volume := by
    have hcont : Continuous (fun z : ℂ => ‖fderiv ℝ η z‖ ^ 2) :=
      ((hη_smooth.continuous_fderiv (by simp)).norm).pow 2
    have hsupp : Function.support (fun z : ℂ => ‖fderiv ℝ η z‖ ^ 2) ⊆
        Metric.closedBall (0 : ℂ) ε := by
      intro z hz
      by_contra hnot
      have hgt : ε < ‖z‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
      have hzero : fderiv ℝ η z = 0 := hfderiv_zero_outside z (by
        simp only [Set.mem_ofPred_eq, not_and_or, not_lt]
        exact Or.inr hgt.le)
      exact hz (by simp [hzero])
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) ε) hsupp)
  let A : Set ℂ := {z : ℂ | ε ^ 2 < ‖z‖ ∧ ‖z‖ < ε}
  let h : ℂ → ℝ := A.indicator (fun z => (C / (‖z‖ * L)) ^ 2)
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hint_h : Integrable h volume := by
    have hdom_int : Integrable
        ((Metric.closedBall (0 : ℂ) ε).indicator (fun _ : ℂ => (C / (ε ^ 2 * L)) ^ 2)) volume :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (integrableOn_const (hs := (isCompact_closedBall (0 : ℂ) ε).measure_lt_top.ne))
    have hmeas : AEStronglyMeasurable h volume :=
      (((measurable_const.div (continuous_norm.measurable.mul measurable_const)).pow_const 2).indicator
        hA_open.measurableSet).aestronglyMeasurable
    refine hdom_int.mono' hmeas (Eventually.of_forall fun z => ?_)
    by_cases hzA : z ∈ A
    · have hzB : z ∈ Metric.closedBall (0 : ℂ) ε := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hzA.2.le
      dsimp only [h]
      rw [Set.indicator_of_mem hzA, Set.indicator_of_mem hzB, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
      have hle_div : C / (‖z‖ * L) ≤ C / (ε ^ 2 * L) := by
        refine div_le_div_of_nonneg_left hC_nn (mul_pos hε2_pos hL_pos) ?_
        exact mul_le_mul_of_nonneg_right hzA.1.le hL_pos.le
      exact pow_le_pow_left₀ (div_nonneg hC_nn (mul_pos (lt_trans hε2_pos hzA.1) hL_pos).le)
        hle_div 2
    · dsimp only [h]
      rw [Set.indicator_of_notMem hzA, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) z
  have hbound_int : (∫ z : ℂ, ‖fderiv ℝ η z‖ ^ 2) ≤ (2 * Real.pi * C ^ 2) / L := by
    have hle : ∀ z : ℂ, ‖fderiv ℝ η z‖ ^ 2 ≤ h z := by
      intro z
      by_cases hzA : z ∈ A
      · dsimp only [h]
        rw [Set.indicator_of_mem hzA]
        exact pow_le_pow_left₀ (norm_nonneg _) (hfderiv_annulus z hzA.1 hzA.2) 2
      · dsimp only [h]
        rw [Set.indicator_of_notMem hzA, hfderiv_zero_outside z hzA, norm_zero, zero_pow two_ne_zero]
    have hmono : (∫ z : ℂ, ‖fderiv ℝ η z‖ ^ 2) ≤ ∫ z : ℂ, h z :=
      integral_mono hint_lhs hint_h hle
    have hh_val : (∫ z : ℂ, h z) = (2 * Real.pi * C ^ 2) / L := by
      rw [← Complex.integral_comp_polarCoord_symm h]
      let g₁ : ℝ → ℝ := (Set.Ioo (ε ^ 2) ε).indicator (fun r => (C ^ 2 / L ^ 2) * r⁻¹)
      let g₂ : ℝ → ℝ := fun _ => (1 : ℝ)
      have hcongr :
          (∫ p in Complex.polarCoord.target, p.1 • h (Complex.polarCoord.symm p)) =
            ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, g₁ p.1 * g₂ p.2 := by
        rw [Complex.polarCoord_target]
        refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
        have hp1 : 0 < p.1 := hp.1
        have hnorm_p : ‖Complex.polarCoord.symm p‖ = p.1 := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
        have hmem_iff : Complex.polarCoord.symm p ∈ A ↔ p.1 ∈ Set.Ioo (ε ^ 2) ε := by
          simp only [A, Set.mem_ofPred_eq, Set.mem_Ioo, hnorm_p]
        dsimp only [h, g₁, g₂]
        by_cases hI : p.1 ∈ Set.Ioo (ε ^ 2) ε
        · rw [Set.indicator_of_mem (hmem_iff.mpr hI), Set.indicator_of_mem hI,
            hnorm_p, smul_eq_mul, mul_one]
          have hp1_ne : p.1 ≠ 0 := hp1.ne'
          field_simp [hp1_ne, hL_ne]
        · rw [Set.indicator_of_notMem (mt hmem_iff.mp hI), Set.indicator_of_notMem hI,
            smul_zero, zero_mul]
      change (∫ p in Complex.polarCoord.target, p.1 • h (Complex.polarCoord.symm p)) = _
      rw [hcongr]
      change (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, g₁ p.1 * g₂ p.2
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) = _
      rw [setIntegral_prod_mul g₁ g₂ (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)]
      have hθ : (∫ θ in Set.Ioo (-Real.pi) Real.pi, g₂ θ) = 2 * Real.pi := by
        dsimp only [g₂]
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
        ring
      have hr : (∫ r in Set.Ioi (0 : ℝ), g₁ r) = C ^ 2 / L := by
        dsimp only [g₁]
        rw [setIntegral_indicator measurableSet_Ioo]
        have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioo (ε ^ 2) ε = Set.Ioo (ε ^ 2) ε := by
          ext r
          simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
          exact ⟨fun h => h.2, fun h => ⟨lt_trans hε2_pos h.1, h⟩⟩
        rw [hinter, integral_const_mul, integral_inv_Ioo hε2_pos hε2_lt.le,
          Real.log_pow, Nat.cast_ofNat]
        have hdiff : Real.log ε - 2 * Real.log ε = L := by linarith [hL_eq]
        rw [hdiff]
        field_simp [hL_ne]
      rw [hr, hθ]
      ring
    linarith
  exact ⟨hη_smooth, hη_bounds, hη_zero, hη_one, hfderiv_zero_outside, hfderiv_annulus,
    hint_lhs, hbound_int⟩

private theorem eLpNorm_withDensity_restrict_le
    {U K : Set E4} {ρ : E4 → ℝ} {Mρ : ℝ}
    (hU : IsOpen U) (hρ_meas : Measurable ρ)
    (hρ_le : ∀ x ∈ K, ρ x ≤ Mρ)
    {G : Type*} [NormedAddCommGroup G] {g : E4 → G}
    (hg_meas_μ : AEStronglyMeasurable g
      ((volume.withDensity fun x : E4 => ENNReal.ofReal (ρ x)).restrict U))
    (hg_meas_v : AEStronglyMeasurable g volume)
    (hg_supp : ∀ x ∉ K, g x = 0) :
    eLpNorm g 2 ((volume.withDensity fun x : E4 => ENNReal.ofReal (ρ x)).restrict U) ≤
      (ENNReal.ofReal Mρ) ^ (1 / 2 : ℝ) * eLpNorm g 2 volume := by
  let μ := (volume.withDensity fun x : E4 => ENNReal.ofReal (ρ x)).restrict U
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_meas_μ,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_meas_v,
    ENNReal.toReal_ofNat]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  change (∫⁻ x in U, ‖g x‖ₑ ^ (2 : ℝ) ∂(volume.withDensity fun x : E4 => ENNReal.ofReal (ρ x))) ≤ _
  have hρ_enn : Measurable (fun x : E4 => ENNReal.ofReal (ρ x)) := ENNReal.measurable_ofReal.comp hρ_meas
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume
    hρ_enn (fun x => ‖g x‖ₑ ^ (2 : ℝ))
    hU.measurableSet (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    (∫⁻ x in U, ((fun x : E4 => ENNReal.ofReal (ρ x)) * fun x => ‖g x‖ₑ ^ (2 : ℝ)) x ∂volume)
        ≤ ∫⁻ x in U, ENNReal.ofReal Mρ * ‖g x‖ₑ ^ (2 : ℝ) ∂volume := by
          refine setLIntegral_mono' hU.measurableSet fun x _ => ?_
          change ENNReal.ofReal (ρ x) * ‖g x‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal Mρ * ‖g x‖ₑ ^ (2 : ℝ)
          by_cases hxK : x ∈ K
          · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hρ_le x hxK)) zero_le
          · simp [hg_supp x hxK]
    _ ≤ ∫⁻ x : E4, ENNReal.ofReal Mρ * ‖g x‖ₑ ^ (2 : ℝ) ∂volume :=
          setLIntegral_le_lintegral U _
    _ = ENNReal.ofReal Mρ * ∫⁻ x : E4, ‖g x‖ₑ ^ (2 : ℝ) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem lintegral_sq_le_normal
    (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    {R : ℝ} {K : Set E4}
    (hK_proj : ∀ x ∈ K,
      (WithLp.ofLp (split x)).1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    {G : Type*} [NormedAddCommGroup G] {g : E4 → G} {b : ℂ → ℝ}
    (hb_meas : Measurable b) (hg_supp : ∀ x ∉ K, g x = 0)
    (hg_le : ∀ x ∈ K, ‖g x‖ ≤ b (WithLp.ofLp (split x)).2) :
    (∫⁻ x : E4, ‖g x‖ₑ ^ (2 : ℝ) ∂volume) ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) *
        ∫⁻ z : ℂ, ENNReal.ofReal (b z ^ 2) ∂volume := by
  let T := EuclideanSpace ℝ (Fin 2)
  let e : E4 → T × ℂ := fun x => WithLp.ofLp (split x)
  have he_mp : MeasurePreserving e (volume : Measure E4)
      ((volume : Measure T).prod (volume : Measure ℂ)) :=
    (WithLp.volume_preserving_ofLp T ℂ).comp split.measurePreserving
  let BT : Set T := Metric.closedBall (0 : T) R
  let f₁ : T → ℝ≥0∞ := BT.indicator (fun _ => (1 : ℝ≥0∞))
  let f₂ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (b z ^ 2)
  have hf₁ : Measurable f₁ := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have hf₂ : Measurable f₂ := ENNReal.measurable_ofReal.comp (hb_meas.pow_const 2)
  calc
    (∫⁻ x : E4, ‖g x‖ₑ ^ (2 : ℝ) ∂volume)
        ≤ ∫⁻ x : E4, (fun p : T × ℂ => f₁ p.1 * f₂ p.2) (e x) ∂volume := by
          refine lintegral_mono fun x => ?_
          rw [← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_two]
          by_cases hxK : x ∈ K
          · dsimp only [f₁, f₂]
            rw [Set.indicator_of_mem (hK_proj x hxK), one_mul]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hg_le x hxK) 2)
          · rw [hg_supp x hxK, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
            exact zero_le
    _ = ∫⁻ p : T × ℂ, f₁ p.1 * f₂ p.2 ∂((volume : Measure T).prod (volume : Measure ℂ)) :=
          he_mp.lintegral_comp ((hf₁.comp measurable_fst).mul (hf₂.comp measurable_snd))
    _ = (∫⁻ t : T, f₁ t ∂volume) * ∫⁻ z : ℂ, f₂ z ∂volume :=
          lintegral_prod_mul hf₁.aemeasurable hf₂.aemeasurable
    _ = volume BT * ∫⁻ z : ℂ, ENNReal.ofReal (b z ^ 2) ∂volume := by
          dsimp only [f₁, f₂]
          rw [show (fun _ : T => (1 : ℝ≥0∞)) = 1 from rfl,
            lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]

private theorem memLp_of_K
    {U K : Set E4} {ρ : E4 → ℝ} {Mρ : ℝ}
    (hU : IsOpen U) (hρ_meas : Measurable ρ) (hKC : IsCompact K)
    (hρ_le : ∀ x ∈ K, ρ x ≤ Mρ)
    {G : Type*} [NormedAddCommGroup G] {g : E4 → G}
    (hg_cont : Continuous g) (hgK : tsupport g ⊆ K) :
    MemLp g 2 ((volume.withDensity fun x : E4 => ENNReal.ofReal (ρ x)).restrict U) := by
  have hgC : HasCompactSupport g := hKC.of_isClosed_subset (isClosed_tsupport _) hgK
  have hg_vol : MemLp g 2 volume := hg_cont.memLp_of_hasCompactSupport hgC
  have hle := eLpNorm_withDensity_restrict_le hU hρ_meas hρ_le
    hg_cont.aestronglyMeasurable hg_cont.aestronglyMeasurable
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hgK h)))
  exact lt_of_le_of_lt hle
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      hg_vol.eLpNorm_lt_top)

private theorem eLpNorm_two_add_le {G : Type*} [NormedAddCommGroup G] {μ : Measure E4}
    {f g : E4 → G} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x + g x) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ := by
  have hfg : AEStronglyMeasurable (fun x => f x + g x) μ := hf.add hg
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hfg,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    ENNReal.toReal_ofNat]
  calc
    (∫⁻ x, ‖f x + g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
        ≤ (∫⁻ x, ((fun y => ‖f y‖ₑ) + (fun y => ‖g y‖ₑ)) x ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
          refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          change ‖f x + g x‖ₑ ≤ ‖f x‖ₑ + ‖g x‖ₑ
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_add_le (f x) (g x))
    _ ≤ (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) +
          (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
          ENNReal.lintegral_Lp_add_le hf.enorm hg.enorm (by norm_num : (1 : ℝ) ≤ 2)

private theorem eLpNorm_two_sub_le {G : Type*} [NormedAddCommGroup G] {μ : Measure E4}
    {f g : E4 → G} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x - g x) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ := by
  have hfg : AEStronglyMeasurable (fun x => f x - g x) μ := hf.sub hg
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hfg,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    ENNReal.toReal_ofNat]
  calc
    (∫⁻ x, ‖f x - g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
        ≤ (∫⁻ x, ((fun y => ‖f y‖ₑ) + (fun y => ‖g y‖ₑ)) x ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
          refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          change ‖f x - g x‖ₑ ≤ ‖f x‖ₑ + ‖g x‖ₑ
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_sub_le (f x) (g x))
    _ ≤ (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) +
          (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
          ENNReal.lintegral_Lp_add_le hf.enorm hg.enorm (by norm_num : (1 : ℝ) ≤ 2)

theorem compact_full_axis_tests_are_limits_of_deleted_axis_tests.{u} :
    let T := EuclideanSpace ℝ (Fin 2);
    let P := WithLp 2 (T × ℂ);
    ∀ (split : E4 ≃ₗᵢ[ℝ] P),
      let normal := fun x : E4 => (WithLp.ofLp (split x)).2;
      let Z := {x : E4 | normal x = 0};
      ∀ (U : Set E4) (ρ : E4 → ℝ),
        IsOpen U → Measurable ρ → ContinuousOn ρ U → (∀ x ∈ U, 0 < ρ x) →
        let μ := (volume.withDensity fun x : E4 => ENNReal.ofReal (ρ x)).restrict U;
        ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E4 → F),
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
          ∃ ψ : ℕ → E4 → F,
            (∀ n, ContDiff ℝ ∞ (ψ n) ∧ HasCompactSupport (ψ n) ∧
              tsupport (ψ n) ⊆ tsupport φ ∧ tsupport (ψ n) ⊆ U \ Z ∧
              MemLp (ψ n) 2 μ ∧ MemLp (fderiv ℝ (ψ n)) 2 μ) ∧
            MemLp φ 2 μ ∧ MemLp (fderiv ℝ φ) 2 μ ∧
            Tendsto (fun n : ℕ => eLpNorm (fun x => ψ n x - φ x) 2 μ) atTop (𝓝 0) ∧
            Tendsto (fun n : ℕ =>
              eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ φ x) 2 μ) atTop (𝓝 0) := by
  intro T P split normal Z U ρ hU hρ_meas hρ_cont _hρ_pos μ F _ _ φ hφ hφC hφU
  obtain ⟨C, hC_nn, hcap⟩ := normal_log_cutoff_has_vanishing_capacity_bound
  let eCLE : E4 ≃L[ℝ] T × ℂ :=
    split.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ T ℂ)
  let normalCLM : E4 →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ T ℂ).comp eCLE.toContinuousLinearMap
  have hnormal_eq : ∀ x : E4, normalCLM x = normal x := fun _ => rfl
  have hnormal_opNorm : ‖normalCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul, hnormal_eq, ← split.norm_map x]
      exact WithLp.norm_snd_le (x := (split x : WithLp 2 (T × ℂ)))
  let K : Set E4 := tsupport φ
  have hK_compact : IsCompact K := hφC
  obtain ⟨Mρ₀, hMρ₀⟩ := hK_compact.exists_bound_of_continuousOn (hρ_cont.mono hφU)
  let Mρ : ℝ := max Mρ₀ 0
  have hρ_le : ∀ x ∈ K, ρ x ≤ Mρ := fun x hx =>
    ((le_abs_self (ρ x)).trans (by simpa [Real.norm_eq_abs] using hMρ₀ x hx)).trans
      (le_max_left Mρ₀ 0)
  have hK_fst_compact : IsCompact ((fun x : E4 => (WithLp.ofLp (split x)).1) '' K) :=
    hK_compact.image (continuous_fst.comp eCLE.continuous)
  obtain ⟨R₀, hR₀⟩ := hK_fst_compact.isBounded.subset_closedBall (0 : T)
  let R : ℝ := max R₀ 0
  have hK_proj : ∀ x ∈ K, (WithLp.ofLp (split x)).1 ∈ Metric.closedBall (0 : T) R := fun x hx =>
    Metric.closedBall_subset_closedBall (le_max_left R₀ 0) (hR₀ ⟨x, hx, rfl⟩)
  have hBT_lt_top : volume (Metric.closedBall (0 : T) R) ≠ ⊤ :=
    (isCompact_closedBall (0 : T) R).measure_lt_top.ne
  obtain ⟨Mφ₀, hMφ₀⟩ := hφC.exists_bound_of_continuous hφ.continuous
  let Mφ : ℝ := max Mφ₀ 0
  have hMφ_nn : 0 ≤ Mφ := le_max_right Mφ₀ 0
  have hφ_le : ∀ x : E4, ‖φ x‖ ≤ Mφ := fun x => (hMφ₀ x).trans (le_max_left Mφ₀ 0)
  have hdφ_cont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hdφ_supp_sub : tsupport (fderiv ℝ φ) ⊆ K := tsupport_fderiv_subset ℝ
  have hdφC : HasCompactSupport (fderiv ℝ φ) :=
    hφC.of_isClosed_subset (isClosed_tsupport _) hdφ_supp_sub
  obtain ⟨Mdφ₀, hMdφ₀⟩ := hdφC.exists_bound_of_continuous hdφ_cont
  let Mdφ : ℝ := max Mdφ₀ 0
  have hMdφ_nn : 0 ≤ Mdφ := le_max_right Mdφ₀ 0
  have hdφ_le : ∀ x : E4, ‖fderiv ℝ φ x‖ ≤ Mdφ := fun x => (hMdφ₀ x).trans (le_max_left Mdφ₀ 0)
  let ε : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n => pow_pos (by norm_num) (n + 1)
  have hε_lt_one : ∀ n, ε n < 1 := fun n => pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
  let L : ℕ → ℝ := fun n => Real.log ((ε n)⁻¹)
  let η : ℕ → ℂ → ℝ := fun n z =>
    if z = 0 then 0 else Real.smoothTransition ((Real.log ‖z‖ - 2 * Real.log (ε n)) / L n)
  let χ : ℕ → E4 → ℝ := fun n x => η n (normal x)
  let ψ : ℕ → E4 → F := fun n x => χ n x • φ x
  have hη_props : ∀ n, ContDiff ℝ ∞ (η n) ∧ (∀ z : ℂ, 0 ≤ η n z ∧ η n z ≤ 1) ∧
      (∀ z : ℂ, ‖z‖ ≤ (ε n) ^ 2 → η n z = 0) ∧
      (∀ z : ℂ, ε n ≤ ‖z‖ → η n z = 1) ∧
      (∀ z : ℂ, z ∉ {z : ℂ | (ε n) ^ 2 < ‖z‖ ∧ ‖z‖ < ε n} → fderiv ℝ (η n) z = 0) ∧
      (∀ z : ℂ, (ε n) ^ 2 < ‖z‖ → ‖z‖ < ε n → ‖fderiv ℝ (η n) z‖ ≤ C / (‖z‖ * L n)) ∧
      Integrable (fun z : ℂ => ‖fderiv ℝ (η n) z‖ ^ 2) volume ∧
      (∫ z : ℂ, ‖fderiv ℝ (η n) z‖ ^ 2) ≤ (2 * Real.pi * C ^ 2) / L n :=
    fun n => hcap (ε n) (hε_pos n) (hε_lt_one n)
  have hχ_smooth : ∀ n, ContDiff ℝ ∞ (χ n) := fun n =>
    (hη_props n).1.comp normalCLM.contDiff
  have hψ_props : ∀ n, ContDiff ℝ ∞ (ψ n) ∧ HasCompactSupport (ψ n) ∧
      tsupport (ψ n) ⊆ tsupport φ ∧ tsupport (ψ n) ⊆ U \ Z ∧
      MemLp (ψ n) 2 μ ∧ MemLp (fderiv ℝ (ψ n)) 2 μ := by
    intro n
    have hψ_sm : ContDiff ℝ ∞ (ψ n) := (hχ_smooth n).smul hφ
    have hψ_sub_K : tsupport (ψ n) ⊆ K := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
      by_contra hnot
      exact hx (by change χ n x • φ x = 0; rw [image_eq_zero_of_notMem_tsupport hnot, smul_zero])
    have hψC : HasCompactSupport (ψ n) :=
      hφC.of_isClosed_subset (isClosed_tsupport _) hψ_sub_K
    have hψ_disj : tsupport (ψ n) ⊆ Zᶜ := by
      have hclosed : IsClosed {x : E4 | (ε n) ^ 2 ≤ ‖normal x‖} :=
        isClosed_le continuous_const (continuous_norm.comp normalCLM.continuous)
      have hsub : Function.support (ψ n) ⊆ {x : E4 | (ε n) ^ 2 ≤ ‖normal x‖} := by
        intro x hx
        by_contra hnot
        have hlt : ‖normal x‖ < (ε n) ^ 2 := not_le.mp hnot
        have hη0 : χ n x = 0 := (hη_props n).2.2.1 (normal x) hlt.le
        exact hx (by change χ n x • φ x = 0; rw [hη0, zero_smul])
      refine (closure_minimal hsub hclosed).trans ?_
      intro x hx hxZ
      have hnorm0 : ‖normal x‖ = 0 := by rw [hxZ, norm_zero]
      have hpos : 0 < (ε n) ^ 2 := sq_pos_of_pos (hε_pos n)
      linarith [show (ε n) ^ 2 ≤ 0 from hnorm0 ▸ hx]
    have hψ_sub_UZ : tsupport (ψ n) ⊆ U \ Z :=
      Set.subset_sdiff.mpr ⟨hψ_sub_K.trans hφU, Set.disjoint_left.mpr fun x hx => hψ_disj hx⟩
    have hψ_Lp : MemLp (ψ n) 2 μ :=
      memLp_of_K hU hρ_meas hφC hρ_le hψ_sm.continuous hψ_sub_K
    have hdψ_Lp : MemLp (fderiv ℝ (ψ n)) 2 μ :=
      memLp_of_K hU hρ_meas hφC hρ_le (hψ_sm.continuous_fderiv (by simp))
        ((tsupport_fderiv_subset ℝ).trans hψ_sub_K)
    exact ⟨hψ_sm, hψC, hψ_sub_K, hψ_sub_UZ, hψ_Lp, hdψ_Lp⟩
  have hφ_Lp : MemLp φ 2 μ :=
    memLp_of_K hU hρ_meas hφC hρ_le hφ.continuous subset_rfl
  have hdφ_Lp : MemLp (fderiv ℝ φ) 2 μ :=
    memLp_of_K hU hρ_meas hφC hρ_le hdφ_cont hdφ_supp_sub
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact hbase.comp (tendsto_add_atTop_nat 1)
  have hball_tendsto :
      Tendsto (fun n : ℕ => volume (Metric.closedBall (0 : ℂ) (ε n))) atTop (𝓝 0) := by
    have hvol_eq : ∀ n, volume (Metric.closedBall (0 : ℂ) (ε n)) =
        ENNReal.ofReal ((ε n) ^ 2) * volume (Metric.ball (0 : ℂ) 1) := by
      intro n
      have h := Measure.addHaar_closedBall (volume : Measure ℂ) (0 : ℂ) (hε_pos n).le
      simpa only [Complex.finrank_real_complex] using h
    simp_rw [hvol_eq]
    have hsq : Tendsto (fun n : ℕ => (ε n) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero] using hε_tendsto.pow 2
    have hof : Tendsto (fun n : ℕ => ENNReal.ofReal ((ε n) ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal ((ε n) ^ 2)) atTop (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp hsq
      rwa [ENNReal.ofReal_zero] at h0
    have hball_ne_top : volume (Metric.ball (0 : ℂ) 1) ≠ ⊤ :=
      (Metric.isBounded_ball.measure_lt_top).ne
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hof (Or.inr hball_ne_top)
  have hcutoff_tail_tendsto : ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (g : E4 → G) (Mg : ℝ), Continuous g → tsupport g ⊆ K → 0 ≤ Mg → (∀ x, ‖g x‖ ≤ Mg) →
      Tendsto (fun n : ℕ => eLpNorm (fun x => (χ n x - 1) • g x) 2 volume) atTop (𝓝 0) := by
    intro G _ _ g Mg hg_cont hgK hMg hg_le
    have hle_n : ∀ n, eLpNorm (fun x => (χ n x - 1) • g x) 2 volume ≤
        (volume (Metric.closedBall (0 : T) R) *
          (ENNReal.ofReal (Mg ^ 2) * volume (Metric.closedBall (0 : ℂ) (ε n)))) ^ (1 / 2 : ℝ) := by
      intro n
      have hcont_n : Continuous (fun x => (χ n x - 1) • g x) :=
        ((hχ_smooth n).continuous.sub continuous_const).smul hg_cont
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hcont_n.aestronglyMeasurable, ENNReal.toReal_ofNat]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      let b : ℂ → ℝ := (Metric.closedBall (0 : ℂ) (ε n)).indicator (fun _ => Mg)
      have hb_meas : Measurable b := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
      have h1 := lintegral_sq_le_normal split hK_proj (g := fun x => (χ n x - 1) • g x) (b := b)
        hb_meas
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hgK h)), smul_zero])
        (fun x _ => by
          rw [norm_smul, Real.norm_eq_abs]
          by_cases hnorm : ‖normal x‖ ≤ ε n
          · have hmem : normal x ∈ Metric.closedBall (0 : ℂ) (ε n) := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
            dsimp only [b]
            rw [Set.indicator_of_mem hmem]
            have h01 := (hη_props n).2.1 (normal x)
            have habs : |χ n x - 1| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith
            calc
              |χ n x - 1| * ‖g x‖ ≤ 1 * Mg :=
                mul_le_mul habs (hg_le x) (norm_nonneg _) zero_le_one
              _ = Mg := one_mul Mg
          · have hge : ε n ≤ ‖normal x‖ := (not_le.mp hnorm).le
            have h1eq : χ n x = 1 := (hη_props n).2.2.2.1 (normal x) hge
            rw [h1eq, sub_self, abs_zero, zero_mul]
            exact Set.indicator_nonneg (fun _ _ => hMg) _)
      have h2 : (∫⁻ z : ℂ, ENNReal.ofReal (b z ^ 2) ∂volume) =
          ENNReal.ofReal (Mg ^ 2) * volume (Metric.closedBall (0 : ℂ) (ε n)) := by
        have hfun : (fun z : ℂ => ENNReal.ofReal (b z ^ 2)) =
            (Metric.closedBall (0 : ℂ) (ε n)).indicator (fun _ => ENNReal.ofReal (Mg ^ 2)) := by
          funext z
          dsimp only [b]
          by_cases hz : z ∈ Metric.closedBall (0 : ℂ) (ε n)
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, zero_pow two_ne_zero,
              ENNReal.ofReal_zero]
        rw [hfun, lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
      rwa [h2] at h1
    have hinner : Tendsto (fun n : ℕ =>
        volume (Metric.closedBall (0 : T) R) *
          (ENNReal.ofReal (Mg ^ 2) * volume (Metric.closedBall (0 : ℂ) (ε n)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ =>
          ENNReal.ofReal (Mg ^ 2) * volume (Metric.closedBall (0 : ℂ) (ε n))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul hball_tendsto (Or.inr ENNReal.ofReal_ne_top)
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h1 (Or.inr hBT_lt_top)
    have hpow : Tendsto (fun n : ℕ =>
        (volume (Metric.closedBall (0 : T) R) *
          (ENNReal.ofReal (Mg ^ 2) * volume (Metric.closedBall (0 : ℂ) (ε n)))) ^ (1 / 2 : ℝ))
        atTop (𝓝 0) := by
      have hr0 : ((0 : ℝ≥0∞) ^ (1 / 2 : ℝ)) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
      have h0 : Tendsto (fun n : ℕ =>
          (volume (Metric.closedBall (0 : T) R) *
            (ENNReal.ofReal (Mg ^ 2) * volume (Metric.closedBall (0 : ℂ) (ε n)))) ^ (1 / 2 : ℝ))
          atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / 2 : ℝ))) :=
        ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hinner
      rwa [hr0] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun _ => zero_le) hle_n
  have hval_vol_tendsto :
      Tendsto (fun n : ℕ => eLpNorm (fun x => ψ n x - φ x) 2 volume) atTop (𝓝 0) := by
    have heq : ∀ n, (fun x => ψ n x - φ x) = (fun x => (χ n x - 1) • φ x) := by
      intro n
      funext x
      dsimp only [ψ]
      rw [sub_smul, one_smul]
    simp_rw [heq]
    exact hcutoff_tail_tendsto φ Mφ hφ.continuous subset_rfl hMφ_nn hφ_le
  have hval_μ_tendsto :
      Tendsto (fun n : ℕ => eLpNorm (fun x => ψ n x - φ x) 2 μ) atTop (𝓝 0) := by
    have hle : ∀ n, eLpNorm (fun x => ψ n x - φ x) 2 μ ≤
        (ENNReal.ofReal Mρ) ^ (1 / 2 : ℝ) * eLpNorm (fun x => ψ n x - φ x) 2 volume := by
      intro n
      have hc : Continuous (fun x => ψ n x - φ x) :=
        (hψ_props n).1.continuous.sub hφ.continuous
      exact eLpNorm_withDensity_restrict_le hU hρ_meas hρ_le
        hc.aestronglyMeasurable hc.aestronglyMeasurable fun x hx => by
          have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
          simp [ψ, hφ0]
    have hlim : Tendsto (fun n : ℕ =>
        (ENNReal.ofReal Mρ) ^ (1 / 2 : ℝ) * eLpNorm (fun x => ψ n x - φ x) 2 volume)
        atTop (𝓝 0) := by
      have hne : (ENNReal.ofReal Mρ) ^ (1 / 2 : ℝ) ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hval_vol_tendsto (Or.inr hne)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) hle
  have hgrad_term1_tendsto :
      Tendsto (fun n : ℕ =>
        eLpNorm (fun x => (fderiv ℝ (χ n) x).smulRight (φ x)) 2 volume) atTop (𝓝 0) := by
    have hL_formula : ∀ n : ℕ, L n = ((n : ℝ) + 1) * Real.log 2 := by
      intro n
      dsimp only [L, ε]
      rw [← inv_pow, one_div, inv_inv, Real.log_pow]
      push_cast
      rfl
    have hinvL_tendsto : Tendsto (fun n : ℕ => (2 * Real.pi * C ^ 2) / L n) atTop (𝓝 0) := by
      have hnat : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.log 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
          (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      have hL_atTop : Tendsto L atTop atTop := by
        rw [show L = fun n : ℕ => ((n : ℝ) + 1) * Real.log 2 from funext hL_formula]
        exact hnat
      exact tendsto_const_nhds.div_atTop hL_atTop
    have hle_n : ∀ n, eLpNorm (fun x => (fderiv ℝ (χ n) x).smulRight (φ x)) 2 volume ≤
        (volume (Metric.closedBall (0 : T) R) *
          (ENNReal.ofReal (Mφ ^ 2) * ENNReal.ofReal ((2 * Real.pi * C ^ 2) / L n))) ^ (1 / 2 : ℝ) := by
      intro n
      have hcont_n : Continuous (fun x => (fderiv ℝ (χ n) x).smulRight (φ x)) :=
        ((ContinuousLinearMap.smulRightL ℝ E4 F).continuous.comp
          ((hχ_smooth n).continuous_fderiv (by simp))).clm_apply hφ.continuous
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hcont_n.aestronglyMeasurable, ENNReal.toReal_ofNat]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      let b : ℂ → ℝ := fun z => Mφ * ‖fderiv ℝ (η n) z‖
      have hb_meas : Measurable b :=
        measurable_const.mul ((hη_props n).1.continuous_fderiv (by simp)).norm.measurable
      have hfderiv_χ : ∀ x : E4, ‖fderiv ℝ (χ n) x‖ ≤ ‖fderiv ℝ (η n) (normal x)‖ := by
        intro x
        have hcomp : HasFDerivAt (χ n) ((fderiv ℝ (η n) (normal x)).comp normalCLM) x :=
          (((hη_props n).1.differentiable (by simp) (normal x)).hasFDerivAt).comp x
            normalCLM.hasFDerivAt
        rw [hcomp.fderiv]
        calc
          ‖(fderiv ℝ (η n) (normal x)).comp normalCLM‖
              ≤ ‖fderiv ℝ (η n) (normal x)‖ * ‖normalCLM‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ (η n) (normal x)‖ * 1 :=
                mul_le_mul_of_nonneg_left hnormal_opNorm (norm_nonneg _)
          _ = ‖fderiv ℝ (η n) (normal x)‖ := mul_one _
      have h1 := lintegral_sq_le_normal split hK_proj
        (g := fun x => (fderiv ℝ (χ n) x).smulRight (φ x)) (b := b) hb_meas
        (fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx]
          simp)
        (fun x _ => by
          calc
            ‖(fderiv ℝ (χ n) x).smulRight (φ x)‖
                = ‖fderiv ℝ (χ n) x‖ * ‖φ x‖ :=
                  ContinuousLinearMap.norm_smulRight_apply _ _
            _ ≤ ‖fderiv ℝ (η n) (normal x)‖ * Mφ :=
                  mul_le_mul (hfderiv_χ x) (hφ_le x) (norm_nonneg _) (norm_nonneg _)
            _ = b (normal x) := mul_comm _ _)
      have h2 : (∫⁻ z : ℂ, ENNReal.ofReal (b z ^ 2) ∂volume) ≤
          ENNReal.ofReal (Mφ ^ 2) * ENNReal.ofReal ((2 * Real.pi * C ^ 2) / L n) := by
        have hfun : (fun z : ℂ => ENNReal.ofReal (b z ^ 2)) =
            fun z : ℂ => ENNReal.ofReal (Mφ ^ 2) * ENNReal.ofReal (‖fderiv ℝ (η n) z‖ ^ 2) := by
          funext z
          dsimp only [b]
          rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg Mφ)]
        rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [← ofReal_integral_eq_lintegral_ofReal (hη_props n).2.2.2.2.2.2.1
          (Eventually.of_forall fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hη_props n).2.2.2.2.2.2.2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 zero_le)
    have hof : Tendsto (fun n : ℕ => ENNReal.ofReal ((2 * Real.pi * C ^ 2) / L n)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal ((2 * Real.pi * C ^ 2) / L n))
          atTop (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp hinvL_tendsto
      rwa [ENNReal.ofReal_zero] at h0
    have hinner : Tendsto (fun n : ℕ =>
        volume (Metric.closedBall (0 : T) R) *
          (ENNReal.ofReal (Mφ ^ 2) * ENNReal.ofReal ((2 * Real.pi * C ^ 2) / L n)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ =>
          ENNReal.ofReal (Mφ ^ 2) * ENNReal.ofReal ((2 * Real.pi * C ^ 2) / L n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hof (Or.inr ENNReal.ofReal_ne_top)
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h1 (Or.inr hBT_lt_top)
    have hpow : Tendsto (fun n : ℕ =>
        (volume (Metric.closedBall (0 : T) R) *
          (ENNReal.ofReal (Mφ ^ 2) * ENNReal.ofReal ((2 * Real.pi * C ^ 2) / L n))) ^ (1 / 2 : ℝ))
        atTop (𝓝 0) := by
      have hr0 : ((0 : ℝ≥0∞) ^ (1 / 2 : ℝ)) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
      have h0 : Tendsto (fun n : ℕ =>
          (volume (Metric.closedBall (0 : T) R) *
            (ENNReal.ofReal (Mφ ^ 2) * ENNReal.ofReal ((2 * Real.pi * C ^ 2) / L n))) ^ (1 / 2 : ℝ))
          atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / 2 : ℝ))) :=
        ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hinner
      rwa [hr0] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun _ => zero_le) hle_n
  have hgrad_term2_tendsto :
      Tendsto (fun n : ℕ =>
        eLpNorm (fun x => (χ n x - 1) • fderiv ℝ φ x) 2 volume) atTop (𝓝 0) :=
    hcutoff_tail_tendsto (fderiv ℝ φ) Mdφ hdφ_cont hdφ_supp_sub hMdφ_nn hdφ_le
  have hgrad_vol_tendsto :
      Tendsto (fun n : ℕ => eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ φ x) 2 volume)
        atTop (𝓝 0) := by
    have hsplit : ∀ n x, fderiv ℝ (ψ n) x - fderiv ℝ φ x =
        (fderiv ℝ (χ n) x).smulRight (φ x) + (χ n x - 1) • fderiv ℝ φ x := by
      intro n x
      have hsm : HasFDerivAt (ψ n)
          (χ n x • fderiv ℝ φ x + (fderiv ℝ (χ n) x).smulRight (φ x)) x :=
        ((hχ_smooth n).differentiable (by simp) x).hasFDerivAt.smul
          (hφ.differentiable (by simp) x).hasFDerivAt
      rw [hsm.fderiv]
      simp only [sub_smul, one_smul]
      abel
    have hle : ∀ n, eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ φ x) 2 volume ≤
        eLpNorm (fun x => (fderiv ℝ (χ n) x).smulRight (φ x)) 2 volume +
          eLpNorm (fun x => (χ n x - 1) • fderiv ℝ φ x) 2 volume := by
      intro n
      have hc1 : Continuous (fun x => (fderiv ℝ (χ n) x).smulRight (φ x)) :=
        ((ContinuousLinearMap.smulRightL ℝ E4 F).continuous.comp
          ((hχ_smooth n).continuous_fderiv (by simp))).clm_apply hφ.continuous
      have hc2 : Continuous (fun x => (χ n x - 1) • fderiv ℝ φ x) :=
        ((hχ_smooth n).continuous.sub continuous_const).smul hdφ_cont
      simp_rw [hsplit n]
      exact eLpNorm_two_add_le hc1.aestronglyMeasurable hc2.aestronglyMeasurable
    have hsum : Tendsto (fun n : ℕ =>
        eLpNorm (fun x => (fderiv ℝ (χ n) x).smulRight (φ x)) 2 volume +
          eLpNorm (fun x => (χ n x - 1) • fderiv ℝ φ x) 2 volume) atTop (𝓝 0) := by
      simpa only [add_zero] using hgrad_term1_tendsto.add hgrad_term2_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) hle
  have hgrad_μ_tendsto :
      Tendsto (fun n : ℕ => eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ φ x) 2 μ)
        atTop (𝓝 0) := by
    have hle : ∀ n, eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ φ x) 2 μ ≤
        (ENNReal.ofReal Mρ) ^ (1 / 2 : ℝ) *
          eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ φ x) 2 volume := by
      intro n
      have hc : Continuous (fun x => fderiv ℝ (ψ n) x - fderiv ℝ φ x) :=
        ((hψ_props n).1.continuous_fderiv (by simp)).sub hdφ_cont
      exact eLpNorm_withDensity_restrict_le hU hρ_meas hρ_le
        hc.aestronglyMeasurable hc.aestronglyMeasurable fun x hx => by
          have h1 : fderiv ℝ (ψ n) x = 0 :=
            fderiv_of_notMem_tsupport ℝ fun h => hx ((hψ_props n).2.2.1 h)
          have h2 : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx
          simp [h1, h2]
    have hlim : Tendsto (fun n : ℕ =>
        (ENNReal.ofReal Mρ) ^ (1 / 2 : ℝ) *
          eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ φ x) 2 volume) atTop (𝓝 0) := by
      have hne : (ENNReal.ofReal Mρ) ^ (1 / 2 : ℝ) ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hgrad_vol_tendsto (Or.inr hne)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) hle
  exact ⟨ψ, hψ_props, hφ_Lp, hdφ_Lp, hval_μ_tendsto, hgrad_μ_tendsto⟩

private theorem integrable_inner_of_memLp
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {μ : Measure E4} {f g : E4 → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x : E4 => inner 𝕜 (f x) (g x)) μ := by
  refine (L2.integrable_inner (𝕜 := 𝕜) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  change inner 𝕜 ((hf.toLp f) x) ((hg.toLp g) x) = _
  rw [hx, hy]

private theorem norm_integral_inner_le
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {μ : Measure E4} {f g : E4 → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x : E4, inner 𝕜 (f x) (g x) ∂μ‖ ≤
      (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hEq : (∫ x : E4, inner 𝕜 (f x) (g x) ∂μ) = inner 𝕜 (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    change inner 𝕜 (f x) (g x) = inner 𝕜 ((hf.toLp f) x) ((hg.toLp g) x)
    rw [hx, hy]
  rw [hEq]
  calc
    ‖inner 𝕜 (hf.toLp f) (hg.toLp g)‖ ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := norm_inner_le_norm _ _
    _ = (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by rw [Lp.norm_toLp, Lp.norm_toLp]

theorem all_finite_native_weak_jets_extend_across_codimension_two.{u, v} :
    let T := EuclideanSpace ℝ (Fin 2);
    let P := WithLp 2 (T × ℂ);
    ∀ (split : E4 ≃ₗᵢ[ℝ] P),
      let normal := fun x : E4 => (WithLp.ofLp (split x)).2;
      let Z := {x : E4 | normal x = 0};
      ∀ (U : Set E4) (ρ : E4 → ℝ),
        IsOpen U → Measurable ρ → ContinuousOn ρ U → (∀ x ∈ U, 0 < ρ x) →
        let μ := (volume.withDensity fun x : E4 => ENNReal.ofReal (ρ x)).restrict U;
        ∀ (𝕜 : Type v) [RCLike 𝕜] (V : ℕ → Type u)
          [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
          [∀ j, InnerProductSpace 𝕜 (V j)]
          (A : (j : ℕ) → E4 → (E4 →L[ℝ] V (j + 1)) →L[ℝ] V j)
          (B : (j : ℕ) → E4 → V (j + 1) →L[ℝ] V j)
          (r : ℕ) (w : (j : ℕ) → E4 → V j),
          (∀ j, j < r → ContinuousOn (A j) U ∧ ContinuousOn (B j) U) →
          (∀ j, j ≤ r → MemLp (w j) 2 μ) →
          let adj := fun (j : ℕ) (φ : E4 → V (j + 1)) (x : E4) =>
            B j x (φ x) - A j x (fderiv ℝ φ x);
          let weak := fun (S : Set E4) (j : ℕ) =>
            ∀ φ : E4 → V (j + 1), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
              Integrable (fun x => inner 𝕜 (φ x) (w (j + 1) x)) μ ∧
              Integrable (fun x => inner 𝕜 (adj j φ x) (w j x)) μ ∧
              (∫ x, inner 𝕜 (φ x) (w (j + 1) x) ∂μ) =
                ∫ x, inner 𝕜 (adj j φ x) (w j x) ∂μ;
          (∀ j, j < r → weak (U \ Z) j) →
          μ Z = 0 ∧ (∀ j, j < r → weak U j) ∧
          (∀ j, j ≤ r → eLpNorm (w j) 2 (μ.restrict (U \ Z)) = eLpNorm (w j) 2 μ) := by
  intro T P split normal Z U ρ hU hρ_meas hρ_cont hρ_pos μ 𝕜 _ V _ _ _ A B r w hAB hw adj weak hweak_del
  let normalCLM : E4 →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ T ℂ).comp
      (split.toContinuousLinearEquiv.trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ T ℂ)).toContinuousLinearMap
  have hZ_closed : IsClosed Z :=
    isClosed_eq normalCLM.continuous continuous_const
  have hvolZ : (volume : Measure E4) Z = 0 := by
    let kerN : Submodule ℝ E4 := LinearMap.ker normalCLM.toLinearMap
    have hZ_ker : Z = (kerN : Set E4) := rfl
    have hne_top : kerN ≠ ⊤ := by
      intro htop
      let x₀ : E4 := split.symm (WithLp.toLp 2 ((0 : T), (1 : ℂ)))
      have hmem : x₀ ∈ kerN := by rw [htop]; trivial
      have h0 : normalCLM x₀ = 0 := hmem
      have h1 : normalCLM x₀ = (1 : ℂ) := by
        change (WithLp.ofLp (split (split.symm (WithLp.toLp 2 ((0 : T), (1 : ℂ)))))).2 = 1
        simp
      exact one_ne_zero (h1.symm.trans h0)
    rw [hZ_ker]
    exact Measure.addHaar_submodule volume kerN hne_top
  have hμZ : μ Z = 0 := by
    have hwd : (volume.withDensity fun x : E4 => ENNReal.ofReal (ρ x)) Z = 0 := by
      rw [withDensity_apply _ hZ_closed.measurableSet, Measure.restrict_eq_zero.mpr hvolZ,
        lintegral_zero_measure]
    exact le_antisymm ((Measure.restrict_apply_le (s := U) Z).trans hwd.le) zero_le
  have hrestrict : μ.restrict (U \ Z) = μ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    have h1 : ∀ᵐ x ∂μ, x ∈ U := ae_restrict_mem hU.measurableSet
    have h2 : ∀ᵐ x ∂μ, x ∉ Z := by
      rw [ae_iff]
      simp only [not_not]
      exact hμZ
    filter_upwards [h1, h2] with x hxU hxZ
    exact ⟨hxU, hxZ⟩
  refine ⟨hμZ, ?_, fun j _ => by rw [hrestrict]⟩
  intro j hj φ hφ hφC hφU
  obtain ⟨ψ, hψ_props, hφ_Lp, hdφ_Lp, hval_lim, hgrad_lim⟩ :=
    compact_full_axis_tests_are_limits_of_deleted_axis_tests.{u}
      split U ρ hU hρ_meas hρ_cont hρ_pos (V (j + 1)) φ hφ hφC hφU
  let K : Set E4 := tsupport φ
  obtain ⟨MA₀, hMA₀⟩ := IsCompact.exists_bound_of_continuousOn
    (E := (E4 →L[ℝ] V (j + 1)) →L[ℝ] V j) (f := A j) hφC ((hAB j hj).1.mono hφU)
  obtain ⟨MB₀, hMB₀⟩ := IsCompact.exists_bound_of_continuousOn
    (E := V (j + 1) →L[ℝ] V j) (f := B j) hφC ((hAB j hj).2.mono hφU)
  let MA : ℝ := max MA₀ 0
  let MB : ℝ := max MB₀ 0
  have hMA_le : ∀ x ∈ K, ‖A j x‖ ≤ MA := fun x hx => (hMA₀ x hx).trans (le_max_left MA₀ 0)
  have hMB_le : ∀ x ∈ K, ‖B j x‖ ≤ MB := fun x hx => (hMB₀ x hx).trans (le_max_left MB₀ 0)
  have hadj_memLp : ∀ g : E4 → V (j + 1), ContDiff ℝ ∞ g → tsupport g ⊆ K →
      MemLp g 2 μ → MemLp (fderiv ℝ g) 2 μ → MemLp (adj j g) 2 μ := by
    intro g hg hgK hgLp hdgLp
    have hB_meas : AEStronglyMeasurable (fun x => B j x (g x)) μ :=
      ((hAB j hj).2.clm_apply hg.continuous.continuousOn).aestronglyMeasurable hU.measurableSet
    have hA_meas : AEStronglyMeasurable (fun x => A j x (fderiv ℝ g x)) μ :=
      ((hAB j hj).1.clm_apply (hg.continuous_fderiv (by simp)).continuousOn).aestronglyMeasurable
        hU.measurableSet
    have hB_Lp : MemLp (fun x => B j x (g x)) 2 μ := by
      refine hgLp.of_le_mul (c := MB) hB_meas (Eventually.of_forall fun x => ?_)
      by_cases hxK : x ∈ K
      · exact ((B j x).le_opNorm (g x)).trans (mul_le_mul_of_nonneg_right (hMB_le x hxK) (norm_nonneg _))
      · have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxK (hgK h)
        simp [hg0]
    have hA_Lp : MemLp (fun x => A j x (fderiv ℝ g x)) 2 μ := by
      refine hdgLp.of_le_mul (c := MA) hA_meas (Eventually.of_forall fun x => ?_)
      by_cases hxK : x ∈ K
      · exact ((A j x).le_opNorm (fderiv ℝ g x)).trans
          (mul_le_mul_of_nonneg_right (hMA_le x hxK) (norm_nonneg _))
      · have hdg0 : fderiv ℝ g x = 0 := fderiv_of_notMem_tsupport ℝ fun h => hxK (hgK h)
        simp [hdg0]
    exact hB_Lp.sub hA_Lp
  have hadj_φ_Lp : MemLp (adj j φ) 2 μ := hadj_memLp φ hφ subset_rfl hφ_Lp hdφ_Lp
  have hadj_ψ_Lp : ∀ n, MemLp (adj j (ψ n)) 2 μ := fun n =>
    hadj_memLp (ψ n) (hψ_props n).1 (hψ_props n).2.2.1 (hψ_props n).2.2.2.2.1 (hψ_props n).2.2.2.2.2
  have hw_j : MemLp (w j) 2 μ := hw j hj.le
  have hw_j1 : MemLp (w (j + 1)) 2 μ := hw (j + 1) (Nat.succ_le_of_lt hj)
  have hint_left : Integrable (fun x => inner 𝕜 (φ x) (w (j + 1) x)) μ :=
    integrable_inner_of_memLp hφ_Lp hw_j1
  have hint_right : Integrable (fun x => inner 𝕜 (adj j φ x) (w j x)) μ :=
    integrable_inner_of_memLp hadj_φ_Lp hw_j
  refine ⟨hint_left, hint_right, ?_⟩
  have hlim_left :
      Tendsto (fun n : ℕ => ∫ x, inner 𝕜 (ψ n x) (w (j + 1) x) ∂μ) atTop
        (𝓝 (∫ x, inner 𝕜 (φ x) (w (j + 1) x) ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ n, ‖(∫ x, inner 𝕜 (ψ n x) (w (j + 1) x) ∂μ) -
        (∫ x, inner 𝕜 (φ x) (w (j + 1) x) ∂μ)‖ ≤
        (eLpNorm (fun x => ψ n x - φ x) 2 μ).toReal * (eLpNorm (w (j + 1)) 2 μ).toReal := by
      intro n
      have hψ_int := integrable_inner_of_memLp (𝕜 := 𝕜) (hψ_props n).2.2.2.2.1 hw_j1
      rw [← integral_sub hψ_int hint_left]
      have hsub : (fun x => inner 𝕜 (ψ n x) (w (j + 1) x) - inner 𝕜 (φ x) (w (j + 1) x)) =
          fun x => inner 𝕜 (ψ n x - φ x) (w (j + 1) x) := by
        funext x
        exact (inner_sub_left _ _ _).symm
      rw [hsub]
      exact norm_integral_inner_le (𝕜 := 𝕜) ((hψ_props n).2.2.2.2.1.sub hφ_Lp) hw_j1
    have htoReal : Tendsto (fun n : ℕ => (eLpNorm (fun x => ψ n x - φ x) 2 μ).toReal)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (eLpNorm (fun x => ψ n x - φ x) 2 μ).toReal)
          atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
        (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hval_lim
      rwa [ENNReal.toReal_zero] at h0
    have hprod : Tendsto (fun n : ℕ =>
        (eLpNorm (fun x => ψ n x - φ x) 2 μ).toReal * (eLpNorm (w (j + 1)) 2 μ).toReal)
        atTop (𝓝 0) := by
      simpa only [zero_mul] using htoReal.mul_const (eLpNorm (w (j + 1)) 2 μ).toReal
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod
      (fun _ => norm_nonneg _) hbound
  have hadj_diff_lim :
      Tendsto (fun n : ℕ => eLpNorm (fun x => adj j (ψ n) x - adj j φ x) 2 μ) atTop (𝓝 0) := by
    have hle : ∀ n, eLpNorm (fun x => adj j (ψ n) x - adj j φ x) 2 μ ≤
        ENNReal.ofReal MB * eLpNorm (fun x => ψ n x - φ x) 2 μ +
          ENNReal.ofReal MA * eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ φ x) 2 μ := by
      intro n
      have hsplit : ∀ x, adj j (ψ n) x - adj j φ x =
          B j x (ψ n x - φ x) - A j x (fderiv ℝ (ψ n) x - fderiv ℝ φ x) := by
        intro x
        dsimp only [adj]
        rw [map_sub, map_sub]
        abel
      have hB_meas : AEStronglyMeasurable (fun x => B j x (ψ n x - φ x)) μ :=
        ((hAB j hj).2.clm_apply
          ((hψ_props n).1.continuous.sub hφ.continuous).continuousOn).aestronglyMeasurable
          hU.measurableSet
      have hA_meas : AEStronglyMeasurable
          (fun x => A j x (fderiv ℝ (ψ n) x - fderiv ℝ φ x)) μ :=
        ((hAB j hj).1.clm_apply
          (((hψ_props n).1.continuous_fderiv (by simp)).sub
            (hφ.continuous_fderiv (by simp))).continuousOn).aestronglyMeasurable
          hU.measurableSet
      simp_rw [hsplit]
      have htri := eLpNorm_two_sub_le hB_meas hA_meas
      have hB_le : eLpNorm (fun x => B j x (ψ n x - φ x)) 2 μ ≤
          ENNReal.ofReal MB * eLpNorm (fun x => ψ n x - φ x) 2 μ := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hB_meas (Eventually.of_forall fun x => ?_) 2
        by_cases hxK : x ∈ K
        · exact ((B j x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hMB_le x hxK) (norm_nonneg _))
        · have hψ0 : ψ n x = 0 :=
            image_eq_zero_of_notMem_tsupport fun h => hxK ((hψ_props n).2.2.1 h)
          have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxK
          simp [hψ0, hφ0]
      have hA_le : eLpNorm (fun x => A j x (fderiv ℝ (ψ n) x - fderiv ℝ φ x)) 2 μ ≤
          ENNReal.ofReal MA * eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ φ x) 2 μ := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hA_meas (Eventually.of_forall fun x => ?_) 2
        by_cases hxK : x ∈ K
        · exact ((A j x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hMA_le x hxK) (norm_nonneg _))
        · have hdψ0 : fderiv ℝ (ψ n) x = 0 :=
            fderiv_of_notMem_tsupport ℝ fun h => hxK ((hψ_props n).2.2.1 h)
          have hdφ0 : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hxK
          simp [hdψ0, hdφ0]
      exact htri.trans (add_le_add hB_le hA_le)
    have hlim : Tendsto (fun n : ℕ =>
        ENNReal.ofReal MB * eLpNorm (fun x => ψ n x - φ x) 2 μ +
          ENNReal.ofReal MA * eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ φ x) 2 μ)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal MB * eLpNorm (fun x => ψ n x - φ x) 2 μ)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hval_lim (Or.inr ENNReal.ofReal_ne_top)
      have h2 : Tendsto (fun n : ℕ =>
          ENNReal.ofReal MA * eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ φ x) 2 μ)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hgrad_lim (Or.inr ENNReal.ofReal_ne_top)
      simpa only [add_zero] using h1.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) hle
  have hlim_right :
      Tendsto (fun n : ℕ => ∫ x, inner 𝕜 (adj j (ψ n) x) (w j x) ∂μ) atTop
        (𝓝 (∫ x, inner 𝕜 (adj j φ x) (w j x) ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ n, ‖(∫ x, inner 𝕜 (adj j (ψ n) x) (w j x) ∂μ) -
        (∫ x, inner 𝕜 (adj j φ x) (w j x) ∂μ)‖ ≤
        (eLpNorm (fun x => adj j (ψ n) x - adj j φ x) 2 μ).toReal * (eLpNorm (w j) 2 μ).toReal := by
      intro n
      have hψ_int := integrable_inner_of_memLp (𝕜 := 𝕜) (hadj_ψ_Lp n) hw_j
      rw [← integral_sub hψ_int hint_right]
      have hsub : (fun x => inner 𝕜 (adj j (ψ n) x) (w j x) - inner 𝕜 (adj j φ x) (w j x)) =
          fun x => inner 𝕜 (adj j (ψ n) x - adj j φ x) (w j x) := by
        funext x
        exact (inner_sub_left _ _ _).symm
      rw [hsub]
      exact norm_integral_inner_le (𝕜 := 𝕜) ((hadj_ψ_Lp n).sub hadj_φ_Lp) hw_j
    have htoReal : Tendsto (fun n : ℕ => (eLpNorm (fun x => adj j (ψ n) x - adj j φ x) 2 μ).toReal)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (eLpNorm (fun x => adj j (ψ n) x - adj j φ x) 2 μ).toReal)
          atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
        (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hadj_diff_lim
      rwa [ENNReal.toReal_zero] at h0
    have hprod : Tendsto (fun n : ℕ =>
        (eLpNorm (fun x => adj j (ψ n) x - adj j φ x) 2 μ).toReal * (eLpNorm (w j) 2 μ).toReal)
        atTop (𝓝 0) := by
      simpa only [zero_mul] using htoReal.mul_const (eLpNorm (w j) 2 μ).toReal
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod
      (fun _ => norm_nonneg _) hbound
  have heq_n : ∀ n, (∫ x, inner 𝕜 (ψ n x) (w (j + 1) x) ∂μ) =
      ∫ x, inner 𝕜 (adj j (ψ n) x) (w j x) ∂μ := fun n =>
    (hweak_del j hj (ψ n) (hψ_props n).1 (hψ_props n).2.1 (hψ_props n).2.2.2.1).2.2
  have hlim_left' :
      Tendsto (fun n : ℕ => ∫ x, inner 𝕜 (adj j (ψ n) x) (w j x) ∂μ) atTop
        (𝓝 (∫ x, inner 𝕜 (φ x) (w (j + 1) x) ∂μ)) := by
    simp_rw [heq_n] at hlim_left
    exact hlim_left
  exact tendsto_nhds_unique hlim_left' hlim_right

set_option backward.isDefEq.respectTransparency false in
theorem same_deleted_direction_has_actual_supported_full_fourier_derivative :
    let T := EuclideanSpace ℝ (Fin 2);
    let P := WithLp 2 (T × ℂ);
    ∀ (split : E4 ≃ₗᵢ[ℝ] P),
      let normal := fun x : E4 => (WithLp.ofLp (split x)).2;
      let Z := {x : E4 | normal x = 0};
      let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let μ : Measure E4 := volume;
      let d := fun (φ : E4 → C) (i : Fin 4) (x : E4) => fderiv ℝ φ x (basis i);
      ∀ (i : Fin 4) (K : Set E4) (u g : E4 → C), IsCompact K → Function.support u ⊆ K →
        MemLp u 2 μ → MemLp g 2 μ →
        (∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Zᶜ →
          Integrable (fun x => inner ℂ (φ x) (g x)) μ ∧
          Integrable (fun x => inner ℂ (d φ i x) (u x)) μ ∧
          (∫ x, inner ℂ (φ x) (g x) ∂μ) = -(∫ x, inner ℂ (d φ i x) (u x) ∂μ)) →
        ∃ gK : E4 → C, gK = K.indicator g ∧ gK =ᵐ[μ] g ∧
          MemLp gK 2 μ ∧ Function.support gK ⊆ K ∧ Integrable u μ ∧ Integrable gK μ ∧
          ∀ ξ : E4, (𝓕 gK) ξ = (((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I) • (𝓕 u) ξ := by
  intro T P split normal Z C μ d i K u g hK huSupp hu₂ hg₂ hDel
  have hμ_eq : ((volume : Measure E4).withDensity fun _ : E4 => ENNReal.ofReal (1 : ℝ)).restrict
      Set.univ = μ := by
    have h1 : (fun _ : E4 => ENNReal.ofReal (1 : ℝ)) = 1 := by
      funext _
      exact ENNReal.ofReal_one
    rw [h1, withDensity_one, Measure.restrict_univ]
  let V : ℕ → Type := fun _ => C
  let A : (j : ℕ) → E4 → (E4 →L[ℝ] V (j + 1)) →L[ℝ] V j :=
    fun _ _ => ContinuousLinearMap.apply ℝ C (basis i)
  let B : (j : ℕ) → E4 → V (j + 1) →L[ℝ] V j := fun _ _ => 0
  let w : (j : ℕ) → E4 → V j := fun j => if j = 0 then u else g
  have hExt := (all_finite_native_weak_jets_extend_across_codimension_two.{0, 0}
    split Set.univ (fun _ => (1 : ℝ)) isOpen_univ measurable_const continuousOn_const
    (fun _ _ => zero_lt_one) ℂ V A B 1 w
    (fun _ _ => ⟨continuousOn_const, continuousOn_const⟩)
    (fun j hj => by
      rw [hμ_eq]
      by_cases hj0 : j = 0
      · subst hj0; simpa only [w, ↓reduceIte] using hu₂
      · simpa only [w, hj0, ↓reduceIte] using hg₂)
    (fun j hj => by
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      intro φ hφ hφC hφS
      have hφZc : tsupport φ ⊆ Zᶜ := fun x hx => (hφS hx).2
      obtain ⟨h1, h2, h3⟩ := hDel φ hφ hφC hφZc
      rw [hμ_eq]
      have hadj : (fun x : E4 => inner ℂ (B 0 x (φ x) - A 0 x (fderiv ℝ φ x)) (w 0 x)) =
          fun x : E4 => -(inner ℂ (d φ i x) (u x)) := by
        funext x
        dsimp only [A, B, w, d]
        simp only [zero_apply, zero_sub, inner_neg_left, ↓reduceIte]
        rfl
      have h1' : Integrable (fun x : E4 => inner ℂ (φ x) (w (0 + 1) x)) μ := by
        simpa only [w, Nat.succ_ne_zero, ↓reduceIte] using h1
      rw [hadj]
      refine ⟨h1', h2.neg, ?_⟩
      rw [integral_neg]
      simpa only [w, Nat.succ_ne_zero, ↓reduceIte] using h3)).2.1 0 zero_lt_one
  have hWD_full :
      ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x : E4 => inner ℂ (φ x) (g x)) μ ∧
        Integrable (fun x : E4 => inner ℂ (d φ i x) (u x)) μ ∧
        (∫ x : E4, inner ℂ (φ x) (g x) ∂μ) = -(∫ x : E4, inner ℂ (d φ i x) (u x) ∂μ) := by
    intro φ hφ hφC
    obtain ⟨h1, h2, h3⟩ := hExt φ hφ hφC (Set.subset_univ _)
    rw [hμ_eq] at h1 h2 h3
    have hadj : (fun x : E4 => inner ℂ (B 0 x (φ x) - A 0 x (fderiv ℝ φ x)) (w 0 x)) =
        fun x : E4 => -(inner ℂ (d φ i x) (u x)) := by
      funext x
      dsimp only [A, B, w, d]
      simp only [zero_apply, zero_sub, inner_neg_left, ↓reduceIte]
      rfl
    rw [hadj] at h2 h3
    have h1' : Integrable (fun x : E4 => inner ℂ (φ x) (g x)) μ := by
      simpa only [w, Nat.succ_ne_zero, ↓reduceIte] using h1
    have h2' : Integrable (fun x : E4 => inner ℂ (d φ i x) (u x)) μ :=
      h2.neg.congr (Eventually.of_forall fun x => by simp only [Pi.neg_apply, neg_neg])
    rw [integral_neg] at h3
    have h3' : (∫ x : E4, inner ℂ (φ x) (g x) ∂μ) = -(∫ x : E4, inner ℂ (d φ i x) (u x) ∂μ) := by
      simpa only [w, Nat.succ_ne_zero, ↓reduceIte] using h3
    exact ⟨h1', h2', h3'⟩
  obtain ⟨gK, hgK_pt, hgK_ae, hgK_Lp, hgK_supp, hgK_WD⟩ :=
    FourCoordinateWeakDerivativeSupportAndProduct.original_weak_direction_representative_support_and_unique.1
      i K u g hK.isClosed huSupp hu₂ hg₂ hWD_full
  obtain ⟨huI, hgKI, hFourier⟩ :=
    FourCoordinateCompactWeakDerivativeFourier.original_compact_weak_direction_fourier
      i K u gK hK huSupp hgK_supp hu₂ hgK_Lp hgK_WD
  exact ⟨gK, funext hgK_pt, hgK_ae, hgK_Lp, hgK_supp, huI, hgKI, hFourier⟩

end KnotHolonomy.ProofExecution20261113.OriginalCodimensionTwoSobolevExtension
