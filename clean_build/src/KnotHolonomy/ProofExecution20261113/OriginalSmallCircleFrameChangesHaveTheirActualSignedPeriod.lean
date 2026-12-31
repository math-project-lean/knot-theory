import KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Topology ContDiff ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallCircleFrameChangesHaveTheirActualSignedPeriod

private theorem complex_parts (T : ℂ →L[ℝ] ℂ) :
    ∃ a b : ℂ, T.det = ‖a‖ ^ 2 - ‖b‖ ^ 2 ∧ ∀ z : ℂ, T z = a * z + b * conj z := by
  let a := (T 1 - Complex.I * T Complex.I) / 2
  let b := (T 1 + Complex.I * T Complex.I) / 2
  refine ⟨a,b,?_,?_⟩
  · have hd : T.det = (T 1).re * (T Complex.I).im - (T Complex.I).re * (T 1).im := by
      rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr,Complex.coe_basisOneI]
    rw [hd, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp [a,b,div_eq_mul_inv]
    ring
  · intro z
    have he : T z = z.re • T 1 + z.im • T Complex.I := by
      rw [← map_smul,← map_smul,← map_add]
      simp [Complex.real_smul]
    rw [he, Complex.real_smul, Complex.real_smul]
    apply Complex.ext <;> simp [a,b,div_eq_mul_inv] <;> ring

private theorem comparison (F f : ℝ → ℂ) (c : ℂ)
    (hF : ContDiff ℝ ∞ F) (hf : ContDiff ℝ ∞ f)
    (eF : F (2 * Real.pi) = F 0) (ef : f (2 * Real.pi) = f 0)
    (gap : ∀ t, ‖F t - c * f t‖ < ‖c * f t‖) :
    (∀ t, F t ≠ 0) ∧ (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate F t) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), angularRate f t := by
  have hp (t) : 0 < ‖c * f t‖ := (norm_nonneg _).trans_lt (gap t)
  have hcn : c ≠ 0 := left_ne_zero_of_mul (norm_pos_iff.mp (hp 0))
  have hfn (t) : f t ≠ 0 := right_ne_zero_of_mul (norm_pos_iff.mp (hp t))
  have hFn (t) : F t ≠ 0 := by
    intro h
    have hbad := gap t
    simp [h] at hbad
  refine ⟨hFn,?_⟩
  let q := fun t => F t / (c * f t)
  have hs (t) : q t ∈ Complex.slitPlane := by
    have h : ‖q t - 1‖ < 1 := by
      rw [show q t - 1 = (F t - c * f t) / (c * f t) by
        rw [sub_div,div_self (norm_pos_iff.mp (hp t))],
        norm_div,div_lt_one (hp t)]
      exact gap t
    have hr := (Complex.abs_re_le_norm (q t - 1)).trans_lt h
    rw [Complex.sub_re,Complex.one_re] at hr
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [(abs_lt.mp hr).1]))
  let B := fun t => (Complex.log (q t)).im
  have hB (t : ℝ) : HasDerivAt B (angularRate F t - angularRate f t) t := by
    have hd := (hF.differentiable (by simp) t).hasDerivAt.div
      ((hf.differentiable (by simp) t).hasDerivAt.const_mul c) (norm_pos_iff.mp (hp t))
    have eq : ((deriv F t * (c * f t) - F t * (c * deriv f t)) / (c * f t) ^ 2) / q t =
        (F t)⁻¹ * deriv F t - (f t)⁻¹ * deriv f t := by
      unfold q
      field_simp [hcn,hfn t,hFn t]

    have aux := hd.clog_real (hs t)
    change HasDerivAt (fun x => Complex.log (q x)) (_ / q t) t at aux
    rw [eq] at aux
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t aux
  have hr (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hgn : ∀ t, g t ≠ 0) :
      IntervalIntegrable (angularRate g) volume 0 (2*Real.pi) :=
    (Complex.continuous_im.comp ((hg.continuous.inv₀ hgn).mul
      (hg.continuous_deriv (by simp)))).intervalIntegrable _ _
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_sub (hr F hF hFn) (hr f hf hfn),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hB t)
      ((hr F hF hFn).sub (hr f hf hfn))]
  simp [B,q,eF,ef]

private theorem conjugate_rate (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w) (t : ℝ) :
    angularRate (fun s => conj (w s)) t = -angularRate w t := by
  have hd := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hw.differentiable (by simp) t).hasDerivAt
  change HasDerivAt (fun s => conj (w s)) (conj (deriv w t)) t at hd
  unfold angularRate
  rw [hd.deriv,← map_inv₀,← map_mul,Complex.conj_im]

private theorem dominated {c d z y x : ℂ} (T S : ℂ →L[ℝ] ℂ)
    (hx : x ≠ 0) (hy : ‖y‖ = ‖x‖) (hz : ‖z‖ = ‖x‖)
    (decomp : S x = c * y + d * z)
    (bound : ‖T - S‖ < ‖c‖ - ‖d‖) :
    ‖T x - c * y‖ < ‖c * y‖ := by
  have eq : T x - c * y = (T - S) x + d * z := by
    rw [sub_apply,decomp]
    ring
  rw [eq,norm_mul,hy]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,hz]
  exact (lt_sub_iff_add_lt.mp (by
    rw [← sub_mul]
    exact ((T-S).le_opNorm x).trans_lt (mul_lt_mul_of_pos_right bound (norm_pos_iff.mpr hx))))

theorem the_same_small_circle_frame_change_has_its_actual_signed_period :
  ∀ L : ℂ → ℂ →L[ℝ] ℂ, (∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ L z) →
    (L 0).det ≠ 0 → ∃ ε : ℝ, 0 < ε ∧
      ∀ r : ℝ, 0 < r → r < ε → ∀ w : ℝ → ℂ,
        ContDiff ℝ ∞ w → (∀ t, w t ≠ 0) → w (2 * Real.pi) = w 0 →
        let W := fun t => L (branchClock r t) (w t)
        ContDiff ℝ ∞ W ∧ (∀ t, W t ≠ 0) ∧ W (2 * Real.pi) = W 0 ∧
          (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate W t) =
            if 0 < (L 0).det then (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate w t)
            else -(∫ t in (0 : ℝ)..(2 * Real.pi), angularRate w t) := by
  intro L hL hd
  obtain ⟨a,b,hdet,hex⟩ := complex_parts (L 0)
  have gap : 0 < |‖a‖ - ‖b‖| := abs_pos.mpr (sub_ne_zero.mpr (by
    intro he
    apply hd
    rw [hdet,he,sub_self]))
  have hcont := hL.self_of_nhds.continuousAt
  have near : ∀ᶠ z in 𝓝 (0 : ℂ), ‖L z - L 0‖ < |‖a‖ - ‖b‖| := by
    exact (hcont.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa using gap))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hL.and near)
  refine ⟨ε,hε,?_⟩
  intro r hr hrε w hw hn he W
  have hc : ContDiff ℝ ∞ (branchClock r) := by
    have hi : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ) * Complex.I) :=
      Complex.ofRealCLM.contDiff.mul contDiff_const
    exact (contDiff_const.mul hi.cexp :
      ContDiff ℝ ∞ (fun t : ℝ => (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
  have close (t : ℝ) : ContDiffAt ℝ ∞ L (branchClock r t) ∧
      ‖L (branchClock r t) - L 0‖ < |‖a‖ - ‖b‖| := by
    apply hball
    simpa [Metric.mem_ball,branchClock,norm_mul,Real.norm_of_nonneg hr.le,abs_of_pos hr]
  have hW : ContDiff ℝ ∞ W := by
    apply ContDiff.clm_apply _ hw
    exact contDiff_iff_contDiffAt.mpr fun t => (close t).1.comp t hc.contDiffAt
  have eW : W (2 * Real.pi) = W 0 := by simp [W,branchClock,he]
  refine ⟨hW,?_⟩
  by_cases pos : 0 < (L 0).det
  · have hab : ‖b‖ < ‖a‖ := by nlinarith [norm_nonneg a,norm_nonneg b]
    have aux := comparison W w a hW hw eW he (fun t =>
      dominated (y := w t) (z := conj (w t)) (L (branchClock r t)) (L 0)
        (hn t) rfl (Complex.norm_conj _) (hex (w t))
        (by simpa [abs_of_pos (sub_pos.mpr hab)] using (close t).2))
    exact ⟨aux.1,eW,by simpa only [ite_eq_left pos] using aux.2⟩
  · have hba : ‖a‖ < ‖b‖ := by nlinarith [norm_nonneg a,norm_nonneg b,lt_of_le_of_ne (not_lt.mp pos) hd]
    have hconj : ContDiff ℝ ∞ (fun t => conj (w t)) :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.comp hw
    have aux := comparison W (fun t => conj (w t)) b hW hconj eW (by rw [he]) (fun t =>
      dominated (y := conj (w t)) (z := w t) (d := a) (L (branchClock r t)) (L 0)
        (hn t) (Complex.norm_conj _) rfl ((hex (w t)).trans (add_comm _ _))
        (by simpa [abs_of_neg (sub_neg.mpr hba)] using (close t).2))
    exact ⟨aux.1,eW,by simp only [ite_eq_right pos,aux.2,conjugate_rate w hw,intervalIntegral.integral_neg]⟩

private theorem checkedExpected :
  ∀ L : ℂ → ℂ →L[ℝ] ℂ, (∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ L z) →
    (L 0).det ≠ 0 → ∃ ε : ℝ, 0 < ε ∧
      ∀ r : ℝ, 0 < r → r < ε → ∀ w : ℝ → ℂ,
        ContDiff ℝ ∞ w → (∀ t, w t ≠ 0) → w (2 * Real.pi) = w 0 →
        let W := fun t => L (branchClock r t) (w t)
        ContDiff ℝ ∞ W ∧ (∀ t, W t ≠ 0) ∧ W (2 * Real.pi) = W 0 ∧
          (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate W t) =
            if 0 < (L 0).det then (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate w t)
            else -(∫ t in (0 : ℝ)..(2 * Real.pi), angularRate w t) := the_same_small_circle_frame_change_has_its_actual_signed_period

end KnotHolonomy.ProofExecution20261113.OriginalSmallCircleFrameChangesHaveTheirActualSignedPeriod
