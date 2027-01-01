import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.BumpFunction.Normed

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Knot036.Forms

theorem segment_potential {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hu : IsOpen U) (a : E → E →L[ℝ] ℂ) (ha : ContDiffOn ℝ ∞ a U)
    (f : E → ℂ) (h : ∀ x ∈ U, ∀ᶠ y in 𝓝 x,
      f y - f x = ∫ t in Icc (0 : ℝ) 1, a (x + t • (y - x)) (y - x)) :
    ContDiffOn ℝ ∞ f U ∧ ∀ x ∈ U, HasFDerivAt f (a x) x := by
  let J : Set ℝ := Icc 0 1
  have hJ : IsCompact J := isCompact_Icc
  have hMeasure : (volume : Measure ℝ).real J = 1 := by
    change (volume : Measure ℝ).real (Icc (0 : ℝ) 1) = 1
    rw [Real.volume_real_Icc_of_le zero_le_one, sub_zero]
  have hDeriv : ∀ x ∈ U, HasFDerivAt f (a x) x := by
    intro x hx
    apply hasFDerivAt_iff_isLittleO.mpr
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    have hOpen := hu.mem_nhds hx
    have hCont : ContinuousAt (fun z => ‖a z - a x‖) x :=
      ((ha.continuousOn.continuousAt hOpen).sub continuousAt_const).norm
    have hSmall : {z | ‖a z - a x‖ < ε} ∈ 𝓝 x :=
      hCont.tendsto (isOpen_Iio.mem_nhds
        (show ‖a x - a x‖ ∈ Iio ε from by simpa only [mem_Iio, sub_self, norm_zero] using hε))
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (inter_mem hOpen hSmall)
    filter_upwards [Metric.ball_mem_nhds x hr, h x hx] with y hy hPotential
    let δ := y - x
    let path (t : ℝ) := x + t • δ
    have hδ : ‖δ‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
    have hPath (t : ℝ) (ht : t ∈ J) : path t ∈ Metric.ball x r := by
      have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      have hSub : path t - x = t • δ := by
        change x + t • δ - x = t • δ
        abel
      rw [Metric.mem_ball, dist_eq_norm, hSub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1]
      exact (mul_le_of_le_one_left (norm_nonneg δ) ht'.2).trans_lt hδ
    have hPathCont : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
    have hA : ContinuousOn (fun t => a (path t)) J :=
      ha.continuousOn.comp hPathCont.continuousOn (fun t ht => (hBall (hPath t ht)).1)
    let eval : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ δ
    have hInt : IntegrableOn (fun t => a (path t) δ) J volume :=
      (eval.continuous.comp_continuousOn hA).integrableOn_compact hJ
    have hConstInt : IntegrableOn (fun _ : ℝ => (a x) δ) J volume :=
      continuousOn_const.integrableOn_compact hJ
    have hIntEq : (∫ t in J, (a (path t) - a x) δ) =
        (∫ t in J, a (path t) δ) - (a x) δ := by
      change (∫ t in J, a (path t) δ - (a x) δ) = _
      rw [integral_sub hInt hConstInt, setIntegral_const, hMeasure, one_smul]
    have hBound : ‖∫ t in J, (a (path t) - a x) δ‖ ≤ ε * ‖δ‖ := by
      have hPoint (t : ℝ) (ht : t ∈ J) : ‖(a (path t) - a x) δ‖ ≤ ε * ‖δ‖ := by
        have hε' : ‖a (path t) - a x‖ < ε := (hBall (hPath t ht)).2
        exact ((a (path t) - a x).le_opNorm δ).trans
          (mul_le_mul_of_nonneg_right hε'.le (norm_nonneg δ))
      have hI := norm_setIntegral_le_of_norm_le_const
        (μ := (volume : Measure ℝ)) hJ.measure_lt_top hPoint
      simpa only [hMeasure, mul_one] using hI
    change ‖f y - f x - a x δ‖ ≤ ε * ‖δ‖
    have hValue : f y - f x = ∫ t in J, a (path t) δ := hPotential
    rw [hValue, ← hIntEq]
    exact hBound
  refine ⟨?_, hDeriv⟩
  have hDifferentiable : DifferentiableOn ℝ f U :=
    fun x hx => (hDeriv x hx).differentiableAt.differentiableWithinAt
  have hSmooth : ContDiffOn ℝ ((∞ : ℕ∞ω) + 1) f U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hu).mpr
      ⟨hDifferentiable, by simp, ha.congr (fun x hx => (hDeriv x hx).fderiv)⟩
  simpa using hSmooth

#print axioms segment_potential

end Knot036.Forms

end
