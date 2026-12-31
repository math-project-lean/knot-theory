import KnotHolonomy.ProofExecution20261113.OriginalDiskInverseDirectionsHaveTheirActualAngularPeriod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod (angularRate)
open private integrate_log_lift from KnotHolonomy.ProofExecution20261113.OriginalDiskInverseDirectionsHaveTheirActualAngularPeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalAffineCirclesHaveTheirExactAngularPeriods

private theorem small_factor (h : ℝ → ℂ) (hc : Continuous h)
    (hs : ∀ t, ‖h t‖ < 1) (hp : h (2 * Real.pi) = h 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ L (2 * Real.pi) = L 0 ∧
      ∀ t, Complex.exp (L t) = 1 + h t := by
  have plane (t) : 1 + h t ∈ Complex.slitPlane := by
    have low := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (hs t))).1
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.add_re,Complex.one_re]
    rw [add_comm]; exact neg_lt_iff_pos_add.mp low
  exact ⟨fun t => Complex.log (1 + h t), (continuous_const.add hc).clog plane,
    by simp only [hp], fun t => Complex.exp_log (Complex.slitPlane_ne_zero (plane t))⟩

theorem the_actual_affine_circle_has_its_exact_angular_period :
  ∀ (c : ℂ) (R : ℝ), 0 < R → ‖c‖ ≠ R →
    let f := fun t : ℝ => c + R • (Circle.exp t : ℂ)
    ContDiff ℝ ∞ f ∧ (∀ t, f t ≠ 0) ∧
    IntervalIntegrable (angularRate f) volume 0 (2 * Real.pi) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate f t) =
      if ‖c‖ < R then 2 * Real.pi else 0 := by
  intro c R hr hne f
  let z := fun t : ℝ => (Circle.exp t : ℂ)
  have hz : ContDiff ℝ ∞ z := by
    have aux : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ) * Complex.I) :=
      Complex.ofRealCLM.contDiff.mul contDiff_const
    exact aux.cexp
  have smooth : ContDiff ℝ ∞ f := (contDiff_const (c := c)).add ((contDiff_const (c := R)).smul hz)
  have nr (t : ℝ) : ‖R • z t‖ = R := by simp [z,abs_of_pos hr]
  have hn (t : ℝ) : f t ≠ 0 := by
    intro h
    have he : c = -(R • z t) := eq_neg_of_add_eq_zero_left h
    exact hne (by rw [he,norm_neg,nr])
  have hc : Continuous (angularRate f) :=
    Complex.continuous_im.comp ((smooth.continuous.inv₀ hn).mul (smooth.continuous_deriv (by simp)))
  refine ⟨smooth,hn,hc.intervalIntegrable _ _,?_⟩
  split
  next hi =>
    let g := fun t => R • z t
    have gn (t : ℝ) : g t ≠ 0 := norm_pos_iff.mp ((nr t).symm ▸ hr : 0 < ‖g t‖)
    obtain ⟨L,hL,hend,hexp⟩ := small_factor (fun t => c / g t)
      (continuous_const.div ((continuous_const (y := R)).smul hz.continuous) gn)
      (fun t => by rw [norm_div,show ‖g t‖ = R from nr t]; exact (div_lt_one hr).mpr hi)
      (by simp [g,z])
    let A := fun t : ℝ => Complex.log R + (t : ℂ) * Complex.I + L t
    have ha : Continuous A :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add hL
    have he (t : ℝ) (_ : t ∈ Icc 0 (2 * Real.pi)) : Complex.exp (A t) = f t := by
      unfold A
      rw [Complex.exp_add,Complex.exp_add,Complex.exp_log (Complex.ofReal_ne_zero.mpr hr.ne'),
        hexp,← Circle.coe_exp,← Complex.real_smul]
      change g t * (1 + c / g t) = c + g t
      rw [mul_add,mul_one,mul_div_cancel₀ _ (gn t),add_comm]
    rw [integrate_log_lift f A smooth hn ha he]
    simp only [A,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,hend]
    ring
  next ho =>
    have hc' : R < ‖c‖ := lt_of_le_of_ne (not_lt.mp ho) hne.symm
    have cn := norm_pos_iff.mp (hr.trans hc')
    obtain ⟨L,hL,hend,hexp⟩ := small_factor (fun t => (R • z t) / c)
      (((continuous_const (y := R)).smul hz.continuous).div_const c)
      (fun t => by rw [norm_div,nr]; exact (div_lt_one (hr.trans hc')).mpr hc')
      (by simp [z])
    have he (t : ℝ) (_ : t ∈ Icc 0 (2 * Real.pi)) :
        Complex.exp (Complex.log c + L t) = f t := by
      rw [Complex.exp_add,Complex.exp_log cn,hexp,mul_add,mul_one,mul_div_cancel₀ _ cn]
    rw [integrate_log_lift f (fun t => Complex.log c + L t) smooth hn
      (continuous_const.add hL) he,hend,sub_self]

private theorem checkedExpected :
  ∀ (c : ℂ) (R : ℝ), 0 < R → ‖c‖ ≠ R →
    let f := fun t : ℝ => c + R • (Circle.exp t : ℂ)
    ContDiff ℝ ∞ f ∧ (∀ t, f t ≠ 0) ∧
    IntervalIntegrable (angularRate f) volume 0 (2 * Real.pi) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate f t) =
      if ‖c‖ < R then 2 * Real.pi else 0 := the_actual_affine_circle_has_its_exact_angular_period

end KnotHolonomy.ProofExecution20261113.OriginalAffineCirclesHaveTheirExactAngularPeriods
