import KnotHolonomy.Dots.Development.SphereIntegration.TubeLongitudeCover
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! A genuine positively oriented local real angular chart on the existing Circle longitude. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Module Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

def tubeLongitudeAngle (c s : Circle) : ℝ := Complex.arg (↑(c⁻¹ * s) : ℂ)

def tubeLongitudeArc (c : Circle) : Set Circle := {s | 0 < (↑(c⁻¹ * s) : ℂ).re}

theorem tubeLongitudeRotation_contMDiff (c : Circle) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun s : Circle => (↑(c⁻¹ * s) : ℂ)) :=
  (ContinuousLinearMap.mul ℝ ℂ (↑(c⁻¹) : ℂ)).contDiff.comp_contMDiff
    (show ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun s : Circle => (s : ℂ)) from
      contMDiff_coe_sphere (E := ℂ) (n := 1))

theorem tubeLongitudeArc_isOpen (c : Circle) : IsOpen (tubeLongitudeArc c) :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (tubeLongitudeRotation_contMDiff c).continuous)

theorem tubeLongitudeArc_self (c : Circle) : c ∈ tubeLongitudeArc c := by
  change 0 < (↑(c⁻¹ * c) : ℂ).re
  rw [inv_mul_cancel]
  norm_num

theorem tubeLongitudeAngle_contMDiffAt (c : Circle) {s : Circle} (hs : s ∈ tubeLongitudeArc c) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (tubeLongitudeAngle c) s := by
  have hslit : (↑(c⁻¹ * s) : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hs)
  have hl : ContDiffAt ℝ ∞ Complex.log (↑(c⁻¹ * s) : ℂ) :=
    (Complex.contDiffAt_log hslit).restrict_scalars ℝ
  have h := (Complex.imCLM.contDiff.contDiffAt.comp _ hl).contMDiffAt.comp s (tubeLongitudeRotation_contMDiff c s)
  convert! h using 1
  funext q
  simp only [comp_def, Complex.imCLM_apply, Complex.log_im]
  rfl

/-- Its source is the genuine rotated right half-circle and its target is the real open interval (-pi/2,pi/2). -/
def tubeLongitudeAngleChart (c : Circle) : OpenPartialHomeomorph Circle ℝ where
  toFun := tubeLongitudeAngle c
  invFun := DiagramReparametrization.angularCurve c
  source := tubeLongitudeArc c
  target := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  map_source' s hs := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs))
  map_target' t ht := by
    change 0 < (↑(c⁻¹ * (c * Circle.exp t)) : ℂ).re
    simpa only [inv_mul_cancel_left, Circle.coe_exp, Complex.exp_re, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, mul_one, zero_add, add_zero, Real.exp_zero, one_mul] using
      Real.cos_pos_of_mem_Ioo ht
  left_inv' s _ := by
    change c * Circle.exp (Complex.arg (↑(c⁻¹ * s) : ℂ)) = s
    rw [Circle.exp_arg]
    simp
  right_inv' t ht := by
    rcases ht with ⟨hlo, hhi⟩
    change Complex.arg (↑(c⁻¹ * (c * Circle.exp t)) : ℂ) = t
    simp only [inv_mul_cancel_left]
    exact Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  open_source := tubeLongitudeArc_isOpen c
  open_target := isOpen_Ioo
  continuousOn_toFun := fun _ hs => (tubeLongitudeAngle_contMDiffAt c hs).continuousAt.continuousWithinAt
  continuousOn_invFun := (DiagramReparametrization.angularCurve_contMDiff c).continuous.continuousOn

theorem tubeLongitudeAngleChart_contMDiffOn (c : Circle) :
    ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (tubeLongitudeAngleChart c) (tubeLongitudeAngleChart c).source :=
  fun _ hs => (tubeLongitudeAngle_contMDiffAt c hs).contMDiffWithinAt

theorem tubeLongitudeAngleChart_symm_contMDiff (c : Circle) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (tubeLongitudeAngleChart c).symm :=
  DiagramReparametrization.angularCurve_contMDiff c

end KnotHolonomy.Dots.Development.SphereIntegration
