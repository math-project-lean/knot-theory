import P053N12OriginalSignedCylinderProfile
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! At the free choice μ = −δ, the posted scalar is a constant-slope
exponential times a bounded factor. Compensated translations preserve the
two ends with the original interpolation and compose on the whole cylinder. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 460000
open scoped ContDiff
namespace Knot036.Cylinder
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01

def factor (γ δ t : ℝ) : ℝ :=
  Real.exp (2 * δ * (1 - signedBlend γ t))

def shift (γ δ s t : ℝ) : ℝ :=
  Real.exp (2 * δ * (signedBlend γ t - signedBlend γ (t + s)))

theorem slope (γ δ t : ℝ) :
    signedCylinderValue γ δ (-δ) t = Real.exp (-δ*t) * factor γ δ t := by
  unfold factor signedCylinderValue signedCylinderLog
  rw [← Real.exp_add]
  congr 1
  ring

theorem shift_weight (γ δ s t : ℝ) :
    signedCylinderValue γ δ (-δ) t * shift γ δ s t =
    Real.exp (δ*s) * signedCylinderValue γ δ (-δ) (t+s) := by
  unfold shift signedCylinderValue signedCylinderLog
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem shift_add (γ δ s r t : ℝ) :
    shift γ δ s t * shift γ δ r (t+s) = shift γ δ (s+r) t := by
  unfold shift
  rw [← Real.exp_add, add_assoc t s r]
  congr 1
  ring

theorem shift_undo (γ δ s t : ℝ) :
    shift γ δ s t * shift γ δ (-s) (t+s) = 1 := by
  rw [shift_add,add_neg_cancel]
  simp [shift]

theorem shift_smooth (γ δ s : ℝ) : ContDiff ℝ ∞ (shift γ δ s) := by
  exact Real.contDiff_exp.comp (contDiff_const.mul ((signedBlend_smooth γ).sub
    ((signedBlend_smooth γ).comp (contDiff_id.add contDiff_const))))

theorem shift_bound (γ δ s t : ℝ) :
    0 < shift γ δ s t ∧ shift γ δ s t ≤ Real.exp (2*|δ|) := by
  have h (u : ℝ) : 0 ≤ signedBlend γ u ∧ signedBlend γ u ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hd : |signedBlend γ t - signedBlend γ (t+s)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(h t).1,(h (t+s)).2],by linarith [(h t).2,(h (t+s)).1]⟩
  refine ⟨Real.exp_pos _,Real.exp_le_exp.mpr ?_⟩
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (abs_nonneg _)) hd

theorem shift_lower (γ δ s t : ℝ) :
    1 ≤ Real.exp (2*|δ|) * shift γ δ s t := by
  calc
    1 = shift γ δ (-s) (t+s) * shift γ δ s t := by rw [mul_comm,shift_undo]
    _ ≤ _ := mul_le_mul_of_nonneg_right (shift_bound γ δ (-s) (t+s)).2
      (shift_bound γ δ s t).1.le

#print axioms slope
#print axioms shift_weight
#print axioms shift_add
#print axioms shift_undo
#print axioms shift_smooth
#print axioms shift_bound
#print axioms shift_lower
end Knot036.Cylinder
end
