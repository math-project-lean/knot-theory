import PulseTube
import PulseShift
import CutResidual
import NeckSurjective

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian


namespace Window
variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ} (d : Window U R b)

variable (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (c : ZeroMatrix)
  (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
  (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) (hc : ContDiffOn ℝ ∞ c U)

theorem basic_decay (p : Plane → WavePoly) (hp : ∀ m i, ParamPoly d.V (fun y => p y m i)) :
    Decays (pulse R b d.η p) (fun _ => 1) := by
  obtain ⟨C,hC,hc⟩ := cut_estimate d.η d.smooth d.cutoff_compact (tsupport b)
    d.support p (fun m i => (hp m i).mono d.inV)
  refine d.tube_decay (d.tube_pulse p) (fun t y => cutWave d.η (p y) t)
    (fun t ht y _ x _ => pulse_shift R b d.η p t ht y x) _ (fun _ _ => zero_le_one) C hC ?_
  exact fun y hy t ht x _ => by simpa only [mul_one] using (hc y hy t ht x).1

include hA hB ha hc
theorem first_decay (p : Plane → WavePoly) (hp : ∀ m i, ParamPoly d.V (fun y => p y m i)) :
    Decays (runField a c (pulse R b d.η p)) (fun t => 1 / Real.sqrt t) := by
  obtain ⟨C,hC,hg⟩ := cut_estimate d.η d.smooth d.cutoff_compact (tsupport b)
    d.support p (fun m i => (hp m i).mono d.inV)
  obtain ⟨M,hM,hm⟩ := d.frozen_bound A B a c hA hB ha hc
  let G : Kernel := fun t y => operate (changeA a (R y) y) (changeB c (R y) y)
    (cutWave d.η (p y) t)
  refine d.tube_decay (d.tube_run (d.tube_pulse p) a c) G
    (fun t ht y _ x _ => d.pulse_first a c p t ht y x) _
    (fun t _ => div_nonneg zero_le_one (Real.sqrt_nonneg t)) (M*C) (mul_nonneg hM hC) ?_
  intro y hy t ht x hx
  have hr : 0 ≤ radial t x := (Real.exp_pos _).le
  have hi : 1 ≤ 1 / Real.sqrt t := (le_div_iff₀ (Real.sqrt_pos.2 ht.1)).2
    (by simpa only [one_mul,Real.sqrt_one] using Real.sqrt_le_sqrt ht.2)
  let D := C * (1 / Real.sqrt t) / t^2 * radial t x
  have hD : 0 ≤ D :=
    mul_nonneg (div_nonneg (mul_nonneg hC (zero_le_one.trans hi)) (sq_nonneg t)) hr
  have h0 : ‖cutWave d.η (p y) t x‖ ≤ D := by
    apply (hg y hy t ht x).1.trans
    apply mul_le_mul_of_nonneg_right _ hr
    apply div_le_div_of_nonneg_right _ (sq_nonneg t)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hi hC
  have h := (hm y hy x hx (cutWave d.η (p y) t) (cutWave_smooth d.η d.smooth (p y) t ht.1)
    D hD h0 (hg y hy t ht x).2).1
  exact h.trans_eq (by unfold D; ring)

theorem error_decay (p : Plane → WavePoly) (hp : ∀ m i, ParamPoly d.V (fun y => p y m i))
    (hL : d.LocalError A B a c p) :
    Decays (heatError (pulse R b d.η p)
      (runField A B (runField a c (pulse R b d.η p)))) (fun t => t^2) := by
  obtain ⟨M,hM,hm⟩ := d.cut_residual A B a c hA hB ha hc p hp hL
  let G : Kernel := fun t y x => d.η x • deriv (fun s => wave (p y) s x) t +
    operate (changeA A (R y) y) (changeB B (R y) y)
      (operate (changeA a (R y) y) (changeB c (R y) y) (cutWave d.η (p y) t)) x
  have hRun := d.tube_run (d.tube_run (d.tube_pulse p) a c) A B
  refine d.tube_decay (d.tube_error p hRun) G ?_ _ (fun t _ => sq_nonneg t) M hM ?_
  · intro t ht y hy x hx
    have hz := d.move_box y (d.inV hy) x (d.slab_box hx)
    unfold heatError runField
    rw [d.pulse_velocity p t ht, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply,
      d.pulse_second A B a c ha hc p t ht y x hz, ← smul_add]
  · intro y hy t ht x hx
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 ht.1.ne')]
    exact hm y hy t ht x hx

end Window
#print axioms Window.basic_decay
#print axioms Window.first_decay
#print axioms Window.error_decay
end Knot036.Chart
end
