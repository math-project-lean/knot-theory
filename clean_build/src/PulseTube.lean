import WindowShell
import PulseVelocity
import ModelRow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian


namespace Window
variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ} (d : Window U R b)

def Tube (F : Kernel) : Prop :=
  ∀ t, 0 < t → ∀ y z, z ∈ tsupport (F t y) →
    y ∈ tsupport b ∧ (R y).symm (z-y) ∈ d.slab

theorem tube_intro (F : Kernel) (h : ∀ t, 0 < t → ∀ y z, F t y z ≠ 0 →
    y ∈ tsupport b ∧ (R y).symm (z-y) ∈ d.slab) : d.Tube F := by
  intro t ht y
  have hs : IsClosed {z | y ∈ tsupport b ∧ (R y).symm (z-y) ∈ d.slab} := by
    have ho := d.compact_slab.isClosed.preimage
      ((R y).symm.continuous.comp (continuous_id.sub (continuous_const (y:=y))))
    by_cases hy : y ∈ tsupport b
    · simp only [hy,true_and]
      exact ho
    · simp only [hy,false_and,Set.ofPred_false]
      exact isClosed_empty
  exact fun z hz => closure_minimal (fun z hz => h t ht y z hz) hs hz

theorem tube_run {F : Kernel} (h : d.Tube F) (A : FirstMatrix) (B : ZeroMatrix) :
    d.Tube (runField A B F) :=
  fun t ht y z hz => h t ht y z (operate_support A B (F t y) hz)

theorem tube_pulse (p : Plane → WavePoly) : d.Tube (pulse R b d.η p) := by
  apply d.tube_intro
  intro t ht y z hn
  rw [pulse_at R b d.η p t ht] at hn
  constructor
  · exact subset_tsupport b (fun h => hn (by rw [h,zero_mul,zero_smul]))
  · exact d.small (subset_tsupport d.η (fun h => hn (by rw [h,zero_smul,smul_zero])))

theorem tube_error (p : Plane → WavePoly) {F : Kernel} (h : d.Tube F) :
    d.Tube (heatError (pulse R b d.η p) F) := by
  apply d.tube_intro
  intro t ht y z hn
  by_cases hf : F t y z = 0
  · unfold heatError at hn
    rw [hf,add_zero,d.pulse_velocity p t ht] at hn
    constructor
    · exact subset_tsupport b (fun h => hn (by rw [h,zero_mul,zero_smul]))
    · exact d.small (subset_tsupport d.η (fun h => hn (by rw [h,zero_smul,smul_zero])))
  exact h t ht y z (subset_tsupport (F t y) hf)

theorem tube_left {F : Kernel} (h : d.Tube F)
    (t : ℝ) (ht : 0 < t) (y : Plane) (hy : y ∉ tsupport b) (z : Plane) :
    F t y z = 0 :=
  Classical.byContradiction fun hn => hy (h t ht y z (subset_tsupport (F t y) hn)).1

theorem tube_right {F : Kernel} (h : d.Tube F)
    (t : ℝ) (ht : 0 < t) (y z : Plane) (hz : z ∉ d.L) :
    F t y z = 0 := by
  by_contra hn
  obtain ⟨hy,hx⟩ := h t ht y z (subset_tsupport (F t y) hn)
  apply hz
  have hg := d.guard y hy _ hx
  rw [ContinuousLinearEquiv.apply_symm_apply,add_sub_cancel] at hg
  exact hg

theorem tube_out {F : Kernel} (h : d.Tube F)
    (t : ℝ) (ht : 0 < t) (y z : Plane) (hx : (R y).symm (z-y) ∉ d.slab) :
    F t y z = 0 :=
  Classical.byContradiction fun hn => hx (h t ht y z (subset_tsupport (F t y) hn)).2

theorem weight_continuous : ContinuousOn (fun y => b y * volumeFactor (R y)) d.V :=
  d.weight.continuous.continuousOn.mul (volumeFactor_continuous R d.V
    (d.direct.continuousOn.mono d.inU))

theorem tube_decay {F : Kernel} (h : d.Tube F) (G : Kernel)
    (he : ∀ t, 0 < t → ∀ y ∈ tsupport b, ∀ x ∈ d.slab,
      F t y (y + R y x) = (b y * volumeFactor (R y)) • G t y x)
    (β : ℝ → ℝ) (hβ : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ β t)
    (M : ℝ) (hM : 0 ≤ M) (hG : ∀ y ∈ tsupport b, ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ d.slab,
       ‖G t y x‖ ≤ M * β t / t^2 * radial t x) : Decays F β := by
  have hk : IsCompact (tsupport b) := d.support
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (d.weight_continuous.mono d.inV)
  let D := max C 0
  have hD : 0 ≤ D := le_max_right _ _
  apply move_decay (tsupport b) hk R (d.direct.continuousOn.mono (d.inV.trans d.inU))
    F β hβ (d.tube_left h) (D*M) (mul_nonneg hD hM)
  intro t ht y hy x
  by_cases hx : x ∈ d.slab
  · rw [he t ht.1 y hy x hx,norm_smul]
    calc
      _ ≤ D * (M * β t / t^2 * radial t x) :=
        mul_le_mul ((hC y hy).trans (le_max_left _ _)) (hG y hy t ht x hx) (norm_nonneg _) hD
      _ = _ := by ring
  · have hx' : (R y).symm (y + R y x - y) ∉ d.slab := by
      rwa [add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply]
    rw [d.tube_out h t ht.1 y _ hx', norm_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hD hM) (hβ t ht)) (sq_nonneg _))
      (Real.exp_pos _).le

end Window
#print axioms Window.Tube
#print axioms Window.tube_intro
#print axioms Window.tube_run
#print axioms Window.tube_pulse
#print axioms Window.tube_error
#print axioms Window.tube_left
#print axioms Window.tube_right
#print axioms Window.tube_out
#print axioms Window.weight_continuous
#print axioms Window.tube_decay
end Knot036.Chart
end
