import KernelVelocity
import GaussianBounds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

open Filter Topology Set MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Knot036.Chart
open ShortIndex

def Decays (F : Kernel) (β : ℝ → ℝ) : Prop :=
  ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ t ∈ Ioc 0 (1:ℝ), ∀ y z,
    ‖F t y z‖ ≤ M * β t / t ^ 2 * bell c t y z

structure GaussianPanel (U K : Set Plane) (b : Plane → ℝ) (k : Fin 12)
    (F C L R : Kernel) : Prop where
  inside : K ⊆ U
  foot : ∀ y, b y ≠ 0 → y ∈ U
  value : Confined K F
  cross : Confined K C
  laplace : Confined K L
  remainder : Confined K R
  test : ∀ t y, TestIn U (F t y)
  residual : ∀ t, 0 < t → ∀ y, TestIn U (R t y)
  derivative : ∀ t, 0 < t → ∀ y z, HasDerivAt (fun s => F s y z) (R t y z - L t y z) t
  basic : Decays F (fun _ => 1)
  first : Decays C (fun t => 1 / Real.sqrt t)
  error : Decays R (fun t => t^2)
  initial : ∀ y, ∀ r : Plane → Fibre, ContDiffOn ℝ ∞ r U →
    Tendsto (fun t => ∫ z in U, inner ℝ (r z) (F t y z))
      (𝓝[>] (0:ℝ)) (𝓝 (b y * r y k))

namespace GaussianPanel
variable {U K : Set Plane} {b : Plane → ℝ} {k : Fin 12} {F C L R : Kernel}
    (h : GaussianPanel U K b k F C L R)
include h

theorem base_bounds :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 (1:ℝ),
      ‖h.value.columns.atTime 0 t‖ ≤ M ∧ ∀ y,
      ‖bin (F t y)‖ ≤ M / t ∧ (∫ z, ‖F t y z‖) ≤ M ∧ ∀ z, ‖F t y z‖ ≤ M / t^2 := by
  obtain ⟨c,D,hc,hD,hd⟩ := h.basic
  simpa only [mul_one] using gaussian_bounds h.value (fun _ => 1)
    (fun _ _ => zero_le_one) c D hc hD hd

theorem first_bounds :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 (1:ℝ),
      ‖h.cross.columns.atTime 0 t‖ ≤ M / Real.sqrt t := by
  obtain ⟨c,D,hc,hD,hd⟩ := h.first
  obtain ⟨M,hM,hm⟩ := gaussian_bounds h.cross (fun t => 1 / Real.sqrt t)
    (fun t _ => by positivity) c D hc hD hd
  exact ⟨M,hM,fun t ht => by simpa only [← mul_div_assoc,mul_one] using (hm t ht).1⟩

theorem residual_bounds :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 (1:ℝ), ∀ y,
      ‖bin (R t y)‖ ≤ M * t ∧ ∀ z, ‖R t y z‖ ≤ M := by
  obtain ⟨c,D,hc,hD,hd⟩ := h.error
  obtain ⟨M,hM,hm⟩ := gaussian_bounds h.remainder (fun t => t^2)
    (fun t _ => sq_nonneg t) c D hc hD hd
  refine ⟨M,hM,?_⟩
  intro t ht y
  obtain ⟨hv,_,hs⟩ := (hm t ht).2 y
  constructor
  · rwa [sq,←mul_assoc,mul_div_cancel_right₀ _ ht.1.ne'] at hv
  · intro z
    exact (hs z).trans_eq (mul_div_cancel_right₀ _ (pow_ne_zero 2 ht.1.ne'))

end GaussianPanel
#print axioms Decays
#print axioms GaussianPanel
#print axioms GaussianPanel.base_bounds
#print axioms GaussianPanel.first_bounds
#print axioms GaussianPanel.residual_bounds
end Knot036.Chart
end
