import WaveHeat
import WindowJoint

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

variable (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (c : ZeroMatrix)
  (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
  (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) (hc : ContDiffOn ℝ ∞ c U)

def LocalError (p : Plane → WavePoly) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ tsupport b, ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ d.slab,
    ‖deriv (fun s => wave (p y) s x) t +
      operate (changeA A (R y) y) (changeB B (R y) y)
        (operate (changeA a (R y) y) (changeB c (R y) y) (wave (p y) t)) x‖ ≤
        M * radial t x

include ha hc hA hB in
theorem wave_family (hn : ∀ y ∈ tsupport b, NormalAt A a R y) (k : Fin 12) :
    ∃ p : Plane → WavePoly,
      (∀ y, solved 5 (affineJet A B a c R y).correct (unitMass k) (p y)) ∧
      (∀ m i, ParamPoly d.V (fun y => p y m i)) ∧ d.LocalError A B a c p := by
  let AN := fun y => changeA A (R y) y
  let BN := fun y => changeB B (R y) y
  let an := fun y => changeA a (R y) y
  let cn := fun y => changeB c (R y) y
  let X := fun y i l j k (x : Rect) => sqTwo (AN y) (an y) i l j k (rectPlane x)
  let Y := fun y i l k (x : Rect) => sqOne (AN y) (BN y) (an y) (cn y) i l k (rectPlane x)
  let Z := fun y i l (x : Rect) => sqZero (AN y) (BN y) (cn y) i l (rectPlane x)
  have hX₀ : ∀ y ∈ tsupport b, ∀ i l j k, X y i l j k 0 = 0 := by
    intro y hy i l j k
    unfold X
    rw [map_zero]
    exact hn y hy i l j k
  obtain ⟨hX,hY,hZ⟩ := joint_freeze U d.V d.outer R A B a c d.domain d.opened d.open_outer
    (d.direct.mono d.inU) (d.inverse.mono d.inU) d.move_outer hA hB ha hc
  obtain ⟨p,hs,hp,M,hM,hm⟩ := param_solution d.V d.outer d.interior d.opened
    d.open_outer d.open_interior d.zero_in d.convex_interior
    (tsupport b) d.middle d.support d.compact_middle d.inV d.inner_middle d.middle_outer
    X Y Z hX₀ hX hY hZ (unitMass k)
  refine ⟨p, hs, hp, 12*M, by positivity, ?_⟩
  intro y hy t ht x hx
  have ht' : Real.sqrt t ≤ 1 := (Real.sqrt_le_sqrt ht.2).trans_eq Real.sqrt_one
  have hh := hm y hy (Real.sqrt t) (Real.sqrt_pos.2 ht.1) ht' x.ofLp (d.slab_inner x hx)
  exact wave_heat_bound (AN y) (BN y) (an y) (cn y) d.box d.open_box
    (d.change_first_at a ha y (d.inV hy)) (d.change_zero_at c hc y (d.inV hy))
    (p y) t ht.1 x (d.slab_box hx) M hM hh

end Window
#print axioms Window.LocalError
#print axioms Window.wave_family
end Knot036.Chart
end
