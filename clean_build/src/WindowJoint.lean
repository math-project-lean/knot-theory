import WindowShell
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

theorem change_first (A : FirstMatrix) (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (j : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : Plane × Plane => changeA A (R p.1) p.1 j p.2) (d.V ×ˢ d.box) :=
  changeA_joint_smooth U d.V d.box R A (d.direct.mono d.inU)
    (d.inverse.mono d.inU) d.move_box hA j

theorem change_zero (B : ZeroMatrix) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (fun p : Plane × Plane => changeB B (R p.1) p.1 p.2) (d.V ×ˢ d.box) :=
  changeB_joint_smooth U d.V d.box R B (d.direct.mono d.inU) d.move_box hB

theorem change_first_at (A : FirstMatrix) (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U)
    (y : Plane) (hy : y ∈ d.V) (j : Fin 4) :
    ContDiffOn ℝ ∞ (changeA A (R y) y j) d.box := by
  have hmap : MapsTo (fun x => (y,x)) d.box (d.V ×ˢ d.box) := fun _ hx => ⟨hy,hx⟩
  have h := (d.change_first A hA j).comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  exact h

theorem change_zero_at (B : ZeroMatrix) (hB : ContDiffOn ℝ ∞ B U)
    (y : Plane) (hy : y ∈ d.V) :
    ContDiffOn ℝ ∞ (changeB B (R y) y) d.box := by
  have hmap : MapsTo (fun x => (y,x)) d.box (d.V ×ˢ d.box) := fun _ hx => ⟨hy,hx⟩
  have h := (d.change_zero B hB).comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  exact h

theorem derivative_joint {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : Plane → Plane → Z)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (d.V ×ˢ d.box)) (u : Plane) :
    ContinuousOn (fun p : Plane × Plane => fderiv ℝ (f p.1) p.2 u) (d.V ×ˢ d.box) := by
  let J : Plane →L[ℝ] Plane × Plane := ContinuousLinearMap.inr ℝ Plane Plane
  have ho := d.opened.prod d.open_box
  have hD : ContinuousOn (fderiv ℝ (Function.uncurry f)) (d.V ×ˢ d.box) := by
    intro p hp
    exact ((hf.contDiffAt (ho.mem_nhds hp)).fderiv_right
      (m := ∞) (by simp)).continuousAt.continuousWithinAt
  apply (hD.clm_apply (continuousOn_const (c := J u))).congr
  intro p hp
  have hIncl : HasFDerivAt (fun x : Plane => (p.1, x)) J p.2 :=
    hasFDerivAt_prodMk_right p.1 p.2
  have hAt := (hf.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have hSlice : HasFDerivAt (f p.1)
      ((fderiv ℝ (Function.uncurry f) p).comp J) p.2 := by
    have hh := HasFDerivAt.comp p.2
      (show HasFDerivAt (Function.uncurry f) _ ((fun x : Plane => (p.1,x)) p.2)
        from hAt.hasFDerivAt) hIncl
    exact hh
  exact congrArg (fun D : Plane →L[ℝ] Z => D u) hSlice.fderiv

theorem change_first_deriv (A : FirstMatrix) (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U)
    (j k : Fin 4) :
    ContinuousOn (fun p : Plane × Plane =>
      fderiv ℝ (changeA A (R p.1) p.1 k) p.2 (EuclideanSpace.single j (1:ℝ)))
      (d.V ×ˢ d.box) :=
  d.derivative_joint (fun y => changeA A (R y) y k) (d.change_first A hA k) _

theorem change_zero_deriv (B : ZeroMatrix) (hB : ContDiffOn ℝ ∞ B U) (j : Fin 4) :
    ContinuousOn (fun p : Plane × Plane =>
      fderiv ℝ (changeB B (R p.1) p.1) p.2 (EuclideanSpace.single j (1:ℝ)))
      (d.V ×ˢ d.box) :=
  d.derivative_joint (fun y => changeB B (R y) y) (d.change_zero B hB) _
end Window
#print axioms Window.change_first
#print axioms Window.change_zero
#print axioms Window.change_first_at
#print axioms Window.change_zero_at
#print axioms Window.derivative_joint
#print axioms Window.change_first_deriv
#print axioms Window.change_zero_deriv
end Knot036.Chart
end
