import JointFreeze
import PulseWindow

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


abbrev rectPlane : Rect ≃L[ℝ] Plane :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm

def affineJet (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (c : ZeroMatrix)
    (R : Plane → Frame4) (y : Plane) :=
  let AN := changeA A (R y) y
  let BN := changeB B (R y) y
  let an := changeA a (R y) y
  let cn := changeB c (R y) y
  smoothJet (fun i l j k x => sqTwo AN an i l j k (rectPlane x))
    (fun i l k x => sqOne AN BN an cn i l k (rectPlane x))
    (fun i l x => sqZero AN BN cn i l (rectPlane x))

def NormalAt (A a : FirstMatrix) (R : Plane → Frame4) (y : Plane) : Prop :=
  ∀ i l j k, sqTwo (changeA A (R y) y) (changeA a (R y) y) i l j k 0 = 0

theorem normal_pair (A : FirstMatrix) (R : Plane → Frame4) (y : Plane)
    (h : ∀ j v, changeA A (R y) y j 0 v =
      P046.SymbolMatrix.asdEuclidean (Pi.single j (1:ℝ)) v) :
    NormalAt (oppA A) A R y ∧ NormalAt A (oppA A) R y := by
  let a := changeA A (R y) y
  have base (M N : FirstMatrix)
      (hs : ∀ j k v, M j 0 (N k 0 v) + M k 0 (N j 0 v) =
        if j = k then -((2:ℝ) • v) else 0)
      (i l : Fin 12) (j k : Fin 4) : sqTwo M N i l j k 0 = 0 := by
    let v : Fibre := EuclideanSpace.single l 1
    have hv := congrArg (fun w : Fibre => w i) (hs j k v)
    change (M j 0 (N k 0 v)) i + (M k 0 (N j 0 v)) i = _ at hv
    unfold sqTwo
    rw [hv]
    by_cases hi : i = l <;> by_cases hj : j = k <;>
      simp [v,hi,hj,Ne.symm, EuclideanSpace.single_apply] <;> norm_num
  unfold NormalAt
  rw [change_oppA]
  exact ⟨base (oppA a) a (fun j k v => (flat_normal a 0 h j k v).1),
    base a (oppA a) (fun j k v => (flat_normal a 0 h j k v).2)⟩

#print axioms rectPlane
#print axioms affineJet
#print axioms NormalAt
#print axioms normal_pair

namespace Window
variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ} (d : Window U R b)

def box := Metric.ball (0:Plane) (4*d.a)
def slab := Metric.closedBall (0:Plane) (2*d.a)
def interior := rectPlane ⁻¹' Metric.ball (0:Plane) (3*d.a)
def outer := rectPlane ⁻¹' d.box
def middle := rectPlane ⁻¹' Metric.closedBall (0:Plane) (3*d.a)

theorem open_box : IsOpen d.box := Metric.isOpen_ball
theorem compact_slab : IsCompact d.slab := isCompact_closedBall _ _
theorem open_interior : IsOpen d.interior := Metric.isOpen_ball.preimage rectPlane.continuous
theorem open_outer : IsOpen d.outer := d.open_box.preimage rectPlane.continuous
theorem compact_middle : IsCompact d.middle :=
  rectPlane.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
theorem convex_interior : Convex ℝ d.interior :=
  (convex_ball (0:Plane) (3*d.a)).linear_preimage rectPlane.toLinearEquiv.toLinearMap
theorem zero_in : (0:Rect) ∈ d.interior := by
  change rectPlane 0 ∈ Metric.ball (0:Plane) (3*d.a)
  rw [map_zero]
  exact Metric.mem_ball_self (by linarith [d.positive])
theorem inner_middle : d.interior ⊆ d.middle :=
  preimage_mono Metric.ball_subset_closedBall
theorem middle_outer : d.middle ⊆ d.outer :=
  preimage_mono (Metric.closedBall_subset_ball (by linarith [d.positive]))
theorem slab_box : d.slab ⊆ d.box :=
  Metric.closedBall_subset_ball (by linarith [d.positive])
theorem slab_inner (x : Plane) (hx : x ∈ d.slab) : x.ofLp ∈ d.interior :=
  (Metric.closedBall_subset_ball (show 2*d.a < 3*d.a by linarith [d.positive])) hx
theorem move_box (y : Plane) (hy : y ∈ d.V) (x : Plane) (hx : x ∈ d.box) :
    y + R y x ∈ U := d.move y hy x (Metric.ball_subset_closedBall hx)
theorem move_outer (y : Plane) (hy : y ∈ d.V) (x : Rect) (hx : x ∈ d.outer) :
    y + R y (WithLp.toLp 2 x) ∈ U := d.move_box y hy (rectPlane x) hx

end Window
#print axioms Window.box
#print axioms Window.slab
#print axioms Window.interior
#print axioms Window.outer
#print axioms Window.middle
#print axioms Window.open_box
#print axioms Window.compact_slab
#print axioms Window.open_interior
#print axioms Window.open_outer
#print axioms Window.compact_middle
#print axioms Window.convex_interior
#print axioms Window.zero_in
#print axioms Window.inner_middle
#print axioms Window.middle_outer
#print axioms Window.slab_box
#print axioms Window.slab_inner
#print axioms Window.move_box
#print axioms Window.move_outer
end Knot036.Chart
end
