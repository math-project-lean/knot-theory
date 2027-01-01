import GramSplit036
import DeckLocal036
import InvariantNormal036
import SingularOrder036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


def axisFrame (R : Frame4) (a : ℝ) : Prop :=
  0 < a ∧ R (unit 2) = a • unit 2 ∧ R (unit 3) = a • unit 3 ∧
  R (unit 0) 2 = 0 ∧ R (unit 0) 3 = 0 ∧ R (unit 1) 2 = 0 ∧ R (unit 1) 3 = 0

theorem split_by_turn (N : ℕ) (hn : 2 < N) (U : Set Plane) (y : Plane) (hy : y ∈ U)
    (g : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (hsym : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
    (hpos : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)
    (hg : ∀ v w, g y (turnBy N 1 v) (turnBy N 1 w) = g y v w) :
    ∃ a, axisFrame (P038Geometry.coframeField U g hsym hpos
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis y).symm a := by
  letI : NeZero N := ⟨by omega⟩
  have h₁ : (1 : ZMod N) ≠ 0 := by
    rw [← ZMod.val_ne_zero,ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    exact one_ne_zero
  have hh := invariant_normal (g y) (hsym y hy) (turnBy N 1) _ _ (turn_matrix N 1)
    (turn_unit N 1) (turn_lt 1 h₁) (nonreal_generator hn) hg
  exact gram_split U g hsym hpos y hy hh

theorem fixed_metric (N : ℕ) (hn : 2 < N) (U : Set Plane) (hu : IsOpen U)
    (g : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (hsym : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
    (hpos : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)
    (e : Plane → Plane) (e' : Plane → Frame4)
    (he : EqOn e (turnBy N 1) U)
    (he' : ∀ z ∈ U, (e' z).toContinuousLinearMap = fderiv ℝ e z)
    (hg : ∀ z ∈ U, ∀ v w, g (e z) (e' z v) (e' z w) = g z v w)
    (x : Axis2) (hx : axisBase x ∈ U) :
    ∃ a, axisFrame (P038Geometry.coframeField U g hsym hpos
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (axisBase x)).symm a := by
  apply split_by_turn N hn U _ hx g hsym hpos
  intro v w
  have h₁ : e (axisBase x) = axisBase x := (he hx).trans (rot_base _ _ _ (turn_matrix N 1) x)
  have h₂ : ∀ u, e' (axisBase x) u = turnBy N 1 u :=
    fun u => DFunLike.congr_fun ((he' _ hx).trans (linear_read_deriv hu he hx)) u
  have heq := hg _ hx v w
  rw [h₁,h₂,h₂] at heq
  exact heq

#print axioms axisFrame
#print axioms split_by_turn
#print axioms fixed_metric
end Knot036.Chart
end
