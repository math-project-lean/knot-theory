import DeckTrace036
import PhysicalSeven
import WeightedReading036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

open scoped Matrix

namespace Knot036.Chart

open Gaussian MvPolynomial

def planeArg (R : Frame4) (s : Plane) : Rect :=
  (R.symm s).ofLp

theorem planeArg_round (R : Frame4) (s : Plane) :
    R (rectPlane (planeArg R s)) = s := by
  change R (R.symm s) = s
  exact R.apply_symm_apply s

def firstScalar (α : ℝ) (C : FibreConn) (R : Plane → Frame4)
    (P : Plane → ℕ → KernelMatrix Row) (s y : Plane) : ℝ :=
  (traceRow 1 (P y) 1 (planeArg (R y) s) + α * flatTr (C y s)) / 12

private theorem flatTr_identity : flatTr (1 : FlatOp) = 12 := by
  rw [flatTr_apply, fibreMatrix_one, Matrix.trace_one] <;> norm_num [Row, Fintype.card_prod]

private theorem pullForm_origin (C : FibreConn) (R : Frame4) (y s : Plane) :
    pullForm C R y 0 (rectPlane (planeArg R s)) = C y s := by
  change C (y + R 0) (R (rectPlane (planeArg R s))) = C y s
  rw [map_zero, add_zero, planeArg_round]

private theorem pullForm_deriv_origin (C : FibreConn) (R : Frame4) (y : Plane)
    (hc : DifferentiableAt ℝ C y) (u v : Plane) :
    fderiv ℝ (pullForm C R y) 0 u v = fderiv ℝ C y (R u) (R v) := by
  let g : Plane → Plane := fun x => y + R x
  have hg : HasFDerivAt g R.toContinuousLinearMap 0 :=
    R.toContinuousLinearMap.hasFDerivAt.const_add y
  have h0 : g 0 = y := by simp only [g, map_zero, add_zero]
  have hC : HasFDerivAt C (fderiv ℝ C y) (g 0) := by
    rw [h0]
    exact hc.hasFDerivAt
  have hComp : HasFDerivAt (fun x => C (g x)) ((fderiv ℝ C y).comp R.toContinuousLinearMap) 0 :=
    by
      exact HasFDerivAt.comp (g := C) (f := g) (0 : Plane) hC hg
  let pre := (ContinuousLinearMap.compL ℝ Plane Plane FlatOp).flip R.toContinuousLinearMap
  have hPull : HasFDerivAt (pullForm C R y)
      (pre.comp ((fderiv ℝ C y).comp R.toContinuousLinearMap)) 0 :=
    by
      have ht := HasFDerivAt.comp (g := ⇑pre) (f := fun x => C (g x)) (0 : Plane) pre.hasFDerivAt hComp
      exact ht
  exact congrArg (fun L : Plane →L[ℝ] Plane →L[ℝ] FlatOp => L u v) hPull.fderiv

variable {α : ℝ} {C : FibreConn} {R : Plane → Frame4} {P : Plane → ℕ → KernelMatrix Row}
  {σ τ : Fin 4 → FlatOp} {p q : Poly} {y : Plane}

theorem firstScalar_eq (ht : localTravel α (pullForm C (R y) y) σ τ p q (P y)) (s : Plane) :
    firstScalar α C R P s y = eval (planeArg (R y) s) p := by
  rw [firstScalar, traceRow_one ht, pullForm_origin, one_mul, flatTr_identity, sub_add_cancel]
  ring

theorem traceRow_one_scaled (ht : localTravel α (pullForm C (R y) y) σ τ p q (P y))
    (H : FlatOp) (s : Plane) :
    traceRow H (P y) 1 (planeArg (R y) s) =
      firstScalar α C R P s y * flatTr H - α * flatTr (H * C y s) := by
  rw [traceRow_one ht, pullForm_origin, firstScalar_eq ht s]

theorem traceRow_two_scaled (ht : localTravel α (pullForm C (R y) y) σ τ p q (P y))
    (hc : DifferentiableAt ℝ C y) (H : FlatOp) (s : Plane) :
    traceRow H (P y) 2 (planeArg (R y) s) =
      eval (planeArg (R y) s) q * flatTr H - firstScalar α C R P s y * flatTr (H * C y s) +
        α * (1 / 2 * endTrace (fun _ => H) C s y -
          flatTr (H * centreValue σ τ (pullForm C (R y) y))) := by
  let u := rectPlane (planeArg (R y) s)
  have hD : fderiv ℝ (pullForm C (R y) y) 0 u u = fderiv ℝ C y s s := by
    rw [pullForm_deriv_origin C (R y) y hc]
    change fderiv ℝ C y ((R y) (rectPlane (planeArg (R y) s)))
      ((R y) (rectPlane (planeArg (R y) s))) = _
    rw [planeArg_round]
  have hTrace := traceRow_two ht H (planeArg (R y) s)
  dsimp only at hTrace
  rw [pullForm_origin, hD] at hTrace
  rw [firstScalar_eq ht s, endTrace]
  exact hTrace

#print axioms planeArg
#print axioms planeArg_round
#print axioms firstScalar
#print axioms firstScalar_eq
#print axioms traceRow_one_scaled
#print axioms traceRow_two_scaled

end Knot036.Chart

end
