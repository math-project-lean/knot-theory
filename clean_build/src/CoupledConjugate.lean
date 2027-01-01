import Intertwiner
import TwistedMatrix
import SpinDerivative
import SpinAlgebra

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1600000

open Set
open Topology
open scoped ContDiff BigOperators

namespace Knot036.Chart

theorem Conjugates.replace_zero {U : Set Plane} {T : ZeroMatrix} {A a : FirstMatrix}
    {B b B' b' : ZeroMatrix} (h : Conjugates U T A B a b)
    (hB : EqOn B B' U) (hb : EqOn b b' U) : Conjugates U T A B' a b' := by
  refine ⟨h.1, fun z hz v => ?_⟩
  have hValue := h.2 z hz v
  unfold operate at hValue ⊢
  rw [← hB hz, ← hb hz]
  exact hValue

theorem coupled_conjugates (U : Set Plane) (A : FirstMatrix) (B : ZeroMatrix)
    (C : Connection RGB) (T : Plane → ColOp)
    (hA : ∀ j, ∀ z ∈ U, IsSpin (A j z)) (hB : ∀ z ∈ U, IsSpin (B z))
    (ht : ContDiff ℝ ∞ T) (ho : ∀ z, T z * (T z).adjoint = 1) :
    Conjugates U (fun z => spread (T z)) A (coupled A B (originalForm C))
      A (coupled A B (turnedForm C T)) := by
  constructor
  · intro z hz j v
    exact congrArg (fun L : FlatOp => L v) ((hA j z hz).commute (T z))
  · intro z hz v
    let G : FlatOp := spread (T z)
    let D (j : Fin 4) : FlatOp := spread (fderiv ℝ T z (unit j))
    let X (j : Fin 4) : FlatOp := spread (originalForm C j z)
    let Y (j : Fin 4) : FlatOp := spread (turnedForm C T j z)
    have hGauge (j : Fin 4) : G * Y j = D j + X j * G := by
      have hColour :
          T z * turnedForm C T j z =
            fderiv ℝ T z (unit j) + originalForm C j z * T z := by
        change T z * ((T z).adjoint * (fderiv ℝ T z (unit j) + C z (unit j) * T z)) =
          fderiv ℝ T z (unit j) + C z (unit j) * T z
        rw [← mul_assoc, ho z, one_mul]
      simpa only [G, D, X, Y, spread_mul, map_add] using
        congrArg (fun L : ColOp => spread L) hColour
    have hTerm (j : Fin 4) :
        A j z * X j * G + A j z * D j = G * (A j z * Y j) := by
      have hComm : A j z * G = G * A j z := (hA j z hz).commute (T z)
      calc
        _ = A j z * (D j + X j * G) := by rw [mul_add, ← mul_assoc, add_comm]
        _ = A j z * (G * Y j) := congrArg (fun L : FlatOp => A j z * L) (hGauge j).symm
        _ = _ := by rw [← mul_assoc, hComm, mul_assoc]
    have hOp :
        coupled A B (originalForm C) z * G + (∑ j, A j z * D j) =
          G * coupled A B (turnedForm C T) z := by
      change (B z + ∑ j, A j z * X j) * G + (∑ j, A j z * D j) =
        G * (B z + ∑ j, A j z * Y j)
      have hCommB : B z * G = G * B z := (hB z hz).commute (T z)
      simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, add_assoc, hCommB]
      rw [← Finset.sum_add_distrib]
      exact congrArg (fun L : FlatOp => G * B z + L) (Finset.sum_congr rfl (fun j _ => hTerm j))
    let ev : ColOp →L[ℝ] Fibre := (ContinuousLinearMap.apply ℝ Fibre v).comp spread
    have hdT : DifferentiableAt ℝ T z := ht.contDiffAt.differentiableAt (by simp)
    have hEval : HasFDerivAt (fun x => spread (T x) v) (ev.comp (fderiv ℝ T z)) z :=
      ev.hasFDerivAt.comp z hdT.hasFDerivAt
    have hDer (j : Fin 4) :
        fderiv ℝ (fun x => spread (T x) v) z (unit j) = D j v :=
      congrArg (fun L : Plane →L[ℝ] Fibre => L (unit j)) hEval.fderiv
    change coupled A B (originalForm C) z (G v) +
      (∑ j, A j z (fderiv ℝ (fun x => spread (T x) v) z (unit j))) =
      G (coupled A B (turnedForm C T) z v)
    simp only [hDer]
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
      congrArg (fun L : FlatOp => L v) hOp

#print axioms Conjugates.replace_zero
#print axioms coupled_conjugates

end Knot036.Chart

end
