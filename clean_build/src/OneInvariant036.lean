import MetricDen036
import ViewColour036
import CapFrames036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000

namespace Knot036.Tail

open scoped BigOperators Matrix RealInnerProductSpace
open Knot036.Chart

private theorem matrix_inner_sum (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A * Aᵀ = 1)
    (C D : Fin 4 → ℂ) :
    (∑ i, inner ℝ (∑ j, A j i • C j) (∑ j, A j i • D j)) =
      ∑ i, inner ℝ (C i) (D i) := by
  have hTerm (i : Fin 4) :
      inner ℝ (∑ j, A j i • C j) (∑ l, A l i • D l) =
        ∑ j, ∑ l, (A j i * A l i) * inner ℝ (C j) (D l) := by
    rw [_root_.sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
      mul_assoc]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _)
  calc
    _ = ∑ i, ∑ j, ∑ l, (A j i * A l i) * inner ℝ (C j) (D l) :=
      Finset.sum_congr rfl (fun i _ => hTerm i)
    _ = ∑ j, ∑ i, ∑ l, (A j i * A l i) * inner ℝ (C j) (D l) :=
      Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ i, (A j i * A l i) * inner ℝ (C j) (D l) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ j, ∑ l, (A * Aᵀ) j l * inner ℝ (C j) (D l) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    _ = _ := by
      rw [hA]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      calc
        _ = (1 : Matrix (Fin 4) (Fin 4) ℝ) j j * inner ℝ (C j) (D j) :=
          Fintype.sum_eq_single j (fun l hl => by simp [Matrix.one_apply, Ne.symm hl])
        _ = _ := by simp [Matrix.one_apply]

theorem one_invariant (a b c d : PE 1) (R S : Frame4) (L : Plane →L[ℝ] Plane)
    (g : Metric4)
    (h : ∀ i j, g (frameVector S i) (frameVector S j) = if i = j then 1 else 0)
    (k : ∀ i j, g (L (frameVector R i)) (L (frameVector R j)) =
      if i = j then 1 else 0)
    (ha : ∀ v, a ![v] = c ![L v]) (hb : ∀ v, b ![v] = d ![L v]) :
    (∑ i, inner ℝ (a ![frameVector R i]) (b ![frameVector R i])) =
      ∑ i, inner ℝ (c ![frameVector S i]) (d ![frameVector S i]) := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map S.toLinearEquiv
  let u (i : Fin 4) := L (frameVector R i)
  let A : Matrix (Fin 4) (Fin 4) ℝ := e.toMatrix u
  have hFrame (i : Fin 4) : e i = frameVector S i := by
    simp only [e, frameVector, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, unit, ContinuousLinearEquiv.coe_toLinearEquiv]
  have hGram (i j : Fin 4) : g (e i) (e j) = if i = j then 1 else 0 := by
    simpa only [hFrame] using h i j
  have hExpand (i : Fin 4) : (∑ j, A j i • e j) = u i := by
    simpa only [A, Module.Basis.toMatrix_apply] using e.sum_repr (u i)
  have hRead (i j : Fin 4) : g (e i) (u j) = A i j := by
    calc
      _ = g (e i) (∑ l, A l j • e l) := congrArg (g (e i)) (hExpand j).symm
      _ = _ := by
        simp only [map_sum, map_smul, smul_eq_mul, hGram, mul_ite, mul_one, mul_zero]
        rw [Fintype.sum_eq_single i]
        · simp
        · intro l hl
          simp [Ne.symm hl]
  have hColumn : Aᵀ * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    calc
      _ = g (∑ l, A l i • e l) (u j) := by
        simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, hRead]
      _ = g (u i) (u j) := congrArg (fun v => g v (u j)) (hExpand i)
      _ = _ := k i j
  have hRow : A * Aᵀ = 1 := mul_eq_one_comm.mp hColumn
  have hValues (B : PE 1) (i : Fin 4) : B ![u i] = ∑ j, A j i • B ![e j] := by
    let equiv := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Plane)
      (F := ℂ) (0 : Fin 1)
    let linear := equiv.symm B
    have hEval (z : Plane) : linear z = B ![z] :=
      congrArg (fun Q : PE 1 => Q ![z]) (equiv.apply_symm_apply B)
    simp only [← hEval]
    calc
      _ = linear (∑ j, A j i • e j) := congrArg linear (hExpand i).symm
      _ = _ := by simp only [map_sum, map_smul]
  simp_rw [ha, hb]
  change (∑ i, inner ℝ (c ![u i]) (d ![u i])) = _
  simp_rw [hValues]
  simpa only [hFrame] using
    matrix_inner_sum A hRow (fun i => c ![e i]) (fun i => d ![e i])

#print axioms one_invariant

end Knot036.Tail
end
