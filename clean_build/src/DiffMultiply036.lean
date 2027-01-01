import ViewColour036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Knot036.Chart
open Set
open scoped ContDiff BigOperators Matrix

private theorem exterior_line_components (a : Plane → PE 1) (z : Plane)
    (ha : DifferentiableAt ℝ a z) (v w : Plane) :
    extDeriv a z ![v, w] =
      fderiv ℝ (fun y ↦ a y ![w]) z v - fderiv ℝ (fun y ↦ a y ![v]) z w := by
  have hzero : (0 : Fin 2).removeNth (![v, w] : Fin 2 → Plane) = ![w] := by
    funext i
    fin_cases i <;> rfl
  have hone : (1 : Fin 2).removeNth (![v, w] : Fin 2 → Plane) = ![v] := by
    funext i
    fin_cases i <;> rfl
  have hv : (![v, w] : Fin 2 → Plane) 0 = v := rfl
  have hw : (![v, w] : Fin 2 → Plane) 1 = w := rfl
  rw [extDeriv_apply ha, Fin.sum_univ_two, hzero, hone, hv, hw]
  change (1 : ℤ) • fderiv ℝ (fun y ↦ a y ![w]) z v +
    (-1 : ℤ) • fderiv ℝ (fun y ↦ a y ![v]) z w = _
  simp only [one_smul, neg_one_zsmul, sub_eq_add_neg]

/-- Exterior differentiation of a scalar multiple of a one-form. -/
theorem diff_multiply {U : Set Plane} (hu : IsOpen U) (f : Plane → ℝ) (a : Plane → PE 1)
    (hf : ContDiffOn ℝ ∞ f U) (ha : ContDiffOn ℝ ∞ a U) (z : Plane) (hz : z ∈ U)
    (v w : Plane) :
    extDeriv (fun y ↦ f y • a y) z ![v, w] =
      f z • extDeriv a z ![v, w] +
        (fderiv ℝ f z v • a z ![w] - fderiv ℝ f z w • a z ![v]) := by
  have hfd : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)
  have had : DifferentiableAt ℝ a z :=
    (ha.contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)
  have hscaled : DifferentiableAt ℝ (fun y ↦ f y • a y) z :=
    (hfd.hasFDerivAt.smul had.hasFDerivAt).differentiableAt
  have hEval (u d : Plane) :
      fderiv ℝ (fun y ↦ (f y • a y) ![u]) z d =
        f z • fderiv ℝ (fun y ↦ a y ![u]) z d + fderiv ℝ f z d • a z ![u] := by
    have hadu : DifferentiableAt ℝ (fun y ↦ a y ![u]) z :=
      had.continuousAlternatingMap_apply
        (g := fun j _ ↦ (![u] : Fin 1 → Plane) j) (fun j ↦ differentiableAt_const _)
    change fderiv ℝ (fun y ↦ f y • (a y ![u])) z d = _
    exact congrArg (fun L : Plane →L[ℝ] ℂ ↦ L d)
      (hfd.hasFDerivAt.smul hadu.hasFDerivAt).fderiv
  rw [exterior_line_components _ z hscaled v w, exterior_line_components a z had v w,
    hEval w v, hEval v w, smul_sub]
  abel

/-- Exterior differentiation of a scalar function viewed as a zero-form. -/
theorem diff_signal {U : Set Plane} (hu : IsOpen U) (f : Plane → ℂ)
    (hf : ContDiffOn ℝ ∞ f U) (z : Plane) (hz : z ∈ U) (v : Plane) :
    extDeriv (fun y ↦ view0 (ContinuousLinearMap.id ℝ ℂ) (f y)) z ![v] =
      fderiv ℝ f z v := by
  let L : ℂ →L[ℝ] PE 0 := view0 (ContinuousLinearMap.id ℝ ℂ)
  have hfd : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)
  have hL : DifferentiableAt ℝ (L ∘ f) z := L.differentiableAt.comp z hfd
  have hRead : (fun y ↦ (L ∘ f) y ((0 : Fin 1).removeNth (![v] : Fin 1 → Plane))) = f := by
    funext y
    exact view0_value (ContinuousLinearMap.id ℝ ℂ) (f y) _
  have hv : (![v] : Fin 1 → Plane) 0 = v := rfl
  change extDeriv (L ∘ f) z ![v] = _
  rw [extDeriv_apply hL, Fin.sum_univ_one, hRead, hv] <;>
    simp only [Fin.val_zero, pow_zero, one_smul]

#print axioms diff_multiply
#print axioms diff_signal

end Knot036.Tail
