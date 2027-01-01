import LocalPair

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Set Knot036.Chart
open scoped BigOperators RealInnerProductSpace ContDiff

theorem gradient_square (s : ℝ) (u : Fin 4 → ℝ) (a : Fin 4 → ℂ) (v : ℂ) :
    0 ≤ (∑ i, inner ℝ ((s ^ 2) • a i + (2 * s * u i) • v) (a i)) +
      (∑ i, (u i) ^ 2) * ‖v‖ ^ 2 := by
  have hSlot (i : Fin 4) :
      inner ℝ ((s ^ 2) • a i + (2 * s * u i) • v) (a i) + (u i) ^ 2 * ‖v‖ ^ 2 =
        ‖s • a i + u i • v‖ ^ 2 := by
    have hComm : inner ℝ v (a i) = inner ℝ (a i) v := real_inner_comm _ _
    rw [norm_add_sq_real, inner_add_left]
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hComm, smul_eq_mul]
    ring
  calc
    0 ≤ ∑ i, ‖s • a i + u i • v‖ ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg ‖s • a i + u i • v‖)
    _ = ∑ i, (inner ℝ ((s ^ 2) • a i + (2 * s * u i) • v) (a i) +
        (u i) ^ 2 * ‖v‖ ^ 2) :=
      Finset.sum_congr rfl (fun i _ => (hSlot i).symm)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]

theorem gradient_deriv {U : Set Plane} (hu : IsOpen U) (s : Plane → ℝ) (v : Plane → ℂ)
    (hs : ContDiffOn ℝ ∞ s U) (hv : ContDiffOn ℝ ∞ v U) (c : ℂ) (z : Plane)
    (hz : z ∈ U) (w : Plane) :
    fderiv ℝ (fun y => (s y) ^ 2 • (v y - c)) z w =
      (s z) ^ 2 • fderiv ℝ v z w + (2 * s z * fderiv ℝ s z w) • (v z - c) := by
  have hs' : DifferentiableAt ℝ s z :=
    (hs.contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)
  have hv' : DifferentiableAt ℝ v z :=
    (hv.contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)
  let ds : Plane →L[ℝ] ℝ := s z • fderiv ℝ s z + (fderiv ℝ s z).smulRight (s z)
  have hSquare : HasFDerivAt (fun y => (s y) ^ 2) ds z := by
    rw [show (fun y => (s y)^2) = s • s from funext fun y => pow_two (s y)]
    exact hs'.hasFDerivAt.smul hs'.hasFDerivAt
  have hShift : HasFDerivAt (fun y => v y - c) (fderiv ℝ v z) z :=
    hv'.hasFDerivAt.sub_const c
  have hEval : ds w = 2 * s z * fderiv ℝ s z w := by
    simp only [ds, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  calc
    _ = (s z) ^ 2 • fderiv ℝ v z w + ds w • (v z - c) :=
      congrArg (fun L : Plane →L[ℝ] ℂ => L w) (hSquare.smul hShift).fderiv
    _ = _ := by rw [hEval]

#print axioms gradient_square
#print axioms gradient_deriv

end Knot036.Tail
end
