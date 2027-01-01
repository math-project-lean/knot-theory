import DiracReflection
import AffineDensity

noncomputable section

open scoped BigOperators Matrix Kronecker

namespace Knot036.Chart

open Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

def reflectBand : Band := reflection ⊗ₖ (1 : Hue)

def reflectAction (V : Band) : Band := reflectBand * V * reflectBand

private theorem reflectBand_diagonal :
    reflectBand = Matrix.diagonal (fun p : Row => ![-1, 1, 1, 1] p.1) := by
  simpa only [reflectBand, reflection, Matrix.diagonal_one, mul_one] using
    (Matrix.diagonal_kronecker_diagonal (![-1, 1, 1, 1] : Fin 4 → ℝ)
      (fun _ : Fin 3 => (1 : ℝ)))

theorem reflectAction_apply (V : Band) (s t : Fin 4) (i j : Fin 3) :
    reflectAction V (s, i) (t, j) = ![-1, 1, 1, 1] s * V (s, i) (t, j) *
      ![-1, 1, 1, 1] t := by
  rw [reflectAction, reflectBand_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]

private theorem reflect_cancel (s : Fin 4) (x : ℝ) :
    ![-1, 1, 1, 1] s * x * ![-1, 1, 1, 1] s = x := by
  fin_cases s <;> simp

theorem reflectAction_spin (V : Band) (hs : ∀ i j : Fin 3, ∑ s : Fin 4, V (s, i) (s, j) = 0) :
    ∀ i j : Fin 3, ∑ s : Fin 4, reflectAction V (s, i) (s, j) = 0 := by
  intro i j
  simpa only [reflectAction_apply, reflect_cancel] using hs i j

theorem reflectAction_colour (V : Band)
    (hc : ∀ s t : Fin 4, ∑ i : Fin 3, V (s, i) (t, i) = 0) :
    ∀ s t : Fin 4, ∑ i : Fin 3, reflectAction V (s, i) (t, i) = 0 := by
  intro s t
  simp_rw [reflectAction_apply]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hc s t, mul_zero, zero_mul]

private theorem reflectBand_sq : reflectBand * reflectBand = 1 := by
  rw [reflectBand, ← Matrix.mul_kronecker_mul, reflect_sq, one_mul,
    Matrix.one_kronecker_one]

theorem reflectAction_square (V : Band) :
    Matrix.trace ((reflectAction V) ^ 2) = Matrix.trace (V ^ 2) := by
  have h :
      (reflectBand * V * reflectBand) * (reflectBand * V * reflectBand) =
        reflectBand * (V * V) * reflectBand := by
    calc
      _ = (reflectBand * V) * (reflectBand * reflectBand) * V * reflectBand := by
        simp only [mul_assoc]
      _ = _ := by rw [reflectBand_sq, mul_one, mul_assoc reflectBand V V]
  rw [pow_two (reflectAction V), pow_two V, reflectAction, h, Matrix.trace_mul_cycle,
    reflectBand_sq, one_mul]

theorem reflectAction_kron_sum (P : Fin 6 → Spin) (F : Fin 6 → Hue) :
    reflectAction (-(∑ j, (P j) ⊗ₖ (F j))) =
      -(∑ j, (reflection * P j * reflection) ⊗ₖ (F j)) := by
  simp only [reflectAction, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, reflectBand,
    ← Matrix.mul_kronecker_mul, one_mul, mul_one]

#print axioms Knot036.Chart.reflectBand
#print axioms Knot036.Chart.reflectAction
#print axioms Knot036.Chart.reflectAction_apply
#print axioms Knot036.Chart.reflectAction_spin
#print axioms Knot036.Chart.reflectAction_colour
#print axioms Knot036.Chart.reflectAction_square
#print axioms Knot036.Chart.reflectAction_kron_sum

end Knot036.Chart
