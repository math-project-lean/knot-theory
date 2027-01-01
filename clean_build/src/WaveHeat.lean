import ParamSolution
import MatrixSquare
import WaveEstimate

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 950000

open Set
open scoped ContDiff BigOperators

namespace Knot036.Chart

variable (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
  (U : Set Plane) (hu : IsOpen U) (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U)
  (hb : ContDiffOn ℝ ∞ b U) (p : WavePoly) (t : ℝ) (ht : 0 < t) (x : Plane) (hx : x ∈ U)

include hu ha hb ht hx

theorem wave_heat (i : Fin 12) :
    (deriv (fun s => wave p s x) t + operate A B (operate a b (wave p t)) x) i =
      Gaussian.actualHeat (fun i l j k => sqTwo A a i l j k x)
        (fun i l k => sqOne A B a b i l k x) (fun i l => sqZero A B b i l x)
        p (Real.sqrt t) x.ofLp i := by
  change deriv (fun s => wave p s x) t i + operate A B (operate a b (wave p t)) x i = _
  rw [wave_deriv p t ht x i, matrix_square A B a b U hu ha hb (wave p t) (wave_smooth p t ht) x hx i]
  unfold Gaussian.actualHeat
  rw [Real.sq_sqrt ht.le]
  simp only [wave_second p t ht x, wave_first p t ht x, wave_at p t x]
  abel

theorem wave_heat_bound (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ i, |Gaussian.actualHeat (fun i l j k => sqTwo A a i l j k x)
      (fun i l k => sqOne A B a b i l k x) (fun i l => sqZero A B b i l x)
      p (Real.sqrt t) x.ofLp i| ≤ M * Real.exp (-(∑ j, (x.ofLp j / Real.sqrt t) ^ 2) / 8)) :
    ‖deriv (fun s => wave p s x) t + operate A B (operate a b (wave p t)) x‖ ≤
      (12 * M) * radial t x := by
  let w : Fibre := deriv (fun s => wave p s x) t + operate A B (operate a b (wave p t)) x
  have hWide : Real.exp (-(∑ j, (x.ofLp j / Real.sqrt t) ^ 2) / 8) ≤ radial t x := by
    unfold radial
    apply Real.exp_le_exp.mpr
    change -(∑ j, (x.ofLp j / Real.sqrt t) ^ 2) / 8 ≤
      -(∑ j, (x.ofLp j / Real.sqrt t) ^ 2) / 16
    have hNonneg : 0 ≤ ∑ j, (x.ofLp j / Real.sqrt t) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    linarith only [hNonneg]
  have hAt (i : Fin 12) : |w i| ≤ M * radial t x := by
    change |(deriv (fun s => wave p s x) t + operate A B (operate a b (wave p t)) x) i| ≤ _
    rw [wave_heat A B a b U hu ha hb p t ht x hx i]
    exact (h i).trans (mul_le_mul_of_nonneg_left hWide hM)
  calc
    ‖w‖ ≤ ∑ i, |w i| := fibre_bound w
    _ ≤ ∑ _i : Fin 12, M * radial t x := Finset.sum_le_sum fun i _ => hAt i
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul] <;> ring

#print axioms wave_heat
#print axioms wave_heat_bound

end Knot036.Chart
