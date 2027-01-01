import ExtraDerivative

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1750000

open Set
open Topology
open scoped ContDiff Matrix Kronecker BigOperators

namespace Knot036.Chart

open Gaussian

def firstDifference (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (c : Colours) (k : Fin 4) : Plane → FlatOp :=
  fun x => oneField A (coupled A B c) a (coupled a b c) k x - oneField A B a b k x

private theorem firstDifference_eq_extra (A : FirstMatrix) (B : ZeroMatrix)
    (a : FirstMatrix) (b : ZeroMatrix) (c : Colours) (k : Fin 4) (x : Plane) :
    firstDifference A B a b c k x = extra A c x * a k x + A k x * extra a c x := by
  simp only [firstDifference, oneField, coupled_eq, add_mul, mul_add]
  abel

private theorem first_difference_spin (P Q : Fin 4 → Spin) (F : Fin 6 → Hue)
    (hPQ : symbolProduct P Q) (k l : Fin 4) :
    (∑ j : Fin 4, P j ⊗ₖ ((1 / 2 : ℝ) • (Matrix.of (skewSix F l j) : Hue))) *
        (Q k ⊗ₖ (1 : Hue)) +
      (P k ⊗ₖ (1 : Hue)) *
        (∑ j : Fin 4, Q j ⊗ₖ ((1 / 2 : ℝ) • (Matrix.of (skewSix F l j) : Hue))) =
      (1 : Spin) ⊗ₖ (Matrix.of (skewSix F k l) : Hue) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ j : Fin 4, (P j * Q k + P k * Q j) ⊗ₖ
        ((1 / 2 : ℝ) • (Matrix.of (skewSix F l j) : Hue)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.add_kronecker]
    _ = _ := by
      rw [Fintype.sum_eq_single k]
      · rw [hPQ k k, if_pos rfl]
        apply Matrix.ext
        rintro ⟨s, i⟩ ⟨t, j⟩
        simp only [two_nsmul, Matrix.kronecker_apply, Matrix.neg_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
        rw [skewSix_skew F l k i j]
        ring
      · intro j hj
        rw [hPQ j k, if_neg hj, Matrix.zero_kronecker]

theorem first_difference (W : Set Plane) (hW : IsOpen W) (h0 : (0 : Plane) ∈ W)
    (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (c : Colours) (P Q : Fin 4 → Spin) (F : Fin 6 → Hue)
    (hA : regularSpin A B W) (ha : regularSpin a b W) (hc : regularColour c W)
    (hF : atCurvature c F) (hP : atSymbol A P) (hQ : atSymbol a Q)
    (hPQ : symbolProduct P Q) (k l : Fin 4) :
    firstDifference A B a b c k 0 = 0 ∧
      fibreMatrix (fderiv ℝ (firstDifference A B a b c k) 0 (unit l)) =
        (1 : Spin) ⊗ₖ (Matrix.of (skewSix F k l) : Hue) := by
  have hEA₀ : extra A c 0 = 0 := extra_zero A c hF.1
  have hEa₀ : extra a c 0 = 0 := extra_zero a c hF.1
  refine ⟨by rw [firstDifference_eq_extra, hEA₀, hEa₀, zero_mul, mul_zero, add_zero], ?_⟩
  have hNear := hW.mem_nhds h0
  have hEA : DifferentiableAt ℝ (extra A c) 0 :=
    ((extra_smooth W A c hA.1 hc.1).contDiffAt hNear).differentiableAt (by simp)
  have hEa : DifferentiableAt ℝ (extra a c) 0 :=
    ((extra_smooth W a c ha.1 hc.1).contDiffAt hNear).differentiableAt (by simp)
  have hDA : DifferentiableAt ℝ (A k) 0 :=
    ((hA.1 k).contDiffAt hNear).differentiableAt (by simp)
  have hDa : DifferentiableAt ℝ (a k) 0 :=
    ((ha.1 k).contDiffAt hNear).differentiableAt (by simp)
  have hD :
      fderiv ℝ (firstDifference A B a b c k) 0 (unit l) =
        fderiv ℝ (extra A c) 0 (unit l) * a k 0 + A k 0 * fderiv ℝ (extra a c) 0 (unit l) := by
    have hFun : firstDifference A B a b c k =
        fun x => extra A c x * a k x + A k x * extra a c x :=
      funext (firstDifference_eq_extra A B a b c k)
    rw [hFun, fderiv_fun_add (show DifferentiableAt ℝ (fun x => extra A c x * a k x) 0 from hEA.mul hDa) (show DifferentiableAt ℝ (fun x => A k x * extra a c x) 0 from hDA.mul hEa),
      fderiv_fun_mul' hEA hDa, fderiv_fun_mul' hDA hEa]
    change (extra A c 0 * fderiv ℝ (a k) 0 (unit l) + fderiv ℝ (extra A c) 0 (unit l) * a k 0) +
      (A k 0 * fderiv ℝ (extra a c) 0 (unit l) + fderiv ℝ (A k) 0 (unit l) * extra a c 0) = _
    simp only [hEA₀, hEa₀, zero_mul, mul_zero, zero_add, add_zero]
  have hExtraA := extra_deriv W hW h0 A c P F hA.1 hc.1 hP hF l
  have hExtraa := extra_deriv W hW h0 a c Q F ha.1 hc.1 hQ hF l
  simp only [hD, fibreMatrix_add, fibreMatrix_mul, hP k, hQ k, hExtraA, hExtraa]
  exact first_difference_spin P Q F hPQ k l

#print axioms firstDifference
#print axioms first_difference

end Knot036.Chart

end
