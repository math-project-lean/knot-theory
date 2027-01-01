import RotatedSpin
import DiracReflection

noncomputable section

open scoped BigOperators Matrix

namespace Knot036.Chart

open Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2500000

def spinAction (M : Spin) : Spin :=
  ∑ p : Fin 6, M (diracPairSecond p) (diracPairFirst p) • T p

theorem skew_expand (M : Spin) (hM : Mᵀ = -M) :
    M = ∑ p : Fin 6, M (diracPairSecond p) (diracPairFirst p) • P p := by
  have he (i j : Fin 4) : M j i = -M i j := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
      congrArg (fun X : Spin => X i j) hM
  have hd (i : Fin 4) : M i i = 0 := by linarith only [he i i]
  have h01 := he 0 1
  have h02 := he 0 2
  have h03 := he 0 3
  have h23 := he 2 3
  have h31 := he 3 1
  have h12 := he 1 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, Gaussian.H, diracPairFirst, diracPairSecond, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ, hd] <;>
    linarith only [h01, h02, h03, h23, h31, h12]

private theorem elementary_skew (a b : Fin 4) : (Gaussian.H a b)ᵀ = -Gaussian.H a b := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Gaussian.H, Matrix.of_apply,
    and_comm, neg_sub]

private theorem T_skew (p : Fin 6) : (T p)ᵀ = -T p := by
  have hp : T p = P (![3, 4, 5, 3, 4, 5] p) := by fin_cases p <;> rfl
  rw [hp]
  exact elementary_skew _ _

theorem spinAction_skew (M : Spin) : (spinAction M)ᵀ = -spinAction M := by
  simp only [spinAction, Matrix.transpose_sum, Matrix.transpose_smul, T_skew, smul_neg,
    Finset.sum_neg_distrib]

theorem spinAction_add (M N : Spin) : spinAction (M + N) = spinAction M + spinAction N := by
  simp only [spinAction, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem spinAction_smul (r : ℝ) (M : Spin) : spinAction (r • M) = r • spinAction M := by
  simp only [spinAction, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

private theorem H_mul_entry (M : Spin) (a b i j : Fin 4) :
    (Gaussian.H a b * M) i j = (if i = b then M a j else 0) - (if i = a then M b j else 0) := by
  rw [Matrix.mul_apply]
  simp only [Gaussian.H, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  by_cases hib : i = b <;> by_cases hia : i = a <;> simp [hib, hia, ite_mul] <;> by_cases he : a=b <;> simp_all [eq_comm]

private theorem mul_H_entry (M : Spin) (a b i j : Fin 4) :
    (M * Gaussian.H a b) i j = (if j = a then M i b else 0) - (if j = b then M i a else 0) := by
  rw [Matrix.mul_apply]
  simp only [Gaussian.H, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
  by_cases hja : j = a <;> by_cases hjb : j = b <;> simp [hja, hjb, mul_ite] <;> by_cases he : a=b <;> simp_all [eq_comm]

private theorem H_asd_col (a b k : Fin 4) :
    (∑ i : Fin 4, Gaussian.H a b i k • asdFin i) =
      (if k = a then asdFin b else 0) - (if k = b then asdFin a else 0) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Gaussian.H, Matrix.of_apply,
    sub_mul, Finset.sum_sub_distrib, Matrix.sub_apply]
  by_cases hka : k = a <;> by_cases hkb : k = b <;> simp [hka, hkb, ite_mul] <;> by_cases he : a=b <;> simp_all [eq_comm]

private theorem generator_asd (p : Fin 6) (k : Fin 4) :
    T p * asdFin k - asdFin k * P p = ∑ i : Fin 4, P p i k • asdFin i := by
  have hp : T p = P (![3, 4, 5, 3, 4, 5] p) := by fin_cases p <;> rfl
  rw [hp]
  unfold P
  rw [H_asd_col]
  ext r s
  simp only [Matrix.sub_apply, H_mul_entry, mul_H_entry]
  fin_cases p <;> fin_cases k <;> fin_cases r <;> fin_cases s <;>
    norm_num [asdFin, P046.SymbolMatrix.asd, Pi.single_apply, diracPairFirst, diracPairSecond]

theorem spinAction_asd (M : Spin) (hM : Mᵀ = -M) (k : Fin 4) :
    spinAction M * asdFin k - asdFin k * M = ∑ i : Fin 4, M i k • asdFin i := by
  let c (p : Fin 6) := M (diracPairSecond p) (diracPairFirst p)
  have hT : spinAction M = ∑ p, c p • T p := rfl
  have hP : M = ∑ p, c p • P p := skew_expand M hM
  calc
    _ = (∑ p, c p • T p) * asdFin k - asdFin k * (∑ p, c p • P p) :=
      congrArg₂ (fun X Y : Spin => X * asdFin k - asdFin k * Y) hT hP
    _ = ∑ p, c p • (T p * asdFin k - asdFin k * P p) := by
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        smul_sub, Finset.sum_sub_distrib]
    _ = ∑ p, c p • (∑ i : Fin 4, P p i k • asdFin i) := by
      simp only [generator_asd]
    _ = ∑ i : Fin 4, (∑ p, c p * P p i k) • asdFin i := by
      simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have h := congrArg (fun X : Spin => X i k) hP
      have hi : (∑ p, c p * P p i k) = M i k := by
        simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h.symm
      rw [hi]

private theorem spinAction_col (M N : Spin) (hM : Mᵀ = -M) (k : Fin 4) :
    spinAction M * (∑ i : Fin 4, N i k • asdFin i) -
      (∑ i : Fin 4, N i k • asdFin i) * M = ∑ i : Fin 4, (M * N) i k • asdFin i := by
  calc
    _ = ∑ i : Fin 4, N i k • (spinAction M * asdFin i - asdFin i * M) := by
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        smul_sub, Finset.sum_sub_distrib]
    _ = ∑ i : Fin 4, N i k • (∑ j : Fin 4, M j i • asdFin j) := by
      simp only [spinAction_asd M hM]
    _ = _ := by
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm]

theorem spinAction_bracket (M N : Spin) (hM : Mᵀ = -M) (hN : Nᵀ = -N) :
    spinAction (M * N - N * M) = spinAction M * spinAction N - spinAction N * spinAction M := by
  have hSkew : (M * N - N * M)ᵀ = -(M * N - N * M) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, hM, hN, neg_mul_neg, neg_sub]
  have hTarget (k : Fin 4) :
      (spinAction M * spinAction N - spinAction N * spinAction M) * asdFin k -
        asdFin k * (M * N - N * M) = ∑ i : Fin 4, (M * N - N * M) i k • asdFin i := by
    calc
      _ = (spinAction M * (spinAction N * asdFin k - asdFin k * N) -
            (spinAction N * asdFin k - asdFin k * N) * M) -
          (spinAction N * (spinAction M * asdFin k - asdFin k * M) -
            (spinAction M * asdFin k - asdFin k * M) * N) := by
        simp only [mul_sub, sub_mul, mul_assoc] <;> abel
      _ = (∑ i : Fin 4, (M * N) i k • asdFin i) -
          (∑ i : Fin 4, (N * M) i k • asdFin i) := by
        rw [spinAction_asd N hN k, spinAction_asd M hM k, spinAction_col M N hM k,
          spinAction_col N M hN k]
      _ = _ := by simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hMul :
      spinAction (M * N - N * M) * asdFin 0 =
        (spinAction M * spinAction N - spinAction N * spinAction M) * asdFin 0 := by
    have h := (spinAction_asd (M * N - N * M) hSkew 0).trans (hTarget 0).symm
    simpa only [sub_add_cancel] using
      congrArg (fun X : Spin => X + asdFin 0 * (M * N - N * M)) h
  have h0 : asdFin 0 = reflection := by simp only [asdFin, asd_basis, diracSigma_zero, mul_one]
  have hUnit : asdFin 0 * asdFin 0 = 1 := by rw [h0, reflect_sq]
  simpa only [mul_assoc, hUnit, mul_one] using congrArg (fun X : Spin => X * asdFin 0) hMul

#print axioms spinAction
#print axioms skew_expand
#print axioms spinAction_skew
#print axioms spinAction_add
#print axioms spinAction_smul
#print axioms spinAction_asd
#print axioms spinAction_bracket

end Knot036.Chart
