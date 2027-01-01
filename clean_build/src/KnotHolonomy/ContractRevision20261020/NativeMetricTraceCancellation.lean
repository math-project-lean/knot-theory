import KnotHolonomy.ContractRevision20261020.NativeInverseMetricDerivative

/-! Exact inverse-metric trace cancellation. Both tensor slots use the
same Levi-Civita matrix, and the same inverse metric is differentiated.
The finite algebra is vector valued, so it applies directly in each actual
adjoint fiber before the original covariant derivative is taken. -/
noncomputable section
set_option autoImplicit false
open Function
open scoped BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeMetricTraceCancellation

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]

def nativeMetricMatrixTrace (H : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) W) : W := ∑ i : Fin n, ∑ j : Fin n, H i j • T i j

def nativeMatrixLeftSlot (C : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) W) : Matrix (Fin n) (Fin n) W :=
  fun i j => ∑ a : Fin n, C a i • T a j

def nativeMatrixRightSlot (C : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) W) : Matrix (Fin n) (Fin n) W :=
  fun i j => ∑ a : Fin n, C a j • T i a

theorem nativeMetricMatrixTrace_sub (H : Matrix (Fin n) (Fin n) ℝ)
    (T U : Matrix (Fin n) (Fin n) W) :
    nativeMetricMatrixTrace H (T-U) = nativeMetricMatrixTrace H T-nativeMetricMatrixTrace H U := by
  simp only [nativeMetricMatrixTrace,Matrix.sub_apply,smul_sub,Finset.sum_sub_distrib]

theorem nativeMetricMatrixTrace_metric_sub (H K : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) W) :
    nativeMetricMatrixTrace (H-K) T = nativeMetricMatrixTrace H T-nativeMetricMatrixTrace K T := by
  simp only [nativeMetricMatrixTrace,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib]

theorem nativeMetricMatrixTrace_metric_neg (H : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) W) :
    nativeMetricMatrixTrace (-H) T = -nativeMetricMatrixTrace H T := by
  simp only [nativeMetricMatrixTrace,Matrix.neg_apply,neg_smul,Finset.sum_neg_distrib]

theorem nativeMetricMatrixTrace_leftSlot (H C : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) W) :
    nativeMetricMatrixTrace H (nativeMatrixLeftSlot C T) = nativeMetricMatrixTrace (C*H) T := by
  change (∑ i : Fin n, ∑ j : Fin n, H i j • (∑ a : Fin n, C a i • T a j)) = _
  simp only [Finset.smul_sum,smul_smul]
  calc
    (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, (H i j*C a i) • T a j) =
        ∑ j : Fin n, ∑ i : Fin n, ∑ a : Fin n, (H i j*C a i) • T a j := Finset.sum_comm
    _ = ∑ j : Fin n, ∑ a : Fin n, ∑ i : Fin n, (H i j*C a i) • T a j := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ a : Fin n, ∑ j : Fin n, ∑ i : Fin n, (H i j*C a i) • T a j := Finset.sum_comm
    _ = nativeMetricMatrixTrace (C*H) T := by
      simp only [nativeMetricMatrixTrace,Matrix.mul_apply,Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm]

theorem nativeMetricMatrixTrace_rightSlot (H C : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) W) :
    nativeMetricMatrixTrace H (nativeMatrixRightSlot C T) = nativeMetricMatrixTrace (H*Cᵀ) T := by
  change (∑ i : Fin n, ∑ j : Fin n, H i j • (∑ a : Fin n, C a j • T i a)) = _
  simp only [Finset.smul_sum,smul_smul]
  calc
    (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, (H i j*C a j) • T i a) =
        ∑ i : Fin n, ∑ a : Fin n, ∑ j : Fin n, (H i j*C a j) • T i a := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = nativeMetricMatrixTrace (H*Cᵀ) T := by
      simp only [nativeMetricMatrixTrace,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_smul]

/-- The literal coordinate derivative of an inverse metric cancels
exactly the two original tensor-slot corrections. -/
theorem nativeMetricTrace_covariant_cancellation
    (H C dH : Matrix (Fin n) (Fin n) ℝ)
    (hdH : ∀ i j, dH i j = -(∑ a : Fin n, C i a*H a j) - ∑ a : Fin n, H i a*C j a)
    (T U : Matrix (Fin n) (Fin n) W) :
    nativeMetricMatrixTrace dH T + nativeMetricMatrixTrace H U =
      nativeMetricMatrixTrace H (U-nativeMatrixLeftSlot C T-nativeMatrixRightSlot C T) := by
  have heq : dH = -(C*H)-H*Cᵀ := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_apply,Matrix.transpose_apply]
    exact hdH i j
  rw [heq,nativeMetricMatrixTrace_metric_sub,nativeMetricMatrixTrace_metric_neg,
    nativeMetricMatrixTrace_sub,nativeMetricMatrixTrace_sub,
    nativeMetricMatrixTrace_leftSlot,nativeMetricMatrixTrace_rightSlot]
  abel

end KnotHolonomy.ContractRevision20261020.NativeMetricTraceCancellation
