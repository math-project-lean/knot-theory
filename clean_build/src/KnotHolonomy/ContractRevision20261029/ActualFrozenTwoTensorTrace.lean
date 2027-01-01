import KnotHolonomy.ContractRevision20261020.NativeMetricTraceCancellation
import KnotHolonomy.ContractRevision20261020.NativeFiniteCoefficientAction
import KnotHolonomy.ContractRevision20261020.PositiveWeightTwoTensorContraction

/-! Exact two-slot change to ONE fixed frame, for the actual normal-cover
four-row dictionary. The same tensor and both tensor slots are retained;
the trace coefficient is Q H Q-transpose, with the actual inverse Q. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Function
open scoped BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualFrozenTwoTensorTrace
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricTraceCancellation

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def fixedMatrixFrame (e : Fin 4 → V) (P : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) : V :=
  ∑ j : Fin 4, P j i • e j

theorem fixedMatrixFrame_inverse (e : Fin 4 → V) (P Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hPQ : P * Q = 1) (i : Fin 4) :
    (∑ j : Fin 4, Q j i • fixedMatrixFrame e P j) = e i := by
  have h : nativeCoefficientMatrixAction Qᵀ (nativeCoefficientMatrixAction Pᵀ e) = e := by
    rw [← nativeCoefficientMatrixAction_mul,← Matrix.transpose_mul,hPQ,
      Matrix.transpose_one,nativeCoefficientMatrixAction_one]
  exact congrFun h i

theorem twoTensor_coordinates_from_fixed
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) W)
    (e : Fin 4 → V) (P Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hPQ : P * Q = 1) (i j : Fin 4) :
    T ![e i,e j] =
      nativeMatrixLeftSlot Q (nativeMatrixRightSlot Q
        (fun a b => T ![fixedMatrixFrame e P a,fixedMatrixFrame e P b])) i j := by
  calc
    _ = T ![∑ a : Fin 4, Q a i • fixedMatrixFrame e P a,
        ∑ b : Fin 4, Q b j • fixedMatrixFrame e P b] := by
      rw [fixedMatrixFrame_inverse e P Q hPQ i,fixedMatrixFrame_inverse e P Q hPQ j]
    _ = _ := by
      simp only [actualTwoTensor_sum_left,actualTwoTensor_sum_right,
        actualTwoTensor_smul_left,actualTwoTensor_smul_right,Finset.smul_sum,
        nativeMatrixLeftSlot,nativeMatrixRightSlot]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      exact smul_comm _ _ _

theorem twoTensor_trace_fixed_frame
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) W)
    (e : Fin 4 → V) (H P Q : Matrix (Fin 4) (Fin 4) ℝ) (hPQ : P * Q = 1) :
    (∑ i : Fin 4, ∑ j : Fin 4, H i j • T ![e i,e j]) =
      ∑ i : Fin 4, ∑ j : Fin 4, (Q * H * Qᵀ) i j •
        T ![fixedMatrixFrame e P i,fixedMatrixFrame e P j] := by
  let M := fun i j => T ![fixedMatrixFrame e P i,fixedMatrixFrame e P j]
  have he : (fun i j => T ![e i,e j]) = nativeMatrixLeftSlot Q (nativeMatrixRightSlot Q M) := by
    funext i j
    exact twoTensor_coordinates_from_fixed T e P Q hPQ i j
  change nativeMetricMatrixTrace H (fun i j => T ![e i,e j]) =
    nativeMetricMatrixTrace (Q * H * Qᵀ) M
  rw [he,nativeMetricMatrixTrace_leftSlot,nativeMetricMatrixTrace_rightSlot]

theorem twoTensor_fixed_coordinates
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) W)
    (e : Fin 4 → V) (P : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    T ![fixedMatrixFrame e P i,fixedMatrixFrame e P j] =
      ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • T ![e a,e b] := by
  unfold fixedMatrixFrame
  rw [actualTwoTensor_sum_left]
  simp only [actualTwoTensor_sum_right,actualTwoTensor_smul_left,
    actualTwoTensor_smul_right,smul_smul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [mul_comm]

#print axioms twoTensor_fixed_coordinates
#print axioms fixedMatrixFrame_inverse
#print axioms twoTensor_coordinates_from_fixed
#print axioms twoTensor_trace_fixed_frame
end KnotHolonomy.ContractRevision20261029.ActualFrozenTwoTensorTrace
end
