import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeAlgebra
import KnotHolonomy.Dots.Development.ImmersedCobordism.RealTwoFormPairs

/-! Actual vector-valued alternating two-form evaluations in four frames.
The original six-pair ordering is matched to all sixteen ordered entries. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function
open scoped BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.ImmersedCobordism

section Algebra
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

theorem actualTwoForm_add_left (A : V [⋀^Fin 2]→L[ℝ] W) (x y z : V) :
    A ![x + y,z] = A ![x,z] + A ![y,z] := by
  simpa only [realPair_update_zero] using A.map_update_add ![0,z] 0 x y

theorem actualTwoForm_add_right (A : V [⋀^Fin 2]→L[ℝ] W) (x y z : V) :
    A ![z,x + y] = A ![z,x] + A ![z,y] := by
  simpa only [realPair_update_one] using A.map_update_add ![z,0] 1 x y

theorem actualTwoForm_smul_left (A : V [⋀^Fin 2]→L[ℝ] W) (c : ℝ) (x z : V) :
    A ![c • x,z] = c • A ![x,z] := by
  simpa only [realPair_update_zero] using A.map_update_smul ![0,z] 0 c x

theorem actualTwoForm_smul_right (A : V [⋀^Fin 2]→L[ℝ] W) (c : ℝ) (x z : V) :
    A ![z,c • x] = c • A ![z,x] := by
  simpa only [realPair_update_one] using A.map_update_smul ![z,0] 1 c x

theorem actualTwoForm_same (A : V [⋀^Fin 2]→L[ℝ] W) (x : V) : A ![x,x] = 0 :=
  A.map_eq_zero_of_eq ![x,x] (i := 0) (j := 1) rfl (by decide)

theorem actualTwoForm_swap (A : V [⋀^Fin 2]→L[ℝ] W) (x y : V) :
    A ![y,x] = -A ![x,y] := by
  have h := A.toAlternatingMap.map_swap (v := ![x,y]) (i := 0) (j := 1) (by decide)
  have he : (![x,y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y,x] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at h
  exact h

def actualTwoFormFrameCoefficient (A : V [⋀^Fin 2]→L[ℝ] W)
    (e : Fin 4 → V) (k : Fin 6) : W :=
  A ![e (ASDGeometry.pairFirst k), e (ASDGeometry.pairSecond k)]

end Algebra

section Coefficients
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace W]

/-- These are the coefficients of the actual evaluated form in the changed
frame, proved by its native multilinearity and alternation. -/
theorem actualTwoForm_matrix_frame_apply
    (A : V [⋀^Fin 2]→L[ℝ] W) (e : Fin 4 → V)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 6) :
    A ![∑ i : Fin 4, R i (ASDGeometry.pairFirst k) • e i,
        ∑ i : Fin 4, R i (ASDGeometry.pairSecond k) • e i] =
      actualTwoFormCoefficientPullback R (actualTwoFormFrameCoefficient A e) k := by
  have h10 := actualTwoForm_swap A (e 0) (e 1)
  have h20 := actualTwoForm_swap A (e 0) (e 2)
  have h30 := actualTwoForm_swap A (e 0) (e 3)
  have h32 := actualTwoForm_swap A (e 2) (e 3)
  have h13 := actualTwoForm_swap A (e 3) (e 1)
  have h21 := actualTwoForm_swap A (e 1) (e 2)
  fin_cases k <;>
    simp [actualTwoFormCoefficientPullback, actualTwoFormFrameCoefficient,
      ASDGeometry.pairFirst, ASDGeometry.pairSecond, Fin.sum_univ_succ,
      actualTwoForm_add_left, actualTwoForm_add_right,
      actualTwoForm_smul_left, actualTwoForm_smul_right, smul_smul,
      actualTwoForm_same, h10, h20, h30, h32, h13, h21] <;> module

theorem actualTwoForm_matrix_row_sum
    (A : V [⋀^Fin 2]→L[ℝ] W) (e : Fin 4 → V)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 6) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      (R (ASDGeometry.pairFirst k) i * R (ASDGeometry.pairSecond k) j) • A ![e i,e j]) =
      actualTwoFormCoefficientPullback Rᵀ (actualTwoFormFrameCoefficient A e) k := by
  have h10 := actualTwoForm_swap A (e 0) (e 1)
  have h20 := actualTwoForm_swap A (e 0) (e 2)
  have h30 := actualTwoForm_swap A (e 0) (e 3)
  have h32 := actualTwoForm_swap A (e 2) (e 3)
  have h13 := actualTwoForm_swap A (e 3) (e 1)
  have h21 := actualTwoForm_swap A (e 1) (e 2)
  fin_cases k <;>
    simp [actualTwoFormCoefficientPullback, actualTwoFormFrameCoefficient,
      ASDGeometry.pairFirst, ASDGeometry.pairSecond, Matrix.transpose_apply,
      Fin.sum_univ_succ, actualTwoForm_same, h10, h20, h30, h32, h13, h21] <;> module

/-- Exactly all sixteen native tensor entries equal twice the six independent
alternating entries.  No normalized two-form norm is silently substituted. -/
theorem actualTwoForm_ordered_norm_sq
    (A : V [⋀^Fin 2]→L[ℝ] W) (e : Fin 4 → V) :
    (∑ i : Fin 4, ∑ j : Fin 4, ‖A ![e i,e j]‖^2) =
      2 * ∑ k : Fin 6, ‖actualTwoFormFrameCoefficient A e k‖^2 := by
  have h10 := actualTwoForm_swap A (e 0) (e 1)
  have h20 := actualTwoForm_swap A (e 0) (e 2)
  have h30 := actualTwoForm_swap A (e 0) (e 3)
  have h32 := actualTwoForm_swap A (e 2) (e 3)
  have h13 := actualTwoForm_swap A (e 3) (e 1)
  have h21 := actualTwoForm_swap A (e 1) (e 2)
  simp [actualTwoFormFrameCoefficient, ASDGeometry.pairFirst, ASDGeometry.pairSecond,
    Fin.sum_univ_succ, actualTwoForm_same, h10, h20, h30, h32, h13, h21]
  ring

end Coefficients

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
