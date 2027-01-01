import DiracCurvature
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace InnerProductSpace

namespace Knot036.Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000

def physicalSymbolMatrix (c : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ i, c i • diracSigma i

private theorem physicalSymbolMatrix_entries (c : Fin 4 → ℝ) :
    physicalSymbolMatrix c =
      !![c 0, c 1, c 2, c 3;
        -c 1, c 0, -c 3, c 2;
        -c 2, c 3, c 0, -c 1;
        -c 3, -c 2, c 1, c 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [physicalSymbolMatrix, diracSigma, J₁, J₂, J₃, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, smul_eq_mul]

private theorem physicalSymbolMatrix_gram (c : Fin 4 → ℝ) :
    (physicalSymbolMatrix c)ᵀ * physicalSymbolMatrix c =
        (∑ i, c i ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      physicalSymbolMatrix c * (physicalSymbolMatrix c)ᵀ =
        (∑ i, c i ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [physicalSymbolMatrix_entries, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.smul_apply, Fin.sum_univ_succ, smul_eq_mul] <;> ring

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def physicalW (c : Fin 4 → ℝ) (v : Fin 4 → E) (i j : Fin 4) : E :=
  c i • v j - c j • v i

def physicalSym (c : Fin 4 → ℝ) (v : Fin 4 → E) : Fin 4 → E :=
  ![∑ i, c i • v i, physicalW c v 0 1 + physicalW c v 2 3,
    physicalW c v 0 2 + physicalW c v 3 1, physicalW c v 0 3 + physicalW c v 1 2]

def physicalBack (c : Fin 4 → ℝ) (y : Fin 4 → E) (k : Fin 4) : E :=
  ∑ j, physicalSymbolMatrix c j k • y j

theorem physicalSym_apply (c : Fin 4 → ℝ) (v : Fin 4 → E) (j : Fin 4) :
    physicalSym c v j = ∑ k, physicalSymbolMatrix c j k • v k := by
  fin_cases j <;>
    norm_num [physicalSym, physicalW, physicalSymbolMatrix_entries, Fin.sum_univ_succ,
      sub_eq_add_neg, neg_smul] <;> abel

private def symbolAct (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → E) (j : Fin 4) : E :=
  ∑ k, A j k • v k

private theorem symbolAct_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → E) :
    symbolAct A (symbolAct B v) = symbolAct (A * B) v := by
  funext j
  simp only [symbolAct, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

private theorem symbolAct_scalar (r : ℝ) (v : Fin 4 → E) :
    symbolAct (r • (1 : Matrix (Fin 4) (Fin 4) ℝ)) v = r • v := by
  funext j
  simp only [symbolAct, Matrix.smul_apply, Matrix.one_apply, Pi.smul_apply]
  refine (Fintype.sum_eq_single j ?_).trans ?_
  · intro k hk
    simp [hk, Ne.symm hk]
  · simp

theorem physicalBack_sym (c : Fin 4 → ℝ) (v : Fin 4 → E) :
    physicalBack c (physicalSym c v) = (∑ i, c i ^ 2) • v := by
  have hSym : physicalSym c v = symbolAct (physicalSymbolMatrix c) v :=
    funext (physicalSym_apply c v)
  change symbolAct (physicalSymbolMatrix c)ᵀ (physicalSym c v) = _
  rw [hSym, symbolAct_mul, (physicalSymbolMatrix_gram c).1, symbolAct_scalar]

theorem physicalSym_back (c : Fin 4 → ℝ) (y : Fin 4 → E) :
    physicalSym c (physicalBack c y) = (∑ i, c i ^ 2) • y := by
  have hSym : physicalSym c (physicalBack c y) =
      symbolAct (physicalSymbolMatrix c) (physicalBack c y) :=
    funext (physicalSym_apply c (physicalBack c y))
  rw [hSym]
  change symbolAct (physicalSymbolMatrix c) (symbolAct (physicalSymbolMatrix c)ᵀ y) = _
  rw [symbolAct_mul, (physicalSymbolMatrix_gram c).2, symbolAct_scalar]

end Module

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem physicalSymbol_inner (c : Fin 4 → ℝ) (v y : Fin 4 → E) :
    (∑ j, ⟪physicalSym c v j, y j⟫_ℝ) = ∑ k, ⟪v k, physicalBack c y k⟫_ℝ := by
  simp only [physicalSym_apply, physicalBack, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  exact Finset.sum_comm

theorem physicalSym_norm_sq (c : Fin 4 → ℝ) (v : Fin 4 → E) :
    (∑ j, ‖physicalSym c v j‖ ^ 2) = (∑ i, c i ^ 2) * ∑ j, ‖v j‖ ^ 2 := by
  calc
    (∑ j, ‖physicalSym c v j‖ ^ 2) =
        ∑ j, ⟪physicalSym c v j, physicalSym c v j⟫_ℝ := by
      simp only [real_inner_self_eq_norm_sq]
    _ = ∑ j, ⟪v j, physicalBack c (physicalSym c v) j⟫_ℝ :=
      physicalSymbol_inner c v (physicalSym c v)
    _ = _ := by
      rw [physicalBack_sym]
      simp only [Pi.smul_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, Finset.mul_sum]

theorem physicalBack_norm_sq (c : Fin 4 → ℝ) (y : Fin 4 → E) :
    (∑ j, ‖physicalBack c y j‖ ^ 2) = (∑ i, c i ^ 2) * ∑ j, ‖y j‖ ^ 2 := by
  calc
    (∑ j, ‖physicalBack c y j‖ ^ 2) =
        ∑ j, ⟪physicalBack c y j, physicalBack c y j⟫_ℝ := by
      simp only [real_inner_self_eq_norm_sq]
    _ = ∑ j, ⟪physicalSym c (physicalBack c y) j, y j⟫_ℝ :=
      (physicalSymbol_inner c (physicalBack c y) y).symm
    _ = _ := by
      rw [physicalSym_back]
      simp only [Pi.smul_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, Finset.mul_sum]

end InnerProduct

#print axioms physicalSymbolMatrix
#print axioms physicalW
#print axioms physicalSym
#print axioms physicalBack
#print axioms physicalSym_apply
#print axioms physicalBack_sym
#print axioms physicalSym_back
#print axioms physicalSym_norm_sq
#print axioms physicalBack_norm_sq

end Knot036.Gaussian

end
