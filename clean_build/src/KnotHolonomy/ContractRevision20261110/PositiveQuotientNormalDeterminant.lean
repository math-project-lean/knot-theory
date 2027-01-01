import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Tactic

/-! Exact two-dimensional quotient-normal determinant readback of a
four-form. The first two vectors are tangent to the literal coordinate
axis. This finite identity is used with the original chart differential;
it introduces no geometric orientation assumption. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix

namespace KnotHolonomy.ContractRevision20261110.PositiveQuotientNormalDeterminant

abbrev E4 := EuclideanSpace ℝ (Fin 4)

theorem fourForm_normal_block (A : E4 [⋀^Fin 4]→L[ℝ] ℝ)
    (a b v w : E4) (ha2 : a 2=0) (ha3 : a 3=0) (hb2 : b 2=0) (hb3 : b 3=0) :
    A ![a,b,v,w]=(v 2*w 3-v 3*w 2)*
      A ![a,b,(EuclideanSpace.basisFun (Fin 4) ℝ) 2,(EuclideanSpace.basisFun (Fin 4) ℝ) 3] := by
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h (u : Fin 4 → E4) : A u=A B * (B.toMatrix u).det := by
    have hh := congrArg (fun f : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ => f u)
      (A.toAlternatingMap.eq_smul_basis_det B)
    simpa only [AlternatingMap.smul_apply,ContinuousAlternatingMap.coe_toAlternatingMap,
      Module.Basis.det_apply,smul_eq_mul] using hh
  rw [h ![a,b,v,w], h ![a,b,(EuclideanSpace.basisFun (Fin 4) ℝ) 2,
    (EuclideanSpace.basisFun (Fin 4) ℝ) 3]]
  have hm (u : Fin 4 → E4) : B.toMatrix u=(fun i j => u j i) := by
    ext i j
    simp only [B,Module.Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
  rw [hm,hm]
  rw [Matrix.det_succ_row_zero (n := 3),Matrix.det_succ_row_zero (n := 3)]
  have hs : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  simp [Fin.sum_univ_succ,Matrix.det_fin_three,
    Matrix.submatrix_apply,EuclideanSpace.basisFun_apply,ha2,ha3,hb2,hb3,hs]
  ring

theorem normal_block_positive (A : E4 [⋀^Fin 4]→L[ℝ] ℝ)
    (a b v w : E4) (ha2 : a 2=0) (ha3 : a 3=0) (hb2 : b 2=0) (hb3 : b 3=0)
    (href : 0 < A ![a,b,(EuclideanSpace.basisFun (Fin 4) ℝ) 2,
      (EuclideanSpace.basisFun (Fin 4) ℝ) 3]) (hphysical : 0 < A ![a,b,v,w]) :
    0 < v 2*w 3-v 3*w 2 := by
  rw [fourForm_normal_block A a b v w ha2 ha3 hb2 hb3] at hphysical
  exact pos_of_mul_pos_left hphysical href.le

end KnotHolonomy.ContractRevision20261110.PositiveQuotientNormalDeterminant
