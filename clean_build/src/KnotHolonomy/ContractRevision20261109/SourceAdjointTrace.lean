import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertBracket
import KnotHolonomy.ContractRevision20261109.SourceCliffordTrace

/-!
The identity heat coefficient uses the trace of the actual pointwise adjoint
action, not a newly postulated three-dimensional representation. We transport
the original HilbertSU2 commutator CLM through literal real coordinates and
compare its intrinsic linear trace with the unchanged 2x2 physical trace.
This is a finite-dimensional bridge; no heat kernel or index theorem is claimed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix BigOperators InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceAdjointTrace

open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

def coordinates : HilbertSU2 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.fst, p.snd.re, p.snd.im]
  invFun v := WithLp.toLp 2 (v 0, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I)
  left_inv p := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · apply Complex.ext <;> simp
  right_inv v := by
    funext i
    fin_cases i <;> simp
  map_add' p q := by
    funext i
    fin_cases i <;> simp
  map_smul' r p := by
    funext i
    fin_cases i <;> simp [Complex.real_smul]

def adjointMatrix (p : HilbertSU2) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -2 * p.snd.im, 2 * p.snd.re;
     2 * p.snd.im, 0, -2 * p.fst;
     -2 * p.snd.re, 2 * p.fst, 0]

theorem actual_adjoint_coordinate_action (p q : HilbertSU2) :
    coordinates (adjoint (toActual p) q) =
      (adjointMatrix p).mulVec (coordinates q) := by
  rw [adjoint_eq_bracketCoordinates]
  funext i
  fin_cases i <;>
    simp [coordinates, bracketCoordinates, adjointMatrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im] <;> ring

theorem conjugate_actual_adjoint (p : HilbertSU2) :
    coordinates.conj (adjoint (toActual p)).toLinearMap =
      Matrix.toLin' (adjointMatrix p) := by
  apply LinearMap.ext
  intro v
  funext i
  change coordinates (adjoint (toActual p) (coordinates.symm v)) i =
    (adjointMatrix p).mulVec v i
  rw [actual_adjoint_coordinate_action, coordinates.apply_symm_apply]

theorem trace_adjoint_matrix_product (p q : HilbertSU2) :
    Matrix.trace (adjointMatrix p * adjointMatrix q) =
      -8 * (p.fst * q.fst + p.snd.re * q.snd.re + p.snd.im * q.snd.im) := by
  simp [adjointMatrix, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem intrinsic_trace_actual_adjoint_product (p q : HilbertSU2) :
    LinearMap.trace ℝ HilbertSU2
      ((adjoint (toActual p)).comp (adjoint (toActual q))).toLinearMap =
        -8 * (p.fst * q.fst + p.snd.re * q.snd.re + p.snd.im * q.snd.im) := by
  rw [← LinearMap.trace_conj' _ coordinates]
  change LinearMap.trace ℝ (Fin 3 → ℝ)
    (coordinates.conj ((adjoint (toActual p)).toLinearMap.comp
      (adjoint (toActual q)).toLinearMap)) = _
  rw [coordinates.conj_comp, conjugate_actual_adjoint, conjugate_actual_adjoint]
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 3))]
  have hm : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
      ((Matrix.toLin' (adjointMatrix p)).comp (Matrix.toLin' (adjointMatrix q))) =
        adjointMatrix p * adjointMatrix q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Matrix.toLin'_apply, LinearMap.comp_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ, adjointMatrix]
  rw [hm]
  exact trace_adjoint_matrix_product p q

theorem actual_trace_adjoint_product (A B : su2) :
    (LinearMap.trace ℝ HilbertSU2 ((adjoint A).comp (adjoint B)).toLinearMap : ℂ) =
      4 * Matrix.trace ((A : Matrix2) * (B : Matrix2)) := by
  let p := toActual.symm A
  let q := toActual.symm B
  have hA : toActual p = A := toActual.apply_symm_apply A
  have hB : toActual q = B := toActual.apply_symm_apply B
  rw [← hA, ← hB, intrinsic_trace_actual_adjoint_product]
  change _ = 4 * Matrix.trace (toMatrix p * toMatrix q)
  rw [trace_product]
  simp [WithLp.prod_inner_apply, Complex.inner, Complex.mul_re, Complex.mul_im]
  push_cast
  ring

#print axioms actual_adjoint_coordinate_action
#print axioms intrinsic_trace_actual_adjoint_product
#print axioms actual_trace_adjoint_product

end KnotHolonomy.ContractRevision20261109.SourceAdjointTrace
end
