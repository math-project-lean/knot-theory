import DiracFirst036
import TwinConnection

noncomputable section

open Set
open scoped BigOperators Matrix

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

theorem dirac_adjoint (a : FirstMatrix) (C D : FibreConn) (Γ : TangentConn)
    (d₀ : ScalarForm) (W : Set Plane) (hT : symmetricConn Γ W)
    (hc : halfAdj C d₀ W) (hl : halfCorrection Γ d₀ W)
    (hp : parallelSymbol (oppA a) D C Γ W) :
    EqOn (oppB a (diracTerm a C)) (diracTerm (oppA a) D) W := by
  intro x hx
  let A : FirstMatrix := oppA a
  let U (i : Fin 4) : FlatOp := C x (unit i)
  let V (i : Fin 4) : FlatOp := D x (unit i)
  let θ (i : Fin 4) : ℝ := 2 * d₀ x (unit i)
  let K (i : Fin 4) : FlatOp := ∑ j, christ Γ x i j i • A j x
  have hAdj (i : Fin 4) : (a i x * U i).adjoint = U i * A i x - θ i • A i x := by
    have hInner : (a i x).adjoint = -(A i x) := by simp only [A, oppA, neg_neg]
    have hOuter : (U i).adjoint = -U i + θ i • (1 : FlatOp) := hc x hx (unit i)
    calc
      _ = (U i).adjoint * (a i x).adjoint := ContinuousLinearMap.adjoint_comp (a i x) (U i)
      _ = _ := by
        rw [hOuter, hInner, mul_neg, add_mul, neg_mul, op_smul_mul, one_mul]
        abel
  have hAdjSum : (diracTerm a C x).adjoint = ∑ i, (U i * A i x - θ i • A i x) := by
    let J : FlatOp ≃ₗᵢ[ℝ] FlatOp := ContinuousLinearMap.adjoint
    change J (∑ i, a i x * U i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => hAdj i)
  have hDeriv (i : Fin 4) :
      fderiv ℝ (fun y => (a i y).adjoint) x (unit i) = -fderiv ℝ (A i) x (unit i) := by
    have he : (fun y => (a i y).adjoint) = -(A i) := by
      funext y
      change (a i y).adjoint = -(A i y)
      simp only [A, oppA, neg_neg]
    rw [he, fderiv_neg, ContinuousLinearMap.neg_apply]
  have hPart (i : Fin 4) :
      fderiv ℝ (A i) x (unit i) = A i x * V i - U i * A i x - K i := by
    have he : fderiv ℝ (A i) x (unit i) + U i * A i x = A i x * V i - K i :=
      hp x hx i i
    calc
      _ = (fderiv ℝ (A i) x (unit i) + U i * A i x) - U i * A i x :=
        (add_sub_cancel_right _ _).symm
      _ = _ := by rw [he]; abel
  have hTrace (j : Fin 4) : (∑ i, christ Γ x i j i) = -θ j := by
    calc
      _ = ∑ i, christ Γ x j i i := Finset.sum_congr rfl (fun i _ =>
        congrArg (fun u : Plane => u i) (hT x hx (unit i) (unit j)))
      _ = (planeMatrix (Γ x (unit j))).trace := rfl
      _ = _ := by
        have he : θ j = -(planeMatrix (Γ x (unit j))).trace := hl x hx (unit j)
        linarith only [he]
  have hContraction : (∑ i, K i) = -(∑ j, θ j • A j x) := by
    apply fibreMatrix_injective
    apply Matrix.ext
    intro m n
    simp only [K, fibreMatrix_sum, Matrix.sum_apply, fibreMatrix_smul, Matrix.smul_apply,
      smul_eq_mul, fibreMatrix_neg, Matrix.neg_apply]
    rw [Finset.sum_comm (f := fun i j => christ Γ x i j i * fibreMatrix (A j x) m n)]
    simp only [← Finset.sum_mul, hTrace, neg_mul, Finset.sum_neg_distrib]
  change (diracTerm a C x).adjoint - ∑ i, fderiv ℝ (fun y => (a i y).adjoint) x (unit i) =
    ∑ i, A i x * V i
  rw [hAdjSum]
  simp only [hDeriv, Finset.sum_neg_distrib, sub_neg_eq_add, hPart, Finset.sum_sub_distrib, hContraction]
  abel

#print axioms dirac_adjoint

end Knot036.Chart
end
