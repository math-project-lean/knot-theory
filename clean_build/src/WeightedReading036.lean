import TriangleTrace036
import TravelReading
import SourceRealize
import PairedTravel036

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1700000

open scoped BigOperators Matrix

namespace Knot036.Chart

open Gaussian MvPolynomial

def traceRow (H : FlatOp) (P : ℕ → KernelMatrix Row) (m : ℕ) (z : Rect) : ℝ :=
  Matrix.trace (fibreMatrix H * evalRows P m z)

private theorem traceRow_operator (H L : FlatOp) (P : ℕ → KernelMatrix Row) (m : ℕ) (z : Rect)
    (h : evalRows P m z = fibreMatrix L) : traceRow H P m z = flatTr (H * L) := by
  rw [traceRow, h, flatTr_apply, fibreMatrix_mul]

section Degrees

variable {α : ℝ} {C : FibreConn} {σ τ : Fin 4 → FlatOp}
    {p q : Poly} {P : ℕ → KernelMatrix Row}

theorem traceRow_zero (ht : localTravel α C σ τ p q P) (H : FlatOp) (z : Rect) :
    traceRow H P 0 z = α * flatTr H := by
  have hs : travelSolved α (connMatrix C) (connDerivative C) (fibreMatrix (centreValue σ τ C)) p q P := ht
  have hM : evalRows P 0 z = fibreMatrix (α • (1 : FlatOp)) := by
    rw [evalRows_zero hs, fibreMatrix_smul, fibreMatrix_one]
  rw [traceRow_operator H _ P 0 z hM]
  simp only [op_mul_smul, mul_one, map_smul, smul_eq_mul]

theorem traceRow_one (ht : localTravel α C σ τ p q P) (H : FlatOp) (z : Rect) :
    traceRow H P 1 z = eval z p * flatTr H - α * flatTr (H * C 0 (rectPlane z)) := by
  have hs : travelSolved α (connMatrix C) (connDerivative C) (fibreMatrix (centreValue σ τ C)) p q P := ht
  have hM : evalRows P 1 z =
      fibreMatrix ((eval z p) • (1 : FlatOp) - α • C 0 (rectPlane z)) := by
    rw [evalRows_one hs, connMatrix_direction]
    simp only [fibreMatrix_sub, fibreMatrix_smul, fibreMatrix_one]
  rw [traceRow_operator H _ P 1 z hM]
  simp only [mul_sub, op_mul_smul, mul_one, map_sub, map_smul, smul_eq_mul]

theorem traceRow_two (ht : localTravel α C σ τ p q P) (H : FlatOp) (z : Rect) :
    let u := rectPlane z
    traceRow H P 2 z = eval z q * flatTr H - eval z p * flatTr (H * C 0 u) +
      α * (1 / 2 * flatTr (H * (C 0 u * C 0 u - fderiv ℝ C 0 u u)) -
        flatTr (H * centreValue σ τ C)) := by
  dsimp only
  let u := rectPlane z
  let L := C 0 u
  let D := fderiv ℝ C 0 u u
  let V := centreValue σ τ C
  have hs : travelSolved α (connMatrix C) (connDerivative C) (fibreMatrix (centreValue σ τ C)) p q P := ht
  have hM : evalRows P 2 z =
      fibreMatrix ((eval z q) • (1 : FlatOp) - (eval z p) • L +
        α • ((1 / 2 : ℝ) • (L * L - D) - V)) := by
    rw [evalRows_two hs, connMatrix_direction, connDerivative_direction]
    simp only [L, D, V, u, fibreMatrix_add, fibreMatrix_sub, fibreMatrix_smul, fibreMatrix_one, fibreMatrix_mul]
  rw [traceRow_operator H _ P 2 z hM]
  simp only [L, D, V, u, mul_add, mul_sub, op_mul_smul, mul_one, map_add, map_sub, map_smul, smul_eq_mul]

end Degrees

theorem traceRow_columns (H : FlatOp) (p : Fin 12 → Plane → WavePoly) (y : Plane) (m : ℕ) (z : Rect) :
    traceRow H (packedRows p y) m z =
      ∑ k : Fin 12, H (WithLp.toLp 2 (fun l => eval z (p k y m l))) k := by
  let column (k : Fin 12) : Fibre := WithLp.toLp 2 (fun l => eval z (p k y m l))
  have hDiag (r : Row) :
      (fibreMatrix H * evalRows (packedRows p y) m z) r r =
        H (column (pack r)) (pack r) := by
    let Q : Fibre →L[ℝ] ℝ := (EuclideanSpace.proj (pack r)).comp H
    let v := column (pack r)
    rw [Matrix.mul_apply]
    change (∑ k : Row, Q (EuclideanSpace.single (pack k) (1 : ℝ)) * v (pack k)) = Q v
    have hBasis :
        (∑ k : Row, v (pack k) • EuclideanSpace.single (pack k) (1 : ℝ)) = v := by
      calc
        _ = ∑ k : Fin 12, v k • EuclideanSpace.single k (1 : ℝ) :=
          Fintype.sum_equiv pack _ _ (fun _ => rfl)
        _ = v := by
          simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
            (EuclideanSpace.basisFun (Fin 12) ℝ).sum_repr v
    calc
      _ = Q (∑ k : Row, v (pack k) • EuclideanSpace.single (pack k) (1 : ℝ)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
      _ = _ := congrArg Q hBasis
  unfold traceRow Matrix.trace
  simp only [Matrix.diag_apply]
  calc
    _ = ∑ r : Row, H (column (pack r)) (pack r) :=
      Finset.sum_congr rfl (fun r _ => hDiag r)
    _ = _ := Fintype.sum_equiv pack _ _ (fun _ => rfl)

#print axioms traceRow
#print axioms traceRow_zero
#print axioms traceRow_one
#print axioms traceRow_two
#print axioms traceRow_columns

end Knot036.Chart

end
