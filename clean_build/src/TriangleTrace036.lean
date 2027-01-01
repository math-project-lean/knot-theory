import LaplaceData036

noncomputable section

open scoped BigOperators Matrix

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

def flatTr : FlatOp →L[ℝ] ℝ :=
  ∑ i : Row, fibre_entry i i

theorem flatTr_apply (L : FlatOp) : flatTr L = (fibreMatrix L).trace := by
  simp only [flatTr, ContinuousLinearMap.sum_apply, fibre_entry_apply, Matrix.trace,
    Matrix.diag_apply]

theorem flatTr_comm (M N : FlatOp) : flatTr (M * N) = flatTr (N * M) := by
  simp only [flatTr_apply, fibreMatrix_mul]
  exact Matrix.trace_mul_comm _ _

theorem flatTr_triple (A B C : FlatOp) : flatTr (A * B * C) = flatTr (B * C * A) := by
  rw [mul_assoc A B C, flatTr_comm A (B * C)]

theorem triangle_first (C : FibreConn) (y n m : Plane) (H : FlatOp) :
    let s := m - n
    let Z := C y
    let P := H * Z m - Z n * H
    flatTr P = flatTr (H * Z s) := by
  dsimp only
  simp only [map_sub, mul_sub, flatTr_comm (C y n) H]

private theorem triangle_second_algebra (H M N A B D E : FlatOp) :
    let P := H * M - N * H
    let Q := P * M + H * A - E * H - N * P
    flatTr Q - 2 * flatTr (P * (M - N) + H * (D - E)) +
      flatTr (H * ((M - N) * (M - N) - ((A - B) - (D - E)))) =
      flatTr (H * (((B - E) - (D - E)) + ((M - N) * N - N * (M - N)))) := by
  dsimp only
  have hRot (X : FlatOp) : flatTr (N * (H * X)) = flatTr (H * (X * N)) := by
    calc
      _ = flatTr (N * H * X) := congrArg flatTr (mul_assoc N H X).symm
      _ = flatTr (H * X * N) := flatTr_triple N H X
      _ = _ := congrArg flatTr (mul_assoc H X N)
  have hNN : flatTr (N * (N * H)) = flatTr (H * (N * N)) :=
    (congrArg flatTr (mul_assoc N N H).symm).trans (flatTr_comm (N * N) H)
  simp only [add_mul, mul_add, sub_mul, mul_sub, mul_assoc, map_add, map_sub, hRot, hNN,
    flatTr_comm E H]
  ring

theorem triangle_second (C : FibreConn) (y n m : Plane) (H : FlatOp) :
    let s := m - n
    let Z := C y
    let E := fderiv ℝ C y
    let P := H * Z m - Z n * H
    let Q := P * Z m + H * E m m - (E n n) * H - Z n * P
    flatTr Q - 2 * flatTr (P * Z s + H * E n s) +
      flatTr (H * (Z s * Z s - E s s)) =
      flatTr (H * connectionField C y s n) := by
  dsimp only
  let Z := C y
  let E := fderiv ℝ C y
  have hZ : Z (m - n) = Z m - Z n := map_sub Z m n
  have hEn : E n (m - n) = E n m - E n n := map_sub (E n) m n
  have hEsn : E (m - n) n = E m n - E n n := by
    rw [map_sub E m n, ContinuousLinearMap.sub_apply]
  have hEs : E (m - n) (m - n) = (E m m - E m n) - (E n m - E n n) := by
    rw [map_sub E m n, ContinuousLinearMap.sub_apply, map_sub (E m) m n, hEn]
  have hField :
      connectionField C y (m - n) n =
        ((E m n - E n n) - (E n m - E n n)) + ((Z m - Z n) * Z n - Z n * (Z m - Z n)) := by
    change (E (m - n) n - E n (m - n)) + (Z (m - n) * Z n - Z n * Z (m - n)) = _
    rw [hEsn, hEn, hZ]
  rw [hField, hEn, hEs, hZ]
  exact triangle_second_algebra H (Z m) (Z n) (E m m) (E m n) (E n m) (E n n)

#print axioms flatTr
#print axioms flatTr_apply
#print axioms flatTr_comm
#print axioms flatTr_triple
#print axioms triangle_first
#print axioms triangle_second

end Knot036.Chart
