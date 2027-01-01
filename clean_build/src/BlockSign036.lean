import AxisBlocks036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open scoped Matrix

namespace Knot036.Chart

open private planeFirst_apply from AxialDet036

private theorem block_matrix_entry {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap i j =
      L ((EuclideanSpace.basisFun (Fin n) ℝ) j) i := by
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr] <;> rfl

theorem blocks_det (M : TangentMat)
    (ht : ∀ v, M (axisBase v) = axisBase (firstBlock M v)) :
    M.det = (firstBlock M).det * (lastBlock M).det := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let b₂ := EuclideanSpace.basisFun (Fin 2) ℝ
  let b₄ := EuclideanSpace.basisFun (Fin 4) ℝ
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix b₂.toBasis b₂.toBasis (firstBlock M).toLinearMap
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    (planeMatrix M).submatrix (Fin.castAdd 2) (Fin.natAdd 2)
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix b₂.toBasis b₂.toBasis (lastBlock M).toLinearMap
  have hPlane : planeMatrix M = LinearMap.toMatrix b₄.toBasis b₄.toBasis M.toLinearMap := by
    apply Matrix.ext
    intro i j
    rw [block_matrix_entry]
    change M (unit j) i = M ((EuclideanSpace.basisFun (Fin 4) ℝ) j) i
    simp only [EuclideanSpace.basisFun_apply, unit]
  have hFirst (i j : Fin 2) :
      planeMatrix M (Fin.castAdd 2 i) (Fin.castAdd 2 j) = A i j := by
    dsimp only [A]
    rw [block_matrix_entry]
    change M (unit (Fin.castAdd 2 j)) (Fin.castAdd 2 i) = planeFirst (M (inclAxis (b₂ j))) i
    rw [inclAxis_unit, planeFirst_apply]
  have hLast (i j : Fin 2) :
      planeMatrix M (Fin.natAdd 2 i) (Fin.natAdd 2 j) = D i j := by
    dsimp only [D]
    rw [block_matrix_entry]
    change M (unit (Fin.natAdd 2 j)) (Fin.natAdd 2 i) = planeLast (M (inclNorm (b₂ j))) i
    rw [inclNorm_unit, planeLast_apply]
  have hLower (i j : Fin 2) :
      planeMatrix M (Fin.natAdd 2 i) (Fin.castAdd 2 j) = 0 := by
    have hUnit : axisBase (b₂ j) = unit (Fin.castAdd 2 j) :=
      (inclAxis_apply (b₂ j)).symm.trans (inclAxis_unit j)
    change M (unit (Fin.castAdd 2 j)) (Fin.natAdd 2 i) = 0
    rw [← hUnit, ht] <;> simp only [axisBase, join2_right, PiLp.zero_apply]
  have hBlocks : (planeMatrix M).submatrix e e = Matrix.fromBlocks A B 0 D := by
    apply Matrix.ext
    rintro (i | i) (j | j)
    · change planeMatrix M (e (Sum.inl i)) (e (Sum.inl j)) = A i j
      exact hFirst i j
    · change planeMatrix M (e (Sum.inl i)) (e (Sum.inr j)) = B i j
      rfl
    · change planeMatrix M (e (Sum.inr i)) (e (Sum.inl j)) = 0
      exact hLower i j
    · change planeMatrix M (e (Sum.inr i)) (e (Sum.inr j)) = D i j
      exact hLast i j
  calc
    M.det = (planeMatrix M).det := by
      rw [hPlane]
      exact (LinearMap.det_toMatrix b₄.toBasis M.toLinearMap).symm
    _ = ((planeMatrix M).submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e (planeMatrix M)).symm
    _ = (Matrix.fromBlocks A B 0 D).det := congrArg Matrix.det hBlocks
    _ = A.det * D.det := Matrix.det_fromBlocks_zero₂₁ A B D
    _ = _ := congrArg₂ (· * ·)
      (LinearMap.det_toMatrix b₂.toBasis (firstBlock M).toLinearMap)
      (LinearMap.det_toMatrix b₂.toBasis (lastBlock M).toLinearMap)

theorem blocks_sign (M : TangentMat)
    (ht : ∀ v, M (axisBase v) = axisBase (firstBlock M v)) (hp : 0 < M.det)
    (h₁ : (firstBlock M).det * (firstBlock M).det = 1)
    (h₂ : (lastBlock M).det * (lastBlock M).det = 1) :
    (lastBlock M).det = (firstBlock M).det := by
  let a := (firstBlock M).det
  let b := (lastBlock M).det
  change a * a = 1 at h₁
  change b * b = 1 at h₂
  have hp' : 0 < a * b := (blocks_det M ht) ▸ hp
  have hSq : (a * b) ^ 2 = 1 := by rw [mul_pow, pow_two a, pow_two b, h₁, h₂, one_mul]
  have hFactor : (a * b - 1) * (a * b + 1) = 0 := by
    calc
      _ = (a * b) ^ 2 - 1 := by ring
      _ = _ := by rw [hSq, sub_self]
  have hProd : a * b = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hFactor).resolve_right (by linarith only [hp']))
  change b = a
  calc
    b = (a * a) * b := by rw [h₁, one_mul]
    _ = a * (a * b) := mul_assoc a a b
    _ = a := by rw [hProd, mul_one]

#print axioms blocks_det
#print axioms blocks_sign

end Knot036.Chart
