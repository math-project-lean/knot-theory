import PhysicalBlocks

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

private abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def entryMatrix {I : Type*} {n : ℕ} (e : I ≃ Fin n)
    (L : Eucl n →L[ℝ] Eucl n) : Matrix I I ℝ :=
  Matrix.of fun i j => L (EuclideanSpace.single (e j) 1) (e i)

private def entryLinear {I : Type*} {n : ℕ} (e : I ≃ Fin n) :
    (Eucl n →L[ℝ] Eucl n) →ₗ[ℝ] Matrix I I ℝ where
  toFun := entryMatrix e
  map_add' L M := by
    ext i j
    rfl
  map_smul' r L := by
    ext i j
    rfl

private theorem reindexed_basis_sum {I : Type*} [Fintype I] {n : ℕ} (e : I ≃ Fin n)
    (v : Eucl n) :
    (∑ j, v (e j) • EuclideanSpace.single (e j) (1 : ℝ)) = v := by
  calc
    _ = ∑ k : Fin n, v k • EuclideanSpace.single k (1 : ℝ) :=
      e.sum_comp (fun k => v k • EuclideanSpace.single k (1 : ℝ))
    _ = v := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v

private theorem entry_mul {I : Type*} [Fintype I] {n : ℕ} (e : I ≃ Fin n)
    (L M : Eucl n →L[ℝ] Eucl n) :
    entryMatrix e (L * M) = entryMatrix e L * entryMatrix e M := by
  ext i j
  rw [Matrix.mul_apply]
  let Q : Eucl n →L[ℝ] ℝ := (EuclideanSpace.proj (e i)).comp L
  let v : Eucl n := M (EuclideanSpace.single (e j) 1)
  change Q v = ∑ k, Q (EuclideanSpace.single (e k) 1) * v (e k)
  calc
    _ = Q (∑ k, v (e k) • EuclideanSpace.single (e k) (1 : ℝ)) :=
      congrArg Q (reindexed_basis_sum e v).symm
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

private theorem entry_one {I : Type*} [DecidableEq I] {n : ℕ} (e : I ≃ Fin n) :
    entryMatrix e (1 : Eucl n →L[ℝ] Eucl n) = (1 : Matrix I I ℝ) := by
  ext i j
  change EuclideanSpace.single (e j) (1 : ℝ) (e i) = (1 : Matrix I I ℝ) i j
  simp only [EuclideanSpace.single_apply, Matrix.one_apply]
  by_cases h : i = j
  · simp only [h, if_true]
  · have h' : e i ≠ e j := fun he => h (e.injective he)
    simp only [h, h', if_false]

private theorem entry_adjoint {I : Type*} {n : ℕ} (e : I ≃ Fin n)
    (L : Eucl n →L[ℝ] Eucl n) :
    entryMatrix e L.adjoint = (entryMatrix e L)ᵀ := by
  ext i j
  let v : Eucl n := EuclideanSpace.single (e i) 1
  let w : Eucl n := EuclideanSpace.single (e j) 1
  change (L.adjoint w) (e i) = (L v) (e j)
  calc
    _ = ⟪L.adjoint w, v⟫_ℝ := by simp [v, EuclideanSpace.inner_single_right]
    _ = ⟪w, L v⟫_ℝ := ContinuousLinearMap.adjoint_inner_left L v w
    _ = _ := by simp [w, EuclideanSpace.inner_single_left]

private theorem entry_injective {I : Type*} [Fintype I] {n : ℕ} (e : I ≃ Fin n) :
    Function.Injective (entryMatrix e) := by
  intro L M h
  have hBasis (j : I) :
      L (EuclideanSpace.single (e j) 1) = M (EuclideanSpace.single (e j) 1) := by
    ext k
    have hEntry := congrArg (fun A : Matrix I I ℝ => A (e.symm k) j) h
    change (L (EuclideanSpace.single (e j) 1)) (e (e.symm k)) =
      (M (EuclideanSpace.single (e j) 1)) (e (e.symm k)) at hEntry
    simpa only [Equiv.apply_symm_apply] using hEntry
  apply ContinuousLinearMap.ext
  intro v
  calc
    _ = L (∑ k, v (e k) • EuclideanSpace.single (e k) (1 : ℝ)) :=
      congrArg L (reindexed_basis_sum e v).symm
    _ = M (∑ k, v (e k) • EuclideanSpace.single (e k) (1 : ℝ)) := by
      simp only [map_sum, map_smul, hBasis]
    _ = _ := congrArg M (reindexed_basis_sum e v)

theorem fibreMatrix_mul (L M : FlatOp) : fibreMatrix (L * M) = fibreMatrix L * fibreMatrix M :=
  entry_mul pack L M

theorem fibreMatrix_add (L M : FlatOp) : fibreMatrix (L + M) = fibreMatrix L + fibreMatrix M :=
  (entryLinear pack).map_add L M

theorem fibreMatrix_sub (L M : FlatOp) : fibreMatrix (L - M) = fibreMatrix L - fibreMatrix M :=
  (entryLinear pack).map_sub L M

theorem fibreMatrix_neg (L : FlatOp) : fibreMatrix (-L) = -fibreMatrix L :=
  (entryLinear pack).map_neg L

theorem fibreMatrix_smul (r : ℝ) (L : FlatOp) : fibreMatrix (r • L) = r • fibreMatrix L :=
  (entryLinear pack).map_smul r L

theorem fibreMatrix_one : fibreMatrix (1 : FlatOp) = (1 : Band) := entry_one pack

theorem fibreMatrix_zero : fibreMatrix (0 : FlatOp) = (0 : Band) := (entryLinear pack).map_zero

theorem fibreMatrix_adjoint (L : FlatOp) : fibreMatrix L.adjoint = (fibreMatrix L)ᵀ :=
  entry_adjoint pack L

theorem fibreMatrix_injective : Function.Injective fibreMatrix := entry_injective pack

theorem fibreMatrix_sum {ι : Type*} (s : Finset ι) (L : ι → FlatOp) :
    fibreMatrix (∑ i ∈ s, L i) = ∑ i ∈ s, fibreMatrix (L i) :=
  map_sum (entryLinear pack) L s

theorem colourMatrix_mul (L M : ColOp) : colourMatrix (L * M) = colourMatrix L * colourMatrix M :=
  entry_mul (Equiv.refl (Fin 3)) L M

theorem colourMatrix_add (L M : ColOp) : colourMatrix (L + M) = colourMatrix L + colourMatrix M :=
  (entryLinear (Equiv.refl (Fin 3))).map_add L M

theorem colourMatrix_sub (L M : ColOp) : colourMatrix (L - M) = colourMatrix L - colourMatrix M :=
  (entryLinear (Equiv.refl (Fin 3))).map_sub L M

theorem colourMatrix_neg (L : ColOp) : colourMatrix (-L) = -colourMatrix L :=
  (entryLinear (Equiv.refl (Fin 3))).map_neg L

theorem colourMatrix_smul (r : ℝ) (L : ColOp) : colourMatrix (r • L) = r • colourMatrix L :=
  (entryLinear (Equiv.refl (Fin 3))).map_smul r L

theorem colourMatrix_one : colourMatrix (1 : ColOp) = (1 : Hue) :=
  entry_one (Equiv.refl (Fin 3))

theorem colourMatrix_zero : colourMatrix (0 : ColOp) = (0 : Hue) :=
  (entryLinear (Equiv.refl (Fin 3))).map_zero

theorem colourMatrix_adjoint (L : ColOp) : colourMatrix L.adjoint = (colourMatrix L)ᵀ :=
  entry_adjoint (Equiv.refl (Fin 3)) L

theorem colourMatrix_injective : Function.Injective colourMatrix :=
  entry_injective (Equiv.refl (Fin 3))

theorem colourMatrix_sum {ι : Type*} (s : Finset ι) (L : ι → ColOp) :
    colourMatrix (∑ i ∈ s, L i) = ∑ i ∈ s, colourMatrix (L i) :=
  map_sum (entryLinear (Equiv.refl (Fin 3))) L s

#print axioms fibreMatrix_mul
#print axioms fibreMatrix_add
#print axioms fibreMatrix_sub
#print axioms fibreMatrix_neg
#print axioms fibreMatrix_smul
#print axioms fibreMatrix_one
#print axioms fibreMatrix_zero
#print axioms fibreMatrix_adjoint
#print axioms fibreMatrix_injective
#print axioms fibreMatrix_sum

#print axioms colourMatrix_mul
#print axioms colourMatrix_add
#print axioms colourMatrix_sub
#print axioms colourMatrix_neg
#print axioms colourMatrix_smul
#print axioms colourMatrix_one
#print axioms colourMatrix_zero
#print axioms colourMatrix_adjoint
#print axioms colourMatrix_injective
#print axioms colourMatrix_sum

end Knot036.Chart
end
