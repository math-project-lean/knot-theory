import KnotHolonomy.ProofExecution20261113.OriginalTheSameGramMatrixControlsBothDirectionsOfTheScaledOverlap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open KnotHolonomy.ProofExecution20261113
open scoped Matrix
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "F4" => ℝ × EuclideanSpace ℝ (Fin 3)
local notation "axis4" => EuclideanSpace.basisFun (Fin 4) ℝ

open OriginalTheSameGramMatrixControlsBothDirectionsOfTheScaledOverlap
open private gram_column gram_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameGramMatrixControlsBothDirectionsOfTheScaledOverlap

namespace KnotHolonomy.ProofExecution20261113.OriginalOneInverseReadsTheShiftedFrameAndItsWholePhysicalGram

-- Columns of R are the coordinates of the inverse images of the frame.
-- The coordinate identity below uses the standard Euclidean basis only.
private theorem coordinate_columns
    (v : Fin 4 → E4)
    (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : ∀ i k, R i k = v k i) :
    ∀ k, (∑ i, R i k • axis4 i) = v k := by
  intro k
  calc
    (∑ i, R i k • axis4 i) =
        ∑ i, (axis4).repr (v k) i • axis4 i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [EuclideanSpace.basisFun_repr, hR]
    _ = v k := (axis4).sum_repr (v k)

-- Reading the first argument puts the column index of R in the row
-- position of the new matrix. No symmetry of g is needed here.
private theorem left_pairing
    (g : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ)
    (v : Fin 4 → E4)
    (R H : Matrix (Fin 4) (Fin 4) ℝ)
    (hv : ∀ k, (∑ i, R i k • axis4 i) = v k)
    (hH : ∀ i j, g (axis4 i) (axis4 j) = H i j) :
    ∀ k j, (Rᵀ * H) k j = g (v k) (axis4 j) := by
  intro k j
  calc
    (Rᵀ * H) k j = ∑ i, R i k * H i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
    _ = ∑ i, R i k * g (axis4 i) (axis4 j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hH]
    _ = (∑ i, R i k • g (axis4 i)) (axis4 j) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    _ = g (∑ i, R i k • axis4 i) (axis4 j) := by
      simp only [map_sum, map_smul]
    _ = g (v k) (axis4 j) := by rw [hv]

-- The second slot is now a single linear functional. Its evaluation
-- gives the product in precisely the order needed for row recovery.
private theorem right_pairing
    (g : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ)
    (v : Fin 4 → E4)
    (M R : Matrix (Fin 4) (Fin 4) ℝ)
    (hv : ∀ k, (∑ i, R i k • axis4 i) = v k)
    (hM : ∀ k j, M k j = g (v k) (axis4 j)) :
    ∀ k l, (M * R) k l = g (v k) (v l) := by
  intro k l
  calc
    (M * R) k l = ∑ j, M k j * R j l := Matrix.mul_apply
    _ = ∑ j, R j l * g (v k) (axis4 j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hM, mul_comm]
    _ = ∑ j, g (v k) (R j l • axis4 j) := by
      simp only [map_smul, smul_eq_mul]
    _ = g (v k) (∑ j, R j l • axis4 j) := by rw [map_sum]
    _ = g (v k) (v l) := by rw [hv]

private theorem both_products
    (g : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ)
    (v : Fin 4 → E4)
    (R H : Matrix (Fin 4) (Fin 4) ℝ)
    (hv : ∀ k, (∑ i, R i k • axis4 i) = v k)
    (hH : ∀ i j, g (axis4 i) (axis4 j) = H i j)
    (ho : ∀ k l, g (v k) (v l) = if k = l then 1 else 0) :
    let M := Rᵀ * H
    M * R = 1 ∧ R * M = 1 := by
  intro M
  have hrow : ∀ k j, M k j = g (v k) (axis4 j) :=
    left_pairing g v R H hv hH
  have hpair : ∀ k l, (M * R) k l = g (v k) (v l) :=
    right_pairing g v M R hv hrow
  have hright : M * R = 1 := by
    apply Matrix.ext
    intro k l
    rw [hpair, ho, Matrix.one_apply]
  exact ⟨hright, mul_eq_one_comm.mp hright⟩

-- Transpose the reverse product. The last factor H stays on the right,
-- so this also proves the full off-diagonal identity without taking Hᵀ.
private theorem recover_gram
    (M R H : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : M = Rᵀ * H)
    (hleft : R * M = 1) :
    Mᵀ * M = H := by
  have ht : Mᵀ * Rᵀ = 1 := by
    calc
      Mᵀ * Rᵀ = (R * M)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ := by rw [hleft]
      _ = 1 := Matrix.transpose_one
  calc
    Mᵀ * M = Mᵀ * (Rᵀ * H) := congrArg (fun X => Mᵀ * X) hM
    _ = (Mᵀ * Rᵀ) * H := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * H := by rw [ht]
    _ = H := one_mul _

private theorem bound_entries
    (s K : ℝ) (hK : 0 ≤ K)
    (M G : Matrix (Fin 4) (Fin 4) ℝ)
    (hgram : Mᵀ * M = (s ^ 2) • G)
    (hdiag : ∀ i, s ^ 2 * G i i ≤ K ^ 2) :
    ∀ i k, |M k i| ≤ K := by
  intro i k
  have hcol : (∑ l, (M l i) ^ 2) ≤ K ^ 2 := by
    rw [gram_column s M G hgram i]
    exact hdiag i
  have hterm : (M k i) ^ 2 ≤ ∑ l, (M l i) ^ 2 :=
    Finset.single_le_sum (f := fun l => (M l i) ^ 2)
      (fun l _ => sq_nonneg (M l i)) (Finset.mem_univ k)
  apply le_of_sq_le_sq _ hK
  rw [sq_abs]
  exact hterm.trans hcol

-- In the expansion along v, collect all terms on a fixed standard
-- axis. The real coefficients commute, while the matrix order is R M.
private theorem collect_axes
    (v : Fin 4 → E4)
    (M R : Matrix (Fin 4) (Fin 4) ℝ)
    (hv : ∀ k, (∑ j, R j k • axis4 j) = v k)
    (i : Fin 4) :
    (∑ k, M k i • v k) = ∑ j, (R * M) j i • axis4 j := by
  calc
    (∑ k, M k i • v k) =
        ∑ k, M k i • (∑ j, R j k • axis4 j) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hv]
    _ = ∑ k, ∑ j, M k i • (R j k • axis4 j) := by
      simp only [Finset.smul_sum]
    _ = ∑ j, ∑ k, M k i • (R j k • axis4 j) := Finset.sum_comm
    _ = ∑ j, ∑ k, (R j k * M k i) • axis4 j := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_smul, mul_comm]
    _ = ∑ j, (R * M) j i • axis4 j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mul_apply, Finset.sum_smul]

private theorem recover_axes
    (v : Fin 4 → E4)
    (M R : Matrix (Fin 4) (Fin 4) ℝ)
    (hv : ∀ k, (∑ j, R j k • axis4 j) = v k)
    (hleft : R * M = 1) :
    ∀ i, axis4 i = ∑ k, M k i • v k := by
  intro i
  symm
  calc
    (∑ k, M k i • v k) = ∑ j, (R * M) j i • axis4 j :=
      collect_axes v M R hv i
    _ = ∑ j, (1 : Matrix (Fin 4) (Fin 4) ℝ) j i • axis4 j := by
      rw [hleft]
    _ = axis4 i := by
      simp [Matrix.one_apply, ite_smul]

-- Apply the same expansion through the given chart derivative.
private theorem recover_images
    (D : E4 →L[ℝ] F4) (hD : D.IsInvertible)
    (B : Fin 4 → F4)
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (haxes : ∀ i, axis4 i = ∑ k, M k i • ContinuousLinearMap.inverse D (B k)) :
    ∀ i, D (axis4 i) = ∑ k, M k i • B k := by
  have hcancel (k : Fin 4) :
      D (ContinuousLinearMap.inverse D (B k)) = B k :=
    (hD.inverse_apply_eq.mp rfl).symm
  intro i
  calc
    D (axis4 i) = D (∑ k, M k i • ContinuousLinearMap.inverse D (B k)) :=
      congrArg D (haxes i)
    _ = ∑ k, D (M k i • ContinuousLinearMap.inverse D (B k)) :=
      map_sum _ _ _
    _ = ∑ k, M k i • B k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, hcancel]

-- The given left inverse of G yields a left inverse of M by the
-- scaled Gram formula. Compare it with the already constructed R.
private theorem identify_inverse
    (s : ℝ) (hs : 0 < s)
    (M R G : Matrix (Fin 4) (Fin 4) ℝ)
    (hgram : Mᵀ * M = (s ^ 2) • G)
    (hright : M * R = 1) :
    ∀ G' : Matrix (Fin 4) (Fin 4) ℝ, G' * G = 1 →
      R = (s ^ 2)⁻¹ • (G' * Mᵀ) := by
  intro G' hG'
  let Z := (s ^ 2)⁻¹ • (G' * Mᵀ)
  have hZ : Z * M = 1 := (gram_inverse s hs M G G' hgram hG').1
  calc
    R = 1 * R := (one_mul R).symm
    _ = (Z * M) * R := by rw [hZ]
    _ = Z * (M * R) := Matrix.mul_assoc _ _ _
    _ = Z * 1 := by rw [hright]
    _ = Z := mul_one _

theorem one_inverse_reads_the_shifted_frame_and_its_whole_physical_gram :
    ∀ (s K : ℝ), 0 < s → 0 ≤ K →
    ∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : E4 →L[ℝ] F4)
      (B : Fin 4 → F4) (g : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ),
    let v := fun k => ContinuousLinearMap.inverse D (B k)
    let R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun i k => v k i)
    let H := (s ^ 2) • G
    let M := Rᵀ * H
    D.IsInvertible →
    (∀ i j, g (axis4 i) (axis4 j) = H i j) →
    (∀ k l, g (v k) (v l) = if k = l then 1 else 0) →
    (∀ i, s ^ 2 * G i i ≤ K ^ 2) →
    M * R = 1 ∧ R * M = 1 ∧ Mᵀ * M = H ∧
    (∀ i k, |M k i| ≤ K) ∧
    (∀ i, axis4 i = ∑ k, M k i • v k) ∧
    (∀ i, D (axis4 i) = ∑ k, M k i • B k) ∧
    ∀ G' : Matrix (Fin 4) (Fin 4) ℝ, G' * G = 1 →
      R = (s ^ 2)⁻¹ • (G' * Mᵀ) := by
  intro s K hs hK G D B g v R H M hD hH ho hdiag
  have hv : ∀ k, (∑ i, R i k • axis4 i) = v k :=
    coordinate_columns v R (fun _ _ => rfl)
  obtain ⟨hright, hleft⟩ := both_products g v R H hv hH ho
  have hgram : Mᵀ * M = H := recover_gram M R H rfl hleft
  have haxes : ∀ i, axis4 i = ∑ k, M k i • v k :=
    recover_axes v M R hv hleft
  exact ⟨hright, hleft, hgram,
    bound_entries s K hK M G hgram hdiag,
    haxes, recover_images D hD B M haxes,
    identify_inverse s hs M R G hgram hright⟩

private theorem checkedExpected :
  ∀ (s K : ℝ), 0 < s → 0 ≤ K →
    ∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : E4 →L[ℝ] F4)
      (B : Fin 4 → F4) (g : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ),
    let v := fun k => ContinuousLinearMap.inverse D (B k)
    let R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun i k => v k i)
    let H := (s ^ 2) • G
    let M := Rᵀ * H
    D.IsInvertible →
    (∀ i j, g (axis4 i) (axis4 j) = H i j) →
    (∀ k l, g (v k) (v l) = if k = l then 1 else 0) →
    (∀ i, s ^ 2 * G i i ≤ K ^ 2) →
    M * R = 1 ∧ R * M = 1 ∧ Mᵀ * M = H ∧
    (∀ i k, |M k i| ≤ K) ∧
    (∀ i, axis4 i = ∑ k, M k i • v k) ∧
    (∀ i, D (axis4 i) = ∑ k, M k i • B k) ∧
    ∀ G' : Matrix (Fin 4) (Fin 4) ℝ, G' * G = 1 →
      R = (s ^ 2)⁻¹ • (G' * Mᵀ) := one_inverse_reads_the_shifted_frame_and_its_whole_physical_gram

end KnotHolonomy.ProofExecution20261113.OriginalOneInverseReadsTheShiftedFrameAndItsWholePhysicalGram
