import KnotHolonomy.ProofExecution20261113.OriginalOneTemporalQuaternionProductNeedsOnlyOneComparisonSlice
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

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
local notation "Q" => Quaternion ℝ

open OriginalOneTemporalQuaternionProductNeedsOnlyOneComparisonSlice

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameGramMatrixControlsBothDirectionsOfTheScaledOverlap

-- The derivative frame is indexed by columns of M. Reconstruction of a
-- physical row therefore uses the columns of the right inverse.
private theorem gram_inverse
    (s : ℝ) (hs : 0 < s)
    (M G H : Matrix (Fin 4) (Fin 4) ℝ)
    (hgram : Mᵀ * M = (s ^ 2) • G)
    (hinv : H * G = 1) :
    let Z := (s ^ 2)⁻¹ • (H * Mᵀ)
    Z * M = 1 ∧ M * Z = 1 := by
  let Z := (s ^ 2)⁻¹ • (H * Mᵀ)
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
  have hleft : Z * M = 1 := by
    calc
      Z * M = (s ^ 2)⁻¹ • ((H * Mᵀ) * M) := Matrix.smul_mul _ _ _
      _ = (s ^ 2)⁻¹ • (H * (Mᵀ * M)) := by rw [Matrix.mul_assoc]
      _ = (s ^ 2)⁻¹ • (H * ((s ^ 2) • G)) := by rw [hgram]
      _ = (s ^ 2)⁻¹ • ((s ^ 2) • (H * G)) := by rw [Matrix.mul_smul]
      _ = H * G := by rw [smul_smul, inv_mul_cancel₀ hs2, one_smul]
      _ = 1 := hinv
  exact ⟨hleft, mul_eq_one_comm.mp hleft⟩

-- Read the diagonal before estimating any coefficient. In particular
-- there is no extra lower bound for the lengths of the columns.
private theorem gram_column
    (s : ℝ) (M G : Matrix (Fin 4) (Fin 4) ℝ)
    (hgram : Mᵀ * M = (s ^ 2) • G)
    (i : Fin 4) :
    (∑ l, (M l i) ^ 2) = s ^ 2 * G i i := by
  calc
    (∑ l, (M l i) ^ 2) = ∑ l, Mᵀ i l * M l i := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Matrix.transpose_apply, sq]
    _ = (Mᵀ * M) i i := by rw [Matrix.mul_apply]
    _ = ((s ^ 2) • G) i i := by rw [hgram]
    _ = s ^ 2 * G i i := by rw [Matrix.smul_apply, smul_eq_mul]

private theorem frame_coefficients
    (s K : ℝ) (hK : 0 ≤ K)
    (M G : Matrix (Fin 4) (Fin 4) ℝ)
    (hgram : Mᵀ * M = (s ^ 2) • G)
    (hdiag : ∀ i, s ^ 2 * G i i ≤ K ^ 2) :
    ∀ l i, |M l i| ≤ K := by
  intro l i
  have hone : (M l i) ^ 2 ≤ ∑ j, (M j i) ^ 2 := by
    exact Finset.single_le_sum
      (f := fun j => (M j i) ^ 2)
      (fun j _ => sq_nonneg (M j i)) (Finset.mem_univ l)
  apply le_of_sq_le_sq _ hK
  rw [sq_abs]
  exact hone.trans ((gram_column s M G hgram i).le.trans (hdiag i))

private theorem product_entry
    (K : ℝ) (hK : 0 ≤ K)
    (M H : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ l i, |M l i| ≤ K)
    (hH : ∀ i j, |H i j| ≤ K)
    (i l : Fin 4) :
    |(H * Mᵀ) i l| ≤ 4 * K ^ 2 := by
  have hterm (j : Fin 4) : |H i j * Mᵀ j l| ≤ K ^ 2 := by
    rw [abs_mul, Matrix.transpose_apply, sq]
    exact mul_le_mul (hH i j) (hM l j) (abs_nonneg _) hK
  rw [Matrix.mul_apply]
  calc
    |∑ j, H i j * Mᵀ j l| ≤ ∑ j, |H i j * Mᵀ j l| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 4, K ^ 2 := Finset.sum_le_sum (fun j _ => hterm j)
    _ = 4 * K ^ 2 := by simp [nsmul_eq_mul]

private theorem inverse_coefficients
    (s K : ℝ) (hK : 0 ≤ K)
    (M H : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ l i, |M l i| ≤ K)
    (hH : ∀ i j, |H i j| ≤ K) :
    let Z := (s ^ 2)⁻¹ • (H * Mᵀ)
    ∀ i l, |Z i l| ≤ 4 * (s ^ 2)⁻¹ * K ^ 2 := by
  intro Z i l
  have hnonneg : 0 ≤ (s ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  calc
    |Z i l| = |(s ^ 2)⁻¹ * (H * Mᵀ) i l| := rfl
    _ = (s ^ 2)⁻¹ * |(H * Mᵀ) i l| := by
      rw [abs_mul, abs_of_nonneg hnonneg]
    _ ≤ (s ^ 2)⁻¹ * (4 * K ^ 2) :=
      mul_le_mul_of_nonneg_left (product_entry K hK M H hM hH i l) hnonneg
    _ = 4 * (s ^ 2)⁻¹ * K ^ 2 := by ring

-- All coefficients are real. Switching summation indices never
-- interchanges the two quaternion factors in the transition.
private theorem compose_rows
    (M Z : Matrix (Fin 4) (Fin 4) ℝ)
    (w : Fin 4 → Q) (l : Fin 4) :
    (∑ i, Z i l • (∑ j, M j i • w j)) =
      ∑ j, (M * Z) j l • w j := by
  calc
    (∑ i, Z i l • (∑ j, M j i • w j)) =
        ∑ i, ∑ j, Z i l • (M j i • w j) := by
      simp only [Finset.smul_sum]
    _ = ∑ j, ∑ i, Z i l • (M j i • w j) := Finset.sum_comm
    _ = ∑ j, (M * Z) j l • w j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mul_apply, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, mul_comm (Z i l)]

private theorem reconstruct_rows
    (M Z : Matrix (Fin 4) (Fin 4) ℝ)
    (hright : M * Z = 1)
    (w y : Fin 4 → Q)
    (hy : ∀ i, y i = ∑ j, M j i • w j) :
    ∀ l, w l = ∑ i, Z i l • y i := by
  intro l
  symm
  calc
    (∑ i, Z i l • y i) = ∑ i, Z i l • (∑ j, M j i • w j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hy i]
    _ = ∑ j, (M * Z) j l • w j := compose_rows M Z w l
    _ = ∑ j, (1 : Matrix (Fin 4) (Fin 4) ℝ) j l • w j := by rw [hright]
    _ = w l := by
      rw [Finset.sum_eq_single l]
      · rw [Matrix.one_apply_eq, one_smul]
      · intro j _ hj
        rw [Matrix.one_apply_ne hj, zero_smul]
      · intro hl
        exact (hl (Finset.mem_univ l)).elim

-- Keep the scale on the vector so that the estimates include v = 0.
private theorem one_scaled_term
    (v a U E : ℝ) (w : Q)
    (ha : |a| ≤ U) (hU : 0 ≤ U)
    (hw : ‖v • w‖ ≤ E) :
    ‖v • (a • w)‖ ≤ U * E := by
  calc
    ‖v • (a • w)‖ = ‖a • (v • w)‖ := by rw [smul_comm v a]
    _ = |a| * ‖v • w‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ U * E := mul_le_mul ha hw (norm_nonneg _) hU

private theorem scaled_sum
    (v U E : ℝ) (hU : 0 ≤ U)
    (a : Fin 4 → ℝ) (w : Fin 4 → Q)
    (ha : ∀ i, |a i| ≤ U)
    (hw : ∀ i, ‖v • w i‖ ≤ E) :
    ‖v • (∑ i, a i • w i)‖ ≤ 4 * U * E := by
  have hterm (i : Fin 4) : ‖v • (a i • w i)‖ ≤ U * E :=
    one_scaled_term v (a i) U E (w i) (ha i) hU (hw i)
  rw [Finset.smul_sum]
  calc
    ‖∑ i, v • (a i • w i)‖ ≤ ∑ i, ‖v • (a i • w i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, U * E := Finset.sum_le_sum (fun i _ => hterm i)
    _ = 4 * (U * E) := by simp [nsmul_eq_mul]
    _ = 4 * U * E := (mul_assoc _ _ _).symm

private theorem scaled_isometry
    (v : ℝ) (A : Q ≃ₗᵢ[ℝ] Q) (w : Q) :
    ‖v • A w‖ = ‖v • w‖ := by
  rw [← map_smul, A.norm_map]

private theorem physical_from_overlap
    (v s K E : ℝ)
    (Z : Matrix (Fin 4) (Fin 4) ℝ)
    (A : Q ≃ₗᵢ[ℝ] Q) (q y : Fin 4 → Q)
    (hZ : ∀ i l, |Z i l| ≤ 4 * (s ^ 2)⁻¹ * K ^ 2)
    (hrec : ∀ l, A (q l) = ∑ i, Z i l • y i)
    (hy : ∀ i, ‖v • y i‖ ≤ 2 * E) :
    ∀ l, ‖v • q l‖ ≤ 32 * (s ^ 2)⁻¹ * K ^ 2 * E := by
  intro l
  let U := 4 * (s ^ 2)⁻¹ * K ^ 2
  have hU : 0 ≤ U :=
    mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (sq_nonneg _))) (sq_nonneg _)
  calc
    ‖v • q l‖ = ‖v • A (q l)‖ := (scaled_isometry v A (q l)).symm
    _ = ‖v • (∑ i, Z i l • y i)‖ := by rw [hrec l]
    _ ≤ 4 * U * (2 * E) :=
      scaled_sum v U (2 * E) hU (fun i => Z i l) y (fun i => hZ i l) hy
    _ = 32 * (s ^ 2)⁻¹ * K ^ 2 * E := by
      dsimp [U]
      ring

private theorem overlap_from_physical
    (v K E : ℝ) (hK : 0 ≤ K)
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (A : Q ≃ₗᵢ[ℝ] Q) (q y : Fin 4 → Q)
    (hM : ∀ l i, |M l i| ≤ K)
    (htrans : ∀ i, y i = ∑ l, M l i • A (q l))
    (hq : ∀ l, ‖v • q l‖ ≤ E) :
    ∀ i, ‖v • y i‖ ≤ 4 * K * E := by
  intro i
  have hA (l : Fin 4) : ‖v • A (q l)‖ ≤ E := by
    rw [scaled_isometry]
    exact hq l
  rw [htrans i]
  exact scaled_sum v K E hK (fun l => M l i) (fun l => A (q l))
    (fun l => hM l i) hA

-- The row reconstruction and both estimates refer to the very same
-- transition, and the only differential input is the two raw residuals.
theorem the_same_gram_matrix_controls_both_directions_of_the_scaled_overlap :
    ∀ (s K : ℝ), 0 < s → 0 ≤ K →
    ∀ (M G H : Matrix (Fin 4) (Fin 4) ℝ),
    Mᵀ * M = (s ^ 2) • G → H * G = 1 →
    (∀ i, s ^ 2 * G i i ≤ K ^ 2) → (∀ i j, |H i j| ≤ K) →
    ∀ (v : ℝ) (A : Q ≃ₗᵢ[ℝ] Q) (q : Fin 4 → Q)
      (B C : Fin 4 → E4 → Q) (L R : E4 → Q) (x : E4),
    let T := fun z => R z * star (L z)
    let d := fun (i : Fin 4) (f : E4 → Q) (y : E4) =>
      fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))
    let D := fun (U' V' : Fin 4 → E4 → Q) (i : Fin 4) (f : E4 → Q) (y : E4) =>
      d i f y + U' i y * f y - f y * V' i y
    DifferentiableAt ℝ L x → DifferentiableAt ℝ R x →
    ‖L x‖ ≤ 2 → ‖R x‖ ≤ 2 →
    (∀ i, (B i x).re = 0 ∧ (C i x).re = 0) →
    (∀ i, D B B i T x = ∑ l, M l i • A (q l)) →
    let Z := (s ^ 2)⁻¹ • (H * Mᵀ)
    (∀ l, A (q l) = ∑ i, Z i l • D B B i T x) ∧
    (∀ i l, |M l i| ≤ K ∧ |Z i l| ≤ 4 * (s ^ 2)⁻¹ * K ^ 2) ∧
    (∀ E : ℝ, 0 ≤ E →
      (∀ i, ‖v • D B C i R x‖ + ‖v • D B C i L x‖ ≤ E) →
      ∀ l, ‖v • q l‖ ≤ 32 * (s ^ 2)⁻¹ * K ^ 2 * E) ∧
    ∀ E : ℝ, 0 ≤ E → (∀ l, ‖v • q l‖ ≤ E) →
      ∀ i, ‖v • D B B i T x‖ ≤ 4 * K * E := by
  intro s K hs hK M G H hgram hinv hdiag hH v A q B C L R x T d D
    hL hR hLn hRn hpure htrans Z
  have hright : M * Z = 1 :=
    (gram_inverse s hs M G H hgram hinv).2
  have hM : ∀ l i, |M l i| ≤ K :=
    frame_coefficients s K hK M G hgram hdiag
  have hZ : ∀ i l, |Z i l| ≤ 4 * (s ^ 2)⁻¹ * K ^ 2 :=
    inverse_coefficients s K hK M H hM hH
  let y := fun i => D B B i T x
  have hrec : ∀ l, A (q l) = ∑ i, Z i l • y i :=
    reconstruct_rows M Z hright (fun l => A (q l)) y htrans
  refine ⟨hrec, fun i l => ⟨hM l i, hZ i l⟩, ?_, ?_⟩
  · intro E _hE hres
    have hrow :=
      (one_temporal_quaternion_product_needs_only_one_comparison_slice v).1
        B C L R x hL hR hLn hRn hpure
    have hy (i : Fin 4) : ‖v • y i‖ ≤ 2 * E := by
      calc
        ‖v • y i‖ ≤ 2 * (‖v • D B C i R x‖ + ‖v • D B C i L x‖) :=
          (hrow.2 i).2
        _ ≤ 2 * E := mul_le_mul_of_nonneg_left (hres i) (by norm_num)
    exact physical_from_overlap v s K E Z A q y hZ hrec hy
  · intro E _hE hq
    exact overlap_from_physical v K E hK M A q y hM htrans hq

private theorem checkedExpected :
  ∀ (s K : ℝ), 0 < s → 0 ≤ K →
    ∀ (M G H : Matrix (Fin 4) (Fin 4) ℝ),
    Mᵀ * M = (s ^ 2) • G → H * G = 1 →
    (∀ i, s ^ 2 * G i i ≤ K ^ 2) → (∀ i j, |H i j| ≤ K) →
    ∀ (v : ℝ) (A : Q ≃ₗᵢ[ℝ] Q) (q : Fin 4 → Q)
      (B C : Fin 4 → E4 → Q) (L R : E4 → Q) (x : E4),
    let T := fun z => R z * star (L z)
    let d := fun (i : Fin 4) (f : E4 → Q) (y : E4) =>
      fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))
    let D := fun (U' V' : Fin 4 → E4 → Q) (i : Fin 4) (f : E4 → Q) (y : E4) =>
      d i f y + U' i y * f y - f y * V' i y
    DifferentiableAt ℝ L x → DifferentiableAt ℝ R x →
    ‖L x‖ ≤ 2 → ‖R x‖ ≤ 2 →
    (∀ i, (B i x).re = 0 ∧ (C i x).re = 0) →
    (∀ i, D B B i T x = ∑ l, M l i • A (q l)) →
    let Z := (s ^ 2)⁻¹ • (H * Mᵀ)
    (∀ l, A (q l) = ∑ i, Z i l • D B B i T x) ∧
    (∀ i l, |M l i| ≤ K ∧ |Z i l| ≤ 4 * (s ^ 2)⁻¹ * K ^ 2) ∧
    (∀ E : ℝ, 0 ≤ E →
      (∀ i, ‖v • D B C i R x‖ + ‖v • D B C i L x‖ ≤ E) →
      ∀ l, ‖v • q l‖ ≤ 32 * (s ^ 2)⁻¹ * K ^ 2 * E) ∧
    ∀ E : ℝ, 0 ≤ E → (∀ l, ‖v • q l‖ ≤ E) →
      ∀ i, ‖v • D B B i T x‖ ≤ 4 * K * E := the_same_gram_matrix_controls_both_directions_of_the_scaled_overlap

end KnotHolonomy.ProofExecution20261113.OriginalTheSameGramMatrixControlsBothDirectionsOfTheScaledOverlap
