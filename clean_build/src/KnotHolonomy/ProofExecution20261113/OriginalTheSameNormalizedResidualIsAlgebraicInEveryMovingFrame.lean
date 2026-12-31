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
open scoped Matrix InnerProductSpace
local notation "Q" => Quaternion ℝ

open OriginalTheSameGramMatrixControlsBothDirectionsOfTheScaledOverlap
open private gram_inverse reconstruct_rows from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameGramMatrixControlsBothDirectionsOfTheScaledOverlap

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameNormalizedResidualIsAlgebraicInEveryMovingFrame

-- The scalar line is fixed pointwise. This only uses the image of 1,
-- independently of the way the frame is obtained.
private theorem fixed_scalar
    (A : Q ≃ₗᵢ[ℝ] Q) (hA : A 1 = 1) (t : ℝ) :
    A (t : Q) = (t : Q) := by
  have ht : (t : Q) = t • (1 : Q) := by
    rw [← Quaternion.coe_mul_eq_smul, mul_one]
  rw [ht, map_smul, hA]

private theorem fixed_real_part
    (A : Q ≃ₗᵢ[ℝ] Q) (hA : A 1 = 1) (x : Q) :
    (A x).re = x.re := by
  have h (z : Q) : ⟪z, (1 : Q)⟫_ℝ = z.re := by
    rw [Quaternion.inner_def, star_one, mul_one]
  calc
    (A x).re = ⟪A x, (1 : Q)⟫_ℝ := (h _).symm
    _ = ⟪A x, A 1⟫_ℝ := by rw [hA]
    _ = ⟪x, (1 : Q)⟫_ℝ := A.inner_map_map x 1
    _ = x.re := h x

private theorem frame_star
    (A : Q ≃ₗᵢ[ℝ] Q) (hA : A 1 = 1) (x : Q) :
    A (star x) = star (A x) := by
  rw [Quaternion.star_eq_two_re_sub, map_sub, fixed_scalar A hA,
    Quaternion.star_eq_two_re_sub, fixed_real_part A hA]

-- No norm is cancelled in this computation. The two neighbouring
-- factors star Y and Y are the only ones removed from the product.
private theorem remove_right_frame
    (Y : Q) (hY : ‖Y‖ = 1) (x z : Q) :
    x * star Y * star (z * star Y) = x * star z := by
  have hunit : star Y * Y = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      hY, one_mul, Quaternion.coe_one]
  calc
    x * star Y * star (z * star Y) = x * star Y * (Y * star z) := by
      rw [star_mul, star_star]
    _ = x * (star Y * Y) * star z := by rw [← mul_assoc (x * star Y) Y, mul_assoc x (star Y) Y]
    _ = x * star z := by rw [hunit, mul_one]

private theorem moving_pairing
    (A : Q ≃ₗᵢ[ℝ] Q) (Y : Q) (hY : ‖Y‖ = 1) (x z : Q) :
    ⟪A x * star Y, A z * star Y⟫_ℝ = ⟪x, z⟫_ℝ := by
  calc
    ⟪A x * star Y, A z * star Y⟫_ℝ =
        (A x * star Y * star (A z * star Y)).re := Quaternion.inner_def _ _
    _ = (A x * star (A z)).re := by rw [remove_right_frame Y hY]
    _ = ⟪A x, A z⟫_ℝ := (Quaternion.inner_def _ _).symm
    _ = ⟪x, z⟫_ℝ := A.inner_map_map x z

private theorem moving_norm
    (A : Q ≃ₗᵢ[ℝ] Q) (Y : Q) (hY : ‖Y‖ = 1) (V : Q) :
    ‖A V * star Y‖ = ‖V‖ := by
  rw [norm_mul, Quaternion.norm_star, hY, mul_one, A.norm_map]

private theorem moving_point
    (A : Q ≃ₗᵢ[ℝ] Q) (Y : Q) (hY : ‖Y‖ = 1) (V : Q) :
    ‖A V * star Y‖⁻¹ • (A V * star Y) =
      A (‖V‖⁻¹ • V) * star Y := by
  rw [moving_norm A Y hY V, map_smul, smul_mul_assoc]

-- Projection against p commutes with the combined real isometry.
-- Here p is arbitrary, so this also applies to the zero normalized point.
private theorem moving_projection
    (A : Q ≃ₗᵢ[ℝ] Q) (Y : Q) (hY : ‖Y‖ = 1) (p x : Q) :
    A x * star Y -
        ⟪A p * star Y, A x * star Y⟫_ℝ • (A p * star Y) =
      A (x - ⟪p, x⟫_ℝ • p) * star Y := by
  rw [moving_pairing A Y hY, map_sub, map_smul, sub_mul, smul_mul_assoc]

private theorem moving_tangent
    (A : Q ≃ₗᵢ[ℝ] Q) (Y : Q) (hY : ‖Y‖ = 1) (V p x : Q) :
    let F := A V * star Y
    let P := A p * star Y
    let U := A x * star Y
    ‖F‖⁻¹ • (U - ⟪P, U⟫_ℝ • P) =
      A (‖V‖⁻¹ • (x - ⟪p, x⟫_ℝ • p)) * star Y := by
  intro F P U
  have hproj : U - ⟪P, U⟫_ℝ • P = A (x - ⟪p, x⟫_ℝ • p) * star Y :=
    moving_projection A Y hY p x
  have hnorm : ‖F‖ = ‖V‖ := moving_norm A Y hY V
  rw [hproj, hnorm, map_smul, smul_mul_assoc]

-- Use multiplicativity only after the right frame has disappeared.
private theorem moving_product
    (A : Q ≃ₗᵢ[ℝ] Q) (hA : A 1 = 1)
    (hmul : ∀ x y, A (x * y) = A x * A y)
    (Y : Q) (hY : ‖Y‖ = 1) (x p : Q) :
    -(A x * star Y * star (A p * star Y)) = A (-(x * star p)) := by
  rw [remove_right_frame Y hY, map_neg, hmul, frame_star A hA]

-- For each fixed normalized point the residual is linear in its row.
-- The coefficient t will be the inverse norm of the unnormalized value.
private def residual (t : ℝ) (p : Q) : Q →ₗ[ℝ] Q where
  toFun x := -((t • (x - ⟪p, x⟫_ℝ • p)) * star p)
  map_add' x y := by
    have hproj :
        x + y - ⟪p, x + y⟫_ℝ • p =
          (x - ⟪p, x⟫_ℝ • p) + (y - ⟪p, y⟫_ℝ • p) := by
      rw [inner_add_right, add_smul]
      abel
    change -((t • (x + y - ⟪p, x + y⟫_ℝ • p)) * star p) =
      -((t • (x - ⟪p, x⟫_ℝ • p)) * star p) +
        -((t • (y - ⟪p, y⟫_ℝ • p)) * star p)
    rw [hproj, smul_add, add_mul, neg_add]
  map_smul' a x := by
    have hproj :
        a • x - ⟪p, a • x⟫_ℝ • p =
          a • (x - ⟪p, x⟫_ℝ • p) := by
      rw [inner_smul_right, smul_sub, smul_smul]
    change -((t • (a • x - ⟪p, a • x⟫_ℝ • p)) * star p) =
      a • (-((t • (x - ⟪p, x⟫_ℝ • p)) * star p))
    rw [hproj, smul_comm t a, smul_mul_assoc, smul_neg]

private theorem moving_residual
    (A : Q ≃ₗᵢ[ℝ] Q) (hA : A 1 = 1)
    (hmul : ∀ x y, A (x * y) = A x * A y)
    (Y : Q) (hY : ‖Y‖ = 1) (V p x : Q) :
    let F := A V * star Y
    let P := A p * star Y
    residual ‖F‖⁻¹ P (A x * star Y) =
      A (residual ‖V‖⁻¹ p x) := by
  intro F P
  let U := A x * star Y
  let v := ‖V‖⁻¹ • (x - ⟪p, x⟫_ℝ • p)
  have hv : ‖F‖⁻¹ • (U - ⟪P, U⟫_ℝ • P) = A v * star Y :=
    moving_tangent A Y hY V p x
  change -((‖F‖⁻¹ • (U - ⟪P, U⟫_ℝ • P)) * star P) = A (-(v * star p))
  rw [hv]
  exact moving_product A hA hmul Y hY v p

-- Form a column combination before applying the residual. Every weight
-- is real, and the fixed quaternion multiplier stays on the right.
private theorem right_weighted_sum
    (A : Q ≃ₗᵢ[ℝ] Q) (Y : Q) (D : Fin 4 → Q) (c : Fin 4 → ℝ) :
    (∑ k, c k • A (D k)) * star Y =
      ∑ k, c k • (A (D k) * star Y) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_mul_assoc]

private theorem residual_weighted_sum
    (A : Q ≃ₗᵢ[ℝ] Q) (Y : Q) (D : Fin 4 → Q) (c : Fin 4 → ℝ)
    (t : ℝ) (P : Q) :
    residual t P ((∑ k, c k • A (D k)) * star Y) =
      ∑ k, c k • residual t P (A (D k) * star Y) := by
  rw [right_weighted_sum A Y D c, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]

private theorem moving_column
    (A : Q ≃ₗᵢ[ℝ] Q) (hA : A 1 = 1)
    (hmul : ∀ x y, A (x * y) = A x * A y)
    (Y : Q) (hY : ‖Y‖ = 1) (V p : Q) (D : Fin 4 → Q)
    (c : Fin 4 → ℝ) :
    let F := A V * star Y
    let P := A p * star Y
    let U := (∑ k, c k • A (D k)) * star Y
    residual ‖F‖⁻¹ P U =
      ∑ k, c k • A (residual ‖V‖⁻¹ p (D k)) := by
  intro F P U
  calc
    residual ‖F‖⁻¹ P U =
        ∑ k, c k • residual ‖F‖⁻¹ P (A (D k) * star Y) :=
      residual_weighted_sum A Y D c ‖F‖⁻¹ P
    _ = ∑ k, c k • A (residual ‖V‖⁻¹ p (D k)) := by
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (fun u : Q => c k • u)
        (moving_residual A hA hmul Y hY V p (D k))

private theorem moving_rows
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (A : Q ≃ₗᵢ[ℝ] Q) (hA : A 1 = 1)
    (hmul : ∀ x y, A (x * y) = A x * A y)
    (Y : Q) (hY : ‖Y‖ = 1) (V : Q) (D : Fin 4 → Q) :
    let p := ‖V‖⁻¹ • V
    let F := A V * star Y
    let R := fun i => (∑ k, M k i • A (D k)) * star Y
    let P := ‖F‖⁻¹ • F
    P = A p * star Y ∧
    ∀ i, residual ‖F‖⁻¹ P (R i) =
      ∑ k, M k i • A (residual ‖V‖⁻¹ p (D k)) := by
  intro p F R P
  have hP : P = A p * star Y := moving_point A Y hY V
  refine ⟨hP, ?_⟩
  intro i
  rw [hP]
  exact moving_column A hA hmul Y hY V p D (fun k => M k i)

-- Both the actual residual and a proposed physical row are read against
-- precisely the same alpha. The right inverse thus recovers their images
-- under A, without choosing any new representatives.
private theorem unique_physical_rows
    (M Z : Matrix (Fin 4) (Fin 4) ℝ)
    (hright : M * Z = 1)
    (A : Q ≃ₗᵢ[ℝ] Q) (b α : Fin 4 → Q)
    (hb : ∀ i, α i = ∑ k, M k i • A (b k)) :
    (∀ k, A (b k) = ∑ i, Z i k • α i) ∧
    ∀ z : Fin 4 → Q, (∀ i, α i = ∑ k, M k i • A (z k)) → z = b := by
  have hrec : ∀ k, A (b k) = ∑ i, Z i k • α i :=
    reconstruct_rows M Z hright (fun k => A (b k)) α hb
  refine ⟨hrec, ?_⟩
  intro z hz
  have hzrec : ∀ k, A (z k) = ∑ i, Z i k • α i :=
    reconstruct_rows M Z hright (fun k => A (z k)) α hz
  funext k
  apply A.injective
  exact (hzrec k).trans (hrec k).symm

theorem the_same_normalized_residual_is_algebraic_in_every_moving_frame :
    ∀ (s : ℝ), 0 < s →
    ∀ (M G H : Matrix (Fin 4) (Fin 4) ℝ),
    Mᵀ * M = (s ^ 2) • G → H * G = 1 →
    ∀ (A : Q ≃ₗᵢ[ℝ] Q), A 1 = 1 → (∀ x y, A (x * y) = A x * A y) →
    ∀ (Y V : Q) (D : Fin 4 → Q), ‖Y‖ = 1 →
    let p := ‖V‖⁻¹ • V
    let b := fun k => -((‖V‖⁻¹ • (D k - ⟪p, D k⟫_ℝ • p)) * star p)
    let F := A V * star Y
    let R := fun i => (∑ k, M k i • A (D k)) * star Y
    let P := ‖F‖⁻¹ • F
    let α := fun i => -((‖F‖⁻¹ • (R i - ⟪P, R i⟫_ℝ • P)) * star P)
    let Z := (s ^ 2)⁻¹ • (H * Mᵀ)
    P = A p * star Y ∧
    (∀ i, α i = ∑ k, M k i • A (b k)) ∧
    (∀ k, A (b k) = ∑ i, Z i k • α i) ∧
    ∀ z : Fin 4 → Q, (∀ i, α i = ∑ k, M k i • A (z k)) → z = b := by
  intro s hs M G H hgram hinv A hA hmul Y V D hY p b F R P α Z
  have hright : M * Z = 1 :=
    (gram_inverse s hs M G H hgram hinv).2
  obtain ⟨hpoint, hrows⟩ := moving_rows M A hA hmul Y hY V D
  have hb : ∀ i, α i = ∑ k, M k i • A (b k) := hrows
  exact ⟨hpoint, hb, unique_physical_rows M Z hright A b α hb⟩

private theorem checkedExpected :
  ∀ (s : ℝ), 0 < s →
    ∀ (M G H : Matrix (Fin 4) (Fin 4) ℝ),
    Mᵀ * M = (s ^ 2) • G → H * G = 1 →
    ∀ (A : Q ≃ₗᵢ[ℝ] Q), A 1 = 1 → (∀ x y, A (x * y) = A x * A y) →
    ∀ (Y V : Q) (D : Fin 4 → Q), ‖Y‖ = 1 →
    let p := ‖V‖⁻¹ • V
    let b := fun k => -((‖V‖⁻¹ • (D k - ⟪p, D k⟫_ℝ • p)) * star p)
    let F := A V * star Y
    let R := fun i => (∑ k, M k i • A (D k)) * star Y
    let P := ‖F‖⁻¹ • F
    let α := fun i => -((‖F‖⁻¹ • (R i - ⟪P, R i⟫_ℝ • P)) * star P)
    let Z := (s ^ 2)⁻¹ • (H * Mᵀ)
    P = A p * star Y ∧
    (∀ i, α i = ∑ k, M k i • A (b k)) ∧
    (∀ k, A (b k) = ∑ i, Z i k • α i) ∧
    ∀ z : Fin 4 → Q, (∀ i, α i = ∑ k, M k i • A (z k)) → z = b := the_same_normalized_residual_is_algebraic_in_every_moving_frame

end KnotHolonomy.ProofExecution20261113.OriginalTheSameNormalizedResidualIsAlgebraicInEveryMovingFrame
