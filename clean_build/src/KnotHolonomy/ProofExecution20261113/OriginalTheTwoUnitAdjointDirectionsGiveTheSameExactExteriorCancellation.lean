import KnotHolonomy.ProofExecution20261113.OriginalTheSameCartanEquationGivesTheNativeHilbertBianchiRows

noncomputable section

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open scoped InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 8000000

local notation "H" => HilbertSU2

open private skew from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameCartanEquationGivesTheNativeHilbertBianchiRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoUnitAdjointDirectionsGiveTheSameExactExteriorCancellation

private abbrev comm (a b : H) : H := adjoint (toActual a) b

/-- Invariance with the sign fixed by the actual matrix commutator. -/
private theorem cyclic (x y z : H) :
    ⟪comm x y, z⟫_ℝ = ⟪x, comm y z⟫_ℝ := by
  have h : comm x y = -comm y x := skew x y
  rw [h, inner_neg_left]
  change -⟪adjoint (toActual y) x, z⟫_ℝ =
    ⟪x, adjoint (toActual y) z⟫_ℝ
  rw [adjoint_inner_skew, neg_neg]

/-- The two independent pairs may refer to entirely different planes. -/
private theorem mixed_area (x y z w : H) :
    ⟪comm x y, comm z w⟫_ℝ =
      4 * (⟪x, z⟫_ℝ * ⟪y, w⟫_ℝ - ⟪x, w⟫_ℝ * ⟪y, z⟫_ℝ) := by
  unfold comm
  rw [adjoint_eq_bracketCoordinates, adjoint_eq_bracketCoordinates]
  simp [bracketCoordinates, WithLp.prod_inner_apply, Complex.inner,
    Complex.mul_re, Complex.mul_im]
  ring

/-- Dualizing the mixed area formula identifies the vector, including
the factor four for the Hilbert trace metric. -/
private theorem iterated (x y z : H) :
    comm (comm x y) z =
      (4 : ℝ) • (⟪x, z⟫_ℝ • y - ⟪y, z⟫_ℝ • x) := by
  apply ext_inner_right ℝ
  intro w
  calc
    ⟪comm (comm x y) z, w⟫_ℝ = ⟪comm x y, comm z w⟫_ℝ :=
      cyclic _ _ _
    _ = 4 * (⟪x, z⟫_ℝ * ⟪y, w⟫_ℝ - ⟪x, w⟫_ℝ * ⟪y, z⟫_ℝ) :=
      mixed_area x y z w
    _ = ⟪(4 : ℝ) • (⟪x, z⟫_ℝ • y - ⟪y, z⟫_ℝ • x), w⟫_ℝ := by
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left]
      ring

/-- Both projections are computed before any division by the common
factor, so the identity also holds for antipodal directions. -/
private theorem projections (j n : H) (hj : ‖j‖ = 1) (hn : ‖n‖ = 1) :
    ⟪j, n + j⟫_ℝ = 1 + ⟪n, j⟫_ℝ ∧
    ⟪n, n + j⟫_ℝ = 1 + ⟪n, j⟫_ℝ := by
  constructor
  · rw [inner_add_right, real_inner_self_eq_norm_sq, hj, one_pow,
      real_inner_comm n j, add_comm]
  · rw [inner_add_right, real_inner_self_eq_norm_sq, hn, one_pow]

private theorem difference_direction (j n : H)
    (hj : ‖j‖ = 1) (hn : ‖n‖ = 1) :
    comm (comm j n) (n + j) =
      (4 * (1 + ⟪n, j⟫_ℝ)) • (n - j) := by
  obtain ⟨h₁, h₂⟩ := projections j n hj hn
  rw [iterated, h₁, h₂, ← smul_sub, mul_smul]

private theorem angle_coefficient (j n A : H) :
    ⟪comm n A, j⟫_ℝ = ⟪comm j n, A⟫_ℝ := by
  rw [real_inner_comm j (comm n A), cyclic j n A]

private theorem angle_bound (j n A : H)
    (hj : ‖j‖ = 1) (hn : ‖n‖ = 1) :
    |⟪comm n A, j⟫_ℝ| ≤ 2 * ‖A‖ := by
  calc
    |⟪comm n A, j⟫_ℝ| = |⟪comm j n, A⟫_ℝ| := by
      rw [angle_coefficient]
    _ ≤ ‖comm j n‖ * ‖A‖ := abs_real_inner_le_norm _ _
    _ ≤ (2 * ‖j‖ * ‖n‖) * ‖A‖ :=
      mul_le_mul_of_nonneg_right (norm_adjoint_apply_le j n) (norm_nonneg _)
    _ = 2 * ‖A‖ := by rw [hj, hn, mul_one, mul_one]

/-- Evaluate the exterior product on an ordered pair of coefficients
by pairing two actual commutators. -/
private theorem exterior_pair (j n A B : H)
    (hj : ‖j‖ = 1) (hn : ‖n‖ = 1) :
    ⟪comm j n, A⟫_ℝ * ⟪n + j, B⟫_ℝ -
      ⟪comm j n, B⟫_ℝ * ⟪n + j, A⟫_ℝ =
        (1 + ⟪n, j⟫_ℝ) * ⟪n - j, comm A B⟫_ℝ := by
  have h := mixed_area (comm j n) (n + j) A B
  rw [difference_direction j n hj hn, real_inner_smul_left] at h
  linarith only [h]

/-- The two terms coming from differentiating the moving direction have
opposite orders of the two one-form arguments. -/
private theorem alternated_direction (n A B : H) :
    ⟪comm n A, B⟫_ℝ - ⟪comm n B, A⟫_ℝ =
      2 * ⟪n, comm A B⟫_ℝ := by
  have h : comm B A = -comm A B := skew B A
  rw [cyclic n A B, cyclic n B A, h, inner_neg_right]
  ring

private theorem pairing_of_curvatures (j n : H)
    (hj : ‖j‖ = 1) (hn : ‖n‖ = 1) (α β : ℝ) :
    ⟪n + j, β • n - α • j⟫_ℝ =
      (1 + ⟪n, j⟫_ℝ) * (β - α) := by
  obtain ⟨h₁, h₂⟩ := projections j n hj hn
  rw [real_inner_comm (β • n - α • j) (n + j), inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, h₁, h₂]
  ring

/-- Keep the full commutator from the curvature equation in this
pairing. Its coefficient is one, independently of the factor two in
the alternated direction term. -/
private theorem pairing_of_difference (j n A B D : H)
    (hj : ‖j‖ = 1) (hn : ‖n‖ = 1) (α β : ℝ)
    (hD : D + comm A B = β • n - α • j) :
    ⟪n + j, D⟫_ℝ =
      (1 + ⟪n, j⟫_ℝ) * (β - α) - ⟪n + j, comm A B⟫_ℝ := by
  apply eq_sub_iff_add_eq.mpr
  rw [← inner_add_right, hD]
  exact pairing_of_curvatures j n hj hn α β

private theorem exterior_derivative (j n A B D : H)
    (hj : ‖j‖ = 1) (hn : ‖n‖ = 1) (α β : ℝ)
    (hD : D + comm A B = β • n - α • j) :
    ⟪comm n A, B⟫_ℝ - ⟪comm n B, A⟫_ℝ + ⟪n + j, D⟫_ℝ =
      (1 + ⟪n, j⟫_ℝ) * (β - α) + ⟪n - j, comm A B⟫_ℝ := by
  rw [alternated_direction, pairing_of_difference j n A B D hj hn α β hD,
    inner_add_left, inner_sub_left]
  ring

/-- The reciprocal contributes exactly the same signed commutator as
the numerator. This is the only step requiring a nonzero denominator. -/
private theorem cancel_scalar (t δ r d e : ℝ)
    (hd : d = t * δ + r) (he : e = t * r) (ht : t ≠ 0) :
    t⁻¹ * d - (t⁻¹) ^ 2 * e = δ := by
  calc
    t⁻¹ * d - (t⁻¹) ^ 2 * e =
        (t⁻¹ * t) * δ + t⁻¹ * r - (t⁻¹ * t) * (t⁻¹ * r) := by
      rw [hd, he]
      ring
    _ = δ := by rw [inv_mul_cancel₀ ht, one_mul, one_mul, add_sub_cancel_right]

private theorem weighted_derivative (j n A B D : H)
    (hj : ‖j‖ = 1) (hn : ‖n‖ = 1) (α β : ℝ)
    (hD : D + comm A B = β • n - α • j)
    (ht : 1 + ⟪n, j⟫_ℝ ≠ 0) :
    (1 + ⟪n, j⟫_ℝ)⁻¹ *
        (⟪comm n A, B⟫_ℝ - ⟪comm n B, A⟫_ℝ + ⟪n + j, D⟫_ℝ) -
      ((1 + ⟪n, j⟫_ℝ)⁻¹) ^ 2 *
        (⟪comm n A, j⟫_ℝ * ⟪n + j, B⟫_ℝ -
          ⟪comm n B, j⟫_ℝ * ⟪n + j, A⟫_ℝ) = β - α := by
  have he :
      ⟪comm n A, j⟫_ℝ * ⟪n + j, B⟫_ℝ -
        ⟪comm n B, j⟫_ℝ * ⟪n + j, A⟫_ℝ =
          (1 + ⟪n, j⟫_ℝ) * ⟪n - j, comm A B⟫_ℝ := by
    rw [angle_coefficient j n A, angle_coefficient j n B]
    exact exterior_pair j n A B hj hn
  exact cancel_scalar _ _ _ _ _
    (exterior_derivative j n A B D hj hn α β hD) he ht

/-- A single four-vector specialization supplies the universal two-bracket
identities as well as the cancellation for unit directions. The curvature
coefficients and the alternating covariant derivative remain free. -/
theorem the_two_unit_adjoint_directions_give_the_same_exact_exterior_cancellation :
    let C := fun a b : H => adjoint (toActual a) b
    ∀ j n A B : H,
      ⟪C j n, C A B⟫_ℝ =
        4 * (⟪j, A⟫_ℝ * ⟪n, B⟫_ℝ - ⟪j, B⟫_ℝ * ⟪n, A⟫_ℝ) ∧
      C (C j n) A =
        (4 : ℝ) • (⟪j, A⟫_ℝ • n - ⟪n, A⟫_ℝ • j) ∧
      (‖j‖ = 1 → ‖n‖ = 1 →
        let c := ⟪n, j⟫_ℝ
        let u := n + j
        let v := n - j
        let w := C j n
        C w u = (4 * (1 + c)) • v ∧
        ⟪C n A, j⟫_ℝ = ⟪w, A⟫_ℝ ∧
        |⟪C n A, j⟫_ℝ| ≤ 2 * ‖A‖ ∧
        (⟪w, A⟫_ℝ * ⟪u, B⟫_ℝ - ⟪w, B⟫_ℝ * ⟪u, A⟫_ℝ =
          (1 + c) * ⟪v, C A B⟫_ℝ) ∧
        ∀ (α β : ℝ) (D : H), D + C A B = β • n - α • j →
          let db := ⟪C n A, B⟫_ℝ - ⟪C n B, A⟫_ℝ + ⟪u, D⟫_ℝ
          db = (1 + c) * (β - α) + ⟪v, C A B⟫_ℝ ∧
          (1 + c ≠ 0 →
            (1 + c)⁻¹ * db - ((1 + c)⁻¹) ^ 2 *
              (⟪C n A, j⟫_ℝ * ⟪u, B⟫_ℝ - ⟪C n B, j⟫_ℝ * ⟪u, A⟫_ℝ) =
                β - α)) := by
  intro C j n A B
  refine ⟨mixed_area j n A B, iterated j n A, ?_⟩
  intro hj hn c u v w
  refine ⟨difference_direction j n hj hn, angle_coefficient j n A,
    angle_bound j n A hj hn, exterior_pair j n A B hj hn, ?_⟩
  intro α β D hD db
  exact ⟨exterior_derivative j n A B D hj hn α β hD,
    weighted_derivative j n A B D hj hn α β hD⟩

private theorem checkedExpected :
  let C := fun a b : H => adjoint (toActual a) b
    ∀ j n A B : H,
      ⟪C j n, C A B⟫_ℝ =
        4 * (⟪j, A⟫_ℝ * ⟪n, B⟫_ℝ - ⟪j, B⟫_ℝ * ⟪n, A⟫_ℝ) ∧
      C (C j n) A =
        (4 : ℝ) • (⟪j, A⟫_ℝ • n - ⟪n, A⟫_ℝ • j) ∧
      (‖j‖ = 1 → ‖n‖ = 1 →
        let c := ⟪n, j⟫_ℝ
        let u := n + j
        let v := n - j
        let w := C j n
        C w u = (4 * (1 + c)) • v ∧
        ⟪C n A, j⟫_ℝ = ⟪w, A⟫_ℝ ∧
        |⟪C n A, j⟫_ℝ| ≤ 2 * ‖A‖ ∧
        (⟪w, A⟫_ℝ * ⟪u, B⟫_ℝ - ⟪w, B⟫_ℝ * ⟪u, A⟫_ℝ =
          (1 + c) * ⟪v, C A B⟫_ℝ) ∧
        ∀ (α β : ℝ) (D : H), D + C A B = β • n - α • j →
          let db := ⟪C n A, B⟫_ℝ - ⟪C n B, A⟫_ℝ + ⟪u, D⟫_ℝ
          db = (1 + c) * (β - α) + ⟪v, C A B⟫_ℝ ∧
          (1 + c ≠ 0 →
            (1 + c)⁻¹ * db - ((1 + c)⁻¹) ^ 2 *
              (⟪C n A, j⟫_ℝ * ⟪u, B⟫_ℝ - ⟪C n B, j⟫_ℝ * ⟪u, A⟫_ℝ) =
                β - α)) := the_two_unit_adjoint_directions_give_the_same_exact_exterior_cancellation

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoUnitAdjointDirectionsGiveTheSameExactExteriorCancellation
