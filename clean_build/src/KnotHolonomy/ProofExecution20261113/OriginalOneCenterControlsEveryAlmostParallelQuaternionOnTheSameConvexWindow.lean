import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 50000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter
open scoped _root_.Topology InnerProductSpace
open KnotHolonomy.ProofExecution20261113
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Q" => Quaternion ℝ
open private skew_left skew_right from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCenterControlsEveryAlmostParallelQuaternionOnTheSameConvexWindow

/- The two skew identities are used on the same difference vector.
   In particular neither the derivative nor a norm bound of the
   connection enters this estimate. -/
private theorem radial_left
    (b q : Q) (hb : b.re = 0) :
    ⟪q, b * q⟫_ℝ = 0 := by
  have h := skew_left b q q hb
  rw [← real_inner_comm (b * q) q] at h
  linarith only [h]

private theorem radial_right
    (b q : Q) (hb : b.re = 0) :
    ⟪q, q * b⟫_ℝ = 0 := by
  have h := skew_right b q q hb
  rw [← real_inner_comm (q * b) q] at h
  linarith only [h]

/- First subtract the covariant derivatives. The order of factors on
   the right matters even when both coefficients are the same. -/
private theorem difference_identity
    (b p q u v : Q) :
    (u + b * p - p * b) - (v + b * q - q * b) =
      (u - v) + b * (p - q) - (p - q) * b := by
  rw [mul_sub, sub_mul]
  abel

private theorem radial_difference
    (b p q u v : Q) (hb : b.re = 0) :
    ⟪p - q, u - v⟫_ℝ =
      ⟪p - q, (u + b * p - p * b) - (v + b * q - q * b)⟫_ℝ := by
  simp only [difference_identity, inner_sub_right, inner_add_right,
    radial_left b (p - q) hb, radial_right b (p - q) hb,
    add_zero, sub_zero]

/- Keep the constants separate until the last step. The factor 2 comes
   from differentiating the square and the factor 6 from the diameter
   of the radius-three ball. -/
private theorem radial_estimate
    (p q r s : Q) (a b : ℝ)
    (hp : ‖p‖ ≤ 3) (hq : ‖q‖ ≤ 3)
    (hr : ‖r‖ ≤ a) (hs : ‖s‖ ≤ b) :
    ‖2 * ⟪p - q, r - s⟫_ℝ‖ ≤ 12 * (a + b) := by
  have hdiam : ‖p - q‖ ≤ 6 := by
    calc
      ‖p - q‖ ≤ ‖p‖ + ‖q‖ := norm_sub_le _ _
      _ ≤ 3 + 3 := add_le_add hp hq
      _ = 6 := by norm_num
  have hres : ‖r - s‖ ≤ a + b :=
    (norm_sub_le _ _).trans (add_le_add hr hs)
  have hinner : |⟪p - q, r - s⟫_ℝ| ≤ 6 * (a + b) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul hdiam hres (norm_nonneg _) (by norm_num)
  calc
    ‖2 * ⟪p - q, r - s⟫_ℝ‖ = 2 * |⟪p - q, r - s⟫_ℝ| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * (6 * (a + b)) :=
      mul_le_mul_of_nonneg_left hinner (by norm_num)
    _ = 12 * (a + b) := by ring

/- The derivative here is ambient even at a boundary point of U.
   This also covers a window contained in a proper affine subspace. -/
private theorem square_has_derivative
    (F G : E4 → Q) (x : E4)
    (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    HasFDerivAt (fun z => ‖F z - G z‖ ^ 2)
      (2 • (innerSL ℝ (F x - G x)).comp
        (fderiv ℝ F x - fderiv ℝ G x)) x := by
  exact (hF.hasFDerivAt.sub hG.hasFDerivAt).norm_sq

private theorem square_on_vector
    (F G : E4 → Q) (x v : E4)
    (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ (fun z => ‖F z - G z‖ ^ 2) x v =
      2 * ⟪F x - G x, fderiv ℝ F x v - fderiv ℝ G x v⟫_ℝ := by
  rw [(square_has_derivative F G x hF hG).fderiv]
  simp only [two_smul, add_apply, ContinuousLinearMap.comp_apply,
    sub_apply, innerSL_apply_apply, two_mul]

/- Apply the skew cancellation before estimating either derivative.
   The two plain derivatives need not be small individually. -/
private theorem square_on_covariant_vector
    (F G : E4 → Q) (x v : E4) (u : Q)
    (hu : u.re = 0)
    (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ (fun z => ‖F z - G z‖ ^ 2) x v =
      2 * ⟪F x - G x,
        (fderiv ℝ F x v + u * F x - F x * u) -
        (fderiv ℝ G x v + u * G x - G x * u)⟫_ℝ := by
  rw [square_on_vector F G x v hF hG,
    radial_difference u (F x) (G x) _ _ hu]

private theorem column_bound
    (F G : E4 → Q) (x : E4) (i : Fin 4) (u : Q) (a b : ℝ)
    (hu : u.re = 0)
    (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x)
    (hp : ‖F x‖ ≤ 3) (hq : ‖G x‖ ≤ 3)
    (hr : ‖fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)) +
      u * F x - F x * u‖ ≤ a)
    (hs : ‖fderiv ℝ G x (EuclideanSpace.single i (1 : ℝ)) +
      u * G x - G x * u‖ ≤ b) :
    ‖fderiv ℝ (fun z => ‖F z - G z‖ ^ 2) x
      (EuclideanSpace.single i (1 : ℝ))‖ ≤ 12 * (a + b) := by
  rw [square_on_covariant_vector F G x _ u hu hF hG]
  exact radial_estimate (F x) (G x) _ _ a b hp hq hr hs

/- Reconstruct an arbitrary vector in the physical Euclidean space.
   We use the standard orthonormal basis, not a product supremum norm. -/
private theorem physical_expansion (v : E4) :
    ∑ i : Fin 4, v i • EuclideanSpace.single i (1 : ℝ) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem evaluate_expansion
    (L : E4 →L[ℝ] ℝ) (v : E4) :
    L v = ∑ i : Fin 4, v i • L (EuclideanSpace.single i (1 : ℝ)) := by
  calc
    L v = L (∑ i : Fin 4, v i • EuclideanSpace.single i (1 : ℝ)) :=
      congrArg L (physical_expansion v).symm
    _ = _ := by rw [map_sum]; simp only [map_smul]

private theorem single_term_bound
    (L : E4 →L[ℝ] ℝ) (v : E4) (i : Fin 4) (K : ℝ)
    (hcol : ‖L (EuclideanSpace.single i (1 : ℝ))‖ ≤ K) :
    ‖v i • L (EuclideanSpace.single i (1 : ℝ))‖ ≤ K * ‖v‖ := by
  calc
    ‖v i • L (EuclideanSpace.single i (1 : ℝ))‖ =
        ‖v i‖ * ‖L (EuclideanSpace.single i (1 : ℝ))‖ := norm_smul _ _
    _ ≤ ‖v‖ * K :=
      mul_le_mul (PiLp.norm_apply_le v i) hcol (norm_nonneg _) (norm_nonneg _)
    _ = K * ‖v‖ := mul_comm _ _

private theorem four_term_bound
    (L : E4 →L[ℝ] ℝ) (v : E4) (K : ℝ)
    (hcol : ∀ i : Fin 4, ‖L (EuclideanSpace.single i (1 : ℝ))‖ ≤ K) :
    ‖L v‖ ≤ (4 * K) * ‖v‖ := by
  calc
    ‖L v‖ = ‖∑ i : Fin 4, v i • L (EuclideanSpace.single i (1 : ℝ))‖ :=
      congrArg (fun t : ℝ => ‖t‖) (evaluate_expansion L v)
    _ ≤ ∑ i : Fin 4, ‖v i • L (EuclideanSpace.single i (1 : ℝ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, K * ‖v‖ :=
      Finset.sum_le_sum fun i _ => single_term_bound L v i K (hcol i)
    _ = (4 * K) * ‖v‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

private theorem differential_bound
    (L : E4 →L[ℝ] ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcol : ∀ i : Fin 4,
      ‖L (EuclideanSpace.single i (1 : ℝ))‖ ≤ 12 * (a + b)) :
    ‖L‖ ≤ 48 * (a + b) := by
  have hK : 0 ≤ 48 * (a + b) :=
    mul_nonneg (by norm_num) (add_nonneg ha hb)
  apply L.opNorm_le_bound hK
  intro v
  calc
    ‖L v‖ ≤ (4 * (12 * (a + b))) * ‖v‖ :=
      four_term_bound L v (12 * (a + b)) hcol
    _ = 48 * (a + b) * ‖v‖ := by ring

/- This step uses convexity only. In particular, no assumption on
   differentiability outside the window occurs in the mean value bound. -/
private theorem compare_square
    (U : Set E4) (hU : Convex ℝ U)
    (F G : E4 → Q) (K : ℝ)
    (hd : ∀ x ∈ U, DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ G x)
    (hL : ∀ x ∈ U,
      ‖fderiv ℝ (fun z => ‖F z - G z‖ ^ 2) x‖ ≤ K)
    (c x : E4) (hc : c ∈ U) (hx : x ∈ U) :
    |‖F x - G x‖ ^ 2 - ‖F c - G c‖ ^ 2| ≤ K * ‖x - c‖ := by
  have hs : ∀ z ∈ U, DifferentiableAt ℝ (fun y => ‖F y - G y‖ ^ 2) z := by
    intro z hz
    obtain ⟨hF, hG⟩ := hd z hz
    exact (square_has_derivative F G z hF hG).differentiableAt
  rw [← Real.norm_eq_abs]
  exact hU.norm_image_sub_le_of_norm_fderiv_le hs hL hc hx

theorem oneCenterEstimate :
∀ (U : Set E4), Convex ℝ U → ∀ c ∈ U, ∀ D : ℝ, 0 ≤ D →
  (∀ x ∈ U, ‖x - c‖ ≤ D) → ∀ B : Fin 4 → E4 → Q,
  (∀ i x, x ∈ U → (B i x).re = 0) →
  let d := fun (i : Fin 4) (f : E4 → Q) (x : E4) =>
    fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))
  let R := fun (i : Fin 4) (f : E4 → Q) (x : E4) =>
    d i f x + B i x * f x - f x * B i x
  ∀ (F G : E4 → Q) (a b : ℝ), 0 ≤ a → 0 ≤ b →
    (∀ x ∈ U, DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ G x ∧
      ‖F x‖ ≤ 3 ∧ ‖G x‖ ≤ 3 ∧ ∀ i, ‖R i F x‖ ≤ a ∧ ‖R i G x‖ ≤ b) →
    (∀ x ∈ U, ∀ i : Fin 4, ‖fderiv ℝ (fun z => ‖F z - G z‖ ^ 2) x
      (EuclideanSpace.single i (1 : ℝ))‖ ≤ 12 * (a + b)) ∧
    (∀ x ∈ U, ‖fderiv ℝ (fun z => ‖F z - G z‖ ^ 2) x‖ ≤ 48 * (a + b)) ∧
    (∀ x ∈ U, |‖F x - G x‖ ^ 2 - ‖F c - G c‖ ^ 2| ≤ 48 * (a + b) * D) := by
  intro U hU c hc D _hD hrad B hB d R F G a b ha hb hFG
  have hcolumns :
      ∀ x ∈ U, ∀ i : Fin 4, ‖fderiv ℝ (fun z => ‖F z - G z‖ ^ 2) x
        (EuclideanSpace.single i (1 : ℝ))‖ ≤ 12 * (a + b) := by
    intro x hx i
    obtain ⟨hF, hG, hp, hq, hres⟩ := hFG x hx
    obtain ⟨hr, hs⟩ := hres i
    exact column_bound F G x i (B i x) a b (hB i x hx)
      hF hG hp hq hr hs
  have hoperator :
      ∀ x ∈ U, ‖fderiv ℝ (fun z => ‖F z - G z‖ ^ 2) x‖ ≤ 48 * (a + b) := by
    intro x hx
    exact differential_bound _ a b ha hb (hcolumns x hx)
  refine ⟨hcolumns, hoperator, ?_⟩
  intro x hx
  have hd : ∀ z ∈ U, DifferentiableAt ℝ F z ∧ DifferentiableAt ℝ G z :=
    fun z hz => ⟨(hFG z hz).1, (hFG z hz).2.1⟩
  calc
    |‖F x - G x‖ ^ 2 - ‖F c - G c‖ ^ 2| ≤ 48 * (a + b) * ‖x - c‖ :=
      compare_square U hU F G (48 * (a + b)) hd hoperator c x hc hx
    _ ≤ 48 * (a + b) * D :=
      mul_le_mul_of_nonneg_left (hrad x hx)
        (mul_nonneg (by norm_num) (add_nonneg ha hb))

private theorem checkedExpected :
  ∀ (U : Set E4), Convex ℝ U → ∀ c ∈ U, ∀ D : ℝ, 0 ≤ D →
  (∀ x ∈ U, ‖x - c‖ ≤ D) → ∀ B : Fin 4 → E4 → Q,
  (∀ i x, x ∈ U → (B i x).re = 0) →
  let d := fun (i : Fin 4) (f : E4 → Q) (x : E4) =>
    fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))
  let R := fun (i : Fin 4) (f : E4 → Q) (x : E4) =>
    d i f x + B i x * f x - f x * B i x
  ∀ (F G : E4 → Q) (a b : ℝ), 0 ≤ a → 0 ≤ b →
    (∀ x ∈ U, DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ G x ∧
      ‖F x‖ ≤ 3 ∧ ‖G x‖ ≤ 3 ∧ ∀ i, ‖R i F x‖ ≤ a ∧ ‖R i G x‖ ≤ b) →
    (∀ x ∈ U, ∀ i : Fin 4, ‖fderiv ℝ (fun z => ‖F z - G z‖ ^ 2) x
      (EuclideanSpace.single i (1 : ℝ))‖ ≤ 12 * (a + b)) ∧
    (∀ x ∈ U, ‖fderiv ℝ (fun z => ‖F z - G z‖ ^ 2) x‖ ≤ 48 * (a + b)) ∧
    (∀ x ∈ U, |‖F x - G x‖ ^ 2 - ‖F c - G c‖ ^ 2| ≤ 48 * (a + b) * D) := oneCenterEstimate

end KnotHolonomy.ProofExecution20261113.OriginalOneCenterControlsEveryAlmostParallelQuaternionOnTheSameConvexWindow
