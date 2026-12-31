import KnotHolonomy.ProofExecution20261113.OriginalTheSameNormalizedResidualIsAlgebraicInEveryMovingFrame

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

open OriginalTheSameNormalizedResidualIsAlgebraicInEveryMovingFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLastQuaternionRampGivesTheseSameRowsAndReturnsTheIdentity

-- Only the temporal physical direction differentiates q.
private theorem time_column
    (c : Fin 4 → ℝ) (d : ℝ) (u : Q) :
    (∑ k, c k • ((if k = 0 then d else 0) • u)) =
      (d * c 0) • u := by
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · simp [smul_smul, mul_comm (c 0)]
  · intro k _ hk
    simp [hk]
  · simp

private theorem scaled_column
    (c : Fin 4 → ℝ) (a : ℝ) (u : Fin 4 → Q) :
    (∑ k, c k • (a • u k)) = a • (∑ k, c k • u k) := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact smul_comm (c k) a (u k)

private theorem ramp_column
    (A : Q ≃ₗᵢ[ℝ] Q) (hA : A 1 = 1)
    (w : Q) (r X : Fin 4 → Q) (q d : ℝ) (c : Fin 4 → ℝ) :
    let D := fun k => (1 - q) • r k - q • X k +
      (if k = 0 then d else 0) • (1 - w)
    (∑ k, c k • A (D k)) =
      (1 - q) • (∑ k, c k • A (r k)) - q • (∑ k, c k • A (X k)) +
        (d * c 0) • (1 - A w) := by
  intro D
  have hterm (k : Fin 4) :
      c k • A (D k) =
        c k • ((1 - q) • A (r k)) - c k • (q • A (X k)) +
          c k • ((if k = 0 then d else 0) • (1 - A w)) := by
    dsimp only [D]
    rw [map_add, map_sub, map_smul, map_smul, map_smul, map_sub, hA,
      smul_add, smul_sub]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [scaled_column c (1 - q) (fun k => A (r k)),
    scaled_column c q (fun k => A (X k)), time_column c d (1 - A w)]

-- At the terminal value the physical row is -X. The projection
-- subtracts zero, and the residual sign returns X.
private theorem ramp_endpoint
    (w : Q) (r X : Fin 4 → Q) (q d : ℝ)
    (hX : ∀ k, (X k).re = 0) (hq : q = 1) (hd : d = 0) :
    let V := (1 - q) • w + q • (1 : Q)
    let D := fun k => (1 - q) • r k - q • X k +
      (if k = 0 then d else 0) • (1 - w)
    let p := ‖V‖⁻¹ • V
    let b := fun k => -((‖V‖⁻¹ • (D k - ⟪p, D k⟫_ℝ • p)) * star p)
    p = 1 ∧ b = X := by
  intro V D p b
  have hV : V = 1 := by simp [V, hq]
  have hD (k : Fin 4) : D k = -X k := by simp [D, hq, hd]
  have hp : p = 1 := by simp [p, hV]
  refine ⟨hp, ?_⟩
  funext k
  have hortho : ⟪p, D k⟫_ℝ = 0 := by
    rw [hp, hD, inner_neg_right, Quaternion.inner_def, one_mul,
      Quaternion.re_star, hX, neg_zero]
  dsimp only [b]
  rw [hortho, zero_smul, sub_zero, hD, hp, hV, norm_one,
    inv_one, one_smul, star_one, mul_one, neg_neg]

theorem the_last_quaternion_ramp_gives_these_same_rows_and_returns_the_identity :
    ∀ (s : ℝ), 0 < s →
    ∀ (M G H : Matrix (Fin 4) (Fin 4) ℝ),
    Mᵀ * M = (s ^ 2) • G → H * G = 1 →
    ∀ (A : Q ≃ₗᵢ[ℝ] Q), A 1 = 1 → (∀ x y, A (x * y) = A x * A y) →
    ∀ (w : Q) (r X : Fin 4 → Q) (q d : ℝ), (∀ k, (X k).re = 0) →
    let V := (1 - q) • w + q • (1 : Q)
    let D := fun k => (1 - q) • r k - q • X k +
      (if k = 0 then d else 0) • (1 - w)
    let p := ‖V‖⁻¹ • V
    let b := fun k => -((‖V‖⁻¹ • (D k - ⟪p, D k⟫_ℝ • p)) * star p)
    let F := (1 - q) • A w + q • (1 : Q)
    let R := fun i =>
      (1 - q) • (∑ k, M k i • A (r k)) - q • (∑ k, M k i • A (X k)) +
        (d * M 0 i) • (1 - A w)
    let P := ‖F‖⁻¹ • F
    let α := fun i => -((‖F‖⁻¹ • (R i - ⟪P, R i⟫_ℝ • P)) * star P)
    P = A p ∧
    (∀ i, α i = ∑ k, M k i • A (b k)) ∧
    (∀ z : Fin 4 → Q, (∀ i, α i = ∑ k, M k i • A (z k)) → z = b) ∧
    (q = 1 → d = 0 → p = 1 ∧ b = X) := by
  intro s hs M G H hgram hinv A hA hmul w r X q d hX V D p b F R P α
  have hF : A V = F := by
    dsimp only [V, F]
    rw [map_add, map_smul, map_smul, hA]
  have hR (i : Fin 4) : (∑ k, M k i • A (D k)) = R i :=
    ramp_column A hA w r X q d (fun k => M k i)
  obtain ⟨hp, hb, _, hu⟩ :=
    the_same_normalized_residual_is_algebraic_in_every_moving_frame
      s hs M G H hgram hinv A hA hmul 1 V D norm_one
  refine ⟨?_, ?_, ?_, ramp_endpoint w r X q d hX⟩
  · simpa only [star_one, mul_one, hF] using hp
  · simpa only [star_one, mul_one, hF, hR] using hb
  · simpa only [star_one, mul_one, hF, hR] using hu

private theorem checkedExpected :
  ∀ (s : ℝ), 0 < s →
    ∀ (M G H : Matrix (Fin 4) (Fin 4) ℝ),
    Mᵀ * M = (s ^ 2) • G → H * G = 1 →
    ∀ (A : Q ≃ₗᵢ[ℝ] Q), A 1 = 1 → (∀ x y, A (x * y) = A x * A y) →
    ∀ (w : Q) (r X : Fin 4 → Q) (q d : ℝ), (∀ k, (X k).re = 0) →
    let V := (1 - q) • w + q • (1 : Q)
    let D := fun k => (1 - q) • r k - q • X k +
      (if k = 0 then d else 0) • (1 - w)
    let p := ‖V‖⁻¹ • V
    let b := fun k => -((‖V‖⁻¹ • (D k - ⟪p, D k⟫_ℝ • p)) * star p)
    let F := (1 - q) • A w + q • (1 : Q)
    let R := fun i =>
      (1 - q) • (∑ k, M k i • A (r k)) - q • (∑ k, M k i • A (X k)) +
        (d * M 0 i) • (1 - A w)
    let P := ‖F‖⁻¹ • F
    let α := fun i => -((‖F‖⁻¹ • (R i - ⟪P, R i⟫_ℝ • P)) * star P)
    P = A p ∧
    (∀ i, α i = ∑ k, M k i • A (b k)) ∧
    (∀ z : Fin 4 → Q, (∀ i, α i = ∑ k, M k i • A (z k)) → z = b) ∧
    (q = 1 → d = 0 → p = 1 ∧ b = X) := the_last_quaternion_ramp_gives_these_same_rows_and_returns_the_identity

end KnotHolonomy.ProofExecution20261113.OriginalTheLastQuaternionRampGivesTheseSameRowsAndReturnsTheIdentity
