import KnotHolonomy.ProofExecution20261113.OriginalTheSameCartanEquationGivesTheNativeHilbertBianchiRows

noncomputable section

open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFourUnrotatedContractionsGiveExactlyTheNormalTarget

private def turn (j b : H) : H := (1 / 2 : ℝ) • adjoint (toActual j) b

private def normal (j b : H) : H := -turn j (turn j b)

private theorem matrix_injective : Function.Injective toMatrix := by
  intro a b hab
  apply toActual.injective
  apply Subtype.val_injective
  exact hab

private theorem turn_matrix (j b : H) :
    toMatrix (turn j b) =
      (1 / 2 : ℝ) • (toMatrix j * toMatrix b - toMatrix b * toMatrix j) := by
  unfold turn
  rw [map_smul, adjoint_eq_bracketCoordinates, toMatrix_bracketCoordinates]

/-- Multiplying the commutator on either side uses the same square relation.
Keeping these products separate fixes the sign of the chosen rotation. -/
private theorem products_of_turn (T B : Matrix2) (hT : T * T = -1) :
    let D := (1 / 2 : ℝ) • (T * B - B * T)
    let P := (1 / 2 : ℝ) • (B + T * B * T)
    T * D = -P ∧ D * T = P := by
  intro D P
  constructor
  · calc
      T * D = (1 / 2 : ℝ) • (T * T * B - T * B * T) := by
        unfold D
        rw [Matrix.mul_smul, mul_sub, ← mul_assoc, ← mul_assoc]
      _ = (1 / 2 : ℝ) • (-(B + T * B * T)) := by
        rw [hT, neg_one_mul, neg_add, sub_eq_add_neg]
      _ = -P := smul_neg _ _
  · calc
      D * T = (1 / 2 : ℝ) • (T * B * T - B * (T * T)) := by
        unfold D
        rw [Matrix.smul_mul, sub_mul, mul_assoc B T T]
      _ = P := by
        unfold P
        rw [hT, mul_neg_one, sub_neg_eq_add, add_comm (T * B * T)]

private theorem normal_matrix (j : H) (hj : toMatrix j * toMatrix j = -1) (b : H) :
    toMatrix (normal j b) =
      (1 / 2 : ℝ) • (toMatrix b + toMatrix j * toMatrix b * toMatrix j) := by
  obtain ⟨hL, hR⟩ := products_of_turn (toMatrix j) (toMatrix b) hj
  unfold normal
  rw [map_neg, turn_matrix, turn_matrix, hL, hR]
  rw [← smul_neg, neg_sub, sub_neg_eq_add, smul_add, ← add_smul,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]

private theorem products_of_normal (T D P : Matrix2)
    (hT : T * T = -1) (hL : T * D = -P) (hR : D * T = P) :
    T * P = D ∧ P * T = -D := by
  constructor
  · calc
      T * P = T * (-(T * D)) := by rw [hL, neg_neg]
      _ = D := by rw [mul_neg, ← mul_assoc, hT, neg_one_mul, neg_neg]
  · calc
      P * T = D * T * T := by rw [hR]
      _ = -D := by rw [mul_assoc, hT, mul_neg_one]

private theorem inverse_sqrt_two :
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- The right factor uses the opposite sign. The two mixed products
give two copies of D and the two copies of P cancel. -/
private theorem conjugate_normal (T D P : Matrix2)
    (hR : D * T = P) (hL' : T * P = D) (hR' : P * T = -D) :
    ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) + T)) * P *
      ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) - T)) = D := by
  have hexp : (1 + T) * P * (1 - T) = D + D := by
    rw [add_mul, one_mul, hL', mul_sub, mul_one, add_mul, hR', hR]
    abel
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inverse_sqrt_two, hexp]
  rw [smul_add, ← add_smul,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]

private theorem turn_normal (j b : H)
    (hL : toMatrix j * toMatrix (normal j b) = toMatrix (turn j b))
    (hR : toMatrix (normal j b) * toMatrix j = -toMatrix (turn j b)) :
    turn j (normal j b) = turn j b := by
  apply matrix_injective
  rw [turn_matrix j (normal j b), hL, hR]
  rw [sub_neg_eq_add, smul_add, ← add_smul,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]

private theorem turn_neg (j b : H) : turn j (-b) = -turn j b := by
  unfold turn
  rw [map_neg, smul_neg]

private theorem normal_identities (j b : H) (h : turn j (normal j b) = turn j b) :
    normal j (normal j b) = normal j b ∧ normal j (turn j b) = turn j b := by
  constructor
  · exact congrArg (fun x => -turn j x) h
  · calc
      normal j (turn j b) = turn j (-(turn j (turn j b))) := (turn_neg _ _).symm
      _ = turn j b := h

private theorem rotation_on_normal (j : H) (hj : toMatrix j * toMatrix j = -1) (b : H) :
    let T := toMatrix j
    let w := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + T)
    let w' := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - T)
    w * toMatrix (normal j b) * w' = toMatrix (turn j b) ∧
    normal j (normal j b) = normal j b ∧
    turn j (normal j b) = turn j b ∧
    normal j (turn j b) = turn j b := by
  intro T w w'
  have hL : T * toMatrix (turn j b) = -toMatrix (normal j b) := by
    rw [turn_matrix, normal_matrix j hj]
    exact (products_of_turn T (toMatrix b) hj).1
  have hR : toMatrix (turn j b) * T = toMatrix (normal j b) := by
    rw [turn_matrix, normal_matrix j hj]
    exact (products_of_turn T (toMatrix b) hj).2
  obtain ⟨hL', hR'⟩ := products_of_normal T _ _ hj hL hR
  have ht := turn_normal j b hL' hR'
  obtain ⟨hpp, hpt⟩ := normal_identities j b ht
  exact ⟨conjugate_normal T _ _ hR hL' hR', hpp, ht, hpt⟩

/-- The given adjoint acts linearly on the second argument. The native
Cartan skew identity supplies the corresponding first-slot formula. -/
private theorem first_scalar (j b : H) (r : ℝ) :
    adjoint (toActual (r • j)) b = r • adjoint (toActual j) b := by
  have h₁ : adjoint (toActual (r • j)) b = -adjoint (toActual b) (r • j) :=
    skew (r • j) b
  have h₂ : adjoint (toActual j) b = -adjoint (toActual b) j := skew j b
  rw [h₁, h₂, map_smul, smul_neg]

private theorem coefficient (η ξ φ t : ℝ) (hφ : φ ≠ 0) :
    φ * (η * t * (η * ξ / (4 * φ))) = η ^ 2 * ξ / 4 * t := by
  field_simp

private theorem one_coefficient (j b : H) (η ξ φ t : ℝ) (hφ : φ ≠ 0) :
    φ • adjoint (toActual ((η * t) • j)) ((η * ξ / (4 * φ)) • b) =
      (η ^ 2 * ξ / 4) • adjoint (toActual j) (t • b) := by
  calc
    _ = φ • ((η * t) • ((η * ξ / (4 * φ)) • adjoint (toActual j) b)) := by
      rw [first_scalar, map_smul]
    _ = (φ * (η * t * (η * ξ / (4 * φ)))) • adjoint (toActual j) b := by
      rw [smul_smul (η * t), smul_smul]
    _ = (η ^ 2 * ξ / 4 * t) • adjoint (toActual j) b := by
      rw [coefficient η ξ φ t hφ]
    _ = (η ^ 2 * ξ / 4) • adjoint (toActual j) (t • b) := by
      rw [map_smul, smul_smul]

section Contraction

variable {V : Type} [AddCommGroup V] [Module ℝ V]

private theorem recover_first_slot (E : Module.Basis (Fin 4) ℝ V)
    (F : V →ₗ[ℝ] V →ₗ[ℝ] H) (u v : V) :
    ∑ i, E.repr u i • F (E i) v = F u v := by
  have he := congrArg (fun x => F x v) (E.sum_repr u)
  simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply] using he

private theorem sum_ordered_terms (j : H) (E : Module.Basis (Fin 4) ℝ V)
    (F : V →ₗ[ℝ] V →ₗ[ℝ] H) (η ξ φ : ℝ) (hφ : φ ≠ 0) (u v : V) :
    (∑ i, φ • adjoint (toActual ((η * E.repr u i) • j))
      ((η * ξ / (4 * φ)) • F (E i) v)) =
      (η ^ 2 * ξ / 4) • adjoint (toActual j) (F u v) := by
  calc
    _ = ∑ i, (η ^ 2 * ξ / 4) • adjoint (toActual j) (E.repr u i • F (E i) v) := by
      apply Finset.sum_congr rfl
      intro i _
      exact one_coefficient j _ η ξ φ _ hφ
    _ = (η ^ 2 * ξ / 4) • adjoint (toActual j) (F u v) := by
      rw [← Finset.smul_sum, ← map_sum, recover_first_slot]

private theorem antisymmetric_terms (j b : H) (a : ℝ) :
    (a / 4) • adjoint (toActual j) b - (a / 4) • adjoint (toActual j) (-b) =
      a • turn j b := by
  rw [map_neg]
  unfold turn
  rw [smul_neg, sub_neg_eq_add, ← add_smul, smul_smul,
    show a / 4 + a / 4 = a * (1 / 2 : ℝ) by ring]

/-- No bracket is built into the second one-form. Both ordered terms
use the same first-slot reconstruction of F. -/
private theorem four_terms (j : H) (E : Module.Basis (Fin 4) ℝ V)
    (F : V →ₗ[ℝ] V →ₗ[ℝ] H) (hF : ∀ u v, F u v = -F v u)
    (η ξ φ : ℝ) (hφ : φ ≠ 0) (u v : V) :
    let p := fun (i : Fin 4) (x : V) => (η * E.repr x i) • j
    let z := fun (i : Fin 4) (x : V) => (η * ξ / (4 * φ)) • F (E i) x
    (∑ i, φ • (adjoint (toActual (p i u)) (z i v) -
      adjoint (toActual (p i v)) (z i u))) = (η ^ 2 * ξ) • turn j (F u v) := by
  intro p z
  calc
    _ = (∑ i, φ • adjoint (toActual (p i u)) (z i v)) -
        (∑ i, φ • adjoint (toActual (p i v)) (z i u)) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
    _ = (η ^ 2 * ξ / 4) • adjoint (toActual j) (F u v) -
        (η ^ 2 * ξ / 4) • adjoint (toActual j) (F v u) :=
      congrArg₂ (· - ·) (sum_ordered_terms j E F η ξ φ hφ u v)
        (sum_ordered_terms j E F η ξ φ hφ v u)
    _ = (η ^ 2 * ξ) • turn j (F u v) := by
      rw [hF v u]
      exact antisymmetric_terms j _ _

end Contraction

private theorem turn_sum (j : H) (r : Fin 4 → H) :
    turn j (∑ i, r i) = ∑ i, turn j (r i) := by
  unfold turn
  rw [map_sum, Finset.smul_sum]

private theorem turn_scalar (j b : H) (a : ℝ) :
    turn j (a • b) = a • turn j b := by
  unfold turn
  rw [map_smul, smul_comm]

private theorem recover_normal (j b : H) (r : Fin 4 → H) (a : ℝ)
    (h : ∑ i, r i = a • turn j b) :
    (∑ i, -turn j (r i)) = a • normal j b := by
  calc
    _ = -turn j (∑ i, r i) := by rw [turn_sum, Finset.sum_neg_distrib]
    _ = -turn j (a • turn j b) := by rw [h]
    _ = a • normal j b := by rw [turn_scalar, normal, smul_neg]

/-- The actual SU(2) normal rotation and the two contractions of the
same four unrotated pairs, with the central residual retained. -/
theorem the_four_unrotated_contractions_give_exactly_the_normal_target :
    ∀ j : H, toMatrix j * toMatrix j = -1 →
    let C := fun (a b : H) => adjoint (toActual a) b
    let K := fun b : H => (1 / 2 : ℝ) • C j b
    let Q := fun b : H => -K (K b)
    let T := toMatrix j
    let w := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + T)
    let w' := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - T)
    (∀ b : H, toMatrix (K b) = (1 / 2 : ℝ) • (T * toMatrix b - toMatrix b * T) ∧
      toMatrix (Q b) = (1 / 2 : ℝ) • (toMatrix b + T * toMatrix b * T) ∧
      w * toMatrix (Q b) * w' = toMatrix (K b) ∧
      Q (Q b) = Q b ∧ K (Q b) = K b ∧ Q (K b) = K b) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (E : Module.Basis (Fin 4) ℝ V)
      (F : V →ₗ[ℝ] V →ₗ[ℝ] H), (∀ u v, F u v = -F v u) →
    ∀ η ξ φ : ℝ, φ ≠ 0 →
    let a := η ^ 2 * ξ
    let p := fun (i : Fin 4) (v : V) => (η * E.repr v i) • j
    let z := fun (i : Fin 4) (v : V) => (η * ξ / (4 * φ)) • F (E i) v
    let R := fun (i : Fin 4) (u v : V) => φ • (C (p i u) (z i v) - C (p i v) (z i u))
    ∀ u v : V, (∑ i, R i u v) = a • K (F u v) ∧
      (∑ i, -K (R i u v)) = a • Q (F u v) ∧
      a • F u v - (∑ i, -K (R i u v)) = a • (F u v - Q (F u v)) := by
  intro j hj C K Q T w w'
  constructor
  · intro b
    exact ⟨turn_matrix j b, normal_matrix j hj b, rotation_on_normal j hj b⟩
  · intro V _ _ E F hF η ξ φ hφ a p z R u v
    have hK : (∑ i, R i u v) = a • K (F u v) :=
      four_terms j E F hF η ξ φ hφ u v
    have hQ : (∑ i, -K (R i u v)) = a • Q (F u v) :=
      recover_normal j (F u v) (fun i => R i u v) a hK
    refine ⟨hK, hQ, ?_⟩
    rw [hQ, smul_sub]

private theorem checkedExpected :
  ∀ j : H, toMatrix j * toMatrix j = -1 →
    let C := fun (a b : H) => adjoint (toActual a) b
    let K := fun b : H => (1 / 2 : ℝ) • C j b
    let Q := fun b : H => -K (K b)
    let T := toMatrix j
    let w := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) + T)
    let w' := (Real.sqrt 2)⁻¹ • ((1 : Matrix2) - T)
    (∀ b : H, toMatrix (K b) = (1 / 2 : ℝ) • (T * toMatrix b - toMatrix b * T) ∧
      toMatrix (Q b) = (1 / 2 : ℝ) • (toMatrix b + T * toMatrix b * T) ∧
      w * toMatrix (Q b) * w' = toMatrix (K b) ∧
      Q (Q b) = Q b ∧ K (Q b) = K b ∧ Q (K b) = K b) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (E : Module.Basis (Fin 4) ℝ V)
      (F : V →ₗ[ℝ] V →ₗ[ℝ] H), (∀ u v, F u v = -F v u) →
    ∀ η ξ φ : ℝ, φ ≠ 0 →
    let a := η ^ 2 * ξ
    let p := fun (i : Fin 4) (v : V) => (η * E.repr v i) • j
    let z := fun (i : Fin 4) (v : V) => (η * ξ / (4 * φ)) • F (E i) v
    let R := fun (i : Fin 4) (u v : V) => φ • (C (p i u) (z i v) - C (p i v) (z i u))
    ∀ u v : V, (∑ i, R i u v) = a • K (F u v) ∧
      (∑ i, -K (R i u v)) = a • Q (F u v) ∧
      a • F u v - (∑ i, -K (R i u v)) = a • (F u v - Q (F u v)) := the_four_unrotated_contractions_give_exactly_the_normal_target

end KnotHolonomy.ProofExecution20261113.OriginalTheFourUnrotatedContractionsGiveExactlyTheNormalTarget
