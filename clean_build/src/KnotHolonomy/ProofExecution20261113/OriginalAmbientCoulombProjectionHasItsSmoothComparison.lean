import KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombCocycleHasItsAmbientProjection
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

noncomputable section
open Set Filter Matrix
open scoped _root_.Topology ContDiff BigOperators Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalAmbientCoulombProjectionHasItsSmoothComparison

universe u v

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (AmbientMatrix FrameColumn ambientQuaternionic SupportedCutoffs ActualCocycle
   actualWeight actualColumn localProjection deckBlocks)

def jMatrix {I : Type u} [DecidableEq I] : AmbientMatrix I :=
  fun a b => if a.1 ≠ b.1 then 0 else if a.2 = 0 ∧ b.2 = 1 then -1
    else if a.2 = 1 ∧ b.2 = 0 then 1 else 0

def quaternionicConj {I : Type u} [DecidableEq I] [Fintype I]
    (A : AmbientMatrix I) : AmbientMatrix I :=
  jMatrix * A.map star * (jMatrix (I := I))ᴴ

def equivariantHermitianPart {I : Type u} [DecidableEq I] [Fintype I]
    (A : AmbientMatrix I) : AmbientMatrix I :=
  (1 / 4 : ℝ) • (A + Aᴴ + quaternionicConj A + quaternionicConj Aᴴ)

def NativeDeckLaw {I : Type u} {Γ : Type v}
    [Fintype I] [DecidableEq I] [Group Γ]
    (D : Γ → E4 → E4) (B : Γ → AmbientMatrix I) : Prop :=
  (∀ g, ContDiff ℝ ∞ (D g)) ∧
  (∀ g h x, D (g * h) x = D g (D h x)) ∧ (∀ x, D 1 x = x) ∧
  (∀ g, (B g)ᴴ * B g = 1 ∧ B g * (B g)ᴴ = 1 ∧ quaternionicConj (B g) = B g) ∧
  (∀ g h, B (g * h) = B g * B h) ∧ B 1 = 1

def covariantAverage {I : Type u} {Γ : Type v}
    [Fintype I] [DecidableEq I] [Group Γ] [Fintype Γ]
    (D : Γ → E4 → E4) (B : Γ → AmbientMatrix I) (S : E4 → AmbientMatrix I)
    (x : E4) : AmbientMatrix I :=
  (Fintype.card Γ : ℝ)⁻¹ • ∑ g : Γ, (B g)ᴴ * S (D g x) * B g

def ExpectedActualQuaternionicMatrixReadsItsAmbientAction : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I],
    let J := jMatrix (I := I)
    Jᴴ * J = 1 ∧ J * Jᴴ = 1 ∧ J * J = -1 ∧
    (∀ z : (I × Fin 2) → ℂ, J.mulVec (fun i => star (z i)) = ambientQuaternionic z)

def ExpectedActualQuaternionicConjugationIsItsRealIsometricInvolution : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I],
    Continuous (quaternionicConj (I := I)) ∧
    (∀ A : AmbientMatrix I, quaternionicConj (quaternionicConj A) = A ∧ ‖quaternionicConj A‖ = ‖A‖ ∧
      quaternionicConj Aᴴ = (quaternionicConj A)ᴴ) ∧
    (∀ A B : AmbientMatrix I,
      quaternionicConj (A + B) = quaternionicConj A + quaternionicConj B ∧
      quaternionicConj (A * B) = quaternionicConj A * quaternionicConj B) ∧
    (∀ (r : ℝ) (A : AmbientMatrix I), quaternionicConj (r • A) = r • quaternionicConj A) ∧
    (∀ A : AmbientMatrix I, quaternionicConj A = A ↔
      ∀ z : (I × Fin 2) → ℂ,
        A.mulVec (ambientQuaternionic z) = ambientQuaternionic (A.mulVec z))

def ExpectedActualHermitianQuaternionicAverageFixesItsSameSubspace : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (A P : AmbientMatrix I),
    let S := equivariantHermitianPart A
    Sᴴ = S ∧ quaternionicConj S = S ∧
    (Pᴴ = P → quaternionicConj P = P →
      equivariantHermitianPart P = P ∧ ‖S - P‖ ≤ ‖A - P‖) ∧
    (∀ f : E4 → AmbientMatrix I, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ (fun x => equivariantHermitianPart (f x)))

def ExpectedActualDeckAverageGivesTheSameSmoothEquivariance : Prop :=
  ∀ (I : Type u) (Γ : Type v) [Fintype I] [DecidableEq I] [Group Γ] [Fintype Γ]
    (D : Γ → E4 → E4) (B : Γ → AmbientMatrix I) (S : E4 → AmbientMatrix I),
    NativeDeckLaw D B →
    (∀ g x, covariantAverage D B S (D g x) =
      B g * covariantAverage D B S x * (B g)ᴴ) ∧
    (ContDiff ℝ ∞ S → ContDiff ℝ ∞ (covariantAverage D B S)) ∧
    ((∀ x, (S x)ᴴ = S x ∧ quaternionicConj (S x) = S x) →
      ∀ x, (covariantAverage D B S x)ᴴ = covariantAverage D B S x ∧
        quaternionicConj (covariantAverage D B S x) = covariantAverage D B S x)

def ExpectedActualDeckAverageKeepsTheSameOperatorError : Prop :=
  ∀ (I : Type u) (Γ : Type v) [Fintype I] [DecidableEq I] [Group Γ] [Fintype Γ]
    (D : Γ → E4 → E4) (B : Γ → AmbientMatrix I) (K : Set E4)
    (P S : E4 → AmbientMatrix I) (δ : ℝ),
    NativeDeckLaw D B → (∀ g, MapsTo (D g) K K) →
    (∀ g x, x ∈ K → P (D g x) = B g * P x * (B g)ᴴ) →
    (∀ x ∈ K, ‖S x - P x‖ ≤ δ) →
    (∀ x ∈ K, covariantAverage D B P x = P x) ∧
    ∀ x ∈ K, ‖covariantAverage D B S x - P x‖ ≤ δ

def ExpectedActualContinuousProjectionHasItsSameSmoothAmbientApproximation : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (K U : Set E4)
    (P : E4 → AmbientMatrix I) (ε : ℝ),
    IsCompact K → IsOpen U → K ⊆ U → ContinuousOn P U → 0 < ε →
    ∃ S : E4 → AmbientMatrix I, ContDiff ℝ ∞ S ∧ (∀ x ∈ K, ‖S x - P x‖ < ε)

def ExpectedActualNativeProjectionHasItsSmoothDeckHermitianApproximation : Prop :=
  ∀ (I : Type u) (Γ : Type v) [Fintype I] [DecidableEq I] [Group Γ] [Fintype Γ]
    (D : Γ → E4 → E4) (B : Γ → AmbientMatrix I) (K U : Set E4)
    (P : E4 → AmbientMatrix I) (ε : ℝ),
    NativeDeckLaw D B → IsCompact K → IsOpen U → K ⊆ U → (∀ g, MapsTo (D g) K K) →
    ContinuousOn P U → (∀ x ∈ K, (P x)ᴴ = P x ∧ quaternionicConj (P x) = P x) →
    (∀ g x, x ∈ K → P (D g x) = B g * P x * (B g)ᴴ) → 0 < ε →
    ∃ S : E4 → AmbientMatrix I,
      ContDiff ℝ ∞ S ∧ (∀ x, (S x)ᴴ = S x ∧ quaternionicConj (S x) = S x) ∧
      (∀ g x, S (D g x) = B g * S x * (B g)ᴴ) ∧ (∀ x ∈ K, ‖S x - P x‖ < ε)

def ExpectedActualNearProjectionHasItsExactSpectralBuffer : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P S : AmbientMatrix I),
    let W : AmbientMatrix I := (2 : ℝ) • P - 1
    let B : AmbientMatrix I := (2 : ℝ) • S - 1
    let Z := B * B - 1
    Pᴴ = P → P * P = P → Sᴴ = S → ‖S - P‖ < (1 / 16 : ℝ) →
    Wᴴ = W ∧ W * W = 1 ∧ ‖W‖ ≤ 1 ∧ Bᴴ = B ∧ Zᴴ = Z ∧
    ‖B - W‖ < (1 / 8 : ℝ) ∧ ‖B‖ < (9 / 8 : ℝ) ∧ ‖Z‖ < (17 / 64 : ℝ)

def ExpectedActualSignFormulaKeepsTheExactNearbyProjection : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P S C : AmbientMatrix I),
    let B : AmbientMatrix I := (2 : ℝ) • S - 1
    let Q : AmbientMatrix I := (1 / 2 : ℝ) • (1 + B * C)
    Pᴴ = P → P * P = P → Sᴴ = S → ‖S - P‖ < (1 / 16 : ℝ) →
    Cᴴ = C → C * B = B * C → (B * B) * (C * C) = 1 → ‖C - 1‖ < (1 / 4 : ℝ) →
    Qᴴ = Q ∧ Q * Q = Q ∧ ‖Q - P‖ < 1 ∧
    ((quaternionicConj S = S ∧ quaternionicConj C = C) → quaternionicConj Q = Q)

def ExpectedActualPolarDenominatorHasItsSameSummandsAndBuffer : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P Q : AmbientMatrix I),
    let D := 1 + P * (Q - P) * P
    Pᴴ = P → P * P = P → Qᴴ = Q → Q * Q = Q →
    Dᴴ = D ∧ D * P = P * D ∧ D = P * Q * P + (1 - P) ∧
    ‖D - 1‖ ≤ ‖Q - P‖ ∧
    ((quaternionicConj P = P ∧ quaternionicConj Q = Q) → quaternionicConj D = D)

def ExpectedActualPolarComparisonUsesTheSameOriginalImage : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P Q R : AmbientMatrix I),
    let D := P * Q * P + (1 - P)
    let V := Q * P * R
    Pᴴ = P → P * P = P → Qᴴ = Q → Q * Q = Q → ‖Q - P‖ < 1 →
    Rᴴ = R → R * P = P * R → R * D * R = 1 →
    Vᴴ * V = P ∧ V * Vᴴ = Q ∧ Q * V = V ∧ V * P = V ∧
    ((quaternionicConj P = P ∧ quaternionicConj Q = Q ∧ quaternionicConj R = R) →
      quaternionicConj V = V)

def ExpectedActualCoulombCocycleGetsItsOwnNearSmoothProjectionInput : Prop :=
  ∀ (I : Type u) (Γ : Type v) [Fintype I] [DecidableEq I] [Group Γ] [Fintype Γ]
    (D : Γ → E4 → E4) (p : Γ → Equiv.Perm I) (w : Γ → I → SU2)
    (O : I → Set E4) (K U : Set E4) (η : I → E4 → ℝ) (h : I → I → E4 → SU2),
    let B := fun g : Γ => deckBlocks (p g) (fun i (_ : E4) => w g i) (0 : E4)
    NativeDeckLaw D B → IsCompact K → IsOpen U → K ⊆ U → U ⊆ ⋃ i, O i →
    (∀ i, IsOpen (O i)) → (∀ g, MapsTo (D g) U U ∧ MapsTo (D g) K K) →
    (∀ g i, MapsTo (D g) (O i) (O (p g i))) →
    (∀ i, ContDiff ℝ ∞ (η i)) → SupportedCutoffs O η → (∀ x ∈ U, ∃ i, 0 < η i x) →
    (∀ g i x, actualWeight η (p g i) (D g x) = actualWeight η i x) →
    ActualCocycle O h → (∀ i j, ContinuousOn (fun x => (h i j x : Matrix2)) (O i ∩ O j)) →
    (∀ g i j x, x ∈ O i → x ∈ O j →
      h (p g i) (p g j) (D g x) = w g i * h i j x * (w g j)⁻¹) →
    ∃ P S : E4 → AmbientMatrix I,
      ContinuousOn P U ∧ (∀ i x, x ∈ U → x ∈ O i → P x = localProjection η h i x) ∧
      (∀ x ∈ U, (P x)ᴴ = P x ∧ P x * P x = P x ∧ quaternionicConj (P x) = P x) ∧
      (∀ g x, x ∈ U → P (D g x) = B g * P x * (B g)ᴴ) ∧
      ContDiff ℝ ∞ S ∧ (∀ x, (S x)ᴴ = S x ∧ quaternionicConj (S x) = S x) ∧
      (∀ g x, S (D g x) = B g * S x * (B g)ᴴ) ∧
      (∀ x ∈ K, ‖S x - P x‖ < (1 / 16 : ℝ))

/-! ### The real quaternionic action in the original block coordinates -/

private def fiberJ : Matrix2 := !![0, -1; 1, 0]

private theorem j_entry {I : Type u} [DecidableEq I] (i k : I) (a b : Fin 2) :
    jMatrix (i,a) (k,b) = if i = k then fiberJ a b else 0 := by
  by_cases h : i = k
  · subst k
    fin_cases a <;> fin_cases b <;> simp [jMatrix, fiberJ]
  · simp [jMatrix, h]

private theorem j_adjoint {I : Type u} [DecidableEq I] :
    (jMatrix (I := I))ᴴ = -jMatrix := by
  ext ⟨i,a⟩ ⟨k,b⟩
  by_cases h : i = k
  · subst k
    fin_cases a <;> fin_cases b <;> simp [Matrix.conjTranspose_apply, j_entry, fiberJ]
  · have hk : k ≠ i := Ne.symm h
    simp [Matrix.conjTranspose_apply, j_entry, h, hk]

private theorem j_square {I : Type u} [Fintype I] [DecidableEq I] :
    (jMatrix (I := I)) * jMatrix = -1 := by
  have hf : fiberJ * fiberJ = -1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [fiberJ, Matrix.mul_apply, Fin.sum_univ_two]
  ext ⟨i,a⟩ ⟨k,b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, j_entry]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = k
    · subst k
      have hval := congrFun (congrFun hf a) b
      simpa [Matrix.mul_apply, Matrix.one_apply] using hval
    · simp [h]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem j_map_star {I : Type u} [DecidableEq I] :
    (jMatrix (I := I)).map star = jMatrix := by
  ext ⟨i,a⟩ ⟨k,b⟩
  by_cases h : i = k
  · subst k
    fin_cases a <;> fin_cases b <;> simp [j_entry, fiberJ]
  · simp [j_entry, h]

theorem the_actual_quaternionic_matrix_reads_its_ambient_action :
    ExpectedActualQuaternionicMatrixReadsItsAmbientAction.{u} := by
  intro I _ _ J
  change jMatrixᴴ * jMatrix = (1 : AmbientMatrix I) ∧
    jMatrix * jMatrixᴴ = 1 ∧ jMatrix * jMatrix = -1 ∧ _
  refine ⟨?_, ?_, j_square, ?_⟩
  · rw [j_adjoint, neg_mul, j_square, neg_neg]
  · rw [j_adjoint, mul_neg, j_square, neg_neg]
  · intro z
    change (jMatrix (I := I)).mulVec (fun i => star (z i)) = ambientQuaternionic z
    ext ⟨i,a⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, j_entry]
    rw [Finset.sum_eq_single i]
    · fin_cases a <;> simp [fiberJ, Fin.sum_univ_two, ambientQuaternionic,
        OriginalFiniteCoulombCocycleHasItsAmbientProjection.fiberQuaternionic]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

private theorem norm_idempotent_le_one {I : Type u} [Fintype I] [DecidableEq I]
    (A : AmbientMatrix I) (hA : Aᴴ = A) (hAA : A * A = A) : ‖A‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hA, hAA] at h
  by_contra! hn
  nlinarith [mul_pos (zero_lt_one.trans hn) (sub_pos.2 hn)]

private theorem norm_unitary_le_one {I : Type u} [Fintype I] [DecidableEq I]
    (A : AmbientMatrix I) (hA : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hA] at h
  have h1 : ‖(1 : AmbientMatrix I)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  by_contra! hn
  nlinarith [mul_pos (zero_lt_one.trans hn) (sub_pos.2 hn)]

private theorem unitary_sandwich {I : Type u} [Fintype I] [DecidableEq I]
    (U A : AmbientMatrix I) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) :
    ‖U * A * Uᴴ‖ = ‖A‖ := by
  have bound (V X : AmbientMatrix I) (hv : Vᴴ * V = 1) : ‖V * X * Vᴴ‖ ≤ ‖X‖ := by
    have hV := norm_unitary_le_one V hv
    calc
      ‖V * X * Vᴴ‖ ≤ (‖V‖ * ‖X‖) * ‖Vᴴ‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖X‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        calc
          ‖V‖ * ‖X‖ * ‖V‖ ≤ (1 * ‖X‖) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hV (norm_nonneg _)) hV (norm_nonneg _)
              (by positivity)
          _ = _ := by simp
  have hrev : Uᴴ * (U * A * Uᴴ) * U = A := by
    calc
      _ = (Uᴴ * U) * A * (Uᴴ * U) := by simp only [mul_assoc]
      _ = A := by rw [hU, one_mul, mul_one]
  have hinv := bound Uᴴ (U * A * Uᴴ) (by simpa only [Matrix.conjTranspose_conjTranspose] using hU')
  rw [Matrix.conjTranspose_conjTranspose, hrev] at hinv
  exact le_antisymm (bound U A hU) hinv

private theorem entry_star_adj {I : Type u} (A : AmbientMatrix I) :
    (Aᴴ).map star = (A.map star)ᴴ := by
  ext i j
  rfl

private theorem entry_star_mul {I : Type u} [Fintype I] (A B : AmbientMatrix I) :
    (A * B).map star = A.map star * B.map star :=
  Matrix.map_mul (f := starRingEnd ℂ)

private theorem entry_star_mulVec {I : Type u} [Fintype I] (A : AmbientMatrix I)
    (z : I × Fin 2 → ℂ) :
    (A.map star).mulVec (fun i => star (z i)) = fun i => star (A.mulVec z i) :=
  by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← starRingEnd_apply, map_sum, map_mul]

private theorem entry_star_opNorm {I : Type u} [Fintype I] [DecidableEq I] (A : AmbientMatrix I) :
    ‖A.map star‖ = ‖A‖ := by
  let conjVec (z : EuclideanSpace ℂ (I × Fin 2)) : EuclideanSpace ℂ (I × Fin 2) :=
    WithLp.toLp 2 (fun i => star (z.ofLp i))
  have hnorm (z : EuclideanSpace ℂ (I × Fin 2)) : ‖conjVec z‖ = ‖z‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp [conjVec]
  have hf (M : AmbientMatrix I) (z : EuclideanSpace ℂ (I × Fin 2)) :
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I × Fin 2) (M.map star) z = conjVec (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I × Fin 2) M (conjVec z)) := by
    apply WithLp.ofLp_injective 2
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I × Fin 2) (M.map star) z).ofLp =
      (fun i => star ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I × Fin 2) M (conjVec z)).ofLp i))
    simp only [Matrix.ofLp_toEuclideanCLM, conjVec, ← entry_star_mulVec, star_star]
  have hle (M : AmbientMatrix I) : ‖M.map star‖ ≤ ‖M‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    rw [hf, hnorm, ← hnorm z]
    exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I × Fin 2) M).le_opNorm (conjVec z)
  have htwo : (A.map star).map star = A := by
    ext i j
    simp
  have hinv := hle (A.map star)
  rw [htwo] at hinv
  exact le_antisymm (hle A) hinv

private theorem quaternionic_add {I : Type u} [Fintype I] [DecidableEq I]
    (A B : AmbientMatrix I) :
    quaternionicConj (A + B) = quaternionicConj A + quaternionicConj B := by
  have hm : (A + B).map star = A.map star + B.map star := by ext i j; simp
  simp only [quaternionicConj, hm, mul_add, add_mul]

private theorem quaternionic_mul {I : Type u} [Fintype I] [DecidableEq I]
    (A B : AmbientMatrix I) :
    quaternionicConj (A * B) = quaternionicConj A * quaternionicConj B := by
  let J := jMatrix (I := I)
  have hJ := (the_actual_quaternionic_matrix_reads_its_ambient_action I).1
  change Jᴴ * J = 1 at hJ
  simp only [quaternionicConj, entry_star_mul]
  change J * (A.map star * B.map star) * Jᴴ = (J * A.map star * Jᴴ) * (J * B.map star * Jᴴ)
  calc
    _ = J * A.map star * (Jᴴ * J) * B.map star * Jᴴ := by rw [hJ, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

private theorem quaternionic_smul {I : Type u} [Fintype I] [DecidableEq I]
    (r : ℝ) (A : AmbientMatrix I) : quaternionicConj (r • A) = r • quaternionicConj A := by
  have hm : (r • A).map star = r • A.map star := by ext i j; simp
  simp only [quaternionicConj, hm, Matrix.mul_smul, Matrix.smul_mul]

private theorem quaternionic_adjoint {I : Type u} [Fintype I] [DecidableEq I]
    (A : AmbientMatrix I) : quaternionicConj Aᴴ = (quaternionicConj A)ᴴ := by
  simp only [quaternionicConj, entry_star_adj, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, mul_assoc]

private theorem quaternionic_one {I : Type u} [Fintype I] [DecidableEq I] :
    quaternionicConj (1 : AmbientMatrix I) = 1 := by
  have hmap : (1 : AmbientMatrix I).map star = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [quaternionicConj, hmap, mul_one]
  exact (the_actual_quaternionic_matrix_reads_its_ambient_action I).2.1

private theorem quaternionic_involution {I : Type u} [Fintype I] [DecidableEq I]
    (A : AmbientMatrix I) : quaternionicConj (quaternionicConj A) = A := by
  have hmap : (A.map star).map star = A := by ext i j; simp
  have hj : ((jMatrix (I := I))ᴴ).map star = (jMatrix (I := I))ᴴ := by
    rw [entry_star_adj, j_map_star]
  simp only [quaternionicConj, entry_star_mul, hj, j_map_star, hmap]
  calc
    _ = (jMatrix * jMatrix) * A * ((jMatrix (I := I))ᴴ * (jMatrix (I := I))ᴴ) := by
      simp only [mul_assoc]
    _ = A := by simp [j_adjoint, j_square]

private def quaternionicLinear {I : Type u} [Fintype I] [DecidableEq I] :
    AmbientMatrix I →ₗ[ℝ] AmbientMatrix I where
  toFun := quaternionicConj
  map_add' := quaternionic_add
  map_smul' := quaternionic_smul

private theorem quaternionic_smooth {I : Type u} [Fintype I] [DecidableEq I] :
    ContDiff ℝ ∞ (quaternionicConj (I := I)) :=
  (quaternionicLinear (I := I)).toContinuousLinearMap.contDiff

private theorem quaternionic_fixed_iff {I : Type u} [Fintype I] [DecidableEq I]
    (A : AmbientMatrix I) : quaternionicConj A = A ↔
      ∀ z, A.mulVec (ambientQuaternionic z) = ambientQuaternionic (A.mulVec z) := by
  let J := jMatrix (I := I)
  have hJ := the_actual_quaternionic_matrix_reads_its_ambient_action I
  have left (z : I × Fin 2 → ℂ) :
      (A * J).mulVec (fun i => star (z i)) = A.mulVec (ambientQuaternionic z) := by
    rw [← Matrix.mulVec_mulVec, hJ.2.2.2]
  have right (z : I × Fin 2 → ℂ) :
      (J * A.map star).mulVec (fun i => star (z i)) = ambientQuaternionic (A.mulVec z) := by
    rw [← Matrix.mulVec_mulVec, entry_star_mulVec, hJ.2.2.2]
  have hU : Jᴴ * J = 1 := hJ.1
  have hU' : J * Jᴴ = 1 := hJ.2.1
  constructor
  · intro h z
    have hmul : J * A.map star = A * J := by
      calc
        _ = quaternionicConj A * J := by
          change _ = (J * A.map star * Jᴴ) * J
          rw [mul_assoc (J * A.map star), hU, mul_one]
        _ = _ := by rw [h]
    rw [← left, ← right, hmul]
  · intro h
    have hmul : A * J = J * A.map star := by
      apply Matrix.ext_iff_mulVec.2
      intro v
      have hz := (left (fun i => star (v i))).trans
        ((h (fun i => star (v i))).trans (right (fun i => star (v i))).symm)
      simpa only [star_star] using hz
    change J * A.map star * Jᴴ = A
    rw [← hmul, mul_assoc, hU', mul_one]

theorem the_actual_quaternionic_conjugation_is_its_real_isometric_involution :
    ExpectedActualQuaternionicConjugationIsItsRealIsometricInvolution.{u} := by
  intro I _ _
  have hj := the_actual_quaternionic_matrix_reads_its_ambient_action I
  refine ⟨quaternionic_smooth.continuous, fun A => ⟨quaternionic_involution A, ?_, quaternionic_adjoint A⟩,
    fun A B => ⟨quaternionic_add A B, quaternionic_mul A B⟩, quaternionic_smul, quaternionic_fixed_iff⟩
  exact (unitary_sandwich jMatrix (A.map star) hj.1 hj.2.1).trans (entry_star_opNorm A)

/-! ### Hermitian symmetrization and averaging over the original deck action -/

private theorem quaternionic_sub {I : Type u} [Fintype I] [DecidableEq I]
    (A B : AmbientMatrix I) :
    quaternionicConj (A - B) = quaternionicConj A - quaternionicConj B :=
  map_sub quaternionicLinear A B

private theorem quaternionic_sum {I : Type u} [Fintype I] [DecidableEq I] {ι : Type*}
    (s : Finset ι) (F : ι → AmbientMatrix I) :
    quaternionicConj (∑ i ∈ s, F i) = ∑ i ∈ s, quaternionicConj (F i) :=
  map_sum quaternionicLinear F s

private theorem adjoint_smooth {I : Type u} [Fintype I] [DecidableEq I] :
    ContDiff ℝ ∞ (fun A : AmbientMatrix I => Aᴴ) :=
  (starL ℝ (A := AmbientMatrix I)).toContinuousLinearEquiv.contDiff

private theorem hermitian_part_norm {I : Type u} [Fintype I] [DecidableEq I]
    (A : AmbientMatrix I) : ‖equivariantHermitianPart A‖ ≤ ‖A‖ := by
  have hQ := (the_actual_quaternionic_conjugation_is_its_real_isometric_involution I).2.1
  have h1 := norm_add_le A Aᴴ
  have h2 := norm_add_le (A + Aᴴ) (quaternionicConj A)
  have h3 := norm_add_le (A + Aᴴ + quaternionicConj A) (quaternionicConj Aᴴ)
  rw [hQ A |>.2.1] at h2
  rw [hQ Aᴴ |>.2.1] at h3
  rw [Matrix.l2_opNorm_conjTranspose] at h1 h3
  rw [equivariantHermitianPart, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/4 : ℝ))]
  linarith

theorem the_actual_hermitian_quaternionic_average_fixes_its_same_subspace :
    ExpectedActualHermitianQuaternionicAverageFixesItsSameSubspace.{u} := by
  intro I _ _ A P S
  have hreal : star (1 / 4 : ℝ) = (1 / 4 : ℝ) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [S, equivariantHermitianPart]
    rw [Matrix.conjTranspose_smul, hreal]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      ← quaternionic_adjoint]
    congr 1
    abel
  · dsimp only [S, equivariantHermitianPart]
    simp only [quaternionic_smul, quaternionic_add, quaternionic_involution]
    congr 1
    abel
  · intro hP hQ
    have hscale : (1 / 4 : ℝ) • (P + P + P + P) = P := by module
    have hfix : equivariantHermitianPart P = P := by
      simp only [equivariantHermitianPart, hP, hQ, hscale]
    refine ⟨hfix, ?_⟩
    have hdiff : S - P = equivariantHermitianPart (A - P) := by
      calc
        S - P = (1 / 4 : ℝ) •
            ((A + Aᴴ + quaternionicConj A + quaternionicConj Aᴴ) - (P + P + P + P)) := by
          rw [smul_sub, hscale]
          rfl
        _ = _ := by
          simp only [equivariantHermitianPart, Matrix.conjTranspose_sub, quaternionic_sub, hP, hQ]
          congr 1
          abel
    rw [hdiff]
    exact hermitian_part_norm (A - P)
  · intro f hf
    exact (((hf.add (adjoint_smooth.comp hf)).add (quaternionic_smooth.comp hf)).add
      (quaternionic_smooth.comp (adjoint_smooth.comp hf))).const_smul (1 / 4 : ℝ)

private theorem deck_conjugate_pullback_term {I : Type u} [Fintype I] [DecidableEq I]
    (U V S : AmbientMatrix I) (hU : U * Uᴴ = 1) :
    U * ((V * U)ᴴ * S * (V * U)) * Uᴴ = Vᴴ * S * V := by
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (U * Uᴴ) * Vᴴ * S * V * (U * Uᴴ) := by simp only [mul_assoc]
    _ = _ := by rw [hU, one_mul, mul_one]

theorem the_actual_deck_average_gives_the_same_smooth_equivariance :
    ExpectedActualDeckAverageGivesTheSameSmoothEquivariance.{u,v} := by
  intro I Γ _ _ _ _ D B S hNative
  rcases hNative with ⟨hD, hDmul, _, hB, hBmul, _⟩
  refine ⟨?_, ?_, ?_⟩
  · intro g x
    let F (k : Γ) := (B k)ᴴ * S (D k x) * B k
    have hreindex : (∑ a : Γ, F (a * g)) = ∑ a : Γ, F a :=
      Equiv.sum_comp (Equiv.mulRight g) F
    calc
      _ = (Fintype.card Γ : ℝ)⁻¹ • ∑ a : Γ, B g * F (a * g) * (B g)ᴴ := by
        unfold covariantAverage
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        dsimp only [F]
        rw [hBmul, hDmul, deck_conjugate_pullback_term _ _ _ (hB g).2.1]
      _ = B g * covariantAverage D B S x * (B g)ᴴ := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, hreindex, covariantAverage, F,
          Matrix.mul_smul, Matrix.smul_mul]
  · intro hs
    unfold covariantAverage
    apply ContDiff.const_smul
    apply ContDiff.sum
    intro g _
    exact (contDiff_const.mul (hs.comp (hD g))).mul contDiff_const
  · intro hs x
    constructor
    · simp only [covariantAverage, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (hs _).1, mul_assoc]
    · have hBstar (g : Γ) : quaternionicConj (B g)ᴴ = (B g)ᴴ := by
        rw [quaternionic_adjoint, (hB g).2.2]
      simp only [covariantAverage, quaternionic_smul, quaternionic_sum, quaternionic_mul,
        hBstar, (hs _).2, (hB _).2.2]

theorem the_actual_deck_average_keeps_the_same_operator_error :
    ExpectedActualDeckAverageKeepsTheSameOperatorError.{u,v} := by
  intro I Γ _ _ _ _ D B K P S δ hNative hMaps hEq hsp
  have hb := hNative.2.2.2.1
  have hc : 0 < (Fintype.card Γ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hfix : ∀ x ∈ K, covariantAverage D B P x = P x := by
    intro x hx
    have hterm (g : Γ) : (B g)ᴴ * P (D g x) * B g = P x := by
      rw [hEq g x hx]
      calc
        _ = ((B g)ᴴ * B g) * P x * ((B g)ᴴ * B g) := by simp only [mul_assoc]
        _ = _ := by rw [(hb g).1, one_mul, mul_one]
    simp only [covariantAverage, hterm, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  refine ⟨hfix, fun x hx => ?_⟩
  let F (g : Γ) := (B g)ᴴ * (S (D g x) - P (D g x)) * B g
  have hsub : covariantAverage D B S x - P x = (Fintype.card Γ : ℝ)⁻¹ • ∑ g, F g := by
    rw [← hfix x hx]
    simp only [covariantAverage, F, mul_sub, sub_mul, Finset.sum_sub_distrib, smul_sub]
  have hterm (g : Γ) : ‖F g‖ ≤ δ := by
    have hs := unitary_sandwich (B g)ᴴ (S (D g x) - P (D g x))
      (by simpa only [Matrix.conjTranspose_conjTranspose] using (hb g).2.1)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using (hb g).1)
    rw [Matrix.conjTranspose_conjTranspose] at hs
    exact hs.le.trans (hsp (D g x) (hMaps g hx))
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hc.le)]
  calc
    _ ≤ (Fintype.card Γ : ℝ)⁻¹ * ∑ g, ‖F g‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hc.le)
    _ ≤ (Fintype.card Γ : ℝ)⁻¹ * (Fintype.card Γ : ℝ) * δ := by
      rw [mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hterm g) (inv_nonneg.2 hc.le)
    _ = δ := by rw [inv_mul_cancel₀ hc.ne', one_mul]

/-! ### Smooth approximation on the actual compact window -/

theorem the_actual_continuous_projection_has_its_same_smooth_ambient_approximation :
    ExpectedActualContinuousProjectionHasItsSameSmoothAmbientApproximation.{u} := by
  intro I _ _ K U P ε hK hU hKU hP hε
  obtain ⟨r, hr, hR⟩ := hK.exists_cthickening_subset_open hU hKU
  let V := Metric.thickening r K
  have hV : IsOpen V := Metric.isOpen_thickening
  have hVc : closure V ⊆ Metric.cthickening r K :=
    closure_minimal (Metric.thickening_subset_cthickening r K) Metric.isClosed_cthickening
  have hKV : K ⊆ V := Metric.self_subset_thickening hr K
  obtain ⟨φ, hφV, hφK, _⟩ := exists_tsupport_one_of_isOpen_isClosed hV
    (hK.cthickening.of_isClosed_subset isClosed_closure hVc) hK.isClosed hKV
  let F (x : E4) := φ x • P x
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.2
    intro x
    by_cases hx : x ∈ U
    · exact φ.continuous.continuousAt.smul (hP.continuousAt (hU.mem_nhds hx))
    · have hxt : x ∉ tsupport φ := fun htx =>
        hx (hR (hVc (subset_closure (hφV htx))))
      have hz : F =ᶠ[𝓝 x] (fun _ : E4 => (0 : AmbientMatrix I)) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxt] with y hy
        have hφy : φ y = 0 := by
          by_contra hne
          exact hy (subset_tsupport φ hne)
        simp [F, hφy]
      exact continuousAt_const.congr hz.symm
  have hFK (x : E4) (hx : x ∈ K) : F x = P x := by
    have hφx : φ x = 1 := hφK hx
    simp [F, hφx]
  have hUF : UniformContinuousOn F (Metric.cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.mp hUF (ε / 2) (half_pos hε)
  obtain ⟨S, hS, herr⟩ := hF.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ)
  refine ⟨S, hS, fun x hx => ?_⟩
  rw [← hFK x hx, ← dist_eq_norm]
  refine (herr x (ε / 2) (fun y hy => ?_)).trans_lt (half_lt_self hε)
  rw [Metric.mem_ball, lt_min_iff] at hy
  exact (hfδ y (Metric.mem_cthickening_of_dist_le _ x _ _ hx hy.1.le)
    x (Metric.self_subset_cthickening _ hx) hy.2).le

theorem the_actual_native_projection_has_its_smooth_deck_hermitian_approximation :
    ExpectedActualNativeProjectionHasItsSmoothDeckHermitianApproximation.{u,v} := by
  intro I Γ _ _ _ _ D B K U P ε hNative hK hU hKU hMaps hP hPfix heq hε
  obtain ⟨A, hA, hAP⟩ := the_actual_continuous_projection_has_its_same_smooth_ambient_approximation
    I K U P (ε / 2) hK hU hKU hP (half_pos hε)
  let T (x : E4) := equivariantHermitianPart (A x)
  have hT (x : E4) := the_actual_hermitian_quaternionic_average_fixes_its_same_subspace I (A x) (P x)
  have hTs : ContDiff ℝ ∞ T := (hT 0).2.2.2 A hA
  have hTF : ∀ x, (T x)ᴴ = T x ∧ quaternionicConj (T x) = T x :=
    fun x => ⟨(hT x).1, (hT x).2.1⟩
  have hnear : ∀ x ∈ K, ‖T x - P x‖ ≤ ε / 2 := fun x hx =>
    ((hT x).2.2.1 (hPfix x hx).1 (hPfix x hx).2).2.trans (hAP x hx).le
  have hS := the_actual_deck_average_gives_the_same_smooth_equivariance I Γ D B T hNative
  have hsNear := (the_actual_deck_average_keeps_the_same_operator_error I Γ D B K P T
    (ε / 2) hNative hMaps heq hnear).2
  exact ⟨covariantAverage D B T, hS.2.1 hTs, hS.2.2 hTF, hS.1,
    fun x hx => (hsNear x hx).trans_lt (half_lt_self hε)⟩

/-! ### The spectral buffer and the sign projection -/

private theorem doubled_sub_one_adjoint {I : Type u} [Fintype I] [DecidableEq I]
    (A : AmbientMatrix I) (hA : Aᴴ = A) : ((2 : ℝ) • A - 1)ᴴ = (2 : ℝ) • A - 1 := by
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_one, hA]

theorem the_actual_near_projection_has_its_exact_spectral_buffer :
    ExpectedActualNearProjectionHasItsExactSpectralBuffer.{u} := by
  intro I _ _ P S W B Z hP hPP hS hNear
  have hW : Wᴴ = W := doubled_sub_one_adjoint P hP
  have hWW : W * W = 1 := by
    change ((2 : ℝ) • P - 1) * ((2 : ℝ) • P - 1) = 1
    rw [show (2 : ℝ) • P = P + P by module]
    calc
      _ = P * P + P * P + P * P + P * P - P - P - P - P + 1 := by noncomm_ring
      _ = 1 := by rw [hPP]; abel
  have hWN : ‖W‖ ≤ 1 := norm_unitary_le_one W (by rwa [hW])
  have hB : Bᴴ = B := doubled_sub_one_adjoint S hS
  have hZ : Zᴴ = Z := by
    simp only [Z, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul, hB]
  have hd : B - W = (2 : ℝ) • (S - P) := by dsimp only [B, W]; module
  have hdN : ‖B - W‖ < (1 / 8 : ℝ) := by
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    linarith
  have hBN : ‖B‖ < (9 / 8 : ℝ) := by
    have h := norm_add_le (B - W) W
    rw [sub_add_cancel] at h
    linarith
  have hz : Z = B * (B - W) + (B - W) * W := by
    dsimp only [Z]
    rw [← hWW]
    noncomm_ring
  refine ⟨hW, hWW, hWN, hB, hZ, hdN, hBN, ?_⟩
  rw [hz]
  calc
    _ ≤ ‖B‖ * ‖B - W‖ + ‖B - W‖ * ‖W‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ ((9 / 8 : ℝ) + 1) * ‖B - W‖ := by
      rw [add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hBN.le (norm_nonneg _))
        (mul_le_of_le_one_right (norm_nonneg _) hWN)
    _ < (17 / 64 : ℝ) := by nlinarith

theorem the_actual_sign_formula_keeps_the_exact_nearby_projection :
    ExpectedActualSignFormulaKeepsTheExactNearbyProjection.{u} := by
  intro I _ _ P S C B Q hP hPP hS hNear hC hCB hSquare hCnear
  let W : AmbientMatrix I := (2 : ℝ) • P - 1
  let E : AmbientMatrix I := B * C
  have hBuff := the_actual_near_projection_has_its_exact_spectral_buffer I P S hP hPP hS hNear
  have hB : Bᴴ = B := hBuff.2.2.2.1
  have hE : Eᴴ = E := by
    simp only [E, Matrix.conjTranspose_mul, hB, hC, hCB]
  have hEE : E * E = 1 := by
    calc
      _ = B * (C * B) * C := by simp only [E, mul_assoc]
      _ = (B * B) * (C * C) := by rw [hCB]; simp only [mul_assoc]
      _ = _ := hSquare
  have hQ : Q = (1 / 2 : ℝ) • (1 + E) := rfl
  have hPE : (1 / 2 : ℝ) • (1 + W) = P := by dsimp only [W]; module
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hQ, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, hE]
  · have hsum : (1 + E) * (1 + E) = (2 : ℝ) • (1 + E) := by
      rw [show (2 : ℝ) • (1 + E) = (1 + E) + (1 + E) by module]
      calc
        _ = 1 + E + E + E * E := by noncomm_ring
        _ = _ := by rw [hEE]; abel
    rw [hQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsum, smul_smul]
    norm_num
  · have hd : Q - P = (1 / 2 : ℝ) • (E - W) := by
      rw [hQ, ← hPE, ← smul_sub]
      congr 1
      abel
    have he : E - W = B * (C - 1) + (B - W) := by
      dsimp only [E]
      noncomm_ring
    have hBW : ‖B - W‖ < (1 / 8 : ℝ) := hBuff.2.2.2.2.2.1
    have hB₂ : ‖B‖ ≤ 2 := by
      have h : ‖B‖ < (9 / 8 : ℝ) := hBuff.2.2.2.2.2.2.1
      linarith
    have hcB : ‖B * (C - 1)‖ ≤ (1 / 2 : ℝ) := by
      calc
        _ ≤ ‖B‖ * ‖C - 1‖ := norm_mul_le _ _
        _ ≤ 2 * (1 / 4 : ℝ) :=
          mul_le_mul hB₂ hCnear.le (norm_nonneg _) (by norm_num)
        _ = _ := by norm_num
    have hbound : ‖E - W‖ < (5 / 8 : ℝ) := by
      rw [he]
      have h := norm_add_le (B * (C - 1)) (B - W)
      linarith
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
    linarith
  · rintro ⟨hSq, hCq⟩
    have hBq : quaternionicConj B = B := by
      simp only [B, quaternionic_sub, quaternionic_smul, quaternionic_one, hSq]
    simp only [hQ, E, quaternionic_smul, quaternionic_add, quaternionic_one,
      quaternionic_mul, hBq, hCq]

/-! ### The polar map on the same original image -/

theorem the_actual_polar_denominator_has_its_same_summands_and_buffer :
    ExpectedActualPolarDenominatorHasItsSameSummandsAndBuffer.{u} := by
  intro I _ _ P Q D hP hPP hQ _
  have hD : D = P * Q * P + (1 - P) := by
    dsimp only [D]
    have hPPP : P * P * P = P := by rw [hPP, hPP]
    rw [mul_sub, sub_mul, hPPP]
    abel
  have hPn := norm_idempotent_le_one P hP hPP
  refine ⟨?_, ?_, hD, ?_, ?_⟩
  · rw [hD]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hP, hQ, mul_assoc]
  · have hRight : P * Q * P * P = P * Q * P := by
      rw [mul_assoc (P * Q), hPP]
    have hLeft : P * (P * Q * P) = P * Q * P := by
      calc
        _ = (P * P) * Q * P := by simp only [mul_assoc]
        _ = _ := by rw [hPP]
    simp only [hD, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, hRight, hLeft]
  · have hd : D - 1 = P * (Q - P) * P := by dsimp only [D]; abel
    rw [hd]
    calc
      _ ≤ (‖P‖ * ‖Q - P‖) * ‖P‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (1 * ‖Q - P‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hPn (norm_nonneg _)) hPn (norm_nonneg _) (by positivity)
      _ = _ := by simp
  · rintro ⟨hp, hq⟩
    simp only [D, quaternionic_add, quaternionic_mul, quaternionic_sub, quaternionic_one, hp, hq]

theorem the_actual_polar_comparison_uses_the_same_original_image :
    ExpectedActualPolarComparisonUsesTheSameOriginalImage.{u} := by
  intro I _ _ P Q R D V hP hPP hQ hQQ hNear hR hRP hRDR
  have hVQ : Q * V = V := by
    dsimp only [V]
    calc
      _ = (Q * Q) * P * R := by simp only [mul_assoc]
      _ = _ := by rw [hQQ]
  have hVP : V * P = V := by
    dsimp only [V]
    calc
      _ = Q * P * (R * P) := mul_assoc _ _ _
      _ = Q * P * (P * R) := by rw [hRP]
      _ = Q * P * R := by rw [← mul_assoc, mul_assoc Q, hPP]
  have hDQ : P * D * P = P * Q * P := by
    dsimp only [D]
    have hmiddle : P * (P * Q * P) * P = P * Q * P := by
      calc
        _ = (P * P) * Q * (P * P) := by simp only [mul_assoc]
        _ = _ := by rw [hPP]
    simp only [mul_add, mul_sub, mul_one, hmiddle, hPP, sub_self, add_zero]
  have hVV : Vᴴ * V = P := by
    calc
      _ = R * P * Q * P * R := by
        simp only [V, Matrix.conjTranspose_mul, hR, hP, hQ]
        calc
          _ = R * P * (Q * Q) * P * R := by simp only [mul_assoc]
          _ = _ := by rw [hQQ]
      _ = R * (P * Q * P) * R := by simp only [mul_assoc]
      _ = R * (P * D * P) * R := congrArg (fun X => R * X * R) hDQ.symm
      _ = (R * P) * D * (P * R) := by simp only [mul_assoc]
      _ = (P * R) * D * (R * P) := congrArg₂ (fun a b => a * D * b) hRP hRP.symm
      _ = P * (R * D * R) * P := by simp only [mul_assoc]
      _ = P := by rw [hRDR, mul_one, hPP]
  have hVstarQ : Vᴴ * Q = Vᴴ := by
    simpa only [Matrix.conjTranspose_mul, hQ] using congrArg Matrix.conjTranspose hVQ
  let L := Q - V * Vᴴ
  have hLQ : L * Q = L := by simp only [L, sub_mul, hQQ, mul_assoc, hVstarQ]
  have hLV : L * V = 0 := by
    change (Q - V * Vᴴ) * V = 0
    rw [sub_mul, hVQ, mul_assoc, hVV, hVP, sub_self]
  have hVD : V * (D * R) = Q * P := by
    change Q * P * R * (D * R) = Q * P
    rw [mul_assoc (Q * P), ← mul_assoc R, hRDR, mul_one]
  have hLP : L * P = 0 := by
    calc
      L * P = L * (Q * P) := by rw [← mul_assoc, hLQ]
      _ = L * (V * (D * R)) := congrArg (L * ·) hVD.symm
      _ = (L * V) * (D * R) := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hLV, zero_mul]
  have hFix : L * (Q - P) = L := by rw [mul_sub, hLQ, hLP, sub_zero]
  have hZero : L = 0 := by
    by_contra hn
    have h := norm_mul_le L (Q - P)
    rw [hFix] at h
    exact (not_lt_of_ge h) (mul_lt_of_lt_one_right (norm_pos_iff.mpr hn) hNear)
  refine ⟨hVV, (sub_eq_zero.mp hZero).symm, hVQ, hVP, ?_⟩
  rintro ⟨hp, hq, hr⟩
  simp only [V, quaternionic_mul, hp, hq, hr]

/-! ### Actual AGY159 cocycle and deck inputs -/

theorem the_actual_coulomb_cocycle_gets_its_own_near_smooth_projection_input :
    ExpectedActualCoulombCocycleGetsItsOwnNearSmoothProjectionInput.{u,v} := by
  intro I Γ _ _ _ _ D p w O K U η h B hNative hK hU hKU hCover hO hMaps hDeckO
    hη hSupport hPos hWeight hc hcont hDeck
  obtain ⟨P, hP, hProj, hCont, _, _⟩ :=
    OriginalFiniteCoulombCocycleHasItsAmbientProjection.the_actual_local_projections_give_one_same_global_projection
      I O U η h hU hCover hO hη hSupport hPos hc
  have hPC : ContinuousOn P U := hCont hcont
  have hProj' (x : E4) (hx : x ∈ U) : (P x)ᴴ = P x ∧ P x * P x = P x ∧
      quaternionicConj (P x) = P x := by
    have hp := hProj x hx
    exact ⟨hp.1, hp.2.1, (quaternionic_fixed_iff (P x)).2 hp.2.2⟩
  have hEP (g : Γ) (x : E4) (hx : x ∈ U) :
      P (D g x) = B g * P x * (B g)ᴴ :=
    OriginalFiniteCoulombCocycleHasItsAmbientProjection.the_same_actual_global_projection_keeps_its_ambient_deck_action
      I (p g) O U η h (fun i _ => w g i) (D g) P hCover (hMaps g).1 hSupport
      (hDeckO g) (hWeight g) (hDeck g) hP x hx
  obtain ⟨S, hS, hSF, hSE, hNear⟩ :=
    the_actual_native_projection_has_its_smooth_deck_hermitian_approximation I Γ D B K U P
      (1 / 16 : ℝ) hNative hK hU hKU (fun g => (hMaps g).2) hPC
      (fun x hx => ⟨(hProj' x (hKU hx)).1, (hProj' x (hKU hx)).2.2⟩)
      (fun g x hx => hEP g x (hKU hx)) (by norm_num)
  exact ⟨P, S, hPC, hP, hProj', hEP, hS, hSF, hSE, hNear⟩

end KnotHolonomy.ProofExecution20261113.OriginalAmbientCoulombProjectionHasItsSmoothComparison
