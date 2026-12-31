import KnotHolonomy.ProofExecution20261113.OriginalAmbientCoulombProjectionHasItsSmoothComparison
import KnotHolonomy.ProofExecution20261113.OriginalAmbientCoulombProjectionHasItsActualInverseRoots

noncomputable section
open Set Filter Matrix
open scoped _root_.Topology ContDiff BigOperators Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap

universe u v

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (AmbientMatrix SupportedCutoffs ActualCocycle actualWeight localProjection deckBlocks)
open OriginalAmbientCoulombProjectionHasItsSmoothComparison (quaternionicConj NativeDeckLaw)
open OriginalAmbientCoulombProjectionHasItsActualInverseRoots (actualInverseRoot)

def signTest {I : Type u} [Fintype I] [DecidableEq I] (S : AmbientMatrix I) : AmbientMatrix I :=
  ((2 : ℝ) • S - 1) * ((2 : ℝ) • S - 1) - 1

def actualSignProjection {I : Type u} [Fintype I] [DecidableEq I]
    (S : AmbientMatrix I) : AmbientMatrix I :=
  (1 / 2 : ℝ) • (1 + ((2 : ℝ) • S - 1) * actualInverseRoot (signTest S))

def actualPolarTest {I : Type u} [Fintype I] [DecidableEq I]
    (P Q : AmbientMatrix I) : AmbientMatrix I :=
  P * Q * P + (1 - P) - 1

def actualPolarComparison {I : Type u} [Fintype I] [DecidableEq I]
    (P Q : AmbientMatrix I) : AmbientMatrix I :=
  Q * P * actualInverseRoot (actualPolarTest P Q)

def IsNativeProjection {I : Type u} [Fintype I] [DecidableEq I] (P : AmbientMatrix I) : Prop :=
  Pᴴ = P ∧ P * P = P ∧ quaternionicConj P = P

def ExpectedActualQuaternionicComparisonUsesItsRealAlgebraAction : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I],
    ∃ J : AmbientMatrix I →ₐ[ℝ] AmbientMatrix I,
      Continuous J ∧ (∀ A, J A = quaternionicConj A) ∧
      (∀ A, ‖J A‖ = ‖A‖ ∧ J (J A) = A)

def ExpectedActualQuaternionicInverseRootStaysInTheSameFixedAlgebra : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Z : AmbientMatrix I),
    ‖Z‖ < 1 → quaternionicConj Z = Z →
    quaternionicConj (actualInverseRoot Z) = actualInverseRoot Z

def ExpectedActualSignFormulaGivesItsOwnNativeProjection : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (S : AmbientMatrix I),
    Sᴴ = S → quaternionicConj S = S → ‖signTest S‖ < 1 →
    IsNativeProjection (actualSignProjection S)

def ExpectedActualSignProjectionStaysWithinItsOriginalQuarterBuffer : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P S : AmbientMatrix I),
    IsNativeProjection P → Sᴴ = S → quaternionicConj S = S → ‖S - P‖ < (1 / 16 : ℝ) →
    ‖signTest S‖ < (17 / 64 : ℝ) ∧ IsNativeProjection (actualSignProjection S) ∧
    ‖actualSignProjection S - P‖ < (1 / 4 : ℝ)

def ExpectedActualSignProjectionIsSmoothOnItsSpectralDomain : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (U : Set E4) (S : E4 → AmbientMatrix I)
    (k : ℕ∞),
    ContDiffOn ℝ k S U → (∀ x ∈ U, ‖signTest (S x)‖ < 1) →
    ContDiffOn ℝ k (fun x => actualSignProjection (S x)) U

def ExpectedActualSignProjectionRespectsItsOriginalDeckBlock : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (p : Equiv.Perm I)
    (w : I → E4 → SU2) (x : E4) (S : AmbientMatrix I),
    let B := deckBlocks p w x
    Bᴴ * B = 1 → B * Bᴴ = 1 → ‖signTest S‖ < 1 →
    signTest (B * S * Bᴴ) = B * signTest S * Bᴴ ∧ ‖signTest (B * S * Bᴴ)‖ < 1 ∧
    actualSignProjection (B * S * Bᴴ) = B * actualSignProjection S * Bᴴ

def ExpectedActualPolarTestStaysInTheSameProjectionBlocks : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P Q : AmbientMatrix I),
    IsNativeProjection P → IsNativeProjection Q →
    (actualPolarTest P Q)ᴴ = actualPolarTest P Q ∧
    quaternionicConj (actualPolarTest P Q) = actualPolarTest P Q ∧
    actualPolarTest P Q * P = P * actualPolarTest P Q ∧
    ‖actualPolarTest P Q‖ ≤ ‖Q - P‖

def ExpectedActualPolarFormulaGivesItsOwnFullImageComparison : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P Q : AmbientMatrix I),
    let V := actualPolarComparison P Q
    IsNativeProjection P → IsNativeProjection Q → ‖Q - P‖ < 1 →
    Vᴴ * V = P ∧ V * Vᴴ = Q ∧ Q * V = V ∧ V * P = V ∧ quaternionicConj V = V

def ExpectedActualPolarComparisonRetainsItsOriginalDeckBlock : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (p : Equiv.Perm I)
    (w : I → E4 → SU2) (x : E4) (P Q : AmbientMatrix I),
    let B := deckBlocks p w x
    Bᴴ * B = 1 → B * Bᴴ = 1 → ‖actualPolarTest P Q‖ < 1 →
    actualPolarTest (B * P * Bᴴ) (B * Q * Bᴴ) = B * actualPolarTest P Q * Bᴴ ∧
    ‖actualPolarTest (B * P * Bᴴ) (B * Q * Bᴴ)‖ < 1 ∧
    actualPolarComparison (B * P * Bᴴ) (B * Q * Bᴴ) =
      B * actualPolarComparison P Q * Bᴴ

def ExpectedActualPolarComparisonRetainsTheSameLocalRegularity : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (U : Set E4) (P Q : E4 → AmbientMatrix I)
    (k : ℕ∞),
    (∀ x ∈ U, ‖actualPolarTest (P x) (Q x)‖ < 1) →
    (ContinuousOn P U → ContinuousOn Q U → ContinuousOn (fun x => actualPolarComparison (P x) (Q x)) U) ∧
    (ContDiffOn ℝ k P U → ContDiffOn ℝ k Q U →
      ContDiffOn ℝ k (fun x => actualPolarComparison (P x) (Q x)) U)

def ExpectedActualPolarComparisonCarriesTheSameOriginalFrameColumns : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P Q : AmbientMatrix I)
    (F : OriginalFiniteCoulombCocycleHasItsAmbientProjection.FrameColumn I),
    let V := actualPolarComparison P Q
    IsNativeProjection P → IsNativeProjection Q → ‖Q - P‖ < 1 →
    Fᴴ * F = (1 : Matrix2) → F * Fᴴ = P →
    (V * F)ᴴ * (V * F) = (1 : Matrix2) ∧ (V * F) * (V * F)ᴴ = Q ∧ Vᴴ * (V * F) = F

def ExpectedActualCoulombCocycleHasItsSameSmoothDeckEquivariantProjection : Prop :=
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
    ∃ (P S : E4 → AmbientMatrix I) (W : Set E4),
      let Q := fun x => actualSignProjection (S x)
      let V := fun x => actualPolarComparison (P x) (Q x)
      IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ (∀ g, MapsTo (D g) W W) ∧
      (∀ i x, x ∈ U → x ∈ O i → P x = localProjection η h i x) ∧
      (∀ x ∈ U, IsNativeProjection (P x)) ∧ ContinuousOn P U ∧ ContDiff ℝ ∞ S ∧
      ContDiffOn ℝ ∞ Q W ∧ (∀ x ∈ W, IsNativeProjection (Q x) ∧ ‖Q x - P x‖ < 1) ∧
      (∀ x ∈ K, ‖Q x - P x‖ < (1 / 4 : ℝ)) ∧
      ContinuousOn V W ∧
      (∀ g x, x ∈ W → Q (D g x) = B g * Q x * (B g)ᴴ ∧ V (D g x) = B g * V x * (B g)ᴴ) ∧
      ∀ x ∈ W, (V x)ᴴ * V x = P x ∧ V x * (V x)ᴴ = Q x ∧
        Q x * V x = V x ∧ V x * P x = V x ∧ quaternionicConj (V x) = V x

open OriginalAmbientCoulombProjectionHasItsSmoothComparison
  (the_actual_quaternionic_conjugation_is_its_real_isometric_involution
   the_actual_near_projection_has_its_exact_spectral_buffer
   the_actual_sign_formula_keeps_the_exact_nearby_projection
   the_actual_polar_denominator_has_its_same_summands_and_buffer
   the_actual_polar_comparison_uses_the_same_original_image
   the_actual_coulomb_cocycle_gets_its_own_near_smooth_projection_input)
open OriginalAmbientCoulombProjectionHasItsActualInverseRoots
  (the_actual_inverse_root_respects_its_real_algebra_action
   the_actual_inverse_root_carries_its_original_adjoint
   the_actual_inverse_root_keeps_the_same_commuting_matrix
   the_actual_inverse_root_squares_against_the_same_denominator
   the_actual_inverse_root_has_all_orders_on_its_same_open_ball
   the_actual_inverse_root_carries_its_original_deck_blocks
   the_actual_sign_denominator_gets_its_exact_inverse_root
   the_actual_polar_denominator_gets_its_exact_inverse_root)

/-! ### The original quaternionic action and its fixed inverse root -/

theorem the_actual_quaternionic_comparison_uses_its_real_algebra_action :
    ExpectedActualQuaternionicComparisonUsesItsRealAlgebraAction.{u} := by
  intro I _ _
  have h := the_actual_quaternionic_conjugation_is_its_real_isometric_involution I
  have hone : quaternionicConj (1 : AmbientMatrix I) = 1 :=
    (h.2.2.2.2 1).2 (fun z => by simp only [Matrix.one_mulVec])
  let J : AmbientMatrix I →ₐ[ℝ] AmbientMatrix I :=
    { toFun := quaternionicConj
      map_one' := hone
      map_mul' := fun A B => (h.2.2.1 A B).2
      map_zero' := by
        simpa only [zero_smul] using h.2.2.2.1 0 (1 : AmbientMatrix I)
      map_add' := fun A B => (h.2.2.1 A B).1
      commutes' := fun r => by
        change quaternionicConj (algebraMap ℝ (AmbientMatrix I) r) = _
        rw [Algebra.algebraMap_eq_smul_one, h.2.2.2.1, hone] }
  exact ⟨J, h.1, fun _ => rfl, fun A => ⟨(h.2.1 A).2.1, (h.2.1 A).1⟩⟩

private theorem sign_test_quaternionic {I : Type u} [Fintype I] [DecidableEq I]
    {S : AmbientMatrix I} (hS : quaternionicConj S = S) : quaternionicConj (signTest S) = signTest S := by
  obtain ⟨J, _, hJ, _⟩ := the_actual_quaternionic_comparison_uses_its_real_algebra_action I
  have hh : J S = S := (hJ S).trans hS
  rw [← hJ]
  simp [signTest, map_sub, map_mul, map_smul, hh]

theorem the_actual_quaternionic_inverse_root_stays_in_the_same_fixed_algebra :
    ExpectedActualQuaternionicInverseRootStaysInTheSameFixedAlgebra.{u} := by
  intro I _ _ Z hZ hZq
  obtain ⟨J, hcont, hJ, _⟩ := the_actual_quaternionic_comparison_uses_its_real_algebra_action I
  have hfix : J Z = Z := (hJ Z).trans hZq
  have h := the_actual_inverse_root_respects_its_real_algebra_action I J Z hcont hZ (by rw [hfix]; exact hZ)
  rw [hfix, hJ] at h
  exact h.symm

/-! ### The sign projection on its open domain -/

private theorem native_projection_of_involution {I : Type u} [Fintype I] [DecidableEq I]
    {A : AmbientMatrix I} (hA : Aᴴ = A) (hAA : A * A = 1) (hAc : quaternionicConj A = A) :
    IsNativeProjection ((1 / 2 : ℝ) • (1 + A)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, hA]
  · have hsum : (1 + A) * (1 + A) = (2 : ℝ) • (1 + A) := by
      rw [show (2 : ℝ) • (1 + A) = (1 + A) + (1 + A) by module]
      calc
        _ = 1 + A + A + A * A := by noncomm_ring
        _ = _ := by rw [hAA]; abel
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsum, smul_smul]
    norm_num
  · obtain ⟨J, _, hJ, _⟩ := the_actual_quaternionic_comparison_uses_its_real_algebra_action I
    have hfix : J A = A := (hJ A).trans hAc
    rw [← hJ]
    simp [map_add, map_smul, hfix]

theorem the_actual_sign_formula_gives_its_own_native_projection :
    ExpectedActualSignFormulaGivesItsOwnNativeProjection.{u} := by
  intro I _ _ S hS hSq hZ
  let A : AmbientMatrix I := (2 : ℝ) • S - 1
  let Z := signTest S
  let C := actualInverseRoot Z
  have hA : Aᴴ = A := by
    simp only [A, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_one, hS]
  have hZh : Zᴴ = Z := by
    change (A * A - 1)ᴴ = A * A - 1
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hA]
  have hC : Cᴴ = C := (the_actual_inverse_root_carries_its_original_adjoint I Z hZ).2 hZh
  have hAZ : A * Z = Z * A := by
    change A * (A * A - 1) = (A * A - 1) * A
    noncomm_ring
  have hCA : C * A = A * C := the_actual_inverse_root_keeps_the_same_commuting_matrix I Z A hZ hAZ
  have hdenom : 1 + Z = A * A := by change 1 + (A * A - 1) = _; abel
  have hSquare := (the_actual_inverse_root_squares_against_the_same_denominator I Z hZ).1
  have hInvolution : (A * C) * (A * C) = 1 := by
    calc
      _ = A * (C * A) * C := by simp only [mul_assoc]
      _ = (A * A) * (C * C) := by rw [hCA]; simp only [mul_assoc]
      _ = _ := hdenom ▸ hSquare
  have hCq : quaternionicConj C = C :=
    the_actual_quaternionic_inverse_root_stays_in_the_same_fixed_algebra I Z hZ
      (sign_test_quaternionic hSq)
  have hAdj : (A * C)ᴴ = A * C := by
    simp only [Matrix.conjTranspose_mul, hA, hC, hCA]
  have hFix : quaternionicConj (A * C) = A * C := by
    obtain ⟨J, _, hJ, _⟩ := the_actual_quaternionic_comparison_uses_its_real_algebra_action I
    have hfix : J S = S := (hJ S).trans hSq
    have hfixC : J C = C := (hJ C).trans hCq
    rw [← hJ]
    simp [A, map_mul, map_sub, map_smul, hfix, hfixC]
  exact native_projection_of_involution hAdj hInvolution hFix

theorem the_actual_sign_projection_stays_within_its_original_quarter_buffer :
    ExpectedActualSignProjectionStaysWithinItsOriginalQuarterBuffer.{u} := by
  intro I _ _ P S hP hS hSq hnear
  let A : AmbientMatrix I := (2 : ℝ) • S - 1
  let T : AmbientMatrix I := (2 : ℝ) • P - 1
  let C := actualInverseRoot (signTest S)
  have h := the_actual_near_projection_has_its_exact_spectral_buffer I P S hP.1 hP.2.1 hS hnear
  have hz : ‖signTest S‖ < (17 / 64 : ℝ) := h.2.2.2.2.2.2.2
  have hn : ‖signTest S‖ < 1 := hz.trans (by norm_num)
  have hC := the_actual_sign_denominator_gets_its_exact_inverse_root I A h.2.2.2.1 hz
  have hCompare := the_actual_sign_formula_keeps_the_exact_nearby_projection I P S C
    hP.1 hP.2.1 hS hnear hC.1 hC.2.1 hC.2.2.1 hC.2.2.2
  have hCq := the_actual_quaternionic_inverse_root_stays_in_the_same_fixed_algebra I (signTest S) hn
    (sign_test_quaternionic hSq)
  have hCd : ‖C - 1‖ < (1 / 4 : ℝ) := hC.2.2.2
  have hAd : ‖A - T‖ < (1 / 8 : ℝ) := h.2.2.2.2.2.1
  have hAn : ‖A‖ < (9 / 8 : ℝ) := h.2.2.2.2.2.2.1
  refine ⟨hz, ⟨hCompare.1, hCompare.2.1, hCompare.2.2.2 ⟨hSq, hCq⟩⟩, ?_⟩
  have hT : (1 / 2 : ℝ) • (1 + T) = P := by dsimp only [T]; module
  have hd : actualSignProjection S - P = (1 / 2 : ℝ) • (A * (C - 1) + (A - T)) := by
    calc
      _ = (1 / 2 : ℝ) • ((1 + A * C) - (1 + T)) := by
        rw [smul_sub, hT]; rfl
      _ = _ := by congr 1; noncomm_ring
  have hmul : ‖A * (C - 1)‖ ≤ (9 / 8 : ℝ) * (1 / 4 : ℝ) :=
    (norm_mul_le _ _).trans (mul_le_mul hAn.le hCd.le (norm_nonneg _) (by norm_num))
  have hadd := norm_add_le (A * (C - 1)) (A - T)
  rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
  linarith

private theorem inverse_root_smooth_composition {I : Type u} [Fintype I] [DecidableEq I]
    {U : Set E4} {Z : E4 → AmbientMatrix I} {k : ℕ∞}
    (hZ : ContDiffOn ℝ k Z U) (hball : ∀ x ∈ U, ‖Z x‖ < 1) :
    ContDiffOn ℝ k (fun x => actualInverseRoot (Z x)) U := by
  have hs := (the_actual_inverse_root_has_all_orders_on_its_same_open_ball I).2.2
  have hk : ContDiffOn ℝ k (actualInverseRoot (I := I)) (Metric.ball 0 1) :=
    hs.of_le (WithTop.coe_le_coe.mpr le_top)
  exact hk.comp hZ (fun x hx => by simpa only [Metric.mem_ball, dist_zero_right] using hball x hx)

private theorem double_sub_one_smooth {I : Type u} [Fintype I] [DecidableEq I]
    {U : Set E4} {S : E4 → AmbientMatrix I} {k : ℕ∞}
    (hS : ContDiffOn ℝ k S U) : ContDiffOn ℝ k (fun x => (2 : ℝ) • S x - 1) U := by
  have hTwo : ContDiffOn ℝ k (fun _ : E4 => (2 : ℝ)) U := contDiffOn_const
  have hOne : ContDiffOn ℝ k (fun _ : E4 => (1 : AmbientMatrix I)) U := contDiffOn_const
  exact (hTwo.smul hS).sub hOne

private theorem sign_test_smooth {I : Type u} [Fintype I] [DecidableEq I]
    {U : Set E4} {S : E4 → AmbientMatrix I} {k : ℕ∞}
    (hS : ContDiffOn ℝ k S U) : ContDiffOn ℝ k (fun x => signTest (S x)) U := by
  have hA := double_sub_one_smooth hS
  exact (hA.mul hA).sub contDiffOn_const

theorem the_actual_sign_projection_is_smooth_on_its_spectral_domain :
    ExpectedActualSignProjectionIsSmoothOnItsSpectralDomain.{u} := by
  intro I _ _ U S k hS hball
  have hA := double_sub_one_smooth hS
  have hC := inverse_root_smooth_composition (sign_test_smooth hS) hball
  have hOne : ContDiffOn ℝ k (fun _ : E4 => (1 : AmbientMatrix I)) U := contDiffOn_const
  have hHalf : ContDiffOn ℝ k (fun _ : E4 => (1 / 2 : ℝ)) U := contDiffOn_const
  exact hHalf.smul (hOne.add (hA.mul hC))

/-! ### The exact unitary block action -/

private def deckConjHom {I : Type u} [Fintype I] [DecidableEq I]
    (B : AmbientMatrix I) (hB : Bᴴ * B = 1) (hB' : B * Bᴴ = 1) :
    AmbientMatrix I →ₐ[ℝ] AmbientMatrix I where
  toFun X := B * X * Bᴴ
  map_one' := by rw [mul_one, hB']
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' X Y := by rw [mul_add, add_mul]
  map_mul' X Y := by
    change B * (X * Y) * Bᴴ = (B * X * Bᴴ) * (B * Y * Bᴴ)
    calc
      _ = B * X * (Bᴴ * B) * Y * Bᴴ := by rw [hB, mul_one, mul_assoc B X]
      _ = _ := by simp only [mul_assoc]
  commutes' r := by
    change B * algebraMap ℝ (AmbientMatrix I) r * Bᴴ = _
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, mul_one, hB']

private theorem deck_sandwich_norm_le {I : Type u} [Fintype I] [DecidableEq I]
    {B : AmbientMatrix I} (hB : Bᴴ * B = 1) (X : AmbientMatrix I) :
    ‖B * X * Bᴴ‖ ≤ ‖X‖ := by
  have hOne : ‖(1 : AmbientMatrix I)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hs := Matrix.l2_opNorm_conjTranspose_mul_self B
  rw [hB] at hs
  have hn : ‖B‖ ≤ 1 := by
    by_contra! h
    have hp : 0 < ‖B‖ * (‖B‖ - 1) :=
      mul_pos (lt_trans zero_lt_one h) (sub_pos.mpr h)
    nlinarith
  calc
    ‖B * X * Bᴴ‖ ≤ ‖B * X‖ * ‖Bᴴ‖ := norm_mul_le _ _
    _ ≤ (‖B‖ * ‖X‖) * ‖Bᴴ‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ‖X‖ := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact (mul_le_of_le_one_right (by positivity) hn).trans
        (mul_le_of_le_one_left (norm_nonneg _) hn)

theorem the_actual_sign_projection_respects_its_original_deck_block :
    ExpectedActualSignProjectionRespectsItsOriginalDeckBlock.{u} := by
  intro I _ _ p w x S B hB hB' hnear
  let J := deckConjHom B hB hB'
  have htest : signTest (J S) = J (signTest S) := by
    simp [signTest, map_sub, map_mul, map_smul]
  have hroot := the_actual_inverse_root_carries_its_original_deck_blocks I p w x (signTest S)
    hnear hB hB'
  have hroot' : actualInverseRoot (J (signTest S)) = J (actualInverseRoot (signTest S)) := hroot.2
  change signTest (J S) = J (signTest S) ∧ ‖signTest (J S)‖ < 1 ∧
    actualSignProjection (J S) = J (actualSignProjection S)
  refine ⟨htest, htest.symm ▸ hroot.1, ?_⟩
  simp [actualSignProjection, htest, hroot', map_add, map_sub, map_mul, map_smul]

/-! ### The polar comparison on its original image -/

theorem the_actual_polar_test_stays_in_the_same_projection_blocks :
    ExpectedActualPolarTestStaysInTheSameProjectionBlocks.{u} := by
  intro I _ _ P Q hP hQ
  let D : AmbientMatrix I := 1 + P * (Q - P) * P
  have h := the_actual_polar_denominator_has_its_same_summands_and_buffer I P Q
    hP.1 hP.2.1 hQ.1 hQ.2.1
  have hD : Dᴴ = D := h.1
  have hDP : D * P = P * D := h.2.1
  have hd : actualPolarTest P Q = D - 1 := congrArg (· - 1) h.2.2.1.symm
  obtain ⟨J, _, hJ, _⟩ := the_actual_quaternionic_comparison_uses_its_real_algebra_action I
  have hDq : J D = D := (hJ D).trans (h.2.2.2.2 ⟨hP.2.2, hQ.2.2⟩)
  rw [hd]
  refine ⟨by simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hD], ?_, ?_,
    h.2.2.2.1⟩
  · rw [← hJ]
    simp only [map_sub, map_one, hDq]
  · simp only [sub_mul, mul_sub, mul_one, one_mul, hDP]

theorem the_actual_polar_formula_gives_its_own_full_image_comparison :
    ExpectedActualPolarFormulaGivesItsOwnFullImageComparison.{u} := by
  intro I _ _ P Q V hP hQ hnear
  let Z := actualPolarTest P Q
  let R := actualInverseRoot Z
  have hTest := the_actual_polar_test_stays_in_the_same_projection_blocks I P Q hP hQ
  have hz : ‖Z‖ < 1 := hTest.2.2.2.trans_lt hnear
  have hR := the_actual_polar_denominator_gets_its_exact_inverse_root I P Q hP.1 hP.2.1 hQ.1 hz
  have hCompare := the_actual_polar_comparison_uses_the_same_original_image I P Q R
    hP.1 hP.2.1 hQ.1 hQ.2.1 hnear hR.1 hR.2.1 hR.2.2
  exact ⟨hCompare.1, hCompare.2.1, hCompare.2.2.1, hCompare.2.2.2.1,
    hCompare.2.2.2.2 ⟨hP.2.2, hQ.2.2,
      the_actual_quaternionic_inverse_root_stays_in_the_same_fixed_algebra I Z hz hTest.2.1⟩⟩

theorem the_actual_polar_comparison_retains_its_original_deck_block :
    ExpectedActualPolarComparisonRetainsItsOriginalDeckBlock.{u} := by
  intro I _ _ p w x P Q B hB hB' hnear
  let J := deckConjHom B hB hB'
  have htest : actualPolarTest (J P) (J Q) = J (actualPolarTest P Q) := by
    simp [actualPolarTest, map_add, map_sub, map_mul]
  have hroot := the_actual_inverse_root_carries_its_original_deck_blocks I p w x
    (actualPolarTest P Q) hnear hB hB'
  have hroot' : actualInverseRoot (J (actualPolarTest P Q)) = J (actualInverseRoot (actualPolarTest P Q)) :=
    hroot.2
  change actualPolarTest (J P) (J Q) = J (actualPolarTest P Q) ∧
    ‖actualPolarTest (J P) (J Q)‖ < 1 ∧
    actualPolarComparison (J P) (J Q) = J (actualPolarComparison P Q)
  refine ⟨htest, htest.symm ▸ hroot.1, ?_⟩
  simp [actualPolarComparison, htest, hroot', map_mul]

theorem the_actual_polar_comparison_retains_the_same_local_regularity :
    ExpectedActualPolarComparisonRetainsTheSameLocalRegularity.{u} := by
  intro I _ _ U P Q k hball
  have hmaps : MapsTo (fun x => actualPolarTest (P x) (Q x)) U (Metric.ball 0 1) := by
    intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using hball x hx
  constructor
  · intro hP hQ
    have hTest : ContinuousOn (fun x => actualPolarTest (P x) (Q x)) U :=
      (((hP.mul hQ).mul hP).add (continuousOn_const.sub hP)).sub continuousOn_const
    have hRoot := (the_actual_inverse_root_has_all_orders_on_its_same_open_ball I).2.2.continuousOn
    exact (hQ.mul hP).mul (hRoot.comp hTest hmaps)
  · intro hP hQ
    have hTest : ContDiffOn ℝ k (fun x => actualPolarTest (P x) (Q x)) U :=
      (((hP.mul hQ).mul hP).add (contDiffOn_const.sub hP)).sub contDiffOn_const
    exact (hQ.mul hP).mul (inverse_root_smooth_composition hTest hball)

theorem the_actual_polar_comparison_carries_the_same_original_frame_columns :
    ExpectedActualPolarComparisonCarriesTheSameOriginalFrameColumns.{u} := by
  intro I _ _ P Q F V hP hQ hnear hFF hFP
  have h := the_actual_polar_formula_gives_its_own_full_image_comparison I P Q hP hQ hnear
  have hVstar : Vᴴ * V = P := h.1
  have hVV : V * Vᴴ = Q := h.2.1
  have hVP : V * P = V := h.2.2.2.1
  have hPF : P * F = F := by rw [← hFP, Matrix.mul_assoc, hFF, Matrix.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Fᴴ, ← Matrix.mul_assoc Vᴴ,
      hVstar, hPF, hFF]
  · calc
      _ = V * (F * Fᴴ) * Vᴴ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Q := by rw [hFP, hVP, hVV]
  · rw [← Matrix.mul_assoc, hVstar, hPF]

/-! ### One invariant open window for the same Coulomb cocycle -/

private theorem isOpen_strict_window {U : Set E4} {f : E4 → ℝ} {r : ℝ}
    (hU : IsOpen U) (hf : ContinuousOn f U) : IsOpen (U ∩ {x | f x < r}) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hc := (hf x hx.1).continuousAt (hU.mem_nhds hx.1)
  exact inter_mem (hU.mem_nhds hx.1) (hc.preimage_mem_nhds (Iio_mem_nhds hx.2))

theorem the_actual_coulomb_cocycle_has_its_same_smooth_deck_equivariant_projection :
    ExpectedActualCoulombCocycleHasItsSameSmoothDeckEquivariantProjection.{u,v} := by
  intro I Γ _ _ _ _ D p w O K U η h B hNative hK hU hKU hCover hO hMaps hDeckO
    hη hSupport hPos hWeight hc hcont hDeck
  obtain ⟨P, S, hPC, hLocal, hP, hPequiv, hS, hSf, hSequiv, hnear⟩ :=
    the_actual_coulomb_cocycle_gets_its_own_near_smooth_projection_input I Γ
      D p w O K U η h hNative hK hU hKU hCover hO hMaps hDeckO
      hη hSupport hPos hWeight hc hcont hDeck
  let Q := fun x => actualSignProjection (S x)
  let V := fun x => actualPolarComparison (P x) (Q x)
  let U₀ : Set E4 := U ∩ {x | ‖signTest (S x)‖ < 1}
  let W : Set E4 := U₀ ∩ {x | ‖Q x - P x‖ < 1}

  have hQuarter (x : E4) (hx : x ∈ K) :
      ‖signTest (S x)‖ < (17 / 64 : ℝ) ∧ IsNativeProjection (Q x) ∧
      ‖Q x - P x‖ < (1 / 4 : ℝ) :=
    the_actual_sign_projection_stays_within_its_original_quarter_buffer I (P x) (S x)
      (hP x (hKU hx)) (hSf x).1 (hSf x).2 (hnear x hx)
  have hKW : K ⊆ W := by
    intro x hx
    exact ⟨⟨hKU hx, (hQuarter x hx).1.trans (by norm_num)⟩,
      (hQuarter x hx).2.2.trans (by norm_num)⟩
  have hU₀ : IsOpen U₀ :=
    isOpen_strict_window hU (sign_test_smooth (k := ⊤) hS.contDiffOn).continuousOn.norm
  have hQ₀ : ContDiffOn ℝ ∞ Q U₀ :=
    the_actual_sign_projection_is_smooth_on_its_spectral_domain I U₀ S ⊤
      hS.contDiffOn (fun _ hx => hx.2)
  have hP₀ : ContinuousOn P U₀ := hPC.mono inter_subset_left
  have hW : IsOpen W := isOpen_strict_window hU₀ (hQ₀.continuousOn.sub hP₀).norm
  have hW₀ : W ⊆ U₀ := inter_subset_left
  have hWU : W ⊆ U := hW₀.trans inter_subset_left

  have hDeckSign (g : Γ) (x : E4) (hx : x ∈ U₀) :
      ‖signTest (S (D g x))‖ < 1 ∧ Q (D g x) = B g * Q x * (B g)ᴴ := by
    have hu := hNative.2.2.2.1 g
    have hs := the_actual_sign_projection_respects_its_original_deck_block I
      (p g) (fun i _ => w g i) 0 (S x) hu.1 hu.2.1 hx.2
    change ‖signTest (S (D g x))‖ < 1 ∧ actualSignProjection (S (D g x)) = _
    rw [hSequiv g x]
    exact hs.2
  have hWDeck (g : Γ) : MapsTo (D g) W W := by
    intro x hx
    have hxu := hWU hx
    have hsign := hDeckSign g x (hW₀ hx)
    have hdist : Q (D g x) - P (D g x) = B g * (Q x - P x) * (B g)ᴴ := by
      rw [hsign.2, hPequiv g x hxu, mul_sub, sub_mul]
    refine ⟨⟨(hMaps g).1 hxu, hsign.1⟩, ?_⟩
    change ‖Q (D g x) - P (D g x)‖ < 1
    rw [hdist]
    exact (deck_sandwich_norm_le (hNative.2.2.2.1 g).1 (Q x - P x)).trans_lt hx.2

  have hProjQ (x : E4) (hx : x ∈ W) : IsNativeProjection (Q x) :=
    the_actual_sign_formula_gives_its_own_native_projection I (S x)
      (hSf x).1 (hSf x).2 (hW₀ hx).2
  have hPolarDomain (x : E4) (hx : x ∈ W) : ‖actualPolarTest (P x) (Q x)‖ < 1 :=
    (the_actual_polar_test_stays_in_the_same_projection_blocks I (P x) (Q x)
      (hP x (hWU hx)) (hProjQ x hx)).2.2.2.trans_lt hx.2
  have hVcont : ContinuousOn V W :=
    (the_actual_polar_comparison_retains_the_same_local_regularity I W P Q ⊤ hPolarDomain).1
      (hPC.mono hWU) (hQ₀.continuousOn.mono hW₀)
  refine ⟨P, S, W, ?_⟩
  refine ⟨hW, hKW, hWU, hWDeck, hLocal, hP, hPC, hS, hQ₀.mono hW₀,
    fun x hx => ⟨hProjQ x hx, hx.2⟩, fun x hx => (hQuarter x hx).2.2, hVcont,
    ?_, fun x hx => the_actual_polar_formula_gives_its_own_full_image_comparison I (P x) (Q x)
      (hP x (hWU hx)) (hProjQ x hx) hx.2⟩
  intro g x hx
  have hq := (hDeckSign g x (hW₀ hx)).2
  refine ⟨hq, ?_⟩
  change actualPolarComparison (P (D g x)) (Q (D g x)) = _
  rw [hPequiv g x (hWU hx), hq]
  have hu := hNative.2.2.2.1 g
  exact (the_actual_polar_comparison_retains_its_original_deck_block I
    (p g) (fun i _ => w g i) 0 (P x) (Q x) hu.1 hu.2.1 (hPolarDomain x hx)).2.2

end KnotHolonomy.ProofExecution20261113.OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap
