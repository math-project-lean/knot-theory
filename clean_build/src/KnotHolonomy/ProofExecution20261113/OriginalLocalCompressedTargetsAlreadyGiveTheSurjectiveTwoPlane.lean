import KnotHolonomy.ProofExecution20261113.OriginalOneCompactInductionSelectsAllTheNeededNormalPairs
import KnotHolonomy.ProofExecution20261113.OriginalTheSameFiniteCorrectionHasASurjectiveNormalTwoPlane

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalOneCompactInductionSelectsAllTheNeededNormalPairs
open KnotHolonomy.ProofExecution20261113.OriginalTheSameFiniteCorrectionHasASurjectiveNormalTwoPlane

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalCompressedTargetsAlreadyGiveTheSurjectiveTwoPlane

universe u

theorem local_compressed_targets_already_give_the_surjective_two_plane :
    ∀ (V Y Z : Type u)
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      [AddCommGroup Z] [Module ℝ Z]
      (P J : V →L[ℝ] V) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z),
      Function.Injective ι →
      (∀ v, P (P v) = P v) →
      (∀ v, P (J v) = J v) →
      (∀ v, J (P v) = J v) →
      (∀ v, J (J v) = -P v) →
      ∀ D : V →L[ℝ] Y, D.IsFredholm → D.index = 2 →
      (∀ v, P v = 0 → D v = 0 → v = 0) →
      (∀ v, ι (D (P v)) = Q (ι (D v))) →
      (∀ v, ι (D (J v)) = K (ι (D v))) →
      ∀ (M₀ : Type) [TopologicalSpace M₀] [ChartedSpace (Model 4) M₀]
        [SigmaCompactSpace M₀] [MeasurableSpace M₀] (μ : Measure M₀),
      let H₀ := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      let Good := fun m : M₀ → ℝ =>
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        (A : Y →L[ℝ] H₀) (π : H₀ →L[ℝ] W) (T : Set (Y × Y)) (S : Set Y),
      Dense S → (∀ y : Y, π (A y) = 0 → y ∈ D.range) →
      let N := Submodule.span ℝ ((fun p : Y × Y => π (A p.1)) '' T)
      (∀ y ∈ S, ∀ x : M₀, ∃ η : M₀ → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
        ∀ ξ : M₀ → ℝ, Good ξ → ∃ f : H₀,
          (∀ᵐ q ∂μ, f q = (η q ^ 2 * ξ q) • ((A y) q)) ∧ π f ∈ N) →
      (∀ p ∈ T, Q (ι p.1) = ι p.1 ∧ Q (ι p.2) = ι p.2 ∧
        K (ι p.1) = ι p.2 ∧ K (ι p.2) = -ι p.1) →
      ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ T) ∧
      D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ ∧
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∃ L : V →L[ℝ] Y,
        (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V → Y) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P v = 0 → L v = 0) ∧
        (∀ v, ι (L (P v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J v)) = K (ι (L v))) ∧
        (∀ v, (D + L) v = 0 → P v = v ∧ (D + L) (J v) = 0) ∧
        Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
        ∀ (v : V) (c s : ℝ), ι (L (v - P v + c • P v + s • J v)) =
          c • ι (L v) + s • K (ι (L v)) := by
  intro V Y Z _ _ _ _ _ _ _ _ P J ι Q K hι hPP hPJ hJP hJJ D hD hi
    hfix hQ hK M₀ _ _ _ _ μ H₀ Good W _ _ _ A π T S hS hRange N hloc hnormal
  obtain ⟨pairs, hpairs, hfill⟩ :=
    one_compact_induction_selects_all_the_needed_normal_pairs
      M₀ μ V Y W D A π T S hS hRange hloc
  refine ⟨pairs, hpairs, hfill, ?_⟩
  exact the_same_finite_correction_has_a_surjective_normal_two_plane
    V Y Z P J ι Q K hι hPP hPJ hJP hJJ D hD hi hfix hQ hK pairs
    (fun p hp => hnormal p (hpairs p hp)) hfill

private theorem checkedExpected :
  ∀ (V Y Z : Type u)
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      [AddCommGroup Z] [Module ℝ Z]
      (P J : V →L[ℝ] V) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z),
      Function.Injective ι →
      (∀ v, P (P v) = P v) →
      (∀ v, P (J v) = J v) →
      (∀ v, J (P v) = J v) →
      (∀ v, J (J v) = -P v) →
      ∀ D : V →L[ℝ] Y, D.IsFredholm → D.index = 2 →
      (∀ v, P v = 0 → D v = 0 → v = 0) →
      (∀ v, ι (D (P v)) = Q (ι (D v))) →
      (∀ v, ι (D (J v)) = K (ι (D v))) →
      ∀ (M₀ : Type) [TopologicalSpace M₀] [ChartedSpace (Model 4) M₀]
        [SigmaCompactSpace M₀] [MeasurableSpace M₀] (μ : Measure M₀),
      let H₀ := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      let Good := fun m : M₀ → ℝ =>
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        (A : Y →L[ℝ] H₀) (π : H₀ →L[ℝ] W) (T : Set (Y × Y)) (S : Set Y),
      Dense S → (∀ y : Y, π (A y) = 0 → y ∈ D.range) →
      let N := Submodule.span ℝ ((fun p : Y × Y => π (A p.1)) '' T)
      (∀ y ∈ S, ∀ x : M₀, ∃ η : M₀ → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
        ∀ ξ : M₀ → ℝ, Good ξ → ∃ f : H₀,
          (∀ᵐ q ∂μ, f q = (η q ^ 2 * ξ q) • ((A y) q)) ∧ π f ∈ N) →
      (∀ p ∈ T, Q (ι p.1) = ι p.1 ∧ Q (ι p.2) = ι p.2 ∧
        K (ι p.1) = ι p.2 ∧ K (ι p.2) = -ι p.1) →
      ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ T) ∧
      D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ ∧
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∃ L : V →L[ℝ] Y,
        (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V → Y) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P v = 0 → L v = 0) ∧
        (∀ v, ι (L (P v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J v)) = K (ι (L v))) ∧
        (∀ v, (D + L) v = 0 → P v = v ∧ (D + L) (J v) = 0) ∧
        Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
        ∀ (v : V) (c s : ℝ), ι (L (v - P v + c • P v + s • J v)) =
          c • ι (L v) + s • K (ι (L v)) := local_compressed_targets_already_give_the_surjective_two_plane.{u}

end KnotHolonomy.ProofExecution20261113.OriginalLocalCompressedTargetsAlreadyGiveTheSurjectiveTwoPlane
