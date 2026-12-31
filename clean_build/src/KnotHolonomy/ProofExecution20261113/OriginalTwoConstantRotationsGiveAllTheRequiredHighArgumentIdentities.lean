import KnotHolonomy.ProofExecution20261113.OriginalTheFourActualHighRotationsDirectlySupplyTheCompactCorrection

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
open WithLp
open KnotHolonomy.ProofExecution20261113.OriginalTheFourActualHighRotationsDirectlySupplyTheCompactCorrection

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoConstantRotationsGiveAllTheRequiredHighArgumentIdentities

universe u

theorem two_constant_rotations_give_all_the_required_high_argument_identities :
    ∀ (X Y Z : Type u)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      [AddCommGroup Z] [Module ℝ Z]
      (P J : X →L[ℝ] X) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z),
      Function.Injective ι →
      (∀ x, P (P x) = P x) →
      (∀ x, P (J x) = J x) →
      (∀ x, J (P x) = J x) →
      (∀ x, J (J x) = -P x) →
      ∀ T : X →L[ℝ] Y, T.IsFredholm → T.index = 1 →
      ∀ (f : Y) (ell : Y →ₗ[ℝ] ℝ),
      (∀ x, ell (T x) = 0) → 0 < ell f →
      (∀ x, P x = 0 → T x = 0 → x = 0) →
      (∀ x, ι (T (P x)) = Q (ι (T x))) →
      (∀ x, ι (T (J x)) = K (ι (T x))) →
      Q (ι f) = 0 → K (ι f) = 0 →
      ∀ (M₀ : Type) [TopologicalSpace M₀] [ChartedSpace (Model 4) M₀]
        [SigmaCompactSpace M₀] [MeasurableSpace M₀] (μ : Measure M₀),
      let H₀ := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      let Good := fun m : M₀ → ℝ =>
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        (A : Y →L[ℝ] H₀) (π : H₀ →L[ℝ] W) (B : X →L[ℝ] X →L[ℝ] Y) (S : Set Y),
      (∀ p z, P p = 0 →
        ι (B p (z - (2 : ℝ) • P z)) = ι (B p z) - (2 : ℝ) • Q (ι (B p z)) ∧
        ι (B p (z - P z + J z)) = ι (B p z) - Q (ι (B p z)) + K (ι (B p z))) →
      let pairs₀ : Set (Y × Y) :=
        {v | ∃ p z : X, P p = 0 ∧ v = (-B p (J z), B p (P z))}
      Dense S → (∀ y : Y, π (A y) = 0 → y - (ell y / ell f) • f ∈ T.range) →
      (∀ y ∈ S, ∀ x : M₀, ∃ η : M₀ → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
        ∀ ξ : M₀ → ℝ, Good ξ → ∃ (g : H₀) (p z : Fin 4 → X),
          (∀ᵐ q ∂μ, g q = (η q ^ 2 * ξ q) • ((A y) q)) ∧
          (∀ i, P (p i) = 0) ∧ π (g - A (∑ i, -B (p i) (J (z i)))) = 0) →
      let V := WithLp 2 (X × ℝ)
      ∃ D : V →L[ℝ] Y, ∃ P' J' : V →L[ℝ] V,
        (∀ v : V, D v = T (ofLp v).1 + (ofLp v).2 • f) ∧
        (∀ v : V, P' v = toLp 2 (P (ofLp v).1, 0)) ∧
        (∀ v : V, J' v = toLp 2 (J (ofLp v).1, 0)) ∧
      ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ pairs₀) ∧
      D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ ∧
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∃ L : V →L[ℝ] Y,
        (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V → Y) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P' v = 0 → L v = 0) ∧
        (∀ v, ι (L (P' v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J' v)) = K (ι (L v))) ∧
        (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) ∧
        Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
        (∀ (v : V) (c s : ℝ), ι (L (v - P' v + c • P' v + s • J' v)) =
          c • ι (L v) + s • K (ι (L v))) ∧
        (∀ v : V, L v = L (toLp 2 ((ofLp v).1, 0))) ∧
        ((∀ p z, P p = 0 → ell (B p (P z)) = 0) →
          (∀ v, ell (L v) = 0) ∧
          ∀ v : V, ell ((D + L) v) = 0 → (ofLp v).2 = 0) := by
  intro X Y Z _ _ _ _ _ _ _ _ P J ι Q K hι hPP hPJ hJP hJJ T hT hi
    f ell hellT hf hfix hQ hK hfQ hfK M₀ _ _ _ _ μ H₀ Good W _ _ _ A π B S hrot
  have hread : ∀ p z, P p = 0 → Q (ι (B p z)) = ι (B p (P z)) ∧
      K (ι (B p z)) = ι (B p (J z)) := by
    intro p z hp
    obtain ⟨hhalf, hquarter⟩ := hrot p z hp
    rw [map_sub, map_smul, map_sub, map_smul] at hhalf
    have hproj : Q (ι (B p z)) = ι (B p (P z)) := by
      apply smul_right_injective Z (two_ne_zero : (2 : ℝ) ≠ 0)
      exact sub_right_inj.mp hhalf.symm
    refine ⟨hproj, ?_⟩
    rw [map_add, map_sub, map_add, map_sub, hproj] at hquarter
    exact add_left_cancel hquarter.symm
  exact the_four_actual_high_rotations_directly_supply_the_compact_correction
    X Y Z P J ι Q K hι hPP hPJ hJP hJJ T hT hi f ell hellT hf hfix hQ hK hfQ hfK
    M₀ μ W A π B S hread

private theorem checkedExpected :
  ∀ (X Y Z : Type u)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      [AddCommGroup Z] [Module ℝ Z]
      (P J : X →L[ℝ] X) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z),
      Function.Injective ι →
      (∀ x, P (P x) = P x) →
      (∀ x, P (J x) = J x) →
      (∀ x, J (P x) = J x) →
      (∀ x, J (J x) = -P x) →
      ∀ T : X →L[ℝ] Y, T.IsFredholm → T.index = 1 →
      ∀ (f : Y) (ell : Y →ₗ[ℝ] ℝ),
      (∀ x, ell (T x) = 0) → 0 < ell f →
      (∀ x, P x = 0 → T x = 0 → x = 0) →
      (∀ x, ι (T (P x)) = Q (ι (T x))) →
      (∀ x, ι (T (J x)) = K (ι (T x))) →
      Q (ι f) = 0 → K (ι f) = 0 →
      ∀ (M₀ : Type) [TopologicalSpace M₀] [ChartedSpace (Model 4) M₀]
        [SigmaCompactSpace M₀] [MeasurableSpace M₀] (μ : Measure M₀),
      let H₀ := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      let Good := fun m : M₀ → ℝ =>
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        (A : Y →L[ℝ] H₀) (π : H₀ →L[ℝ] W) (B : X →L[ℝ] X →L[ℝ] Y) (S : Set Y),
      (∀ p z, P p = 0 →
        ι (B p (z - (2 : ℝ) • P z)) = ι (B p z) - (2 : ℝ) • Q (ι (B p z)) ∧
        ι (B p (z - P z + J z)) = ι (B p z) - Q (ι (B p z)) + K (ι (B p z))) →
      let pairs₀ : Set (Y × Y) :=
        {v | ∃ p z : X, P p = 0 ∧ v = (-B p (J z), B p (P z))}
      Dense S → (∀ y : Y, π (A y) = 0 → y - (ell y / ell f) • f ∈ T.range) →
      (∀ y ∈ S, ∀ x : M₀, ∃ η : M₀ → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
        ∀ ξ : M₀ → ℝ, Good ξ → ∃ (g : H₀) (p z : Fin 4 → X),
          (∀ᵐ q ∂μ, g q = (η q ^ 2 * ξ q) • ((A y) q)) ∧
          (∀ i, P (p i) = 0) ∧ π (g - A (∑ i, -B (p i) (J (z i)))) = 0) →
      let V := WithLp 2 (X × ℝ)
      ∃ D : V →L[ℝ] Y, ∃ P' J' : V →L[ℝ] V,
        (∀ v : V, D v = T (ofLp v).1 + (ofLp v).2 • f) ∧
        (∀ v : V, P' v = toLp 2 (P (ofLp v).1, 0)) ∧
        (∀ v : V, J' v = toLp 2 (J (ofLp v).1, 0)) ∧
      ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ pairs₀) ∧
      D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ ∧
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∃ L : V →L[ℝ] Y,
        (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V → Y) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P' v = 0 → L v = 0) ∧
        (∀ v, ι (L (P' v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J' v)) = K (ι (L v))) ∧
        (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) ∧
        Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
        (∀ (v : V) (c s : ℝ), ι (L (v - P' v + c • P' v + s • J' v)) =
          c • ι (L v) + s • K (ι (L v))) ∧
        (∀ v : V, L v = L (toLp 2 ((ofLp v).1, 0))) ∧
        ((∀ p z, P p = 0 → ell (B p (P z)) = 0) →
          (∀ v, ell (L v) = 0) ∧
          ∀ v : V, ell ((D + L) v) = 0 → (ofLp v).2 = 0) := two_constant_rotations_give_all_the_required_high_argument_identities.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTwoConstantRotationsGiveAllTheRequiredHighArgumentIdentities
