import KnotHolonomy.ProofExecution20261113.OriginalOneActualFixedColumnRaisesTheFullIndexAndFillsTheMissingRange
import KnotHolonomy.ProofExecution20261113.OriginalLocalCompressedTargetsAlreadyGiveTheSurjectiveTwoPlane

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
open KnotHolonomy.ProofExecution20261113.OriginalOneActualFixedColumnRaisesTheFullIndexAndFillsTheMissingRange
open KnotHolonomy.ProofExecution20261113.OriginalLocalCompressedTargetsAlreadyGiveTheSurjectiveTwoPlane

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameLocalPairsGiveASurjectionWithOneFixedColumn

universe u

private theorem vanishes_on_pair_span {Y : Type u}
    [AddCommGroup Y] [Module ℝ Y] (ell : Y →ₗ[ℝ] ℝ)
    (pairs₀ : Set (Y × Y)) (pairs : List (Y × Y))
    (hpairs : ∀ p ∈ pairs, p ∈ pairs₀)
    (hzero : ∀ p ∈ pairs₀, ell p.1 = 0 ∧ ell p.2 = 0) :
    Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2} ≤
      LinearMap.ker ell := by
  apply Submodule.span_le.mpr
  rintro y ⟨p, hp, rfl | rfl⟩
  · exact (hzero p (hpairs p hp)).1
  · exact (hzero p (hpairs p hp)).2

theorem the_same_local_pairs_give_a_surjection_with_one_fixed_column :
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
        (A : Y →L[ℝ] H₀) (π : H₀ →L[ℝ] W) (pairs₀ : Set (Y × Y)) (S : Set Y),
      Dense S → (∀ y : Y, π (A y) = 0 → y - (ell y / ell f) • f ∈ T.range) →
      let N := Submodule.span ℝ ((fun p : Y × Y => π (A p.1)) '' pairs₀)
      (∀ y ∈ S, ∀ x : M₀, ∃ η : M₀ → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
        ∀ ξ : M₀ → ℝ, Good ξ → ∃ f : H₀,
          (∀ᵐ q ∂μ, f q = (η q ^ 2 * ξ q) • ((A y) q)) ∧ π f ∈ N) →
      (∀ p ∈ pairs₀, Q (ι p.1) = ι p.1 ∧ Q (ι p.2) = ι p.2 ∧
        K (ι p.1) = ι p.2 ∧ K (ι p.2) = -ι p.1) →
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
        ((∀ p ∈ pairs₀, ell p.1 = 0 ∧ ell p.2 = 0) →
          (∀ v, ell (L v) = 0) ∧
          ∀ v : V, ell ((D + L) v) = 0 → (ofLp v).2 = 0) := by
  intro X Y Z _ _ _ _ _ _ _ _ P J ι Q K hι hPP hPJ hJP hJJ T hT hi
    f ell hellT hf hfix hQ hK hfQ hfK M₀ _ _ _ _ μ H₀ Good W _ _ _ A π pairs₀ S
    hS hRange N hloc hnormal V
  obtain ⟨D, P', J', hD, hP, hJ, hFred, hidx, hpp, hpj, hjp, hjj,
      hfixed, hcovP, hcovJ, hr, _hfill⟩ :=
    one_actual_fixed_column_raises_the_full_index_and_fills_the_missing_range
      X Y Z P J ι Q K hι hPP hPJ hJP hJJ T hT hi f ell hellT hf hfix hQ hK hfQ hfK
  have hR : ∀ y : Y, π (A y) = 0 → y ∈ D.range :=
    fun y hy => (hr y).mpr (hRange y hy)
  obtain ⟨pairs, hpairs, hspan, L, hL, hc, hF, hiL, hzero, hLP, hLJ, hker,
      hsurj, hrank, hrot⟩ :=
    local_compressed_targets_already_give_the_surjective_two_plane
      V Y Z P' J' ι Q K hι hpp hpj hjp hjj D hFred hidx hfixed hcovP hcovJ
      M₀ μ W A π pairs₀ S hS hR hloc hnormal
  refine ⟨D, P', J', hD, hP, hJ, pairs, hpairs, hspan, L, hL, hc, hF, hiL,
    hzero, hLP, hLJ, hker, hsurj, hrank, hrot, ?_, ?_⟩
  · intro v
    let w : V := toLp 2 ((ofLp v).1, 0)
    have he : P' v = P' w := (hP v).trans (hP w).symm
    have hw : P' (v - w) = 0 := by
      rw [map_sub, he, sub_self]
    have hz := hzero _ hw
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  · intro hall
    have hvan : ∀ v : V, ell (L v) = 0 :=
      fun v => vanishes_on_pair_span ell pairs₀ pairs hpairs hall (hL v)
    refine ⟨hvan, ?_⟩
    intro v hv
    change ell (D v + L v) = 0 at hv
    rw [map_add, hvan, add_zero, hD, map_add, hellT, zero_add, map_smul,
      smul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_right hf.ne'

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
        (A : Y →L[ℝ] H₀) (π : H₀ →L[ℝ] W) (pairs₀ : Set (Y × Y)) (S : Set Y),
      Dense S → (∀ y : Y, π (A y) = 0 → y - (ell y / ell f) • f ∈ T.range) →
      let N := Submodule.span ℝ ((fun p : Y × Y => π (A p.1)) '' pairs₀)
      (∀ y ∈ S, ∀ x : M₀, ∃ η : M₀ → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
        ∀ ξ : M₀ → ℝ, Good ξ → ∃ f : H₀,
          (∀ᵐ q ∂μ, f q = (η q ^ 2 * ξ q) • ((A y) q)) ∧ π f ∈ N) →
      (∀ p ∈ pairs₀, Q (ι p.1) = ι p.1 ∧ Q (ι p.2) = ι p.2 ∧
        K (ι p.1) = ι p.2 ∧ K (ι p.2) = -ι p.1) →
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
        ((∀ p ∈ pairs₀, ell p.1 = 0 ∧ ell p.2 = 0) →
          (∀ v, ell (L v) = 0) ∧
          ∀ v : V, ell ((D + L) v) = 0 → (ofLp v).2 = 0) := the_same_local_pairs_give_a_surjection_with_one_fixed_column.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameLocalPairsGiveASurjectionWithOneFixedColumn
