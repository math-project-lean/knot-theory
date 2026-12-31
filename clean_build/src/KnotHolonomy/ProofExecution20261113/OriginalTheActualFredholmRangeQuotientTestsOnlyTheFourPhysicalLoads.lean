import KnotHolonomy.ProofExecution20261113.OriginalAnOntoScalarBlockNeedsNoSecondRowCurvatureIdentity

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
open KnotHolonomy.ProofExecution20261113.OriginalAnOntoScalarBlockNeedsNoSecondRowCurvatureIdentity

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualFredholmRangeQuotientTestsOnlyTheFourPhysicalLoads

universe u

private theorem measured_graph_transport
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {SX H₀ X₀ Xm Ym : Type}
    [NormedAddCommGroup SX] [NormedSpace ℝ SX]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
    [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]
    (IX : X₀ ≃L[ℝ] SX) (IXm : Xm ≃L[ℝ] X) (IYm : Ym ≃L[ℝ] Y)
    (Q₀ : X₀ →L[ℝ] H₀) (Qm : Xm →L[ℝ] Ym) (iY : Ym →L[ℝ] H₀)
    (h₀ : Q₀.IsFredholm) (hm : Qm.IsFredholm)
    (hi : Qm.index = Q₀.index) (hone : Q₀.index = 1)
    (hr : Qm.range = Q₀.range.comap iY.toLinearMap)
    (Aall : Y →L[ℝ] H₀) (ha : ∀ y, Aall (IYm y) = iY y) :
    let T := IYm.toContinuousLinearMap.comp (Qm.comp IXm.symm.toContinuousLinearMap)
    let Pa := Q₀.comp IX.symm.toContinuousLinearMap
    Pa.IsFredholm ∧ T.IsFredholm ∧ T.index = 1 ∧
      T.range = Pa.range.comap Aall.toLinearMap := by
  intro T Pa
  refine ⟨h₀.comp IX.symm.isFredholm, IYm.isFredholm.comp (hm.comp IXm.symm.isFredholm),
    ?_, ?_⟩
  · change (IYm.toContinuousLinearMap.comp (Qm.comp IXm.symm.toContinuousLinearMap)).index = 1
    rw [IYm.isFredholm.index_comp (hm.comp IXm.symm.isFredholm),
      hm.index_comp IXm.symm.isFredholm,
      show IYm.toContinuousLinearMap.index = 0 from LinearMap.index_of_bijective IYm.bijective,
      show IXm.symm.toContinuousLinearMap.index = 0 from LinearMap.index_of_bijective IXm.symm.bijective,
      zero_add, add_zero, hi, hone]
  · apply SetLike.ext
    intro y
    change y ∈ T.range ↔ Aall y ∈ Pa.range
    constructor
    · rintro ⟨x, rfl⟩
      have hy : Qm (IXm.symm x) ∈ Qm.range := ⟨IXm.symm x, rfl⟩
      rw [hr] at hy
      change iY (Qm (IXm.symm x)) ∈ Q₀.range at hy
      obtain ⟨w, hw⟩ := hy
      refine ⟨IX w, ?_⟩
      change Q₀ (IX.symm (IX w)) = Aall (IYm (Qm (IXm.symm x)))
      rw [IX.symm_apply_apply, ha]
      exact hw
    · rintro ⟨w, hw⟩
      have hy : IYm.symm y ∈ Qm.range := by
        rw [hr]
        change iY (IYm.symm y) ∈ Q₀.range
        rw [← ha, IYm.apply_symm_apply]
        exact ⟨IX.symm w, hw⟩
      obtain ⟨x, hx⟩ := hy
      refine ⟨IXm x, ?_⟩
      change IYm (Qm (IXm.symm (IXm x))) = y
      change Qm x = IYm.symm y at hx
      rw [IXm.symm_apply_apply, hx, IYm.apply_symm_apply]

theorem the_actual_fredholm_range_quotient_tests_only_the_four_physical_loads :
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
      ∀ (SX : Type) [NormedAddCommGroup SX] [NormedSpace ℝ SX]
        (Q₀ : SX →L[ℝ] H₀), Q₀.IsFredholm →
      let Good := fun m : M₀ → ℝ =>
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ (A : Y →L[ℝ] H₀) (B : X →L[ℝ] X →L[ℝ] Y) (S : Set Y),
      (∀ p z, P p = 0 → Q (ι (B p z)) = ι (B p (P z)) ∧
        K (ι (B p z)) = ι (B p (J z))) →
      let pairs₀ : Set (Y × Y) :=
        {v | ∃ p z : X, P p = 0 ∧ v = (-B p (J z), B p (P z))}
      Dense S →
      ∀ (R : Type u) [AddCommGroup R] [Module ℝ R]
        (q : Y →ₗ[ℝ] R) (Λ : R →ₗ[ℝ] ℝ),
      ell = Λ.comp q →
      ∀ (U : Type u) [AddCommGroup U] [Module ℝ U]
        (d : U →ₗ[ℝ] X) (E : U ≃ₗ[ℝ] LinearMap.ker Λ),
      (∀ w, q (T (d w)) = -(E w).val) →
      (∀ p z, q (B p z) = 0) →
      ∀ Aall : Y →L[ℝ] H₀,
      (∀ y, q y = 0 → A y = Aall y) →
      T.range = Q₀.range.comap Aall.toLinearMap →
      (∀ y ∈ S, ∀ x : M₀, ∃ η : M₀ → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
        ∀ ξ : M₀ → ℝ, Good ξ → ∃ (g : H₀) (p z : Fin 4 → X),
          (∀ᵐ q ∂μ, g q = (η q ^ 2 * ξ q) • ((A y) q)) ∧
          (∀ i, P (p i) = 0) ∧
          ∀ (W₀ : Type) [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
            (π₀ : H₀ →L[ℝ] W₀), (∀ x, π₀ (Q₀ x) = 0) →
            π₀ (g - A (∑ i, -B (p i) (J (z i)))) = 0) →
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
        (∀ v, ell (L v) = 0) ∧
        ∀ v : V, ell ((D + L) v) = 0 → (ofLp v).2 = 0 := by
  intro X Y Z _ _ _ _ _ _ _ _ P J ι Q K hι hPP hPJ hJP hJJ T hT hi
    f ell hellT hf hfix hQ hK hfQ hfK M₀ _ _ _ _ μ H₀ SX _ _ Q₀ h₀ Good A B S hread
    pairs₀ hS R _ _ q Λ hell U _ _ d E hd hB Aall hA hRange hloc V
  let _ : IsClosed (Q₀.range : Set H₀) := h₀.isClosed_range
  let _ : FiniteDimensional ℝ (H₀ ⧸ Q₀.range) := h₀.finite_coker
  have hzero : ∀ v : H₀, Q₀.range.mkQL v = 0 ↔ v ∈ Q₀.range := by
    intro v
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hkill : ∀ x, Q₀.range.mkQL (Q₀ x) = 0 := fun x =>
    (hzero _).mpr ⟨x, rfl⟩
  refine an_onto_scalar_block_needs_no_second_row_curvature_identity
    X Y Z P J ι Q K hι hPP hPJ hJP hJJ T hT hi f ell hellT hf hfix hQ hK hfQ hfK
    M₀ μ (H₀ ⧸ Q₀.range) A Q₀.range.mkQL B S hread hS R q Λ hell U d E hd hB Aall hA ?_ ?_
  · intro y hy
    rw [hRange]
    exact (hzero (Aall y)).mp hy
  · intro y hy x
    obtain ⟨η, hη, heq, htest⟩ := hloc y hy x
    refine ⟨η, hη, heq, ?_⟩
    intro ξ hξ
    obtain ⟨g, p, z, hg, hp, hz⟩ := htest ξ hξ
    exact ⟨g, p, z, hg, hp, hz (H₀ ⧸ Q₀.range) Q₀.range.mkQL hkill⟩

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
      ∀ (SX : Type) [NormedAddCommGroup SX] [NormedSpace ℝ SX]
        (Q₀ : SX →L[ℝ] H₀), Q₀.IsFredholm →
      let Good := fun m : M₀ → ℝ =>
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ (A : Y →L[ℝ] H₀) (B : X →L[ℝ] X →L[ℝ] Y) (S : Set Y),
      (∀ p z, P p = 0 → Q (ι (B p z)) = ι (B p (P z)) ∧
        K (ι (B p z)) = ι (B p (J z))) →
      let pairs₀ : Set (Y × Y) :=
        {v | ∃ p z : X, P p = 0 ∧ v = (-B p (J z), B p (P z))}
      Dense S →
      ∀ (R : Type u) [AddCommGroup R] [Module ℝ R]
        (q : Y →ₗ[ℝ] R) (Λ : R →ₗ[ℝ] ℝ),
      ell = Λ.comp q →
      ∀ (U : Type u) [AddCommGroup U] [Module ℝ U]
        (d : U →ₗ[ℝ] X) (E : U ≃ₗ[ℝ] LinearMap.ker Λ),
      (∀ w, q (T (d w)) = -(E w).val) →
      (∀ p z, q (B p z) = 0) →
      ∀ Aall : Y →L[ℝ] H₀,
      (∀ y, q y = 0 → A y = Aall y) →
      T.range = Q₀.range.comap Aall.toLinearMap →
      (∀ y ∈ S, ∀ x : M₀, ∃ η : M₀ → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
        ∀ ξ : M₀ → ℝ, Good ξ → ∃ (g : H₀) (p z : Fin 4 → X),
          (∀ᵐ q ∂μ, g q = (η q ^ 2 * ξ q) • ((A y) q)) ∧
          (∀ i, P (p i) = 0) ∧
          ∀ (W₀ : Type) [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
            (π₀ : H₀ →L[ℝ] W₀), (∀ x, π₀ (Q₀ x) = 0) →
            π₀ (g - A (∑ i, -B (p i) (J (z i)))) = 0) →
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
        (∀ v, ell (L v) = 0) ∧
        ∀ v : V, ell ((D + L) v) = 0 → (ofLp v).2 = 0 := the_actual_fredholm_range_quotient_tests_only_the_four_physical_loads.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualFredholmRangeQuotientTestsOnlyTheFourPhysicalLoads
