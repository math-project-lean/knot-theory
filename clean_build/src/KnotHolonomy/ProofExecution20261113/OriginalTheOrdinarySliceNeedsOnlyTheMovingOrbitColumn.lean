import KnotHolonomy.ProofExecution20261113.OriginalAOneDimensionalCompletionRepairsTheGaugeRowAtEveryInjectiveOrbit

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOrdinarySliceNeedsOnlyTheMovingOrbitColumn

universe u

theorem the_ordinary_slice_needs_only_the_moving_orbit_column :
  ∀ (W X V : Type u)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (Λ : V →L[ℝ] ℝ) (f : V), 0 < Λ f →
    ∀ (E : W ≃L[ℝ] Λ.ker) (R₀ : X →L[ℝ] V)
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X) (j : X →L[ℝ] X),
      (∀ ξ, R₀ (-d ξ) = (E ξ).val) →
      ∀ x : X, ∃ T₀ T : (W × ℝ) →L[ℝ] X,
        (∀ p, T₀ p = -d p.1) ∧
        (∀ p, T p = B p.1 x - d p.1 + p.2 • j x) ∧
        (IsCompactOperator (fun ξ => B ξ x) → Function.Injective T →
          ∃ (F : X →L[ℝ] V) (A : V ≃L[ℝ] (W × ℝ)),
            FiniteDimensional ℝ F.range ∧ IsCompactOperator (F : X → V) ∧
            (∀ v, (A v).2 = (Λ f)⁻¹ * Λ v ∧
              (E (A v).1).val = v - (A v).2 • f) ∧
            let R := R₀ + F
            ∃ e : (W × ℝ) ≃L[ℝ] V, (∀ p, e p = R (T p)) ∧ Function.Surjective R ∧
              (∀ x : X, ∃! p : W × ℝ, x - T p ∈ R.ker) ∧
              ∃ P : X →L[ℝ] X, (∀ x, P x = x - T (e.symm (R x))) ∧
                P.range = R.ker ∧ P.ker = T.range ∧ (∀ x, P (P x) = P x) ∧
                ∀ (Y : Type u) [AddCommGroup Y] [Module ℝ Y] (D : X →ₗ[ℝ] Y),
                  (∀ p, D (T p) = 0) → ∀ v, ∃ w : R.ker, D (v - w.val) = 0) := by
  intro W X V _ _ _ _ _ _ _ _ _ Λ f hf E R₀ d B j hd x
  let fst := ContinuousLinearMap.fst ℝ W ℝ
  let snd := ContinuousLinearMap.snd ℝ W ℝ
  let L : (W × ℝ) →L[ℝ] X := (B.flip x).comp fst
  let J : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight (j x)
  let T₀ : (W × ℝ) →L[ℝ] X := -(d.comp fst)
  let T : (W × ℝ) →L[ℝ] X := L - d.comp fst + J.comp snd
  have hT₀ (p : W × ℝ) : T₀ p = -d p.1 := rfl
  have hT (p : W × ℝ) : T p = B p.1 x - d p.1 + p.2 • j x := rfl
  refine ⟨T₀, T, hT₀, hT, ?_⟩
  intro hB hi
  have hbase (p : W × ℝ) : R₀ (T₀ p) = (E p.1).val := hd p.1
  have hL : IsCompactOperator (L : (W × ℝ) → X) := hB.comp_clm fst
  have hJ : IsCompactOperator ((J.comp snd) : (W × ℝ) → X) :=
    (isCompactOperator_of_locallyCompactSpace_dom snd).clm_comp J
  have hmove : IsCompactOperator ((T - T₀ : (W × ℝ) →L[ℝ] X) : (W × ℝ) → X) := by
    have heq : T - T₀ = L + J.comp snd := by
      unfold T T₀
      abel
    rw [heq]
    exact hL.add hJ
  obtain ⟨F, A, hfin, hF, hA, e, he, hs, hu, P, hP, hrange, hker, hid⟩ :=
    OriginalAOneDimensionalCompletionRepairsTheGaugeRowAtEveryInjectiveOrbit.a_one_dimensional_completion_repairs_the_gauge_row_at_every_injective_orbit
      W X V Λ f hf E R₀ T₀ T hbase hmove hi
  refine ⟨F, A, hfin, hF, hA, e, he, hs, hu, P, hP, hrange, hker, hid, ?_⟩
  intro Y _ _ D hD v
  have hmem : P v ∈ (R₀ + F).ker := by
    rw [← hrange]
    exact ⟨v, rfl⟩
  refine ⟨⟨P v, hmem⟩, ?_⟩
  change D (v - P v) = 0
  rw [hP, sub_sub_cancel]
  exact hD _

private theorem checkedExpected :
  ∀ (W X V : Type u)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (Λ : V →L[ℝ] ℝ) (f : V), 0 < Λ f →
    ∀ (E : W ≃L[ℝ] Λ.ker) (R₀ : X →L[ℝ] V)
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X) (j : X →L[ℝ] X),
      (∀ ξ, R₀ (-d ξ) = (E ξ).val) →
      ∀ x : X, ∃ T₀ T : (W × ℝ) →L[ℝ] X,
        (∀ p, T₀ p = -d p.1) ∧
        (∀ p, T p = B p.1 x - d p.1 + p.2 • j x) ∧
        (IsCompactOperator (fun ξ => B ξ x) → Function.Injective T →
          ∃ (F : X →L[ℝ] V) (A : V ≃L[ℝ] (W × ℝ)),
            FiniteDimensional ℝ F.range ∧ IsCompactOperator (F : X → V) ∧
            (∀ v, (A v).2 = (Λ f)⁻¹ * Λ v ∧
              (E (A v).1).val = v - (A v).2 • f) ∧
            let R := R₀ + F
            ∃ e : (W × ℝ) ≃L[ℝ] V, (∀ p, e p = R (T p)) ∧ Function.Surjective R ∧
              (∀ x : X, ∃! p : W × ℝ, x - T p ∈ R.ker) ∧
              ∃ P : X →L[ℝ] X, (∀ x, P x = x - T (e.symm (R x))) ∧
                P.range = R.ker ∧ P.ker = T.range ∧ (∀ x, P (P x) = P x) ∧
                ∀ (Y : Type u) [AddCommGroup Y] [Module ℝ Y] (D : X →ₗ[ℝ] Y),
                  (∀ p, D (T p) = 0) → ∀ v, ∃ w : R.ker, D (v - w.val) = 0) := the_ordinary_slice_needs_only_the_moving_orbit_column.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOrdinarySliceNeedsOnlyTheMovingOrbitColumn
