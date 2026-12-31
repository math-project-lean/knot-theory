import KnotHolonomy.ProofExecution20261113.OriginalOneFiniteRepairLandsInAnyPrescribedDenseSubspace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalAOneDimensionalCompletionRepairsTheGaugeRowAtEveryInjectiveOrbit

universe u

section Coordinates

variable {W V : Type u}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Read the real coordinate before solving in the kernel of the row. -/
private theorem completeRow [CompleteSpace W] [CompleteSpace V]
    (Λ : V →L[ℝ] ℝ) (f : V) (hf : 0 < Λ f) (E : W ≃L[ℝ] Λ.ker) :
    ∃ A : V ≃L[ℝ] (W × ℝ), ∀ v, (A v).2 = (Λ f)⁻¹ * Λ v ∧
      (E (A v).1).val = v - (A v).2 • f := by
  let fst := ContinuousLinearMap.fst ℝ W ℝ
  let snd := ContinuousLinearMap.snd ℝ W ℝ
  let C : (W × ℝ) →L[ℝ] V :=
    Λ.ker.subtypeL.comp (E.toContinuousLinearMap.comp fst) + snd.smulRight f
  have hC (p : W × ℝ) : C p = (E p.1).val + p.2 • f := rfl
  have hΛ (p : W × ℝ) : Λ (C p) = p.2 * Λ f := by
    have hzero : Λ (E p.1).val = 0 := (E p.1).property
    rw [hC, map_add, hzero, zero_add, map_smul, smul_eq_mul]
  have hcoord (p : W × ℝ) : (Λ f)⁻¹ * Λ (C p) = p.2 := by
    rw [hΛ, mul_comm p.2, ← mul_assoc, inv_mul_cancel₀ hf.ne', one_mul]
  have hi : Function.Injective C := by
    intro p q hpq
    have ht : p.2 = q.2 := by
      calc
        p.2 = (Λ f)⁻¹ * Λ (C p) := (hcoord p).symm
        _ = (Λ f)⁻¹ * Λ (C q) := by rw [hpq]
        _ = q.2 := hcoord q
    refine Prod.ext (E.injective (Subtype.ext ?_)) ht
    rw [hC, hC, ht] at hpq
    exact add_right_cancel hpq
  have hs : Function.Surjective C := by
    intro v
    let t := (Λ f)⁻¹ * Λ v
    have ht : t * Λ f = Λ v := by
      dsimp only [t]
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hf.ne', one_mul]
    have hmem : v - t • f ∈ Λ.ker := by
      change Λ (v - t • f) = 0
      rw [map_sub, map_smul, smul_eq_mul, ht, sub_self]
    let w : Λ.ker := ⟨v - t • f, hmem⟩
    refine ⟨(E.symm w, t), ?_⟩
    change (E (E.symm w)).val + t • f = v
    rw [E.apply_symm_apply]
    exact sub_add_cancel v (t • f)
  let J := ContinuousLinearEquiv.ofBijective C
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  refine ⟨J.symm, ?_⟩
  intro v
  have hv : C (J.symm v) = v := J.apply_symm_apply v
  have ht := hcoord (J.symm v)
  rw [hv] at ht
  rw [hC] at hv
  exact ⟨ht.symm, eq_sub_iff_add_eq.mpr hv⟩

end Coordinates

section Repair

variable {W X V : Type u}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Compute the signed defect on the Hilbert space V. The discarded
coordinate factors through the single real component of the product. -/
private theorem compactDefect
    (Λ : V →L[ℝ] ℝ) (f : V) (E : W ≃L[ℝ] Λ.ker)
    (A : V ≃L[ℝ] (W × ℝ))
    (hA : ∀ v, (E (A v).1).val = v - (A v).2 • f)
    (R₀ : X →L[ℝ] V) (T₀ T : (W × ℝ) →L[ℝ] X)
    (hbase : ∀ p, R₀ (T₀ p) = (E p.1).val)
    (hmove : IsCompactOperator ((T - T₀ : (W × ℝ) →L[ℝ] X) : (W × ℝ) → X)) :
    IsCompactOperator
      ((R₀.comp (T.comp A.toContinuousLinearMap) - ContinuousLinearMap.id ℝ V) :
        V → V) := by
  let L : V →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ W ℝ).comp A.toContinuousLinearMap
  let J : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight f
  have hrank : IsCompactOperator (fun v : V => (A v).2 • f) :=
    (isCompactOperator_of_locallyCompactSpace_dom L).clm_comp J
  have hpert : IsCompactOperator (fun v : V => R₀ ((T - T₀) (A v))) :=
    (hmove.comp_clm A.toContinuousLinearMap).clm_comp R₀
  have heq :
      ((R₀.comp (T.comp A.toContinuousLinearMap) - ContinuousLinearMap.id ℝ V) : V → V)
        = (fun v : V => R₀ ((T - T₀) (A v))) - (fun v : V => (A v).2 • f) := by
    funext v
    change R₀ (T (A v)) - v = R₀ (T (A v) - T₀ (A v)) - (A v).2 • f
    rw [map_sub, hbase, hA]
    abel
  rw [heq]
  exact hpert.sub hrank

/-- Transfer bijectivity back to the ordinary product by composing on
the right with the inverse of the completion. -/
private theorem repairRow [CompleteSpace X] [CompleteSpace V]
    (A : V ≃L[ℝ] (W × ℝ))
    (R₀ : X →L[ℝ] V) (T : (W × ℝ) →L[ℝ] X)
    (hcompact : IsCompactOperator
      ((R₀.comp (T.comp A.toContinuousLinearMap) - ContinuousLinearMap.id ℝ V) :
        V → V))
    (hi : Function.Injective T) :
    ∃ F : X →L[ℝ] V, FiniteDimensional ℝ F.range ∧ IsCompactOperator (F : X → V) ∧
      ∃ e : (W × ℝ) ≃L[ℝ] V, ∀ p, e p = (R₀ + F) (T p) := by
  let U : V →L[ℝ] X := T.comp A.toContinuousLinearMap
  let H : V →L[ℝ] V := R₀.comp U
  have hd : Dense ((⊤ : Submodule ℝ V) : Set V) := by
    rw [Submodule.top_coe]
    exact dense_univ
  have hsep : ∀ v, H v = 0 → U v = 0 → v = 0 := by
    intro v _ hv
    apply A.injective
    apply hi
    rw [map_zero, map_zero]
    exact hv
  obtain ⟨F, hfin, _, hbij⟩ :=
    OriginalOneFiniteRepairLandsInAnyPrescribedDenseSubspace.one_finite_repair_lands_in_any_prescribed_dense_subspace
      V X H U ⊤ hd hcompact hsep
  have hF : IsCompactOperator (F : X → V) := by
    let _ : FiniteDimensional ℝ F.range := hfin
    exact (isCompactOperator_of_locallyCompactSpace_dom F.rangeRestrict).clm_comp
      F.range.subtypeL
  let K := H + F.comp U
  let J := ContinuousLinearEquiv.ofBijective K
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨F, hfin, hF, A.symm.trans J, ?_⟩
  intro p
  change R₀ (T (A (A.symm p))) + F (T (A (A.symm p))) = R₀ (T p) + F (T p)
  rw [A.apply_symm_apply]

end Repair

section Slice

variable {W X V : Type u}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Each affine orbit meets the repaired kernel in exactly one parameter.
The same parameter gives the bounded projection along the orbit. -/
private theorem splitOrbit
    (R : X →L[ℝ] V) (T : (W × ℝ) →L[ℝ] X)
    (e : (W × ℝ) ≃L[ℝ] V) (he : ∀ p, e p = R (T p)) :
    Function.Surjective R ∧
      (∀ x : X, ∃! p : W × ℝ, x - T p ∈ R.ker) ∧
      ∃ P : X →L[ℝ] X, (∀ x, P x = x - T (e.symm (R x))) ∧
        P.range = R.ker ∧ P.ker = T.range ∧ (∀ x, P (P x) = P x) := by
  have hright (v : V) : R (T (e.symm v)) = v := by
    rw [← he, e.apply_symm_apply]
  have hs : Function.Surjective R := fun v => ⟨T (e.symm v), hright v⟩
  have hmeet (x : X) : x - T (e.symm (R x)) ∈ R.ker := by
    change R (x - T (e.symm (R x))) = 0
    rw [map_sub, hright, sub_self]
  have hu (x : X) : ∃! p : W × ℝ, x - T p ∈ R.ker := by
    refine ⟨e.symm (R x), hmeet x, ?_⟩
    intro p hp
    change R (x - T p) = 0 at hp
    rw [map_sub, sub_eq_zero] at hp
    apply e.injective
    rw [e.apply_symm_apply, he, hp]
  let P : X →L[ℝ] X := ContinuousLinearMap.id ℝ X -
    T.comp (e.symm.toContinuousLinearMap.comp R)
  have hP (x : X) : P x = x - T (e.symm (R x)) := rfl
  have hmem (x : X) : P x ∈ R.ker := hmeet x
  have hfix (x : X) (hx : x ∈ R.ker) : P x = x := by
    change R x = 0 at hx
    rw [hP, hx, map_zero, map_zero, sub_zero]
  have hrange : P.range = R.ker := by
    apply le_antisymm
    · intro y hy
      obtain ⟨x, rfl⟩ := hy
      exact hmem x
    · intro x hx
      exact ⟨x, hfix x hx⟩
  have hker : P.ker = T.range := by
    apply le_antisymm
    · intro x hx
      change P x = 0 at hx
      rw [hP, sub_eq_zero] at hx
      exact ⟨e.symm (R x), hx.symm⟩
    · intro x hx
      obtain ⟨p, hp⟩ := hx
      change T p = x at hp
      change P x = 0
      rw [← hp, hP, ← he, e.symm_apply_apply, sub_self]
  exact ⟨hs, hu, P, hP, hrange, hker, fun x => hfix (P x) (hmem x)⟩

end Slice

theorem a_one_dimensional_completion_repairs_the_gauge_row_at_every_injective_orbit :
  ∀ (W X V : Type u)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (Λ : V →L[ℝ] ℝ) (f : V), 0 < Λ f →
    ∀ (E : W ≃L[ℝ] Λ.ker) (R₀ : X →L[ℝ] V)
      (T₀ T : (W × ℝ) →L[ℝ] X),
      (∀ p, R₀ (T₀ p) = (E p.1).val) →
      IsCompactOperator ((T - T₀ : (W × ℝ) →L[ℝ] X) : (W × ℝ) → X) →
      Function.Injective T →
      ∃ (F : X →L[ℝ] V) (A : V ≃L[ℝ] (W × ℝ)),
        FiniteDimensional ℝ F.range ∧ IsCompactOperator (F : X → V) ∧
        (∀ v, (A v).2 = (Λ f)⁻¹ * Λ v ∧
          (E (A v).1).val = v - (A v).2 • f) ∧
        let R := R₀ + F
        ∃ e : (W × ℝ) ≃L[ℝ] V, (∀ p, e p = R (T p)) ∧ Function.Surjective R ∧
          (∀ x : X, ∃! p : W × ℝ, x - T p ∈ R.ker) ∧
          ∃ P : X →L[ℝ] X, (∀ x, P x = x - T (e.symm (R x))) ∧
            P.range = R.ker ∧ P.ker = T.range ∧ (∀ x, P (P x) = P x) := by
  intro W X V _ _ _ _ _ _ _ _ _ Λ f hf E R₀ T₀ T hbase hmove hi
  obtain ⟨A, hA⟩ := completeRow Λ f hf E
  have hc := compactDefect Λ f E A (fun v => (hA v).2) R₀ T₀ T hbase hmove
  obtain ⟨F, hfin, hF, e, he⟩ := repairRow A R₀ T hc hi
  exact ⟨F, A, hfin, hF, hA, e, he, splitOrbit (R₀ + F) T e he⟩

private theorem checkedExpected :
  ∀ (W X V : Type u)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (Λ : V →L[ℝ] ℝ) (f : V), 0 < Λ f →
    ∀ (E : W ≃L[ℝ] Λ.ker) (R₀ : X →L[ℝ] V)
      (T₀ T : (W × ℝ) →L[ℝ] X),
      (∀ p, R₀ (T₀ p) = (E p.1).val) →
      IsCompactOperator ((T - T₀ : (W × ℝ) →L[ℝ] X) : (W × ℝ) → X) →
      Function.Injective T →
      ∃ (F : X →L[ℝ] V) (A : V ≃L[ℝ] (W × ℝ)),
        FiniteDimensional ℝ F.range ∧ IsCompactOperator (F : X → V) ∧
        (∀ v, (A v).2 = (Λ f)⁻¹ * Λ v ∧
          (E (A v).1).val = v - (A v).2 • f) ∧
        let R := R₀ + F
        ∃ e : (W × ℝ) ≃L[ℝ] V, (∀ p, e p = R (T p)) ∧ Function.Surjective R ∧
          (∀ x : X, ∃! p : W × ℝ, x - T p ∈ R.ker) ∧
          ∃ P : X →L[ℝ] X, (∀ x, P x = x - T (e.symm (R x))) ∧
            P.range = R.ker ∧ P.ker = T.range ∧ (∀ x, P (P x) = P x) := a_one_dimensional_completion_repairs_the_gauge_row_at_every_injective_orbit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAOneDimensionalCompletionRepairsTheGaugeRowAtEveryInjectiveOrbit
