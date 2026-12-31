import KnotHolonomy.ProofExecution20261113.OriginalCoulombParameterFamilyHasItsActualLocalZero

noncomputable section
open Set Filter
open scoped _root_.Topology
set_option Elab.async false
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckActionFixesItsActualLocalCoulombZero

universe u v w z

def ExpectedActualFiniteDeckActionFixesItsLocalZero : Prop :=
  ∀ (P : Type u) [TopologicalSpace P]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y : Type w) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Γ : Type z) [Finite Γ]
    (S : Γ → X →L[ℝ] X) (Q : Γ → Y →L[ℝ] Y)
    (F : P → X → Y) (D : P → X → (X →L[ℝ] Y)),
    Continuous (fun p : P × X => F p.1 p.2) →
    Continuous (fun p : P × X => D p.1 p.2) →
    (∀ p x, HasFDerivAt (F p) (D p x) x) →
    (∀ (γ : Γ) (p : P) (x : X), F p (S γ x) = Q γ (F p x)) →
    ∀ (t : P) (K : Y →L[ℝ] X) (ε : ℝ),
      F t 0 = 0 →
      (D t 0).comp K = ContinuousLinearMap.id ℝ Y →
      K.comp (D t 0) = ContinuousLinearMap.id ℝ X →
      0 < ε →
      ∃ (U : Set P) (r : ℝ), IsOpen U ∧ t ∈ U ∧ 0 < r ∧ r < ε ∧
        ∃ s : U → X, Continuous s ∧
          (∀ p : U, (p : P) = t → s p = 0) ∧
          (∀ p : U, ‖s p‖ ≤ r) ∧
          (∀ p : U, F p (s p) = 0) ∧
          (∀ (p : U) x, ‖x‖ ≤ r → F p x = 0 → x = s p) ∧
          (∀ p : U, ‖s p‖ ≤ 2 * ‖K (F p 0)‖) ∧
          (∀ (p : U) (γ : Γ), ‖S γ (s p)‖ < r ∧ S γ (s p) = s p)

open OriginalCoulombParameterFamilyHasItsActualLocalZero
  (the_same_actual_parameter_family_has_its_local_zero_with_the_same_inverse)

theorem the_same_finite_deck_action_fixes_its_actual_local_coulomb_zero :
    ExpectedActualFiniteDeckActionFixesItsLocalZero.{u, v, w, z} := by
  intro P _ X _ _ _ Y _ _ Γ _ S Q F D hF hD hDerivative hEquiv t K ε
    htZero hRight hLeft hε
  obtain ⟨U₀, r, hOpen₀, ht₀, hr, hrε, s₀, hContinuous₀, hCenter₀, hNorm₀,
      hZero₀, hUnique₀, hEstimate₀⟩ :=
    the_same_actual_parameter_family_has_its_local_zero_with_the_same_inverse
      P X Y F D hF hD hDerivative t 0 K ε htZero hRight hLeft hε
  let V : Set U₀ := ⋂ γ : Γ, {p | ‖S γ (s₀ p)‖ < r}
  have hOpenV : IsOpen V :=
    isOpen_iInter_of_finite fun γ =>
      isOpen_lt ((S γ).continuous.comp hContinuous₀).norm continuous_const
  let t₀ : U₀ := ⟨t, ht₀⟩
  have hMemV : t₀ ∈ V := by
    apply Set.mem_iInter.mpr
    intro γ
    change ‖S γ (s₀ t₀)‖ < r
    rw [hCenter₀ t₀ rfl, map_zero, norm_zero]
    exact hr
  let U : Set P := Subtype.val '' V
  have hOpen : IsOpen U := hOpen₀.isOpenMap_subtype_val V hOpenV
  have hMem : t ∈ U := ⟨t₀, hMemV, rfl⟩
  have hSubset : U ⊆ U₀ := by
    rintro x ⟨p, _, rfl⟩
    exact p.property
  let lift (p : U) : U₀ := ⟨p, hSubset p.property⟩
  have hLiftContinuous : Continuous lift :=
    continuous_subtype_val.subtype_mk (fun p : U => hSubset p.property)
  have hLiftMem (p : U) : lift p ∈ V := by
    obtain ⟨a, ha, heq⟩ := p.property
    have h : a = lift p := Subtype.ext heq
    exact h ▸ ha
  let s : U → X := s₀ ∘ lift
  have hZero (p : U) : F (p : P) (s p) = 0 := hZero₀ (lift p)
  have hUnique (p : U) (x : X) (hx : ‖x‖ ≤ r) (h : F (p : P) x = 0) : x = s p :=
    hUnique₀ (lift p) x (by simpa only [sub_zero] using hx) h
  refine ⟨U, r, hOpen, hMem, hr, hrε, s, hContinuous₀.comp hLiftContinuous,
    fun p hp => hCenter₀ (lift p) hp, ?_, hZero, hUnique, ?_, ?_⟩
  · intro p
    change ‖s₀ (lift p)‖ ≤ r
    simpa only [sub_zero] using hNorm₀ (lift p)
  · intro p
    change ‖s₀ (lift p)‖ ≤ 2 * ‖K (F (lift p : P) 0)‖
    simpa only [sub_zero] using hEstimate₀ (lift p)
  · intro p γ
    have hNorm : ‖S γ (s p)‖ < r := Set.mem_iInter.mp (hLiftMem p) γ
    have hFixedZero : F (p : P) (S γ (s p)) = 0 := by
      rw [hEquiv, hZero p, map_zero]
    exact ⟨hNorm, hUnique p _ hNorm.le hFixedZero⟩

end KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckActionFixesItsActualLocalCoulombZero

#print axioms KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckActionFixesItsActualLocalCoulombZero.the_same_finite_deck_action_fixes_its_actual_local_coulomb_zero
