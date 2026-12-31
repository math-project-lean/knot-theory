import KnotHolonomy.ProofExecution20261113.OriginalThePerturbedPhysicalDiskUsesOnlyItsTrueScalarRow

noncomputable section
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalZeroSliceOfTheStabilizedMapAlreadyGivesTheCorrectedDisk

universe u

theorem the_physical_zero_slice_of_the_stabilized_map_already_gives_the_corrected_disk :
∀ (A B : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B],
  let V := WithLp 2 (A × ℝ);
  let i := fun a : A => WithLp.toLp 2 (a, (0 : ℝ));
  ∀ (R : V →L[ℝ] B) (P J : A →L[ℝ] A) (Λ : B →L[ℝ] ℝ) (c : B),
    0 < Λ c → Function.Surjective R → Module.finrank ℝ R.ker = 2 →
    (∀ v : V, Λ (R v) = (WithLp.ofLp v).2 * Λ c) →
    (∀ a : A, R (i a) = 0 → P a = a ∧ R (i (J a)) = 0) →
    ∃ T : A →L[ℝ] B, (∀ a, T a = R (i a)) ∧
    T.range = Λ.ker ∧ Module.finrank ℝ T.ker = 2 ∧
    (∀ a, T a = 0 → P a = a ∧ T (J a) = 0) ∧
    (∃ e : T.ker ≃ₗ[ℝ] R.ker, ∀ a, (e a).val = i a.val) ∧
    ∀ (ρ : ℂ → A →L[ℝ] A),
    Continuous (fun p : Circle × A => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    ∀ (F : A → B),
    (∀ a, Λ (F a) = 0) → F 0 = 0 → ContDiffAt ℝ 1 F 0 → HasFDerivAt F T 0 →
    ∀ (U₀ : Set A), IsOpen U₀ → 0 ∈ U₀ →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ a ∈ U₀, F a = 0 → ρ w a ∈ U₀ → F (ρ w a) = 0) →
    ∃ e : T.ker ≃L[ℝ] ℂ,
      (∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) ∧
      ∃ κ : A →L[ℝ] ℂ, (∀ z, κ (e.symm z).val = z) ∧
        (∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a) ∧
        ∃ (V : Set A) (ε : NNReal) (ξ : ℂ → A), IsOpen V ∧ 0 ∈ V ∧ V ⊆ U₀ ∧ 0 < ε ∧
          let D := {k : ℂ | ‖k‖₊ < ε}
          ContinuousOn ξ D ∧ ξ 0 = 0 ∧
          (∀ k ∈ D, ξ k ∈ V ∧ F (ξ k) = 0 ∧ κ (ξ k) = k) ∧
          (∀ a ∈ V, F a = 0 → κ a ∈ D ∧ ξ (κ a) = a) ∧
          (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) := by
  intro A B _ _ _ _ _ _ V i R P J Λ c hpos hsur hdim hrow hstable
  let j : A →L[ℝ] V :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ A ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ A ℝ)
  have hj : ∀ a : A, j a = i a := fun _ => rfl
  let T : A →L[ℝ] B := R.comp j
  have hT : ∀ a : A, T a = R (i a) := fun a => congrArg R (hj a)
  have hs : ∀ v : V, Λ (R v) = 0 → i (WithLp.ofLp v).1 = v := by
    intro v hv
    have ht : (WithLp.ofLp v).2 = 0 :=
      (mul_eq_zero.mp ((hrow v).symm.trans hv)).resolve_right hpos.ne'
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ A ℝ).injective
    exact Prod.ext rfl ht.symm
  have hr : T.range = Λ.ker := by
    apply le_antisymm
    · rintro y ⟨a, rfl⟩
      change Λ (T a) = 0
      rw [hT, hrow]
      exact zero_mul (Λ c)
    · intro y hy
      have hy' : Λ y = 0 := hy
      obtain ⟨v, hv⟩ := hsur y
      have hz := hs v ((congrArg Λ hv).trans hy')
      exact ⟨(WithLp.ofLp v).1, (hT _).trans ((congrArg R hz).trans hv)⟩
  have hback (v : R.ker) : i (WithLp.ofLp v.val).1 = v.val := by
    have hv : R v.val = 0 := v.property
    exact hs v.val ((congrArg Λ hv).trans (map_zero Λ))
  let e : T.ker ≃ₗ[ℝ] R.ker :=
    { toFun := fun a => ⟨j a.val, show R (j a.val) = 0 from a.property⟩
      invFun := fun v => ⟨(WithLp.ofLp v.val).1, by
        change T (WithLp.ofLp v.val).1 = 0
        rw [hT, hback v]
        exact v.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun v => Subtype.ext ((hj _).trans (hback v))
      map_add' := fun a b => Subtype.ext (map_add j a.val b.val)
      map_smul' := fun r a => Subtype.ext (map_smul j r a.val) }
  have ht : Module.finrank ℝ T.ker = 2 := e.finrank_eq.trans hdim
  have hp : ∀ a, T a = 0 → P a = a ∧ T (J a) = 0 := by
    intro a ha
    obtain ⟨hpa, hja⟩ := hstable a ((hT a).symm.trans ha)
    exact ⟨hpa, (hT _).trans hja⟩
  refine ⟨T, hT, hr, ht, hp, ⟨e, fun a => hj a.val⟩, ?_⟩
  intro ρ hc hm hw F
  exact OriginalThePerturbedPhysicalDiskUsesOnlyItsTrueScalarRow.the_perturbed_physical_disk_uses_only_its_true_scalar_row
    A B T P J ρ hc hm hw ht hp F Λ c hpos hr

private theorem checkedExpected :
  ∀ (A B : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B],
  let V := WithLp 2 (A × ℝ);
  let i := fun a : A => WithLp.toLp 2 (a, (0 : ℝ));
  ∀ (R : V →L[ℝ] B) (P J : A →L[ℝ] A) (Λ : B →L[ℝ] ℝ) (c : B),
    0 < Λ c → Function.Surjective R → Module.finrank ℝ R.ker = 2 →
    (∀ v : V, Λ (R v) = (WithLp.ofLp v).2 * Λ c) →
    (∀ a : A, R (i a) = 0 → P a = a ∧ R (i (J a)) = 0) →
    ∃ T : A →L[ℝ] B, (∀ a, T a = R (i a)) ∧
    T.range = Λ.ker ∧ Module.finrank ℝ T.ker = 2 ∧
    (∀ a, T a = 0 → P a = a ∧ T (J a) = 0) ∧
    (∃ e : T.ker ≃ₗ[ℝ] R.ker, ∀ a, (e a).val = i a.val) ∧
    ∀ (ρ : ℂ → A →L[ℝ] A),
    Continuous (fun p : Circle × A => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    ∀ (F : A → B),
    (∀ a, Λ (F a) = 0) → F 0 = 0 → ContDiffAt ℝ 1 F 0 → HasFDerivAt F T 0 →
    ∀ (U₀ : Set A), IsOpen U₀ → 0 ∈ U₀ →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ a ∈ U₀, F a = 0 → ρ w a ∈ U₀ → F (ρ w a) = 0) →
    ∃ e : T.ker ≃L[ℝ] ℂ,
      (∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) ∧
      ∃ κ : A →L[ℝ] ℂ, (∀ z, κ (e.symm z).val = z) ∧
        (∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a) ∧
        ∃ (V : Set A) (ε : NNReal) (ξ : ℂ → A), IsOpen V ∧ 0 ∈ V ∧ V ⊆ U₀ ∧ 0 < ε ∧
          let D := {k : ℂ | ‖k‖₊ < ε}
          ContinuousOn ξ D ∧ ξ 0 = 0 ∧
          (∀ k ∈ D, ξ k ∈ V ∧ F (ξ k) = 0 ∧ κ (ξ k) = k) ∧
          (∀ a ∈ V, F a = 0 → κ a ∈ D ∧ ξ (κ a) = a) ∧
          (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) := the_physical_zero_slice_of_the_stabilized_map_already_gives_the_corrected_disk.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalZeroSliceOfTheStabilizedMapAlreadyGivesTheCorrectedDisk
