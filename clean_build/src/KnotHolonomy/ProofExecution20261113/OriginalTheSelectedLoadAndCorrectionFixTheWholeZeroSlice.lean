import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalZeroSliceOfTheStabilizedMapAlreadyGivesTheCorrectedDisk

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSelectedLoadAndCorrectionFixTheWholeZeroSlice

universe u

theorem the_selected_load_and_correction_fix_the_whole_zero_slice :
∀ (A B : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B],
  let V := WithLp 2 (A × ℝ);
  let i := fun a : A => WithLp.toLp 2 (a, (0 : ℝ));
  ∀ (T₀ : A →L[ℝ] B) (D L : V →L[ℝ] B) (P' J' : V →L[ℝ] V)
    (P J : A →L[ℝ] A) (Λ : B →L[ℝ] ℝ) (c : B),
    0 < Λ c → (∀ x, Λ (T₀ x) = 0) →
    (∀ v, D v = T₀ (WithLp.ofLp v).1 + (WithLp.ofLp v).2 • c) →
    (∀ v, Λ (L v) = 0) →
    (∀ v, P' v = i (P (WithLp.ofLp v).1)) →
    (∀ v, J' v = i (J (WithLp.ofLp v).1)) →
    (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) →
    Function.Surjective (D + L) → Module.finrank ℝ (D + L).ker = 2 →
    ∃ T : A →L[ℝ] B, (∀ a, T a = (D + L) (i a)) ∧
    (∀ a, T a = T₀ a + L (i a)) ∧
    T.range = Λ.ker ∧ Module.finrank ℝ T.ker = 2 ∧
    (∀ a, T a = 0 → P a = a ∧ T (J a) = 0) ∧
    (∃ e : T.ker ≃ₗ[ℝ] (D + L).ker, ∀ a, (e a).val = i a.val) ∧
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
  intro A B _ _ _ _ _ _ V i T₀ D L P' J' P J Λ c hpos h₀ hD hL hP hJ hstable hsur hdim
  have hrow (v : V) : Λ ((D + L) v) = (WithLp.ofLp v).2 * Λ c := by
    change Λ (D v + L v) = _
    rw [map_add, hL, add_zero, hD, map_add, h₀, zero_add, map_smul, smul_eq_mul]
  have hs (a : A) (ha : (D + L) (i a) = 0) :
      P a = a ∧ (D + L) (i (J a)) = 0 := by
    obtain ⟨hp, hj⟩ := hstable (i a) ha
    have he : i (P a) = i a := (hP (i a)).symm.trans hp
    refine ⟨congrArg (fun v : V => (WithLp.ofLp v).1) he, ?_⟩
    exact (congrArg (fun v : V => (D + L) v) (hJ (i a)).symm).trans hj
  obtain ⟨T, hT, hrest⟩ :=
    OriginalThePhysicalZeroSliceOfTheStabilizedMapAlreadyGivesTheCorrectedDisk.the_physical_zero_slice_of_the_stabilized_map_already_gives_the_corrected_disk
      A B (D + L) P J Λ c hpos hsur hdim hrow hs
  refine ⟨T, hT, ?_, hrest⟩
  intro a
  rw [hT]
  change D (i a) + L (i a) = _
  rw [hD]
  change T₀ a + (0 : ℝ) • c + L (i a) = _
  rw [zero_smul, add_zero]

private theorem checkedExpected :
  ∀ (A B : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B],
  let V := WithLp 2 (A × ℝ);
  let i := fun a : A => WithLp.toLp 2 (a, (0 : ℝ));
  ∀ (T₀ : A →L[ℝ] B) (D L : V →L[ℝ] B) (P' J' : V →L[ℝ] V)
    (P J : A →L[ℝ] A) (Λ : B →L[ℝ] ℝ) (c : B),
    0 < Λ c → (∀ x, Λ (T₀ x) = 0) →
    (∀ v, D v = T₀ (WithLp.ofLp v).1 + (WithLp.ofLp v).2 • c) →
    (∀ v, Λ (L v) = 0) →
    (∀ v, P' v = i (P (WithLp.ofLp v).1)) →
    (∀ v, J' v = i (J (WithLp.ofLp v).1)) →
    (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) →
    Function.Surjective (D + L) → Module.finrank ℝ (D + L).ker = 2 →
    ∃ T : A →L[ℝ] B, (∀ a, T a = (D + L) (i a)) ∧
    (∀ a, T a = T₀ a + L (i a)) ∧
    T.range = Λ.ker ∧ Module.finrank ℝ T.ker = 2 ∧
    (∀ a, T a = 0 → P a = a ∧ T (J a) = 0) ∧
    (∃ e : T.ker ≃ₗ[ℝ] (D + L).ker, ∀ a, (e a).val = i a.val) ∧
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
          (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) := the_selected_load_and_correction_fix_the_whole_zero_slice.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSelectedLoadAndCorrectionFixTheWholeZeroSlice
