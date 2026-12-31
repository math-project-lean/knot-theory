import KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedTwoPlaneItselfCarriesTheActualWeightTwoCoordinate
import KnotHolonomy.ProofExecution20261113.OriginalPositiveCoulombStabilizationSuppliesItsWeightTwoDisk

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedTwoPlaneItselfCarriesTheActualWeightTwoCoordinate
open private positiveStabilization actualZeroDisk from KnotHolonomy.ProofExecution20261113.OriginalPositiveCoulombStabilizationSuppliesItsWeightTwoDisk
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 35000000

namespace KnotHolonomy.ProofExecution20261113.OriginalThePerturbedPhysicalDiskUsesOnlyItsTrueScalarRow

universe u

theorem the_perturbed_physical_disk_uses_only_its_true_scalar_row :
    ∀ (A B : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
      (T : A →L[ℝ] B) (P J : A →L[ℝ] A) (ρ : ℂ → A →L[ℝ] A),
    Continuous (fun p : Circle × A => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    Module.finrank ℝ T.ker = 2 →
    (∀ x, T x = 0 → P x = x ∧ T (J x) = 0) →
    ∀ (F : A → B) (Λ : B →L[ℝ] ℝ) (c : B), 0 < Λ c → T.range = Λ.ker →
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
  intro A B _ _ _ _ _ _ T P J ρ hc hm hρ hdim hK F Λ c hpos hr hF h0 hf hd U₀ ho hz hinv
  obtain ⟨e,he,κ,hk,heq⟩ :=
    the_corrected_two_plane_itself_carries_the_actual_weight_two_coordinate
      A B T P J ρ hc hm hρ hdim hK
  let c₁ := (Λ c)⁻¹ • c
  have hc₁ : Λ c₁ = 1 := by
    dsimp only [c₁]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  have hT (a : A) : Λ (T a) = 0 := by
    have ha : T a ∈ T.range := ⟨a,rfl⟩
    rw [hr] at ha
    exact ha
  have haux (a : A) (t : ℝ) : Λ (F a + t • c₁) = t := by
    rw [map_add, hF, map_smul, hc₁, smul_eq_mul, mul_one, zero_add]
  obtain ⟨E,_,hder⟩ := positiveStabilization F T Λ c₁ κ e hk hc₁ hT hr hd
  exact ⟨e,he,κ,hk,heq,
    actualZeroDisk F Λ c₁ κ ρ hc heq U₀ ho hz hinv h0 hf haux E hder⟩

private theorem checkedExpected :
  ∀ (A B : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
      (T : A →L[ℝ] B) (P J : A →L[ℝ] A) (ρ : ℂ → A →L[ℝ] A),
    Continuous (fun p : Circle × A => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    Module.finrank ℝ T.ker = 2 →
    (∀ x, T x = 0 → P x = x ∧ T (J x) = 0) →
    ∀ (F : A → B) (Λ : B →L[ℝ] ℝ) (c : B), 0 < Λ c → T.range = Λ.ker →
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
          (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) := the_perturbed_physical_disk_uses_only_its_true_scalar_row.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePerturbedPhysicalDiskUsesOnlyItsTrueScalarRow
