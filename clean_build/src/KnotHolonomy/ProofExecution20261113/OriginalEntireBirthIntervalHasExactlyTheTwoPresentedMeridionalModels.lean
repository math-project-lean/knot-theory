import KnotHolonomy.Handoff20261011.BirthMeridionalFullInterval
import KnotHolonomy.Family.SU2CharacterChamber
import KnotHolonomy.Family.SU2SmoothCharacterFamily
import KnotHolonomy.Analysis.SU2BoundaryPlane

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.BirthMeridionalFullInterval
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.FlatCorrespondence
open scoped Matrix Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12500000
set_option maxRecDepth 9000

namespace KnotHolonomy.ProofExecution20261113.OriginalEntireBirthIntervalHasExactlyTheTwoPresentedMeridionalModels

section
open KnotHolonomy.Family.CPresentation

private theorem commChar_generator_images_equal :
    ∀ (m : ℕ) (ρ : Presented m →* SU2Characters.SU2),
      ρ (meridian m) * ρ (secondGenerator m) =
        ρ (secondGenerator m) * ρ (meridian m) →
      ρ (meridian m) = ρ (secondGenerator m) := by
  intro m ρ hab
  let A := ρ (meridian m)
  let B := ρ (secondGenerator m)
  let W := ρ (presentedWord m)
  have hAB : Commute A B := hab
  have hw : W = (A * B⁻¹)^m * (A⁻¹ * B)^m := by
    dsimp only [W, A, B]
    rw [RileyRelatorDetection.presentedWord_eq]
    simp only [map_mul, map_pow, map_inv]
  have hAW : Commute A W := by
    rw [hw]
    have h₁ : Commute A (A * B⁻¹) :=
      (Commute.refl A).mul_right hAB.inv_right
    have h₂ : Commute A (A⁻¹ * B) :=
      (Commute.refl A).inv_right.mul_right hAB
    exact (h₁.pow_right m).mul_right (h₂.pow_right m)
  have hr : A * W^m = W^m * B := by
    simpa only [A, B, W, map_mul, map_pow] using
      congrArg ρ (CPresentation.relation m)
  exact mul_left_cancel ((hAW.pow_right m).eq.symm.trans hr)

/-- Full equality of the ORIGINAL presented-group homomorphisms. No trace
range is needed: the pinned SU2 diagonalizer works for every real angle. -/
private theorem commChar_conjugate_to_birthAbelian :
    ∀ (m : ℕ) (θ : ℝ) (ρ : Presented m →* SU2Characters.SU2),
      (ρ (meridian m) : SU2Characters.CMatrix).trace = (2 * Real.cos θ : ℝ) →
      ρ (meridian m) * ρ (secondGenerator m) =
        ρ (secondGenerator m) * ρ (meridian m) →
      ∃ Q : SU2Characters.SU2, SU2CharacterChamber.conjugateRepresentation Q ρ =
        birthAbelianRepresentation m θ := by
  intro m θ ρ htrace hcomm
  have hgen := commChar_generator_images_equal m ρ hcomm
  obtain ⟨Q, hQ⟩ := SU2NormalForm.exists_diagonalizer (ρ (meridian m)) θ htrace
  refine ⟨Q, PresentedGroup.ext ?_⟩
  intro gen
  cases gen with
  | a =>
      simpa only [SU2CharacterChamber.conjugateRepresentation_apply,
        birthAbelianRepresentation_generator,
        KnotHolonomy.Family.CPresentation.meridian,
        KnotHolonomy.Family.SU2CharacterChamber.SU2,
        KnotHolonomy.Family.SU2Characters.SU2,
        KnotHolonomy.Analysis.SU2BoundaryPlane.SU2] using hQ
  | b =>
      have hQB : Q⁻¹ * ρ (secondGenerator m) * Q = SU2Characters.meridian θ := by
        rw [← hgen]
        exact hQ
      simpa only [SU2CharacterChamber.conjugateRepresentation_apply,
        birthAbelianRepresentation_generator,
        KnotHolonomy.Family.CPresentation.secondGenerator,
        KnotHolonomy.Family.SU2CharacterChamber.SU2,
        KnotHolonomy.Family.SU2Characters.SU2,
        KnotHolonomy.Analysis.SU2BoundaryPlane.SU2] using hQB

end

private theorem recoverOriginal {m : ℕ} (ρ σ : CPresentation.Presented m →* SU2)
    (h : ∃ Q : SU2, SU2CharacterChamber.conjugateRepresentation Q ρ = σ) :
    ∃ u : SU2, ∀ g, ρ g = u * σ g * u⁻¹ := by
  obtain ⟨Q, rfl⟩ := h
  refine ⟨Q, fun g => ?_⟩
  change ρ g = Q * (Q⁻¹ * ρ g * Q) * Q⁻¹
  rw [mul_assoc Q⁻¹, mul_inv_cancel_left, mul_inv_cancel_right]

theorem every_actual_presented_character_above_birth_is_the_reference_or_full_model_with_its_true_generator_test :
  ∀ (m : ℕ) (hm : 2 ≤ m) (lam : birthTargetResidueInterval m),
    birthTargetLowerResidue m < lam.val →
    ∀ ρ : CPresentation.Presented m →* SU2,
      (ρ (CPresentation.meridian m) : SU2Characters.CMatrix).trace =
        (2 * Real.cos (lam.val * (2 * Real.pi)) : ℝ) →
      let A := ρ (CPresentation.meridian m)
      let B := ρ (CPresentation.secondGenerator m)
      ((A * B = B * A) ∧ ∃ u : SU2, ∀ g,
        ρ g = u * birthAbelianRepresentation m (lam.val * (2 * Real.pi)) g * u⁻¹) ∨
      ((A * B ≠ B * A) ∧ ∃ u : SU2, ∀ g,
        ρ g = u * fullTargetResidueRepresentation m hm lam g * u⁻¹) := by
  intro m hm lam hlo ρ htrace
  by_cases hc : ρ (CPresentation.meridian m) * ρ (CPresentation.secondGenerator m) =
      ρ (CPresentation.secondGenerator m) * ρ (CPresentation.meridian m)
  · exact Or.inl ⟨hc, recoverOriginal _ _
      (commChar_conjugate_to_birthAbelian m (lam.val * (2 * Real.pi)) ρ htrace hc)⟩
  · refine Or.inr ⟨hc, recoverOriginal ρ _ ?_⟩
    have hu := birthTargetParameter_mem_full m hm lam.property
    have hp := birthTargetParameter_pos m hm lam.property hlo
    unfold fullTargetResidueRepresentation
    rw [fullBirthRepresentation_eq_smoothCanonical m hm hu hp]
    refine SU2SmoothCharacterFamily.representation_universal m hm
      ⟨_, fullBirthPositive_chamber m hm hu hp⟩ ρ ?_ hc
    change (ρ (CPresentation.meridian m) : SU2Characters.CMatrix).trace =
      (2 * Real.cos (birthPhaseAngle m (birthTargetParameter m hm lam.val)) : ℝ)
    rw [birthTargetParameter_phase m hm lam.property, mul_comm (2 * Real.pi) lam.val]
    exact htrace

end KnotHolonomy.ProofExecution20261113.OriginalEntireBirthIntervalHasExactlyTheTwoPresentedMeridionalModels
