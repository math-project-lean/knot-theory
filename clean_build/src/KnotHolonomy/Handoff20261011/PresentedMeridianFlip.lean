import KnotHolonomy.Family.Presentation
import Mathlib.Algebra.Group.End

/-!
An automorphism of the literal C-presentation which reverses its named meridian.
It is constructed by descending a generator substitution through the actual
relator, then composing with an inner automorphism. No longitude or geometric
fundamental-group identification is asserted here.
-/

namespace KnotHolonomy.Handoff20261011

open KnotHolonomy.Family

noncomputable section

private def flippedGenerators (m : ℕ) : CPresentation.Generator → CPresentation.Presented m
  | .a => (CPresentation.secondGenerator m)⁻¹
  | .b => (CPresentation.meridian m)⁻¹

private theorem lifted_flipped_word (m : ℕ) :
    FreeGroup.lift (flippedGenerators m) (CPresentation.word m) =
      (CPresentation.presentedWord m)⁻¹ := by
  simp [CPresentation.word, flippedGenerators, CPresentation.presentedWord,
    CPresentation.meridian, CPresentation.secondGenerator, PresentedGroup.of,
    mul_inv_rev, ← inv_pow]

private theorem flipped_relations (m : ℕ) :
    ∀ r ∈ CPresentation.relations m, FreeGroup.lift (flippedGenerators m) r = 1 := by
  intro r hr
  have hr' : r = CPresentation.relator m := by
    simpa [CPresentation.relations] using hr
  subst r
  have hinv :
      (CPresentation.secondGenerator m)⁻¹ * ((CPresentation.presentedWord m)⁻¹)^m =
        ((CPresentation.presentedWord m)⁻¹)^m * (CPresentation.meridian m)⁻¹ := by
    simpa only [mul_inv_rev, inv_pow] using
      (congrArg (fun x : CPresentation.Presented m => x⁻¹)
        (CPresentation.relation m)).symm
  simp only [CPresentation.relator, map_mul, map_inv, map_pow,
    FreeGroup.lift_apply_of, lifted_flipped_word, flippedGenerators]
  rw [hinv]
  exact mul_inv_cancel _

private def swappedHom (m : ℕ) : CPresentation.Presented m →* CPresentation.Presented m :=
  PresentedGroup.toGroup (flipped_relations m)

private theorem swappedHom_meridian (m : ℕ) :
    swappedHom m (CPresentation.meridian m) = (CPresentation.secondGenerator m)⁻¹ := by
  simp [swappedHom, CPresentation.meridian, flippedGenerators]

private theorem swappedHom_secondGenerator (m : ℕ) :
    swappedHom m (CPresentation.secondGenerator m) = (CPresentation.meridian m)⁻¹ := by
  simp [swappedHom, CPresentation.secondGenerator, flippedGenerators]

private theorem swappedHom_involutive (m : ℕ) : Function.Involutive (swappedHom m) := by
  have h : (swappedHom m).comp (swappedHom m) =
      MonoidHom.id (CPresentation.Presented m) := by
    apply PresentedGroup.ext
    intro g
    cases g with
    | a =>
      change swappedHom m (swappedHom m (CPresentation.meridian m)) =
        CPresentation.meridian m
      rw [swappedHom_meridian, map_inv, swappedHom_secondGenerator, inv_inv]
    | b =>
      change swappedHom m (swappedHom m (CPresentation.secondGenerator m)) =
        CPresentation.secondGenerator m
      rw [swappedHom_secondGenerator, map_inv, swappedHom_meridian, inv_inv]
  intro x
  exact congrArg (fun f : CPresentation.Presented m →* CPresentation.Presented m => f x) h

private def swappedEquiv (m : ℕ) : CPresentation.Presented m ≃* CPresentation.Presented m where
  toFun := swappedHom m
  invFun := swappedHom m
  left_inv := swappedHom_involutive m
  right_inv := swappedHom_involutive m
  map_mul' := (swappedHom m).map_mul

/-- The actual presented-group automorphism J_m = conj(W^m) after generator swap/inversion. -/
def presentedMeridianFlip (m : ℕ) : CPresentation.Presented m ≃* CPresentation.Presented m :=
  (swappedEquiv m).trans (MulAut.conj ((CPresentation.presentedWord m)^m))

/-- Its literal formula uses the descended quotient hom, followed by conjugation. -/
theorem presentedMeridianFlip_apply (m : ℕ) (x : CPresentation.Presented m) :
    presentedMeridianFlip m x =
      (CPresentation.presentedWord m)^m * swappedHom m x *
        ((CPresentation.presentedWord m)^m)⁻¹ := by
  rfl

/-- J_m sends the named positive meridian to its inverse. -/
theorem presentedMeridianFlip_meridian (m : ℕ) :
    presentedMeridianFlip m (CPresentation.meridian m) = (CPresentation.meridian m)⁻¹ := by
  rw [presentedMeridianFlip_apply, swappedHom_meridian]
  have hinv :
      (CPresentation.secondGenerator m)⁻¹ * ((CPresentation.presentedWord m)^m)⁻¹ =
        ((CPresentation.presentedWord m)^m)⁻¹ * (CPresentation.meridian m)⁻¹ := by
    simpa only [mul_inv_rev] using
      (congrArg (fun x : CPresentation.Presented m => x⁻¹)
        (CPresentation.relation m)).symm
  rw [mul_assoc, hinv]
  simp

/-- Consequently J_m sends the inverse meridian to the named positive meridian. -/
theorem presentedMeridianFlip_inverse_meridian (m : ℕ) :
    presentedMeridianFlip m ((CPresentation.meridian m)⁻¹) = CPresentation.meridian m := by
  rw [map_inv, presentedMeridianFlip_meridian, inv_inv]

/-- A supplied negative meridian identification becomes positive by actual composition with J_m. -/
theorem presentedMeridianFlip_positive_transport {G : Type*} [Group G] (m : ℕ)
    (Pminus : G ≃* CPresentation.Presented m) (μ : G)
    (hμ : Pminus μ = (CPresentation.meridian m)⁻¹) :
    (Pminus.trans (presentedMeridianFlip m)) μ = CPresentation.meridian m := by
  change presentedMeridianFlip m (Pminus μ) = CPresentation.meridian m
  rw [hμ, presentedMeridianFlip_inverse_meridian]

end

end KnotHolonomy.Handoff20261011
