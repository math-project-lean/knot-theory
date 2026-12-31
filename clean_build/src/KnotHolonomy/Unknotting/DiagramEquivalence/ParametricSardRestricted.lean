import KnotHolonomy.Unknotting.DiagramEquivalence.ParametricSard

/-!
# Parametric Sard on a jointly restricted relevant locus

The relevant set may depend simultaneously on the parameter and the source
point. An actual countable cover of its zero-set subtype combines the local
IFT/Sard nullity theorem; no openness or measurability of the relevant set is
required.
-/

noncomputable section

open Set Function Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : P × X → Y} {Ω : Set (P × X)}

section Measure

variable [MeasurableSpace P] [BorelSpace P] (ν : Measure P) [IsAddHaarMeasure ν]

/-- Jointly restricted critical zeros have a Haar-null parameter image. The
restriction Ω may be arbitrary and may depend on both coordinates. -/
theorem addHaar_bad_parameters_restricted_image_eq_zero
    (hF : ContDiff ℝ ∞ F)
    (hsub : ∀ w ∈ Ω, F w = 0 → Surjective (fderiv ℝ F w)) :
    ν (Prod.fst '' {w : P × X | w ∈ Ω ∧ F w = 0 ∧
      ¬ Surjective (fderiv ℝ (fun x => F (w.1, x)) w.2)}) = 0 := by
  classical
  let S := {w : P × X | w ∈ Ω ∧ F w = 0}
  let B := {w : P × X | w ∈ Ω ∧ F w = 0 ∧
    ¬ Surjective (fderiv ℝ (fun x => F (w.1, x)) w.2)}
  have hlocal : ∀ a : S, ∃ W : Set (P × X), IsOpen W ∧ (a : P × X) ∈ W ∧
      ν (Prod.fst '' (W ∩ B)) = 0 := by
    intro a
    exact local_bad_parameters_null_on ν hF hsub a a.property.1 a.property.2
  choose W hWo hWa hWnull using hlocal
  let O : S → Set S := fun a => Subtype.val ⁻¹' W a
  have hOnhds : ∀ a : S, O a ∈ 𝓝 a := by
    intro a
    exact ((hWo a).preimage continuous_subtype_val).mem_nhds (hWa a)
  obtain ⟨s, hsc, hcover⟩ := TopologicalSpace.countable_cover_nhds hOnhds
  have hnull : ν (⋃ a ∈ s, Prod.fst '' (W a ∩ B)) = 0 :=
    (measure_biUnion_null_iff hsc).2 (fun a _ => hWnull a)
  apply measure_mono_null ?_ hnull
  rintro p ⟨w, hw, rfl⟩
  let a : S := ⟨w, hw.1, hw.2.1⟩
  have ha : a ∈ ⋃ b ∈ s, O b := by rw [hcover]; trivial
  obtain ⟨b, hbs, hab⟩ := mem_iUnion₂.mp ha
  exact mem_iUnion₂.mpr ⟨b, hbs, w, ⟨hab, hw⟩, rfl⟩

/-- **Jointly restricted parametric Sard.** The bad set is expressed directly
as the parameters admitting a relevant critical zero of the actual slice. -/
theorem addHaar_bad_parameters_restricted_eq_zero
    (hF : ContDiff ℝ ∞ F)
    (hsub : ∀ w ∈ Ω, F w = 0 → Surjective (fderiv ℝ F w)) :
    ν {p : P | ∃ x : X, (p, x) ∈ Ω ∧ F (p, x) = 0 ∧
      ¬ Surjective (fderiv ℝ (fun z => F (p, z)) x)} = 0 := by
  have hset : {p : P | ∃ x : X, (p, x) ∈ Ω ∧ F (p, x) = 0 ∧
      ¬ Surjective (fderiv ℝ (fun z => F (p, z)) x)} =
      Prod.fst '' {w : P × X | w ∈ Ω ∧ F w = 0 ∧
        ¬ Surjective (fderiv ℝ (fun x => F (w.1, x)) w.2)} := by
    ext p
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨(p, x), hx, rfl⟩
    · rintro ⟨w, hw, hwp⟩
      subst p
      exact ⟨w.2, hw⟩
  rw [hset]
  exact addHaar_bad_parameters_restricted_image_eq_zero ν hF hsub

/-- The Haar-nullity conclusion also follows directly from surjectivity of
the actual parameter partial derivative at the jointly restricted zeros. -/
theorem addHaar_bad_parameters_restricted_eq_zero_of_parameter_surjective
    (hF : ContDiff ℝ ∞ F)
    (hparam : ∀ p x, (p, x) ∈ Ω → F (p, x) = 0 →
      Surjective (fderiv ℝ (fun q => F (q, x)) p)) :
    ν {p : P | ∃ x : X, (p, x) ∈ Ω ∧ F (p, x) = 0 ∧
      ¬ Surjective (fderiv ℝ (fun z => F (p, z)) x)} = 0 := by
  apply addHaar_bad_parameters_restricted_eq_zero ν hF
  intro w hw hw0
  have hp := hparam w.1 w.2 hw hw0
  have hd := (hF.differentiable (by simp) w).hasFDerivAt.comp w.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) w.1 w.2)
  dsimp only [Function.comp_def] at hd
  rw [hd.fderiv] at hp
  intro y
  obtain ⟨p, hp⟩ := hp y
  exact ⟨(p, 0), hp⟩

end Measure

/-- Densely many parameters have no critical zero inside the jointly relevant
locus. This follows from nullity of the whole bad set, not intersection of
individually dense sets. -/
theorem dense_regular_parameters_restricted
    (hF : ContDiff ℝ ∞ F)
    (hsub : ∀ w ∈ Ω, F w = 0 → Surjective (fderiv ℝ F w)) :
    Dense {p : P | ∀ x : X, (p, x) ∈ Ω → F (p, x) = 0 →
      Surjective (fderiv ℝ (fun z => F (p, z)) x)} := by
  classical
  borelize P
  have hset : {p : P | ∀ x : X, (p, x) ∈ Ω → F (p, x) = 0 →
      Surjective (fderiv ℝ (fun z => F (p, z)) x)} =
      {p : P | ∃ x : X, (p, x) ∈ Ω ∧ F (p, x) = 0 ∧
        ¬ Surjective (fderiv ℝ (fun z => F (p, z)) x)}ᶜ := by
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_and, not_not]
  rw [hset]
  exact interior_eq_empty_iff_dense_compl.1 <| Measure.interior_eq_empty_of_null <|
    addHaar_bad_parameters_restricted_eq_zero (ν := addHaar) hF hsub

/-- Practical dense-parameter conclusion using the actual parameter partial
derivative on the jointly restricted relevant zero set. -/
theorem dense_regular_parameters_restricted_of_parameter_surjective
    (hF : ContDiff ℝ ∞ F)
    (hparam : ∀ p x, (p, x) ∈ Ω → F (p, x) = 0 →
      Surjective (fderiv ℝ (fun q => F (q, x)) p)) :
    Dense {p : P | ∀ x : X, (p, x) ∈ Ω → F (p, x) = 0 →
      Surjective (fderiv ℝ (fun z => F (p, z)) x)} := by
  classical
  borelize P
  have hset : {p : P | ∀ x : X, (p, x) ∈ Ω → F (p, x) = 0 →
      Surjective (fderiv ℝ (fun z => F (p, z)) x)} =
      {p : P | ∃ x : X, (p, x) ∈ Ω ∧ F (p, x) = 0 ∧
        ¬ Surjective (fderiv ℝ (fun z => F (p, z)) x)}ᶜ := by
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_and, not_not]
  rw [hset]
  exact interior_eq_empty_iff_dense_compl.1 <| Measure.interior_eq_empty_of_null <|
    addHaar_bad_parameters_restricted_eq_zero_of_parameter_surjective (ν := addHaar) hF hparam

end KnotHolonomy.Unknotting.DiagramEquivalence

