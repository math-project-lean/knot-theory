import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthRepresentationDomain

/-! Genuine presented-group homomorphisms on the signed birth interval. The
positive relation follows from the frozen Riley representation; the negative
relation follows by full-SU2 conjugation; the endpoint relation is computed.
No knot-group or peripheral identification is assumed or asserted here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

theorem constantGenerator_relations (m : ℕ) (U : SU2) :
    ∀ w ∈ CPresentation.relations m,
      FreeGroup.lift (fun _ : CPresentation.Generator => U) w = 1 := by
  intro w hw
  obtain rfl := Set.mem_singleton_iff.mp hw
  simp [CPresentation.relator, CPresentation.word]

def birthAbelianRepresentation (m : ℕ) (θ : ℝ) : CPresentation.Presented m →* SU2 :=
  PresentedGroup.toGroup (constantGenerator_relations m (SU2Characters.meridian θ))

@[simp] theorem birthAbelianRepresentation_generator (m : ℕ) (θ : ℝ)
    (gen : CPresentation.Generator) :
    birthAbelianRepresentation m θ (PresentedGroup.of gen) = SU2Characters.meridian θ := by
  exact PresentedGroup.toGroup.of _ (x := gen)

theorem birthGenerators_relations_zero (m : ℕ) :
    ∀ w ∈ CPresentation.relations m, FreeGroup.lift (birthGenerators m 0) w = 1 := by
  have h : birthGenerators m 0 = fun _ : CPresentation.Generator => birthMeridian m 0 := by
    funext gen
    cases gen <;> simp [birthGenerators]
  rw [h]
  exact constantGenerator_relations m (birthMeridian m 0)

theorem birthGenerators_relations_positive (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ birthParameterInterval m hm) (hu0 : 0 < u) :
    ∀ w ∈ CPresentation.relations m, FreeGroup.lift (birthGenerators m u) w = 1 := by
  rw [birthPositive_generators_eq m hm hu hu0]
  obtain ⟨hθ, hθhi, _, _, hu1, hq⟩ := birthPositive_bounds m hm hu hu0
  exact SU2Representation.su2_relations m hm _ _ hθ hθhi
    (birthPositive_coordinate_abs m hm hu hu0) (birthPhase_riley_root m hm u hu1 hq)

theorem birthGenerators_relations_negative (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ birthParameterInterval m hm) (hu0 : u < 0) :
    ∀ w ∈ CPresentation.relations m, FreeGroup.lift (birthGenerators m u) w = 1 := by
  have he : FreeGroup.lift (birthGenerators m u) =
      (MulAut.conj birthSignGauge).toMonoidHom.comp (FreeGroup.lift (birthGenerators m (-u))) := by
    apply FreeGroup.ext_hom
    intro gen
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    change birthGenerators m u gen = birthSignGauge * birthGenerators m (-u) gen * birthSignGauge⁻¹
    simpa only [neg_neg] using birthGenerators_neg m (-u) gen
  intro w hw
  rw [he, MonoidHom.comp_apply,
    birthGenerators_relations_positive m hm (neg_mem_birthParameterInterval m hm hu)
      (neg_pos.mpr hu0) w hw, map_one]

theorem birthGenerators_relations (m : ℕ) (hm : 2 ≤ m) (u : birthParameterInterval m hm) :
    ∀ w ∈ CPresentation.relations m, FreeGroup.lift (birthGenerators m u.val) w = 1 := by
  rcases lt_trichotomy u.val 0 with h | h | h
  · exact birthGenerators_relations_negative m hm u.property h
  · rw [h]
    exact birthGenerators_relations_zero m
  · exact birthGenerators_relations_positive m hm u.property h

def birthRepresentation (m : ℕ) (hm : 2 ≤ m) (u : birthParameterInterval m hm) :
    CPresentation.Presented m →* SU2 :=
  PresentedGroup.toGroup (birthGenerators_relations m hm u)

@[simp] theorem birthRepresentation_generator (m : ℕ) (hm : 2 ≤ m)
    (u : birthParameterInterval m hm) (gen : CPresentation.Generator) :
    birthRepresentation m hm u (PresentedGroup.of gen) = birthGenerators m u.val gen := by
  exact PresentedGroup.toGroup.of _ (x := gen)

theorem birthRepresentation_word (m : ℕ) (hm : 2 ≤ m)
    (u : birthParameterInterval m hm) (w : FreeGroup CPresentation.Generator) :
    birthRepresentation m hm u (PresentedGroup.mk (CPresentation.relations m) w) =
      FreeGroup.lift (birthGenerators m u.val) w := rfl

theorem birthRepresentation_zero (m : ℕ) (hm : 2 ≤ m) :
    birthRepresentation m hm ⟨0, zero_mem_birthParameterInterval m hm⟩ =
      birthAbelianRepresentation m (Real.arcsin (1 / (2 * (m : ℝ)))) := by
  apply PresentedGroup.ext
  intro gen
  rw [birthRepresentation_generator, birthAbelianRepresentation_generator]
  cases gen <;> simp [birthGenerators, birthMeridian_zero m hm]

end KnotHolonomy.Dots.Development.FlatCorrespondence
