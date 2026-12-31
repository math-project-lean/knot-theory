import KnotHolonomy.Handoff20261011.BirthTargetOpenInterval
import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthRepresentationSmooth

/-!
# The literal signed representation on the full target interval

The existing generators satisfy the original presented-group relator wherever
the physical scalar bounds hold.  Negative parameters use the same fixed SU2
conjugation as at birth.  This constructs a new homomorphism on the proved full
open interval and proves agreement with the old local representation.  It does
not reinterpret the old total curve's constant fallback as a physical family.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Family

namespace KnotHolonomy.Handoff20261011

/-- The positive physical bounds follow from the literal scalar inequalities;
no local birth-radius membership is needed. -/
theorem birthPositive_bounds_of_physical (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu0 : 0 < u) (hu : |u| < 1) (hq : diagonalQ m u ∈ Ioo (0 : ℝ) 1)
    (hθ : birthPhaseAngle m u ∈ Ioo (0 : ℝ) (1 / (m : ℝ)))
    (hS : |birthPhaseS m u| < 1) :
    0 < birthPhaseAngle m u ∧ birthPhaseAngle m u ≤ Real.pi / 2 ∧
      0 < birthPhaseS m u ∧ birthPhaseS m u < 1 ∧
      u ∈ Icc (0 : ℝ) 1 ∧ diagonalQ m u ∈ Icc (0 : ℝ) 1 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hrecip : 1 / (m : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hmpos).mpr
    linarith
  have hθhi : birthPhaseAngle m u ≤ Real.pi / 2 := by
    linarith [hθ.2, Real.one_le_pi_div_two]
  have hs : 0 < Real.sin (birthPhaseAngle m u) := SU2Characters.sin_pos hθ.1 hθhi
  have hu1 : u < 1 := (abs_lt.mp hu).2
  exact ⟨hθ.1, hθhi, birthPhaseS_pos m hm hu0 hu1 hs,
    (abs_lt.mp hS).2, ⟨hu0.le, hu1.le⟩, ⟨hq.1.le, hq.2.le⟩⟩

/-- The actual positive generators obey the frozen Riley relator on the full
physical domain, proved by their literal matrix identification. -/
theorem birthGenerators_relations_of_positive_physical (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu0 : 0 < u) (hu : |u| < 1) (hq : diagonalQ m u ∈ Ioo (0 : ℝ) 1)
    (hθ : birthPhaseAngle m u ∈ Ioo (0 : ℝ) (1 / (m : ℝ)))
    (hS : |birthPhaseS m u| < 1) :
    ∀ w ∈ CPresentation.relations m, FreeGroup.lift (birthGenerators m u) w = 1 := by
  obtain ⟨hθ0, hθhi, hS0, hS1, hu1, hq1⟩ :=
    birthPositive_bounds_of_physical m hm hu0 hu hq hθ hS
  have hp := birthPhase_physical m u hθ0 hθhi hS0 hS1
  have hc := SU2Characters.coordinate_abs_lt_one hθ0 hθhi hp.1 hp.2
  have hg : birthGenerators m u = SU2Representation.generators (birthPhaseAngle m u)
      (2 * Real.cos (u / (m : ℝ))) hc := by
    funext gen
    cases gen with
    | a => rfl
    | b =>
      apply Subtype.ext
      exact birthPartner_eq_canonical_matrix m u (SU2Characters.sin_pos hθ0 hθhi).ne'
        hS0.le hS1.le
  rw [hg]
  exact SU2Representation.su2_relations m hm _ _ hθ0 hθhi hc
    (birthPhase_riley_root m hm u hu1 hq1)

/-- Reflection uses full SU2 conjugation and the actual even/odd scalar
identities. The interval need not be symmetric to prove this relator. -/
theorem birthGenerators_relations_of_physical (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : |u| < 1) (hq : diagonalQ m u ∈ Ioo (0 : ℝ) 1)
    (hθ : birthPhaseAngle m u ∈ Ioo (0 : ℝ) (1 / (m : ℝ)))
    (hS : |birthPhaseS m u| < 1) :
    ∀ w ∈ CPresentation.relations m, FreeGroup.lift (birthGenerators m u) w = 1 := by
  rcases lt_trichotomy u 0 with hneg | hzero | hpos
  · have he : FreeGroup.lift (birthGenerators m u) =
        (MulAut.conj birthSignGauge).toMonoidHom.comp (FreeGroup.lift (birthGenerators m (-u))) := by
      apply FreeGroup.ext_hom
      intro gen
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      change birthGenerators m u gen = birthSignGauge * birthGenerators m (-u) gen * birthSignGauge⁻¹
      simpa only [neg_neg] using birthGenerators_neg m (-u) gen
    have hrel := birthGenerators_relations_of_positive_physical m hm (neg_pos.mpr hneg)
      (by simpa only [abs_neg] using hu)
      (by simpa only [diagonalQ_even] using hq)
      (by simpa only [birthPhaseAngle_even] using hθ)
      (by simpa only [birthPhaseS_odd, abs_neg] using hS)
    intro w hw
    rw [he, MonoidHom.comp_apply, hrel w hw, map_one]
  · rw [hzero]
    exact birthGenerators_relations_zero m
  · exact birthGenerators_relations_of_positive_physical m hm hpos hu hq hθ hS

/-- All relation hypotheses are produced from the proved full open interval. -/
theorem fullBirth_generators_relations (m : ℕ) (hm : 2 ≤ m)
    (u : fullBirthParameterOpen m hm) :
    ∀ w ∈ CPresentation.relations m, FreeGroup.lift (birthGenerators m u.val) w = 1 := by
  obtain ⟨hu, hq, hθ, hS⟩ := fullBirthParameter_bounds m hm u.property
  exact birthGenerators_relations_of_physical m hm hu hq hθ hS

/-- A genuine homomorphism on the unchanged actual presented group, with the
same literal generator family throughout the full target domain. -/
def fullBirthRepresentation (m : ℕ) (hm : 2 ≤ m) (u : fullBirthParameterOpen m hm) :
    CPresentation.Presented m →* SU2 :=
  PresentedGroup.toGroup (fullBirth_generators_relations m hm u)

@[simp] theorem fullBirthRepresentation_generator (m : ℕ) (hm : 2 ≤ m)
    (u : fullBirthParameterOpen m hm) (gen : CPresentation.Generator) :
    fullBirthRepresentation m hm u (PresentedGroup.of gen) = birthGenerators m u.val gen := by
  exact PresentedGroup.toGroup.of _ (x := gen)

theorem fullBirthRepresentation_word (m : ℕ) (hm : 2 ≤ m)
    (u : fullBirthParameterOpen m hm) (w : FreeGroup CPresentation.Generator) :
    fullBirthRepresentation m hm u (PresentedGroup.mk (CPresentation.relations m) w) =
      FreeGroup.lift (birthGenerators m u.val) w := rfl

/-- Agreement is proved on the intersection, without changing either domain. -/
theorem fullBirthRepresentation_eq_local (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hfull : u ∈ fullBirthParameterOpen m hm) (hlocal : u ∈ birthParameterInterval m hm) :
    fullBirthRepresentation m hm ⟨u, hfull⟩ = birthRepresentation m hm ⟨u, hlocal⟩ := by
  apply PresentedGroup.ext
  intro gen
  rw [fullBirthRepresentation_generator, birthRepresentation_generator]

theorem fullBirthRepresentation_zero (m : ℕ) (hm : 2 ≤ m) :
    fullBirthRepresentation m hm ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ =
      birthAbelianRepresentation m (Real.arcsin (1 / (2 * (m : ℝ)))) := by
  rw [fullBirthRepresentation_eq_local m hm (zero_mem_fullBirthParameterOpen m hm)
    (zero_mem_birthParameterInterval m hm), birthRepresentation_zero]

end KnotHolonomy.Handoff20261011
