import KnotHolonomy.Handoff20261011.BirthTargetRepresentation
import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthFamilyBundle

/-!
# Smoothness and the canonical branch on the whole target interval

Every actual presented-group word is smooth on the newly produced full open
interval. The total real curve below is used only on that proved domain. Its
germ at zero equals the original birth germ, and its entire positive portion
is the literal canonical physical representation after the same phase map.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Family

namespace KnotHolonomy.Handoff20261011

theorem fullBirthFreeWord_contDiffOn (m : ℕ) (hm : 2 ≤ m)
    (w : FreeGroup CPresentation.Generator) :
    ContDiffOn ℝ ∞ (fun u => (FreeGroup.lift (birthGenerators m u) w : Matrix2))
      (fullBirthParameterOpen m hm) := by
  have hg (gen : CPresentation.Generator) :
      ContDiffOn ℝ ∞ (fun u => (birthGenerators m u gen : Matrix2))
        (fullBirthParameterOpen m hm) := by
    cases gen
    · exact (fullBirthParameter_generatorData_contDiffOn m hm).snd.fst
    · exact (fullBirthParameter_generatorData_contDiffOn m hm).snd.snd
  induction w using FreeGroup.induction_on with
  | one => simpa using! (contDiffOn_const :
      ContDiffOn ℝ ∞ (fun _ : ℝ => (1 : Matrix2)) (fullBirthParameterOpen m hm))
  | of gen => simpa only [FreeGroup.lift_apply_of] using hg gen
  | inv_of gen _ =>
    intro u hu
    have h := ((hg gen) u hu).contDiffAt ((fullBirthParameterOpen m hm).isOpen.mem_nhds hu)
    simpa only [map_inv, FreeGroup.lift_apply_of] using
      (su2Inverse_contDiffAt (fun t => birthGenerators m t gen) h).contDiffWithinAt
  | mul w v hw hv =>
    intro u hu
    have h := matrix_contDiffAt_mul_coordinates
      ((hw u hu).contDiffAt ((fullBirthParameterOpen m hm).isOpen.mem_nhds hu))
      ((hv u hu).contDiffAt ((fullBirthParameterOpen m hm).isOpen.mem_nhds hu))
    simpa only [map_mul, Submonoid.coe_mul] using h.contDiffWithinAt

/-- The arbitrary continuation outside the new full interval carries no
physical or smoothness claim. Inside, this is the actual new homomorphism. -/
def fullBirthRepresentationCurve (m : ℕ) (hm : 2 ≤ m) (u : ℝ) :
    CPresentation.Presented m →* SU2 := by
  classical
  exact if hu : u ∈ fullBirthParameterOpen m hm then fullBirthRepresentation m hm ⟨u, hu⟩
    else fullBirthRepresentation m hm ⟨0, zero_mem_fullBirthParameterOpen m hm⟩

theorem fullBirthRepresentationCurve_of_mem (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ fullBirthParameterOpen m hm) :
    fullBirthRepresentationCurve m hm u = fullBirthRepresentation m hm ⟨u, hu⟩ := by
  simp only [fullBirthRepresentationCurve, dite_eq_left hu]

theorem fullBirthRepresentationCurve_word (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ fullBirthParameterOpen m hm) (w : FreeGroup CPresentation.Generator) :
    fullBirthRepresentationCurve m hm u (PresentedGroup.mk (CPresentation.relations m) w) =
      FreeGroup.lift (birthGenerators m u) w := by
  rw [fullBirthRepresentationCurve_of_mem m hm hu, fullBirthRepresentation_word]

theorem fullBirthRepresentationCurve_contDiffAt (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ fullBirthParameterOpen m hm) (γ : CPresentation.Presented m) :
    ContDiffAt ℝ ∞ (fun t => (fullBirthRepresentationCurve m hm t γ : Matrix2)) u := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective (CPresentation.relations m) γ
  have he : (fun t => (fullBirthRepresentationCurve m hm t
      (PresentedGroup.mk (CPresentation.relations m) w) : Matrix2)) =ᶠ[𝓝 u]
      (fun t => (FreeGroup.lift (birthGenerators m t) w : Matrix2)) := by
    filter_upwards [(fullBirthParameterOpen m hm).isOpen.mem_nhds hu] with t ht
    rw [fullBirthRepresentationCurve_word m hm ht]
  exact (((fullBirthFreeWord_contDiffOn m hm w) u hu).contDiffAt
    ((fullBirthParameterOpen m hm).isOpen.mem_nhds hu)).congr_of_eventuallyEq he

/-- Native smoothness on the actual full open parameter manifold. -/
theorem fullBirthRepresentation_word_contMDiff (m : ℕ) (hm : 2 ≤ m)
    (γ : CPresentation.Presented m) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) ∞
      (fun t : fullBirthParameterOpen m hm => (fullBirthRepresentation m hm t γ : Matrix2)) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) ∞
      (fun t : fullBirthParameterOpen m hm => (fullBirthRepresentationCurve m hm t.val γ : Matrix2)) := by
    intro t
    exact (contMDiffAt_subtype_iff (U := fullBirthParameterOpen m hm)
      (f := fun u : ℝ => (fullBirthRepresentationCurve m hm u γ : Matrix2))).mpr
      (fullBirthRepresentationCurve_contDiffAt m hm t.property γ).contMDiffAt
  convert h using 1
  funext t
  rw [fullBirthRepresentationCurve_of_mem m hm t.property]

/-- The new and old real curves have the same actual germ at signed birth. -/
theorem fullBirthRepresentationCurve_eventuallyEq_local (m : ℕ) (hm : 2 ≤ m) :
    fullBirthRepresentationCurve m hm =ᶠ[𝓝 (0 : ℝ)] birthRepresentationCurve m hm := by
  filter_upwards [(fullBirthParameterOpen m hm).isOpen.mem_nhds
    (zero_mem_fullBirthParameterOpen m hm),
    isOpen_Ioo.mem_nhds (zero_mem_birthParameterInterval m hm)] with u hfull hlocal
  rw [fullBirthRepresentationCurve_of_mem m hm hfull,
    birthRepresentationCurve_of_mem m hm hlocal,
    fullBirthRepresentation_eq_local m hm hfull hlocal]

/-- Every positive point of the full interval lies in the original canonical
noncommuting chamber, using strict monotonicity of the actual diagonal. -/
theorem fullBirthPositive_chamber (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ fullBirthParameterOpen m hm) (hu0 : 0 < u) :
    birthPhaseAngle m u ∈ SU2SmoothCharacterFamily.chamber m := by
  obtain ⟨hu1, hq, hθ, hS⟩ := fullBirthParameter_bounds m hm hu
  have hpos := birthPositive_bounds_of_physical m hm hu0 hu1 hq hθ hS
  have hmono := diagonalQ_strictMonoOn m hm (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    hpos.2.2.2.2.1 hu0
  have hs : Real.sqrt (diagonalQ m 0) < Real.sqrt (diagonalQ m u) :=
    Real.sqrt_lt_sqrt (diagonalQ_zero_mem_Ioo m hm).1.le hmono
  have he := Real.arcsin_lt_arcsin
    (le_trans (by norm_num) (Real.sqrt_nonneg (diagonalQ m 0))) hs
    (Real.sqrt_le_one.mpr hq.2.le)
  rw [sqrt_diagonalQ_zero m hm] at he
  exact ⟨he, hθ.2⟩

/-- Equality on the entire positive physical interval, with exactly the same
phase map, Riley root and SU2 matrices as the canonical branch. -/
theorem fullBirthRepresentation_eq_smoothCanonical (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ fullBirthParameterOpen m hm) (hu0 : 0 < u) :
    fullBirthRepresentation m hm ⟨u, hu⟩ = SU2SmoothCharacterFamily.representation m hm
      ⟨birthPhaseAngle m u, fullBirthPositive_chamber m hm hu hu0⟩ := by
  have hch := fullBirthPositive_chamber m hm hu hu0
  obtain ⟨hu1, hq, hθ, hS⟩ := fullBirthParameter_bounds m hm hu
  obtain ⟨hθ0, hθhi, hS0, hS1, hu1', hq'⟩ :=
    birthPositive_bounds_of_physical m hm hu0 hu1 hq hθ hS
  have hphys := birthPhase_physical m u hθ0 hθhi hS0 hS1
  have hroot := birthPhase_riley_root m hm u hu1' hq'
  obtain ⟨y, hy, huniq⟩ := riley_existsUnique_physical_root m hm hch.1 hch.2.le
  have he : 2 * Real.cos (u / (m : ℝ)) =
      SU2SmoothCharacterFamily.physicalRoot m hm (birthPhaseAngle m u) :=
    (huniq _ ⟨hphys, hroot⟩).trans
      (huniq _ (SU2SmoothCharacterFamily.physicalRoot_spec m hm hch)).symm
  apply PresentedGroup.ext
  intro gen
  apply Subtype.ext
  cases gen with
  | a =>
    rw [fullBirthRepresentation_generator]
    exact (SU2SmoothCharacterFamily.representation_meridian_matrix m hm
      ⟨birthPhaseAngle m u, hch⟩).symm
  | b =>
    rw [fullBirthRepresentation_generator]
    change (birthPartner m u : Matrix2) = _
    rw [birthPartner_eq_canonical_matrix m u (SU2Characters.sin_pos hθ0 hθhi).ne'
      hS0.le hS1.le, he]
    exact (SU2SmoothCharacterFamily.representation_partner_matrix m hm
      ⟨birthPhaseAngle m u, hch⟩).symm

end KnotHolonomy.Handoff20261011
