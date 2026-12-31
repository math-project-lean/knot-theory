import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthRepresentationFamily

/-! Every actual group element is smoothly parameterized on the same signed
interval. A total real curve is used only through its genuine local germ;
there is no smoothness assertion for the arbitrary continuation outside it. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Family
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

theorem birthFreeWord_contDiffOn (m : ℕ) (hm : 2 ≤ m)
    (w : FreeGroup CPresentation.Generator) :
    ContDiffOn ℝ ∞ (fun u => (FreeGroup.lift (birthGenerators m u) w : Matrix2))
      (birthParameterInterval m hm) := by
  have hg (gen : CPresentation.Generator) :
      ContDiffOn ℝ ∞ (fun u => (birthGenerators m u gen : Matrix2))
        (birthParameterInterval m hm) := by
    cases gen
    · exact birthMeridian_contDiffOn m hm
    · exact birthPartner_contDiffOn m hm
  induction w using FreeGroup.induction_on with
  | one => simpa using! (contDiffOn_const :
      ContDiffOn ℝ ∞ (fun _ : ℝ => (1 : Matrix2)) (birthParameterInterval m hm))
  | of gen => simpa only [FreeGroup.lift_apply_of] using hg gen
  | inv_of gen _ =>
    intro u hu
    have h := ((hg gen) u hu).contDiffAt (isOpen_Ioo.mem_nhds hu)
    simpa only [map_inv, FreeGroup.lift_apply_of] using
      (su2Inverse_contDiffAt (fun t => birthGenerators m t gen) h).contDiffWithinAt
  | mul w v hw hv =>
    intro u hu
    have h := matrix_contDiffAt_mul_coordinates
      ((hw u hu).contDiffAt (isOpen_Ioo.mem_nhds hu))
      ((hv u hu).contDiffAt (isOpen_Ioo.mem_nhds hu))
    simpa only [map_mul, Submonoid.coe_mul] using h.contDiffWithinAt

def birthRepresentationCurve (m : ℕ) (hm : 2 ≤ m) (u : ℝ) : CPresentation.Presented m →* SU2 := by
  classical
  exact if hu : u ∈ birthParameterInterval m hm then birthRepresentation m hm ⟨u, hu⟩
    else birthRepresentation m hm ⟨0, zero_mem_birthParameterInterval m hm⟩

theorem birthRepresentationCurve_of_mem (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ birthParameterInterval m hm) :
    birthRepresentationCurve m hm u = birthRepresentation m hm ⟨u, hu⟩ := by
  simp only [birthRepresentationCurve, dite_eq_left hu]

theorem birthRepresentationCurve_word (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ birthParameterInterval m hm) (w : FreeGroup CPresentation.Generator) :
    birthRepresentationCurve m hm u (PresentedGroup.mk (CPresentation.relations m) w) =
      FreeGroup.lift (birthGenerators m u) w := by
  rw [birthRepresentationCurve_of_mem m hm hu, birthRepresentation_word]

theorem birthRepresentationCurve_contDiffAt (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ birthParameterInterval m hm) (gen : CPresentation.Presented m) :
    ContDiffAt ℝ ∞ (fun t => (birthRepresentationCurve m hm t gen : Matrix2)) u := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective (CPresentation.relations m) gen
  have he : (fun t => (birthRepresentationCurve m hm t
      (PresentedGroup.mk (CPresentation.relations m) w) : Matrix2)) =ᶠ[𝓝 u]
      (fun t => (FreeGroup.lift (birthGenerators m t) w : Matrix2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
    rw [birthRepresentationCurve_word m hm ht]
  exact (((birthFreeWord_contDiffOn m hm w) u hu).contDiffAt
    (isOpen_Ioo.mem_nhds hu)).congr_of_eventuallyEq he

theorem birthRepresentationCurve_differentiable (m : ℕ) (hm : 2 ≤ m)
    (gen : CPresentation.Presented m) :
    DifferentiableAt ℝ (fun t => (birthRepresentationCurve m hm t gen : Matrix2)) 0 :=
  (birthRepresentationCurve_contDiffAt m hm (zero_mem_birthParameterInterval m hm) gen).differentiableAt
    (by simp)

theorem birthRepresentationCurve_zero (m : ℕ) (hm : 2 ≤ m) :
    birthRepresentationCurve m hm 0 =
      birthAbelianRepresentation m (Real.arcsin (1 / (2 * (m : ℝ)))) := by
  rw [birthRepresentationCurve_of_mem m hm (zero_mem_birthParameterInterval m hm),
    birthRepresentation_zero]

theorem birthRepresentationCurve_meridian_hasDerivAt (m : ℕ) (hm : 2 ≤ m) :
    HasDerivAt (fun t => (birthRepresentationCurve m hm t (CPresentation.meridian m) : Matrix2)) 0 0 := by
  apply (birthMeridian_hasDerivAt_zero m hm).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (zero_mem_birthParameterInterval m hm)] with t ht
  rw [birthRepresentationCurve_of_mem m hm ht]
  simp only [CPresentation.meridian, birthRepresentation_generator, birthGenerators_a]

theorem birthRepresentationCurve_partner_hasDerivAt (m : ℕ) (hm : 2 ≤ m) :
    HasDerivAt (fun t => (birthRepresentationCurve m hm t (CPresentation.secondGenerator m) : Matrix2))
      ((1 / (m : ℝ)) • X 1) 0 := by
  apply (birthPartner_hasDerivAt_zero m hm).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (zero_mem_birthParameterInterval m hm)] with t ht
  rw [birthRepresentationCurve_of_mem m hm ht]
  simp only [CPresentation.secondGenerator, birthRepresentation_generator, birthGenerators_b]

/-- Exact equality with the frozen canonical representation on the positive
side, after the proved phase-to-angle reparameterization. -/
theorem birthRepresentationCurve_eq_smoothCanonical (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ birthParameterInterval m hm) (hu0 : 0 < u) :
    birthRepresentationCurve m hm u = SU2SmoothCharacterFamily.representation m hm
      ⟨birthPhaseAngle m u, birthPositive_chamber m hm hu hu0⟩ := by
  have hch := birthPositive_chamber m hm hu hu0
  obtain ⟨hθ, hθhi, hS, hS1, hu1, hq⟩ := birthPositive_bounds m hm hu hu0
  have hphys := birthPhase_physical m u hθ hθhi hS hS1
  have hroot := birthPhase_riley_root m hm u hu1 hq
  obtain ⟨y, hy, huniq⟩ := riley_existsUnique_physical_root m hm hch.1 hch.2.le
  have he : 2 * Real.cos (u / (m : ℝ)) =
      SU2SmoothCharacterFamily.physicalRoot m hm (birthPhaseAngle m u) :=
    (huniq _ ⟨hphys, hroot⟩).trans
      (huniq _ (SU2SmoothCharacterFamily.physicalRoot_spec m hm hch)).symm
  rw [birthRepresentationCurve_of_mem m hm hu]
  apply PresentedGroup.ext
  intro gen
  apply Subtype.ext
  cases gen with
  | a =>
    rw [birthRepresentation_generator]
    exact (SU2SmoothCharacterFamily.representation_meridian_matrix m hm
      ⟨birthPhaseAngle m u, hch⟩).symm
  | b =>
    rw [birthRepresentation_generator]
    change (birthPartner m u : Matrix2) = _
    rw [birthPartner_eq_canonical_matrix m u (SU2Characters.sin_pos hθ hθhi).ne' hS.le hS1.le, he]
    exact (SU2SmoothCharacterFamily.representation_partner_matrix m hm
      ⟨birthPhaseAngle m u, hch⟩).symm

end KnotHolonomy.Dots.Development.FlatCorrespondence
