import KnotHolonomy.Handoff20261011.ActualTargetFullRepresentation
import KnotHolonomy.Handoff20261011.ActualTargetBirthRestriction
import KnotHolonomy.Handoff20261011.BirthMeridionalFullInterval

/-!
# The actual target local system over the entire original residue interval

The full representation is pulled back through the same canonical positive
presentation and restricted along the same actual radial meridian.  Its
positive members have zero native H0 and meridional H1; the lower endpoint is
the same actual birth representation belonging to D=P.toBaseline.  No use is
made of the old total curve outside its small birth domain.  Physical Hodge
or singular Hessian-domain identifications are separate statements.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs

open KnotHolonomy.Family KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open BirthAdjointFixedSpace BirthMeridionalCohomology BirthMeridionalRestriction
open BirthMeridionalTransport BirthMeridionalNoncommuting BirthMeridionalFullInterval
open TargetConvention
attribute [local instance] LieRing.ofAssociativeRing
local instance targetFullCohomologySU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

/-- The whole positive target family has zero actual stabilizer. -/
theorem target_full_positive_adjoint_invariants_eq_bot
    (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) (ht : 0 < t.val) :
    (adjointRep (targetFullRepresentation m hm t)).ρ.invariants = ⊥ := by
  change (adjointRep ((fullBirthRepresentation m hm t).comp
    (targetPresentation m hm).toMonoidHom)).ρ.invariants = ⊥
  rw [adjoint_invariants_comp_equiv,
    fullBirthRepresentation_eq_smoothCanonical m hm t.property ht]
  exact noncommuting_chamber_adjoint_invariants_eq_bot m hm
    ⟨birthPhaseAngle m t.val, fullBirthPositive_chamber m hm t.property ht⟩

theorem target_full_positive_adjoint_H0_finiteDimensional
    (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) (ht : 0 < t.val) :
    FiniteDimensional ℝ (groupCohomology.H0 (adjointRep (targetFullRepresentation m hm t))) := by
  letI : FiniteDimensional ℝ (adjointRep (targetFullRepresentation m hm t)).ρ.invariants := by
    rw [target_full_positive_adjoint_invariants_eq_bot m hm t ht]
    infer_instance
  exact FiniteDimensional.of_injective
    (groupCohomology.H0Iso (adjointRep (targetFullRepresentation m hm t))).toLinearEquiv.toLinearMap
    (groupCohomology.H0Iso (adjointRep (targetFullRepresentation m hm t))).toLinearEquiv.injective

theorem target_full_positive_adjoint_H0_finrank_zero
    (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) (ht : 0 < t.val) :
    Module.finrank ℝ (groupCohomology.H0 (adjointRep (targetFullRepresentation m hm t))) = 0 := by
  rw [(groupCohomology.H0Iso
    (adjointRep (targetFullRepresentation m hm t))).toLinearEquiv.finrank_eq]
  rw [target_full_positive_adjoint_invariants_eq_bot m hm t ht]
  exact finrank_bot ℝ _

/-- The actual native cohomology map induced by the same canonical target
presentation transports the proved full-interval vanishing. -/
theorem target_full_positive_meridionalH1Image_eq_bot
    (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) (ht : 0 < t.val) :
    meridionalH1Image (targetFullRepresentation m hm t) (targetBasedMeridian m) = ⊥ := by
  let rho := fullBirthRepresentation m hm t
  have hcp : meridionalH1Image rho (targetPresentation m hm (targetBasedMeridian m)) = ⊥ := by
    rw [targetBasedMeridian_image]
    exact (fullPositiveBirth_native_cohomology m hm t ht).2.2.1
  apply le_antisymm _ bot_le
  intro x hx
  have hx' := (adjointH1CompEquiv_mem_meridionalImage_iff rho (targetPresentation m hm)
    (targetBasedMeridian m) x).mpr hx
  have hz : adjointH1CompEquiv rho (targetPresentation m hm) x = 0 := by
    simpa only [hcp, Submodule.mem_bot] using hx'
  apply (Submodule.mem_bot ℝ).mpr
  apply (adjointH1CompEquiv rho (targetPresentation m hm)).injective
  simpa only [map_zero] using hz

theorem target_full_positive_meridionalH1Image_finiteDimensional
    (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) (ht : 0 < t.val) :
    FiniteDimensional ℝ (meridionalH1Image
      (targetFullRepresentation m hm t) (targetBasedMeridian m)) := by
  rw [target_full_positive_meridionalH1Image_eq_bot m hm t ht]
  infer_instance

theorem target_full_positive_meridionalH1Image_finrank_zero
    (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) (ht : 0 < t.val) :
    Module.finrank ℝ (meridionalH1Image
      (targetFullRepresentation m hm t) (targetBasedMeridian m)) = 0 := by
  rw [target_full_positive_meridionalH1Image_eq_bot m hm t ht]
  exact finrank_bot ℝ _

theorem target_full_positive_nativeRestriction_ker_eq_bot
    (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) (ht : 0 < t.val) :
    LinearMap.ker (nativeCyclicRestriction
      (targetFullRepresentation m hm t) (targetBasedMeridian m)) = ⊥ := by
  rw [← meridionalH1Image_eq_ker_nativeCyclicRestriction]
  exact target_full_positive_meridionalH1Image_eq_bot m hm t ht

/-- Literal actual-group consumer with explicit finiteness and the actual
integral-meridian restriction, over the entire genuine positive parameter domain. -/
theorem target_full_positive_native_cohomology
    (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) (ht : 0 < t.val) :
    FiniteDimensional ℝ (groupCohomology.H0 (adjointRep (targetFullRepresentation m hm t))) ∧
    Module.finrank ℝ (groupCohomology.H0 (adjointRep (targetFullRepresentation m hm t))) = 0 ∧
    meridionalH1Image (targetFullRepresentation m hm t) (targetBasedMeridian m) = ⊥ ∧
    FiniteDimensional ℝ (meridionalH1Image
      (targetFullRepresentation m hm t) (targetBasedMeridian m)) ∧
    Module.finrank ℝ (meridionalH1Image
      (targetFullRepresentation m hm t) (targetBasedMeridian m)) = 0 ∧
    LinearMap.ker (nativeCyclicRestriction
      (targetFullRepresentation m hm t) (targetBasedMeridian m)) = ⊥ :=
  ⟨target_full_positive_adjoint_H0_finiteDimensional m hm t ht,
    target_full_positive_adjoint_H0_finrank_zero m hm t ht,
    target_full_positive_meridionalH1Image_eq_bot m hm t ht,
    target_full_positive_meridionalH1Image_finiteDimensional m hm t ht,
    target_full_positive_meridionalH1Image_finrank_zero m hm t ht,
    target_full_positive_nativeRestriction_ker_eq_bot m hm t ht⟩

/-- The actual target representation at the unique original residue parameter. -/
def targetFullResidueRepresentation (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) :
    FundamentalGroup (Complement (targetRepresentative m)) (targetBasepoint m) →* SU2 :=
  targetFullRepresentation m hm
    ⟨birthTargetParameter m hm lambda.val, birthTargetParameter_mem_full m hm lambda.property⟩

/-- The terminal residue is included by the genuine full parameter domain. -/
theorem target_full_residue_native_cohomology
    (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (hlo : birthTargetLowerResidue m < lambda.val) :
    FiniteDimensional ℝ (groupCohomology.H0
      (adjointRep (targetFullResidueRepresentation m hm lambda))) ∧
    Module.finrank ℝ (groupCohomology.H0
      (adjointRep (targetFullResidueRepresentation m hm lambda))) = 0 ∧
    meridionalH1Image (targetFullResidueRepresentation m hm lambda) (targetBasedMeridian m) = ⊥ ∧
    FiniteDimensional ℝ (meridionalH1Image
      (targetFullResidueRepresentation m hm lambda) (targetBasedMeridian m)) ∧
    Module.finrank ℝ (meridionalH1Image
      (targetFullResidueRepresentation m hm lambda) (targetBasedMeridian m)) = 0 ∧
    LinearMap.ker (nativeCyclicRestriction
      (targetFullResidueRepresentation m hm lambda) (targetBasedMeridian m)) = ⊥ :=
  target_full_positive_native_cohomology m hm
    ⟨birthTargetParameter m hm lambda.val, birthTargetParameter_mem_full m hm lambda.property⟩
    (birthTargetParameter_pos m hm lambda.property hlo)

/-- The actual lower endpoint is the same birth representation, with no
independent target, lift, or period-baseline choice. -/
theorem targetFullResidueRepresentation_lower (m : ℕ) (hm : 2 ≤ m) :
    targetFullResidueRepresentation m hm
      ⟨birthTargetLowerResidue m, le_rfl, (birthTargetResidue_bounds m hm).2.1.le⟩ =
      targetBirthRepresentation m hm (birthParameterZero m hm) := by
  change (fullTargetResidueRepresentation m hm
    ⟨birthTargetLowerResidue m, le_rfl, (birthTargetResidue_bounds m hm).2.1.le⟩).comp
      (targetPresentation m hm).toMonoidHom = _
  rw [fullTargetResidueRepresentation_lower, targetBirthRepresentation_zero]

/-- The genuine lower endpoint retains finite H0 of dimension one and the
finite meridional root plane of dimension two in the literal actual group. -/
theorem target_full_residue_lower_native_cohomology (m : ℕ) (hm : 2 ≤ m) :
    let rho := targetFullResidueRepresentation m hm
      ⟨birthTargetLowerResidue m, le_rfl, (birthTargetResidue_bounds m hm).2.1.le⟩
    FiniteDimensional ℝ (groupCohomology.H0 (adjointRep rho)) ∧
    Module.finrank ℝ (groupCohomology.H0 (adjointRep rho)) = 1 ∧
    FiniteDimensional ℝ (meridionalH1Image rho (targetBasedMeridian m)) ∧
    Module.finrank ℝ (meridionalH1Image rho (targetBasedMeridian m)) = 2 := by
  dsimp only
  rw [targetFullResidueRepresentation_lower]
  exact ⟨target_birth_adjoint_H0_finiteDimensional m hm,
    target_birth_adjoint_H0_finrank_one m hm,
    target_birth_meridionalH1Image_finiteDimensional m hm,
    target_birth_meridionalH1Image_finrank_two m hm⟩

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
