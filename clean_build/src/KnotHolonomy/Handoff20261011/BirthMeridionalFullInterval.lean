import KnotHolonomy.Handoff20261011.BirthMeridionalChamberCohomology
import KnotHolonomy.Handoff20261011.BirthTargetRepresentationSmooth

/-!
# Native cohomology throughout the original full residue interval

These consumers use the genuine full signed representation and the proved
actual phase inverse. The old small-interval total curve is not used outside
its original domain. Every original a < lambda <= b is covered, including b.
The statements concern the native presented-group cohomology; a physical
Hodge/domain comparison is a separate theorem.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Set
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.BirthMeridionalFullInterval

open KnotHolonomy.Family
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open BirthAdjointFixedSpace BirthMeridionalCohomology BirthMeridionalRestriction
open BirthMeridionalChamberCohomology
attribute [local instance] LieRing.ofAssociativeRing
local instance fullIntervalCohomologySU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

/-- The actual inverse parameter lies in the proved full open domain. -/
theorem birthTargetParameter_mem_full (m : ℕ) (hm : 2 ≤ m) {lambda : ℝ}
    (hlambda : lambda ∈ birthTargetResidueInterval m) :
    birthTargetParameter m hm lambda ∈ fullBirthParameterOpen m hm := by
  apply fullBirthParameter_contains_target m hm
  rw [← birthTargetParameter_image m hm]
  exact ⟨lambda, hlambda, rfl⟩

theorem birthTargetParameter_pos (m : ℕ) (hm : 2 ≤ m) {lambda : ℝ}
    (hlambda : lambda ∈ birthTargetResidueInterval m)
    (hlo : birthTargetLowerResidue m < lambda) :
    0 < birthTargetParameter m hm lambda := by
  have ha : birthTargetLowerResidue m ∈ birthTargetResidueInterval m :=
    ⟨le_rfl, (birthTargetResidue_bounds m hm).2.1.le⟩
  simpa only [birthTargetParameter_lower] using
    (birthTargetParameter_strictMonoOn m hm ha hlambda hlo)

/-- The same literal representation evaluated at the actual phase inverse. -/
def fullTargetResidueRepresentation (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) : CPresentation.Presented m →* SU2 :=
  fullBirthRepresentation m hm
    ⟨birthTargetParameter m hm lambda.val, birthTargetParameter_mem_full m hm lambda.property⟩

theorem fullTargetResidueRepresentation_lower (m : ℕ) (hm : 2 ≤ m) :
    fullTargetResidueRepresentation m hm
      ⟨birthTargetLowerResidue m, le_rfl, (birthTargetResidue_bounds m hm).2.1.le⟩ =
      birthAbelianRepresentation m (birthStarAngle m) := by
  unfold fullTargetResidueRepresentation
  simp only [birthTargetParameter_lower]
  exact fullBirthRepresentation_zero m hm

/-- The positive full-interval native consumer follows from the proved
canonical equality, with no chamber/regularity conclusion as an input. -/
theorem fullPositiveBirth_native_cohomology (m : ℕ) (hm : 2 ≤ m)
    (u : fullBirthParameterOpen m hm) (hu0 : 0 < u.val) :
    FiniteDimensional ℝ (groupCohomology.H0 (adjointRep (fullBirthRepresentation m hm u))) ∧
    Module.finrank ℝ (groupCohomology.H0 (adjointRep (fullBirthRepresentation m hm u))) = 0 ∧
    meridionalH1Image (fullBirthRepresentation m hm u) (CPresentation.meridian m) = ⊥ ∧
    FiniteDimensional ℝ (meridionalH1Image (fullBirthRepresentation m hm u)
      (CPresentation.meridian m)) ∧
    Module.finrank ℝ (meridionalH1Image (fullBirthRepresentation m hm u)
      (CPresentation.meridian m)) = 0 ∧
    LinearMap.ker (nativeCyclicRestriction (fullBirthRepresentation m hm u)
      (CPresentation.meridian m)) = ⊥ := by
  rw [fullBirthRepresentation_eq_smoothCanonical m hm u.property hu0]
  exact noncommuting_chamber_native_cohomology m hm
    ⟨birthPhaseAngle m u.val, fullBirthPositive_chamber m hm u.property hu0⟩

/-- Every original a < lambda <= b, with the actual inverse and full group
map retained literally. In particular the upper endpoint is included. -/
theorem fullTargetResidue_native_cohomology (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (hlo : birthTargetLowerResidue m < lambda.val) :
    FiniteDimensional ℝ (groupCohomology.H0 (adjointRep (fullTargetResidueRepresentation m hm lambda))) ∧
    Module.finrank ℝ (groupCohomology.H0 (adjointRep (fullTargetResidueRepresentation m hm lambda))) = 0 ∧
    meridionalH1Image (fullTargetResidueRepresentation m hm lambda) (CPresentation.meridian m) = ⊥ ∧
    FiniteDimensional ℝ (meridionalH1Image (fullTargetResidueRepresentation m hm lambda)
      (CPresentation.meridian m)) ∧
    Module.finrank ℝ (meridionalH1Image (fullTargetResidueRepresentation m hm lambda)
      (CPresentation.meridian m)) = 0 ∧
    LinearMap.ker (nativeCyclicRestriction (fullTargetResidueRepresentation m hm lambda)
      (CPresentation.meridian m)) = ⊥ :=
  fullPositiveBirth_native_cohomology m hm
    ⟨birthTargetParameter m hm lambda.val, birthTargetParameter_mem_full m hm lambda.property⟩
    (birthTargetParameter_pos m hm lambda.property hlo)

/-- The lower endpoint retains the actual birth H0 line and finite H1 root plane. -/
theorem fullTargetResidue_lower_native_cohomology (m : ℕ) (hm : 2 ≤ m) :
    let rho := fullTargetResidueRepresentation m hm
      ⟨birthTargetLowerResidue m, le_rfl, (birthTargetResidue_bounds m hm).2.1.le⟩
    Module.finrank ℝ (groupCohomology.H0 (adjointRep rho)) = 1 ∧
    FiniteDimensional ℝ (meridionalH1Image rho (CPresentation.meridian m)) ∧
    Module.finrank ℝ (meridionalH1Image rho (CPresentation.meridian m)) = 2 := by
  dsimp only
  rw [fullTargetResidueRepresentation_lower]
  exact ⟨birth_adjoint_H0_finrank_one m hm,
    birth_meridionalH1Image_finiteDimensional m hm, birth_meridionalH1Image_finrank_two m hm⟩

end KnotHolonomy.Handoff20261011.BirthMeridionalFullInterval
