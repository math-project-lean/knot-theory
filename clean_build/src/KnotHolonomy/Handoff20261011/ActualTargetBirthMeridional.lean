import KnotHolonomy.Handoff20261011.ActualTargetBirthAdjoint
import KnotHolonomy.Handoff20261011.BirthMeridionalBirthTransport

/-!
# Actual target meridional H1 at the single constructed physical baseline

The meridian is the positive radial meridian based using the already fixed
canonical paths.  The same canonical target presentation transports native
cochains and native ordinary H1.  The physical holonomy is that of the single
chosen period baseline P and D=P.toBaseline.  These are cohomology statements;
an analytical Hodge or Hessian-kernel identification is not asserted here.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs

open KnotHolonomy.Family
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open BirthAdjointFixedSpace BirthMeridionalCohomology BirthMeridionalTransport TargetConvention
open BirthMeridionalBirthTransport
attribute [local instance] LieRing.ofAssociativeRing
local instance targetBirthMeridionalSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

/-- The actual positive based radial meridian from the same canonical path family. -/
abbrev targetBasedMeridian (m : ℕ) :
    FundamentalGroup (Complement (targetRepresentative m)) (targetBasepoint m) :=
  basedRadialMeridian (targetRepresentative m) (targetBasepoint m)
    (collarBaseRadius (targetRepresentative m))
    (collarBaseRadius_pos (targetRepresentative m))
    (collarBaseRadius_lt_tube (targetRepresentative m)) 1
    (collarRadialWhisker (targetRepresentative m) (targetBasepoint m) (targetReferencePaths m))

theorem targetBasedMeridian_image (m : ℕ) (hm : 2 ≤ m) :
    targetPresentation m hm (targetBasedMeridian m) = CPresentation.meridian m :=
  targetCollarMeridian m hm

/-- The actual target meridional image is one complex root plane over Real,
through the same native cohomology map induced by the canonical presentation. -/
def targetBirthMeridionalH1EquivComplex (m : ℕ) (hm : 2 ≤ m) :
    meridionalH1Image (targetBirthRepresentation m hm (birthParameterZero m hm))
      (targetBasedMeridian m) ≃ₗ[ℝ] ℂ :=
  identifiedBirthMeridionalEquivComplex m hm
    (targetBirthRepresentation m hm (birthParameterZero m hm))
    (targetPresentation m hm) (targetBasedMeridian m)
    (targetBirthRepresentation_zero m hm) (targetBasedMeridian_image m hm)

theorem target_birth_meridionalH1Image_finiteDimensional (m : ℕ) (hm : 2 ≤ m) :
    FiniteDimensional ℝ (meridionalH1Image
      (targetBirthRepresentation m hm (birthParameterZero m hm)) (targetBasedMeridian m)) :=
  identifiedBirthMeridional_finiteDimensional m hm
    (targetBirthRepresentation m hm (birthParameterZero m hm))
    (targetPresentation m hm) (targetBasedMeridian m)
    (targetBirthRepresentation_zero m hm) (targetBasedMeridian_image m hm)

theorem target_birth_meridionalH1Image_finrank_two (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (meridionalH1Image
      (targetBirthRepresentation m hm (birthParameterZero m hm)) (targetBasedMeridian m)) = 2 :=
  identifiedBirthMeridional_finrank_two m hm
    (targetBirthRepresentation m hm (birthParameterZero m hm))
    (targetPresentation m hm) (targetBasedMeridian m)
    (targetBirthRepresentation_zero m hm) (targetBasedMeridian_image m hm)

/-- Coherent real-linear classes in actual ordinary target-group H1. -/
def targetBirthRootClasses (m : ℕ) (hm : 2 ≤ m) :
    ℂ →ₗ[ℝ] groupCohomology.H1 (adjointRep
      (targetBirthRepresentation m hm (birthParameterZero m hm))) :=
  identifiedBirthRootClasses m hm (targetBirthRepresentation m hm (birthParameterZero m hm))
    (targetPresentation m hm) (targetBasedMeridian m)
    (targetBirthRepresentation_zero m hm) (targetBasedMeridian_image m hm)

theorem targetBirthRootClasses_mem (m : ℕ) (hm : 2 ≤ m) (z : ℂ) :
    targetBirthRootClasses m hm z ∈ meridionalH1Image
      (targetBirthRepresentation m hm (birthParameterZero m hm)) (targetBasedMeridian m) :=
  identifiedBirthRootClasses_mem m hm (targetBirthRepresentation m hm (birthParameterZero m hm))
    (targetPresentation m hm) (targetBasedMeridian m)
    (targetBirthRepresentation_zero m hm) (targetBasedMeridian_image m hm) z

theorem targetBirthRootClasses_injective (m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (targetBirthRootClasses m hm) :=
  identifiedBirthRootClasses_injective m hm
    (targetBirthRepresentation m hm (birthParameterZero m hm))
    (targetPresentation m hm) (targetBasedMeridian m)
    (targetBirthRepresentation_zero m hm) (targetBasedMeridian_image m hm)

theorem targetBirthRootClasses_one_I_independent (m : ℕ) (hm : 2 ≤ m) (r s : ℝ)
    (h : r • targetBirthRootClasses m hm 1 + s • targetBirthRootClasses m hm Complex.I = 0) :
    r = 0 ∧ s = 0 :=
  identifiedBirthRootClasses_one_I_independent m hm
    (targetBirthRepresentation m hm (birthParameterZero m hm))
    (targetPresentation m hm) (targetBasedMeridian m)
    (targetBirthRepresentation_zero m hm) (targetBasedMeridian_image m hm) r s h

/-- The literal physical baseline holonomy from the single retained P.toBaseline. -/
def targetBaselineMeridionalH1EquivComplex (m : ℕ) (hm : 2 ≤ m) :
    meridionalH1Image
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)) (targetBasedMeridian m) ≃ₗ[ℝ] ℂ :=
  identifiedBirthMeridionalEquivComplex m hm
    (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
      (targetBasepoint m)) (targetPresentation m hm) (targetBasedMeridian m)
    ((targetBaseline m hm).holonomy.trans (targetBirthRepresentation_zero m hm))
    (targetBasedMeridian_image m hm)

theorem target_baseline_meridionalH1Image_finiteDimensional (m : ℕ) (hm : 2 ≤ m) :
    FiniteDimensional ℝ (meridionalH1Image
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)) (targetBasedMeridian m)) :=
  identifiedBirthMeridional_finiteDimensional m hm
    (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
      (targetBasepoint m)) (targetPresentation m hm) (targetBasedMeridian m)
    ((targetBaseline m hm).holonomy.trans (targetBirthRepresentation_zero m hm))
    (targetBasedMeridian_image m hm)

theorem target_baseline_meridionalH1Image_finrank_two (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (meridionalH1Image
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)) (targetBasedMeridian m)) = 2 :=
  identifiedBirthMeridional_finrank_two m hm
    (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
      (targetBasepoint m)) (targetPresentation m hm) (targetBasedMeridian m)
    ((targetBaseline m hm).holonomy.trans (targetBirthRepresentation_zero m hm))
    (targetBasedMeridian_image m hm)

/-- The actual signed family's literal birth member has the same meridional H1. -/
theorem target_original_birth_meridionalH1Image_finrank_two (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (meridionalH1Image
      (complementFlatHolonomy (targetRepresentative m)
        (targetOriginalForm m hm (birthParameterZero m hm))
        (targetOriginalForm_mem_su2 m hm (birthParameterZero m hm))
        (targetOriginalForm_contMDiff m hm (birthParameterZero m hm))
        (targetOriginalForm_flat m hm (birthParameterZero m hm)) (targetBasepoint m))
      (targetBasedMeridian m)) = 2 :=
  identifiedBirthMeridional_finrank_two m hm
    (complementFlatHolonomy (targetRepresentative m)
      (targetOriginalForm m hm (birthParameterZero m hm))
      (targetOriginalForm_mem_su2 m hm (birthParameterZero m hm))
      (targetOriginalForm_contMDiff m hm (birthParameterZero m hm))
      (targetOriginalForm_flat m hm (birthParameterZero m hm)) (targetBasepoint m))
    (targetPresentation m hm) (targetBasedMeridian m)
    ((targetOriginalForm_holonomy m hm (birthParameterZero m hm)).trans
      (targetBirthRepresentation_zero m hm)) (targetBasedMeridian_image m hm)

/-- A literal actual consumer: native H0 and the finite-dimensional meridional
image in native H1 of this constructed physical baseline, from m and 2≤m only. -/
theorem target_baseline_native_cohomology (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (groupCohomology.H0 (adjointRep
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)))) = 1 ∧
    FiniteDimensional ℝ (meridionalH1Image
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)) (targetBasedMeridian m)) ∧
    Module.finrank ℝ (meridionalH1Image
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)) (targetBasedMeridian m)) = 2 :=
  ⟨target_baseline_adjoint_H0_finrank_one m hm,
    target_baseline_meridionalH1Image_finiteDimensional m hm,
    target_baseline_meridionalH1Image_finrank_two m hm⟩

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
