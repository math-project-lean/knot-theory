import KnotHolonomy.Handoff20261011.ActualTargetBirthMeridional
import KnotHolonomy.Handoff20261011.BirthMeridionalRestriction

/-!
# Native meridian restriction for the actual constructed target baseline

The meridian, canonical presentation, and physical baseline are exactly those
already fixed in ActualTargetBirthInputs.  In particular the local system is
the full based holonomy of D=P.toBaseline, and the restriction is the actual
group cohomology map along the integer powers of that same meridian.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs

open KnotHolonomy.Family
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open BirthMeridionalCohomology BirthMeridionalRestriction TargetConvention
attribute [local instance] LieRing.ofAssociativeRing
local instance targetBirthRestrictionSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

/-- Literal native restriction kernel of the constructed physical baseline. -/
theorem target_baseline_meridionalH1Image_eq_restrictionKernel (m : ℕ) (hm : 2 ≤ m) :
    meridionalH1Image
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)) (targetBasedMeridian m) =
    LinearMap.ker (nativeCyclicRestriction
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)) (targetBasedMeridian m)) :=
  meridionalH1Image_eq_ker_nativeCyclicRestriction _ _

theorem target_baseline_nativeRestriction_ker_finiteDimensional (m : ℕ) (hm : 2 ≤ m) :
    FiniteDimensional ℝ (LinearMap.ker (nativeCyclicRestriction
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)) (targetBasedMeridian m))) := by
  rw [← target_baseline_meridionalH1Image_eq_restrictionKernel]
  exact target_baseline_meridionalH1Image_finiteDimensional m hm

theorem target_baseline_nativeRestriction_ker_finrank_two (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (LinearMap.ker (nativeCyclicRestriction
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)) (targetBasedMeridian m))) = 2 := by
  rw [← target_baseline_meridionalH1Image_eq_restrictionKernel]
  exact target_baseline_meridionalH1Image_finrank_two m hm

/-- The actual signed-family birth member has the same native restriction kernel dimension. -/
theorem target_original_birth_nativeRestriction_ker_finrank_two (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (LinearMap.ker (nativeCyclicRestriction
      (complementFlatHolonomy (targetRepresentative m)
        (targetOriginalForm m hm (birthParameterZero m hm))
        (targetOriginalForm_mem_su2 m hm (birthParameterZero m hm))
        (targetOriginalForm_contMDiff m hm (birthParameterZero m hm))
        (targetOriginalForm_flat m hm (birthParameterZero m hm)) (targetBasepoint m))
      (targetBasedMeridian m))) = 2 := by
  rw [← meridionalH1Image_eq_ker_nativeCyclicRestriction]
  exact target_original_birth_meridionalH1Image_finrank_two m hm

/-- The geometric baseline's actual H0 and native restriction kernel are
supplied with their dimensions and finiteness, from m and 2≤m only. -/
theorem target_baseline_native_restriction_consumer (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (groupCohomology.H0 (adjointRep
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)))) = 1 ∧
    FiniteDimensional ℝ (LinearMap.ker (nativeCyclicRestriction
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)) (targetBasedMeridian m))) ∧
    Module.finrank ℝ (LinearMap.ker (nativeCyclicRestriction
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)) (targetBasedMeridian m))) = 2 :=
  ⟨target_baseline_adjoint_H0_finrank_one m hm,
    target_baseline_nativeRestriction_ker_finiteDimensional m hm,
    target_baseline_nativeRestriction_ker_finrank_two m hm⟩

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
