import KnotHolonomy.Handoff20261011.BirthPeripheralCollarExactness
import KnotHolonomy.Handoff20261011.ActualTargetBirthTorusExactness

/-!
# Whole-collar native primitives for the literal physical birth baseline

The same P.toBaseline form, canonical access paths, original collar atlas,
positive meridian and framed longitude are retained.  Native meridional de
Rham membership gives a genuine covariant primitive on the actual open
collar.  Compact support and singular analytic realization remain separate
subsequent steps; no such conclusion is supplied as an input certificate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs

open KnotHolonomy.Family KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open BirthMeridionalDeRham BirthMeridionalRestriction BirthPeripheralCollarExactness
open TargetConvention
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- Every meridional native form for the same actual birth baseline has a whole-collar primitive. -/
theorem target_baseline_native_collar_exact (m : ℕ) (hm : 2 ≤ m)
    (α : complementClosedOneForms (targetRepresentative m) (targetBasepoint m)
      (targetReferencePaths m)
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)))
    (hα : complementClosedFormCocycle (targetRepresentative m) (targetBasepoint m)
      (targetReferencePaths m)
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)) α ∈ meridionalCocycles
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)) (targetBasedMeridian m)) :
    NativeCollarExact (targetRepresentative m) (targetBasepoint m) (targetReferencePaths m)
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)) α :=
  birth_nativeCollarExact_of_meridional (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m)
    (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
      (targetBasepoint m)) m hm (targetPresentation m hm)
    ((targetBaseline m hm).holonomy.trans (targetBirthRepresentation_zero m hm)) α
    (targetReferencePaths m (collarComplementCover (targetRepresentative m) 0))
    (targetBasedMeridian_image m hm) hα

/-- A literal original-field consumer: native meridional de Rham membership gives whole-collar exactness. -/
theorem target_baseline_original_collar_exact_of_class_mem (m : ℕ) (hm : 2 ≤ m)
    (B : complementOriginalClosedOneForms (targetRepresentative m)
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2)
    (hB : (complementOriginalExactOneForms (targetRepresentative m)
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth).mkQ B ∈
      originalNativeMeridionalDeRham (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)) :
    OriginalNativeCollarExact (targetRepresentative m) (targetBasepoint m) (targetReferencePaths m)
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth
      (targetBaseline m hm).flat B := by
  apply target_baseline_native_collar_exact m hm
    ((complementClosedReconstruction (targetRepresentative m) (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
      (targetBasepoint m) (targetReferencePaths m)).symm B)
  change nativeCyclicRestriction
    (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
      (targetBasepoint m)) (targetBasedMeridian m)
    (complementOriginalDeRhamToGroupH1 (targetRepresentative m) (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
      (targetBasepoint m) (targetReferencePaths m)
      ((complementOriginalExactOneForms (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth).mkQ B)) = 0 at hB
  rw [originalDeRhamToGroupH1_mk] at hB
  exact (nativeCyclicRestriction_H1π_eq_zero_iff _ _ _).mp hB

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
