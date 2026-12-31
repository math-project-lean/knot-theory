import KnotHolonomy.Handoff20261011.BirthOriginalCompactRepresentative
import KnotHolonomy.Handoff20261011.ActualTargetBirthCollarExactness

/-!
# Compact representatives at the same literal physical birth baseline

The actual meridional classes supply the previously proved whole-collar
primitive.  The constructed cutoff subtraction and the genuine original
fiber reconstruction then give compact support and retain the actual native
quotient class at the unchanged targetBaseline form.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Family KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open BirthMeridionalDeRham BirthMeridionalRestriction
open BirthNativeCompactRepresentative BirthOriginalCompactRepresentative
open TargetConvention
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- The unchanged actual native meridional class has a genuinely compact representative. -/
theorem target_baseline_native_compactRepresentative_of_meridional (m : ℕ) (hm : 2 ≤ m)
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
    ∃ β : complementClosedOneForms (targetRepresentative m) (targetBasepoint m)
      (targetReferencePaths m)
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)),
      HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from β.val x)) ∧
      (complementExactOneForms (targetRepresentative m) (targetBasepoint m) (targetReferencePaths m)
        (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
          (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
          (targetBasepoint m))).mkQ β =
      (complementExactOneForms (targetRepresentative m) (targetBasepoint m) (targetReferencePaths m)
        (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
          (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
          (targetBasepoint m))).mkQ α :=
  exists_compactRepresentative_of_nativeCollarExact (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m) _ α (target_baseline_native_collar_exact m hm α hα)

/-- The literal original-form meridional class retains its class and gains compact support. -/
theorem target_baseline_original_compactRepresentative_of_class_mem (m : ℕ) (hm : 2 ≤ m)
    (B : complementOriginalClosedOneForms (targetRepresentative m)
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2)
    (hB : (complementOriginalExactOneForms (targetRepresentative m)
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth).mkQ B ∈
      originalNativeMeridionalDeRham (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)) :
    ∃ B' : complementOriginalClosedOneForms (targetRepresentative m)
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2,
      HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from B'.val x)) ∧
      (complementOriginalExactOneForms (targetRepresentative m)
        (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth).mkQ B' =
      (complementOriginalExactOneForms (targetRepresentative m)
        (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth).mkQ B :=
  exists_original_compactRepresentative_of_nativeCollarExact (targetRepresentative m)
    (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth
    (targetBaseline m hm).flat (targetBasepoint m) (targetReferencePaths m) B
    (target_baseline_original_collar_exact_of_class_mem m hm B hB)

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
