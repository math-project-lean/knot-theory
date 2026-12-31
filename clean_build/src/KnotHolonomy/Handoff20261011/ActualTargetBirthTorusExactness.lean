import KnotHolonomy.Handoff20261011.BirthPeripheralTorusExactness
import KnotHolonomy.Handoff20261011.ActualTargetBirthPeripheralCocycle
import KnotHolonomy.Handoff20261011.ActualTargetBirthDeRham

/-!
# Whole-torus native primitives for the literal actual physical birth baseline

The existing positive radial meridian, framed radial longitude, collar radius,
basepoint and canonical paths remain fixed.  The same P.toBaseline form and its
actual native smooth closed/exact quotient are used throughout.  Meridian-only
cohomology membership now gives a smooth primitive on the whole actual radial
torus through the derived common peripheral affine fixed point and native
covering lift.  This does not yet give a collar primitive, compact support,
singular Hodge realization, a kernel dimension upper bound, or a gap.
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
open BirthMeridionalDeRham BirthMeridionalRestriction BirthPeripheralTorusExactness
open TargetConvention
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- The same actual birth baseline has a genuine whole-torus primitive for every meridional native form. -/
theorem target_baseline_native_torus_exact (m : ℕ) (hm : 2 ≤ m)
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
    NativeTorusExact (targetRepresentative m) (targetBasepoint m) (targetReferencePaths m)
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)) α
      (collarBaseRadius (targetRepresentative m))
      (collarBaseRadius_pos (targetRepresentative m))
      (collarBaseRadius_lt_tube (targetRepresentative m)) :=
  birth_nativeTorusExact_of_meridional (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m)
    (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
      (targetBasepoint m)) m hm (targetPresentation m hm)
    ((targetBaseline m hm).holonomy.trans (targetBirthRepresentation_zero m hm)) α
    (collarBaseRadius (targetRepresentative m))
    (collarBaseRadius_pos (targetRepresentative m))
    (collarBaseRadius_lt_tube (targetRepresentative m))
    (collarRadialWhisker (targetRepresentative m) (targetBasepoint m) (targetReferencePaths m))
    (targetBasedMeridian_image m hm) hα

/-- A literal original-field consumer: native meridional de Rham membership gives whole-torus exactness. -/
theorem target_baseline_original_torus_exact_of_class_mem (m : ℕ) (hm : 2 ≤ m)
    (B : complementOriginalClosedOneForms (targetRepresentative m)
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2)
    (hB : (complementOriginalExactOneForms (targetRepresentative m)
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth).mkQ B ∈
      originalNativeMeridionalDeRham (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)) :
    OriginalNativeTorusExact (targetRepresentative m) (targetBasepoint m) (targetReferencePaths m)
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth
      (targetBaseline m hm).flat B
      (collarBaseRadius (targetRepresentative m))
      (collarBaseRadius_pos (targetRepresentative m))
      (collarBaseRadius_lt_tube (targetRepresentative m)) := by
  apply target_baseline_native_torus_exact m hm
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
