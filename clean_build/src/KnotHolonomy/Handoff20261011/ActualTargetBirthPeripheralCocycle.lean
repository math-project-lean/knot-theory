import KnotHolonomy.Handoff20261011.BirthPeripheralRootCocycle
import KnotHolonomy.Handoff20261011.ActualTargetBirthMeridional
import KnotHolonomy.Dots.Development.FlatCorrespondence.RadialPeripheralMeridian

/-!
# Actual target peripheral normalization at the same physical birth baseline

The longitude is the unchanged framed radial torus loop at the fixed collar
radius, basepoint, and canonical whisker.  Its commutation with the existing
positive based meridian is a geometric theorem.  Every native meridional
cocycle of the literal retained D=P.toBaseline has a cohomologous globally
root-valued cocycle with both actual peripheral values zero.  No preferred
longitude equality or longitude holonomy value is assumed.  The full beta in
the underlying connection and representation is left unchanged.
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
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.FlatCorrespondence
open TargetConvention BirthPeripheralRootCocycle
attribute [local instance] LieRing.ofAssociativeRing
local instance targetPeripheralRootSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

/-- The literal framed radial longitude using the same collar and fixed canonical whisker. -/
abbrev targetBasedRadialLongitude (m : ℕ) :
    FundamentalGroup (Complement (targetRepresentative m)) (targetBasepoint m) :=
  radialPeripheralHom (targetRepresentative m) (targetBasepoint m)
    (collarBaseRadius (targetRepresentative m))
    (collarBaseRadius_pos (targetRepresentative m))
    (collarBaseRadius_lt_tube (targetRepresentative m))
    (collarRadialWhisker (targetRepresentative m) (targetBasepoint m) (targetReferencePaths m))
    peripheralLongitudeTorusClass

/-- The actual geometric torus yields commutation with the exact existing positive meridian. -/
theorem targetBasedMeridian_commutes_radialLongitude (m : ℕ) :
    Commute (targetBasedMeridian m) (targetBasedRadialLongitude m) :=
  (radialLongitude_commutes_basedRadialMeridian (targetRepresentative m) (targetBasepoint m)
    (collarBaseRadius (targetRepresentative m))
    (collarBaseRadius_pos (targetRepresentative m))
    (collarBaseRadius_lt_tube (targetRepresentative m))
    (collarRadialWhisker (targetRepresentative m) (targetBasepoint m)
      (targetReferencePaths m))).symm

/-- The cocycle commuting identity on the literal physical baseline and actual peripheral loops. -/
theorem target_baseline_cocycle_peripheral_identity (m : ℕ) (hm : 2 ≤ m)
    (τ : groupCohomology.cocycles₁ (adjointRep
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)))) :
    adjointDifference
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m) (targetBasedMeridian m)) (τ (targetBasedRadialLongitude m)) =
      adjointDifference
        (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
          (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
          (targetBasepoint m) (targetBasedRadialLongitude m)) (τ (targetBasedMeridian m)) :=
  cocycle_commuting_identity _ τ (targetBasedMeridian m) (targetBasedRadialLongitude m)
    (targetBasedMeridian_commutes_radialLongitude m)

/-- Actual presentation and holonomy theorems derive the global root-plane conclusion. -/
theorem target_baseline_normalized_cocycle_root (m : ℕ) (hm : 2 ≤ m)
    (τ : groupCohomology.cocycles₁ (adjointRep
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)))) (hτ : τ (targetBasedMeridian m) = 0)
    (g : FundamentalGroup (Complement (targetRepresentative m)) (targetBasepoint m)) :
    SU2Coordinates.diagonalProjection (τ g) = 0 :=
  identified_birth_normalized_root_valued m hm
    (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
      (targetBasepoint m)) (targetPresentation m hm) (targetBasedMeridian m)
    ((targetBaseline m hm).holonomy.trans (targetBirthRepresentation_zero m hm))
    (targetBasedMeridian_image m hm) τ hτ g

/-- The actual radial longitude cocycle value vanishes without assigning its holonomy value. -/
theorem target_baseline_normalized_cocycle_longitude_zero (m : ℕ) (hm : 2 ≤ m)
    (τ : groupCohomology.cocycles₁ (adjointRep
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)))) (hτ : τ (targetBasedMeridian m) = 0) :
    τ (targetBasedRadialLongitude m) = 0 :=
  identified_birth_normalized_peripheral_zero m hm
    (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
      (targetBasepoint m)) (targetPresentation m hm) (targetBasedMeridian m)
    (targetBasedRadialLongitude m)
    ((targetBaseline m hm).holonomy.trans (targetBirthRepresentation_zero m hm))
    (targetBasedMeridian_image m hm) (targetBasedMeridian_commutes_radialLongitude m) τ hτ

/-- A literal actual consumer: one genuine coboundary preserves H1 and kills both peripheral values. -/
theorem target_baseline_peripheral_normalization (m : ℕ) (hm : 2 ≤ m)
    (τ : groupCohomology.cocycles₁ (adjointRep
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m))))
    (hτ : τ ∈ meridionalCocycles
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)) (targetBasedMeridian m)) :
    ∃ Y : su2,
      (τ - coboundaryCocycle
        (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
          (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
          (targetBasepoint m)) Y) (targetBasedMeridian m) = 0 ∧
      (∀ g : FundamentalGroup (Complement (targetRepresentative m)) (targetBasepoint m),
        SU2Coordinates.diagonalProjection
          ((τ - coboundaryCocycle
            (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
              (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
              (targetBasepoint m)) Y) g) = 0) ∧
      (τ - coboundaryCocycle
        (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
          (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
          (targetBasepoint m)) Y) (targetBasedRadialLongitude m) = 0 ∧
      groupCohomology.H1π (adjointRep
        (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
          (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
          (targetBasepoint m)))
        (τ - coboundaryCocycle
          (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
            (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
            (targetBasepoint m)) Y) =
      groupCohomology.H1π (adjointRep
        (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
          (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
          (targetBasepoint m))) τ :=
  exists_identified_birth_peripheral_normalization m hm
    (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
      (targetBasepoint m)) (targetPresentation m hm) (targetBasedMeridian m)
    (targetBasedRadialLongitude m)
    ((targetBaseline m hm).holonomy.trans (targetBirthRepresentation_zero m hm))
    (targetBasedMeridian_image m hm) (targetBasedMeridian_commutes_radialLongitude m) τ hτ

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
