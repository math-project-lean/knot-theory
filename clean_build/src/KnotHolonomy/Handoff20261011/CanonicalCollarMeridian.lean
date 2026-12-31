import KnotHolonomy.Handoff20261011.TargetCanonicalMeridian
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarMeridianIdentification
import KnotHolonomy.Family.KnotComplementPathConnected

/-!
# Canonical boundary meridian and the actual birth-collar meridian

The native closed-radius annulus supplies the boundary-to-collar path.
The path family is fixed at the actual collar endpoint.  Neither a desired
meridian equality nor an agreement with an arbitrary path family is an input.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff unitInterval
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Handoff20261011.CanonicalCollarMeridian

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Topology.CircleFundamentalGroup
open TargetCanonicalMeridian TargetCanonicalMeridian.Annular

/-- The unchanged canonical boundary basepoint. -/
abbrev canonicalBasepoint (K : Representative) : Complement K :=
  exteriorInclusion K (boundaryPoint K)

/-- The actual birth-collar radius as a point of the closed native annulus. -/
def collarRadiusPoint (K : Representative) : PositiveTubeRadius K :=
  ⟨collarBaseRadius K, collarBaseRadius_pos K, (collarBaseRadius_lt_tube K).le⟩

/-- Both small-circle maps use the same literal tube coordinates. -/
theorem annulusCircle_eq_radial (K : Representative) (z : Circle) :
    normalAnnulusMap K 1 (collarRadiusPoint K, z) =
      radialMeridianCircleMap K (collarBaseRadius K) (collarBaseRadius_pos K)
        (collarBaseRadius_lt_tube K) 1 z := by
  apply Subtype.ext
  rfl

/-- The native annulus starts at the unchanged canonical boundary point. -/
theorem annulusBoundaryBase_eq (K : Representative) :
    canonicalBasepoint K =
      normalAnnulusMap K 1 (canonicalTubeRadiusPoint K, (1 : Circle)) := by
  rw [normalAnnulusMap_at_boundary]
  exact complement_basepoint_eq_meridian K

/-- The generated annular path ends at the actual radial meridian basepoint. -/
def canonicalCollarRadialJoiningPath (K : Representative) :
    Path (canonicalBasepoint K)
      (radialMeridianCircleMap K (collarBaseRadius K) (collarBaseRadius_pos K)
        (collarBaseRadius_lt_tube K) 1 1) :=
  (mappedAnnularJoiningPath (normalAnnulusMap K 1)
    (canonicalTubeRadiusPoint K) (collarRadiusPoint K) 1).cast
      (annulusBoundaryBase_eq K) (annulusCircle_eq_radial K 1).symm

/-- The same generated path, with the actual collar-cover endpoint. -/
def canonicalCollarJoiningPath (K : Representative) :
    Path (canonicalBasepoint K) (collarComplementCover K 0) :=
  (canonicalCollarRadialJoiningPath K).cast rfl (collarRadialBase_eq K).symm

/-- Actual reference paths whose collar value is the generated radial path. -/
def canonicalCollarReferencePaths (K : Representative) :
    (x : Complement K) → Path.Homotopic.Quotient (canonicalBasepoint K) x := by
  classical
  exact fun x => if hx : x = collarComplementCover K 0 then
    (Path.Homotopic.Quotient.mk (canonicalCollarJoiningPath K)).cast rfl hx
  else Path.Homotopic.Quotient.mk (KnotComplementPathConnected.path K (canonicalBasepoint K) x)

/-- The distinguished path value is an output of the definition, not a premise. -/
@[simp] theorem canonicalCollarReferencePaths_at_collar (K : Representative) :
    canonicalCollarReferencePaths K (collarComplementCover K 0) =
      Path.Homotopic.Quotient.mk (canonicalCollarJoiningPath K) := by
  classical
  simp [canonicalCollarReferencePaths]

private theorem quotient_cast_symm_cast {X : Type*} [TopologicalSpace X]
    {a b c : X} (h : b = c) (q : Path.Homotopic.Quotient a b) :
    (q.cast rfl h.symm).cast rfl h = q := by
  cases h
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- The factory's radial whisker is exactly the generated annular class. -/
theorem canonicalCollarRadialWhisker_eq (K : Representative) :
    collarRadialWhisker K (canonicalBasepoint K) (canonicalCollarReferencePaths K) =
      Path.Homotopic.Quotient.mk (canonicalCollarRadialJoiningPath K) := by
  rw [collarRadialWhisker, canonicalCollarReferencePaths_at_collar]
  simp only [canonicalCollarJoiningPath, Path.Homotopic.Quotient.mk_cast]
  exact quotient_cast_symm_cast (collarRadialBase_eq K) _

/-- The generated small positive loop is the actual native radial positive loop. -/
theorem annularCollarPositiveLoop_eq_radial (K : Representative) :
    (annularPositiveLoop (normalAnnulusMap K 1) (collarRadiusPoint K)).cast
      (annulusCircle_eq_radial K 1).symm (annulusCircle_eq_radial K 1).symm =
      positiveLoop.map
        (radialMeridianCircleMap K (collarBaseRadius K) (collarBaseRadius_pos K)
          (collarBaseRadius_lt_tube K) 1).contMDiff.continuous := by
  apply Path.ext
  funext t
  exact annulusCircle_eq_radial K (positiveLoop t)

/-- The original canonical loop is actually homotopic to the generated based small loop. -/
theorem canonicalCollarPositiveLoop_homotopic (K : Representative) :
    (complementMeridianLoop K).Homotopic
      (((canonicalCollarRadialJoiningPath K).trans
        (positiveLoop.map
          (radialMeridianCircleMap K (collarBaseRadius K) (collarBaseRadius_pos K)
            (collarBaseRadius_lt_tube K) 1).contMDiff.continuous)).trans
        (canonicalCollarRadialJoiningPath K).symm) := by
  have h := annularPositiveLoop_radius_homotopic (normalAnnulusMap K 1)
    (canonicalTubeRadiusPoint K) (collarRadiusPoint K)
  rw [annular_boundaryLoop_eq_canonical] at h
  exact h

/-- The generated radial whisker identifies the unchanged canonical positive meridian. -/
theorem canonicalCollarRadialMeridian_eq_complementMeridian (K : Representative) :
    basedRadialMeridian K (canonicalBasepoint K)
      (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1
      (Path.Homotopic.Quotient.mk (canonicalCollarRadialJoiningPath K)) =
      complementMeridian K := by
  symm
  change Path.Homotopic.Quotient.mk (complementMeridianLoop K) =
    Path.Homotopic.Quotient.mk
      (((canonicalCollarRadialJoiningPath K).trans
        (positiveLoop.map
          (radialMeridianCircleMap K (collarBaseRadius K) (collarBaseRadius_pos K)
            (collarBaseRadius_lt_tube K) 1).contMDiff.continuous)).trans
        (canonicalCollarRadialJoiningPath K).symm)
  exact Path.Homotopic.Quotient.eq.mpr (canonicalCollarPositiveLoop_homotopic K)

/-- The existing birth-collar factory's exact based positive meridian equals the original canonical class. -/
theorem canonicalCollarMeridian_eq_complementMeridian (K : Representative) :
    basedRadialMeridian K (canonicalBasepoint K)
      (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1
      (collarRadialWhisker K (canonicalBasepoint K) (canonicalCollarReferencePaths K)) =
      complementMeridian K := by
  rw [canonicalCollarRadialWhisker_eq]
  exact canonicalCollarRadialMeridian_eq_complementMeridian K

end KnotHolonomy.Handoff20261011.CanonicalCollarMeridian