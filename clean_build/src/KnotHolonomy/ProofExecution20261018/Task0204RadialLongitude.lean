import KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
import KnotHolonomy.ProofContracts20261013.RepresentationPreferredLongitude
import KnotHolonomy.Dots.Development.FlatCorrespondence.RadialPeripheralMeridian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261018.Task0204.RadialLongitude
open KnotHolonomy.Unknotting
open KnotHolonomy.Family
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotFramingCorrection
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian
open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian.Annular
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Topology.CircleFundamentalGroup
open TargetConvention

/-- The original normal tube, now varying the longitude and keeping normal phase one. -/
private def longitudeAnnulusMap (K : KnotType.Representative) :
    C(PositiveTubeRadius K × Circle, Complement K) where
  toFun p := normalAnnulusMap K p.2 (p.1, 1)
  continuous_toFun := by
    have hcoordinates : Continuous (fun p : PositiveTubeRadius K × Circle =>
        (normalAnnulusCoordinates K (p.1, (1 : Circle))).val) :=
      continuous_subtype_val.comp ((normalAnnulusCoordinates K).continuous.comp
        (continuous_fst.prodMk continuous_const))
    have hambient : Continuous (fun p : PositiveTubeRadius K × Circle =>
        tubeMap K (p.2, (normalAnnulusCoordinates K (p.1, (1 : Circle))).val)) :=
      (tubeMap_contMDiff K).continuous.comp (continuous_snd.prodMk hcoordinates)
    exact hambient.subtype_mk _

private theorem longitude_boundary_loop (K : KnotType.Representative) :
    annularPositiveLoop (longitudeAnnulusMap K) (canonicalTubeRadiusPoint K) =
      complementFramedLongitudeLoop K := by
  apply Path.ext
  funext t
  rfl

/-- Both actual cylinders have the same joining path, not merely conjugate endpoints. -/
private theorem longitude_joining_path (K : KnotType.Representative) :
    mappedAnnularJoiningPath (longitudeAnnulusMap K)
      (canonicalTubeRadiusPoint K) (collarRadiusPoint K) 1 =
        canonicalCollarRadialJoiningPath K := by
  apply Path.ext
  funext t
  change normalAnnulusMap K ((Circle.path 1 1) t)
      (radialPath (canonicalTubeRadiusPoint K) (collarRadiusPoint K) t, 1) =
    normalAnnulusMap K 1
      (radialPath (canonicalTubeRadiusPoint K) (collarRadiusPoint K) t, (Circle.path 1 1) t)
  rw [Circle.path_self] <;> rfl

private theorem longitude_radius_homotopic (K : KnotType.Representative) :
    (complementFramedLongitudeLoop K).Homotopic
      (((canonicalCollarRadialJoiningPath K).trans
        (annularPositiveLoop (longitudeAnnulusMap K) (collarRadiusPoint K))).trans
          (canonicalCollarRadialJoiningPath K).symm) := by
  have h := annularPositiveLoop_radius_homotopic (longitudeAnnulusMap K)
    (canonicalTubeRadiusPoint K) (collarRadiusPoint K)
  rw [longitude_boundary_loop, longitude_joining_path] at h
  exact h

private theorem canonical_radial_longitude_eq (K : KnotType.Representative) :
    radialPeripheralHom K (canonicalBasepoint K)
      (collarBaseRadius K) (collarBaseRadius_pos K) (collarBaseRadius_lt_tube K)
      (collarRadialWhisker K (canonicalBasepoint K) (canonicalCollarReferencePaths K))
      peripheralLongitudeTorusClass = complementFramedLongitude K := by
  rw [canonicalCollarRadialWhisker_eq]
  symm
  change Path.Homotopic.Quotient.mk (complementFramedLongitudeLoop K) =
    Path.Homotopic.Quotient.mk
      (((canonicalCollarRadialJoiningPath K).trans
        (annularPositiveLoop (longitudeAnnulusMap K) (collarRadiusPoint K))).trans
          (canonicalCollarRadialJoiningPath K).symm)
  exact Path.Homotopic.Quotient.eq.mpr (longitude_radius_homotopic K)

/-- The actual fixed-radius, fixed-whisker target loop equals the original framed class. -/
theorem targetBasedRadialLongitude_eq_complementFramedLongitude (m : ℕ) :
    targetBasedRadialLongitude m = complementFramedLongitude (targetRepresentative m) := by
  exact canonical_radial_longitude_eq (targetRepresentative m)

/-- Consume the actual based equality in the unchanged original 02.04 radial-word goal. -/
theorem preferredRadialWordGoal :
    ∀ (m : ℕ) (hm : 2 ≤ m),
      KnotHolonomy.ProofContracts20261013.Representation.Preferred.PreferredRadialWordGoal m hm := by
  intro m hm
  change correctedComplementLongitude (targetRepresentative m)
      (KnotHolonomy.ProofContracts20261013.Representation.Preferred.targetFramingInteger m hm) =
    (targetBasedMeridian m) ^
      (-KnotHolonomy.ProofContracts20261013.Representation.Preferred.targetFramingInteger m hm) *
        targetBasedRadialLongitude m
  rw [correctedComplementLongitude_eq]
  have hMeridian := canonicalCollarMeridian_eq_complementMeridian (targetRepresentative m)
  change targetBasedMeridian m = complementMeridian (targetRepresentative m) at hMeridian
  rw [hMeridian, targetBasedRadialLongitude_eq_complementFramedLongitude]

#check targetBasedRadialLongitude_eq_complementFramedLongitude
#print axioms targetBasedRadialLongitude_eq_complementFramedLongitude
#print targetBasedRadialLongitude_eq_complementFramedLongitude
#check preferredRadialWordGoal
#print axioms preferredRadialWordGoal
#print preferredRadialWordGoal

end KnotHolonomy.ProofExecution20261018.Task0204.RadialLongitude
