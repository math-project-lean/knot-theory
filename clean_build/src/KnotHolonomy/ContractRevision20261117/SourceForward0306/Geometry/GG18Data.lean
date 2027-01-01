import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18TubeContraction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18OverlapContraction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18PeripheralMaps
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18ExteriorReadback
import KnotHolonomy.FullContracts20261013.ASDSetup
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family KnotTubularNeighborhood KnotBoundaryTorus
open KnotHolonomy.Topology.CircleFundamentalGroup
open Geometry.GG18

/-- Actual geometric MV input, including the literal inclusion/retraction maps.
The open exterior side is the original complement, with its actual compact
exterior equivalence. Longitude means ORIGINAL framed longitude, not a silently
selected preferred zero-linking longitude. No homology rank replaces a map. -/
structure GG18Data (K : Representative) (anchor : Circle) where
  cover : (exteriorOpen K : Set S3) ∪ tubularOpen K = Set.univ
  core_same_knot : ∀ s, (tubeCore K s).val = K s
  tube_projection_section : ∀ s, tubeProjection K (tubeCore K s) = s
  tube_homotopy : (ContinuousMap.id (TubeOpen K)).Homotopy ((tubeCore K).comp (tubeProjection K))
  tube_homotopy_fixed : ∀ t s, tube_homotopy (t,tubeCore K s) = tubeCore K s
  overlap_coordinates : Overlap K ≃ₜ ↑(puncturedDomain K)
  overlap_coordinates_readback : ∀ x, (overlap_coordinates x).val = overlapCoordinates K x
  overlap_radius_pos : 0 < overlapRadius K
  overlap_radius_inside : overlapRadius K < tubeRadius K
  torus_projection_section : ∀ p, overlapProjection K (torusInOverlap K p) = p
  overlap_homotopy : (ContinuousMap.id (Overlap K)).Homotopy ((torusInOverlap K).comp (overlapProjection K))
  overlap_homotopy_fixed : ∀ t p, overlap_homotopy (t,torusInOverlap K p) = torusInOverlap K p
  compact_exterior_equivalence : ContinuousMap.HomotopyEquiv (KnotExterior.Exterior K) (ExteriorOpen K)
  compact_exterior_torus_readback : ∀ p,
    overlapToCompactExterior K (torusInOverlap K p) = KnotExterior.boundaryToExterior K p
  basepoint_readback : overlapProjection K (overlapBasepoint K anchor) = torusAnchor anchor
  positive_meridian_readback : ∀ t,
    overlapProjection K (positiveMeridianInOverlap K anchor t) = (anchor,positiveLoop t)
  framed_longitude_readback : ∀ t,
    overlapProjection K (framedLongitudeInOverlap K anchor t) = (anchor*positiveLoop t,1)
  tube_meridian_projection : ∀ t,
    tubeProjection K (overlapToTube K (positiveMeridianInOverlap K anchor t)) = anchor
  tube_longitude_projection : ∀ t,
    tubeProjection K (overlapToTube K (framedLongitudeInOverlap K anchor t)) = anchor*positiveLoop t
  tube_boundary_orientation : ∀ s z : Circle,
    0 < (KnotNormalOrientation.rowFrame (boundaryTorus K (s,z)).val
      (KnotTubeOrientation.boundaryRadialDerivative K s z)
      (KnotTubeOrientation.boundaryMeridianDerivative K s z)
      (KnotTubeOrientation.boundaryLongitudeDerivative K s z)).det
  exterior_boundary_orientation : ∀ s z : Circle,
    (KnotNormalOrientation.rowFrame (boundaryTorus K (s,z)).val
      (-KnotTubeOrientation.boundaryRadialDerivative K s z)
      (KnotTubeOrientation.boundaryMeridianDerivative K s z)
      (KnotTubeOrientation.boundaryLongitudeDerivative K s z)).det < 0

def GG18Data.ofKnot (K : Representative) (anchor : Circle) : GG18Data K anchor where
  cover := actual_open_cover K
  core_same_knot := tubeCore_same_original_knot K
  tube_projection_section := tubeProjection_core K
  tube_homotopy := tubeContraction K
  tube_homotopy_fixed := tubeContraction_fixes_core K
  overlap_coordinates := overlapHomeomorph K
  overlap_coordinates_readback := fun _ => rfl
  overlap_radius_pos := overlapRadius_pos K
  overlap_radius_inside := overlapRadius_lt K
  torus_projection_section := overlapProjection_torus K
  overlap_homotopy := overlapContraction K
  overlap_homotopy_fixed := overlapContraction_fixes_torus K
  compact_exterior_equivalence := actualExteriorHomotopyEquiv K
  compact_exterior_torus_readback := overlapToCompactExterior_torus K
  basepoint_readback := overlapProjection_torus K (torusAnchor anchor)
  positive_meridian_readback := positiveMeridian_overlapProjection K anchor
  framed_longitude_readback := framedLongitude_overlapProjection K anchor
  tube_meridian_projection := positiveMeridian_tubeProjection K anchor
  tube_longitude_projection := framedLongitude_tubeProjection K anchor
  tube_boundary_orientation := KnotTubeOrientation.tubeBoundaryMeridianLongitude_det_pos K
  exterior_boundary_orientation := KnotTubeOrientation.exteriorBoundaryMeridianLongitude_det_neg K

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
/-- Literal original boundary knot of the SAME original S. No conversion from
special target H1 or an unproved exterior/homeomorphism is used. -/
def GG18Data.ofOriginalBoundary (S : ASDSetup.Raw.{u} d nu omega) (side : Bool) (anchor : Circle) :
    GG18Data (ASDGeometry.endKnot (K := K) side) anchor :=
  GG18Data.ofKnot (ASDGeometry.endKnot (K := K) side) anchor

end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG18Data.ofKnot
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG18Data.ofOriginalBoundary
