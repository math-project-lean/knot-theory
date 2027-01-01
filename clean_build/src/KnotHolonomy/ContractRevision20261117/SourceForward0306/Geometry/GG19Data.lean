import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19MVExact
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19PeripheralHomology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family KnotBoundaryTorus
open DifferentialGeometry.Topology
open Geometry.GG18 Geometry.GG19
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass

/-- Original integral MV segment with its actual maps and positive peripheral
classes. All group maps are from the original cover; longitude remains the
original framed longitude, without a preferred-longitude claim. -/
structure GG19Data (K : Representative) (anchor : Circle) where
  geometry : GG18Data K anchor
  sphere_H1_zero : Subsingleton (integralSingularHomology 1 S3)
  sphere_H2_zero : Subsingleton (integralSingularHomology 2 S3)
  tube_H2_zero : Subsingleton (integralSingularHomology 2 (TubeOpen K))
  torus_equiv : H1 TorusSource ≃ₗ[ℤ] H1 (ExteriorOpen K) × H1 (TubeOpen K)
  torus_equiv_actual : torus_equiv = actualTorusMVDifferenceEquiv K anchor geometry
  torus_readback : ∀ x, torus_equiv x =
    (integralSingularHomologyMap 1 ((overlapToExterior K).comp (torusInOverlap K)) x,
    -integralSingularHomologyMap 1 ((overlapToTube K).comp (torusInOverlap K)) x)
  exact_torus : Function.Exact (actualTorusMVConnecting K anchor geometry) torus_equiv
  exact_sum : Function.Exact torus_equiv (mvSum K)
  meridian_original_loop : actualMeridianClass K anchor = loopClassZ (positiveMeridianInOverlap K anchor)
  longitude_original_loop : actualLongitudeClass K anchor = loopClassZ (framedLongitudeInOverlap K anchor)
  tube_meridian_zero : integralSingularHomologyMap 1 (overlapToTube K) (actualMeridianClass K anchor)=0
  tube_longitude_positive : tubePositiveCoordinates K anchor geometry
    (integralSingularHomologyMap 1 (overlapToTube K) (actualLongitudeClass K anchor))=1
  compact_exterior_map : (integralSingularHomologyMap 1 (overlapToCompactExterior K)).comp
    (integralSingularHomologyMap 1 (torusInOverlap K)) =
    integralSingularHomologyMap 1
      ⟨KnotExterior.boundaryToExterior K,KnotExterior.boundaryToExterior_continuous K⟩

def GG19Data.ofGeometry (K : Representative) (anchor : Circle) (D : GG18Data K anchor) : GG19Data K anchor where
  geometry := D
  sphere_H1_zero := originalS3_H1_subsingleton
  sphere_H2_zero := originalS3_H2_subsingleton
  tube_H2_zero := actualTube_H2_subsingleton K anchor D
  torus_equiv := actualTorusMVDifferenceEquiv K anchor D
  torus_equiv_actual := rfl
  torus_readback := actualTorusMVDifference_readback K anchor D
  exact_torus := actual_MV_exact_torus K anchor D
  exact_sum := actual_MV_exact_torus_sum K anchor D
  meridian_original_loop := actualMeridianClass_loop K anchor
  longitude_original_loop := actualLongitudeClass_loop K anchor
  tube_meridian_zero := actual_tube_meridian_zero K anchor D
  tube_longitude_positive := actual_tube_longitude_positive K anchor D
  compact_exterior_map := actual_torus_exterior_H1_map K anchor D

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
def GG19Data.ofOriginalBoundary (S : ASDSetup.Raw.{u} d nu omega) (side : Bool) (anchor : Circle) :
    GG19Data (ASDGeometry.endKnot (K := K) side) anchor :=
  GG19Data.ofGeometry _ anchor (GG18Data.ofOriginalBoundary S side anchor)

end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG19Data.ofGeometry
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG19Data.ofOriginalBoundary
