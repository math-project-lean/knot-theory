import KnotHolonomy.ProofExecution20261018.Task0302PolygonBoundary
import KnotHolonomy.ProofExecution20261018.Task0302NorthPlanePositiveCircle
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality

/-! Compose the accepted actual signed-boundary and literal-circle comparisons.
The original square B relative class maps to the independently fixed original
north-plane positive local class. Its coordinate is then the original value 1.
No generator is defined from that image. No torus local-chart comparison,
finite localization, global fiber count, four Gauss values or Contract is proved. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology CategoryTheory
namespace KnotHolonomy.ProofExecution20261018.Task0302.SquarePositiveLocal
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open DifferentialGeometry.Topology
open SquarePair PolygonBoundary NorthPlanePositiveCircle

/-- The actual original ordered isometry postcomposition equals the actual
original square north-plane map, as a continuous map. -/
theorem northPlaneComplexMap_comp_squareComplexMap :
    northPlaneComplexMap.comp squareComplexMap = squareNorthPlaneMap := by
  apply ContinuousMap.ext
  intro x
  exact squareComplexMap_northPlane x

/-- The actual original relative homology map factors through the original
centered complex map and the original J pair map, on the same square B class. -/
theorem squareNorthPlane_relativeImage_eq_composed :
    integralRelativeHomologyMap 2 squareNorthPlaneMap squareNorthPlaneMap_mapsTo_punctures
      squareTriangleBRelativeClass =
    integralRelativeHomologyMap 2 northPlaneComplexMap northPlaneComplexMap_mapsTo_punctures
      (integralRelativeHomologyMap 2 squareComplexMap squareComplexMap_mapsTo_punctures
        squareTriangleBRelativeClass) := by
  change integralRelativeHomologyMap 2 (northPlaneComplexMap.comp squareComplexMap)
      (northPlaneComplexMap_mapsTo_punctures.comp squareComplexMap_mapsTo_punctures)
        squareTriangleBRelativeClass = _
  exact LinearMap.congr_fun
    (integralRelativeHomologyMap_comp 2 squareComplexMap northPlaneComplexMap
      squareComplexMap_mapsTo_punctures northPlaneComplexMap_mapsTo_punctures)
    squareTriangleBRelativeClass

/-- Actual connecting naturality carries the accepted signed polygon boundary,
then its literal positive-circle H1 class, to the independent original local boundary. -/
theorem squareNorthPlane_relativeImage_connecting_eq_positiveLocal_boundary :
    integralRelativeConnecting 1 ({0}ᶜ : Set NorthEquatorPlaneZ)
      (integralRelativeHomologyMap 2 squareNorthPlaneMap squareNorthPlaneMap_mapsTo_punctures
        squareTriangleBRelativeClass) =
      integralRelativeConnecting 1 ({0}ᶜ : Set NorthEquatorPlaneZ) northPlanePositiveLocalZ := by
  have hnat := LinearMap.congr_fun
    (integralRelativeConnecting_natural 1 northPlaneComplexMap northPlaneComplexMap_mapsTo_punctures)
    (integralRelativeHomologyMap 2 squareComplexMap squareComplexMap_mapsTo_punctures
      squareTriangleBRelativeClass)
  change integralSingularHomologyMap 1 northPlanePunctureMap
      (integralRelativeConnecting 1 ({0}ᶜ : Set ℂ)
        (integralRelativeHomologyMap 2 squareComplexMap squareComplexMap_mapsTo_punctures
          squareTriangleBRelativeClass)) =
    integralRelativeConnecting 1 ({0}ᶜ : Set NorthEquatorPlaneZ)
      (integralRelativeHomologyMap 2 northPlaneComplexMap northPlaneComplexMap_mapsTo_punctures
        (integralRelativeHomologyMap 2 squareComplexMap squareComplexMap_mapsTo_punctures
          squareTriangleBRelativeClass)) at hnat
  calc
    _ = integralRelativeConnecting 1 ({0}ᶜ : Set NorthEquatorPlaneZ)
        (integralRelativeHomologyMap 2 northPlaneComplexMap northPlaneComplexMap_mapsTo_punctures
          (integralRelativeHomologyMap 2 squareComplexMap squareComplexMap_mapsTo_punctures
            squareTriangleBRelativeClass)) :=
      congrArg (integralRelativeConnecting 1 ({0}ᶜ : Set NorthEquatorPlaneZ))
        squareNorthPlane_relativeImage_eq_composed
    _ = integralSingularHomologyMap 1 northPlanePunctureMap
        (integralRelativeConnecting 1 ({0}ᶜ : Set ℂ)
          (integralRelativeHomologyMap 2 squareComplexMap squareComplexMap_mapsTo_punctures
            squareTriangleBRelativeClass)) := hnat.symm
    _ = integralSingularHomologyMap 1 northPlanePunctureMap
        (loopClassZ PolygonCircle.polygonPuncturedLoop) := by
      rw [squareTriangleBRelativeClass_connecting_eq_polygon]
    _ = integralSingularHomologyMap 1 northPlanePunctureMap
        (loopClassZ PolygonCircle.positiveCircleLoop) := by
      rw [PolygonCircle.polygonClassZ_eq_positiveCircle]
    _ = integralRelativeConnecting 1 ({0}ᶜ : Set NorthEquatorPlaneZ) northPlanePositiveLocalZ :=
      northPlanePunctureMap_positiveCircle_H1_eq_positiveLocal_boundary

/-- The actual square B relative image is the original independently normalized
positive local class, by injectivity of the actual contractible-plane connecting map. -/
theorem squareNorthPlane_relativeImage_eq_positiveLocal :
    integralRelativeHomologyMap 2 squareNorthPlaneMap squareNorthPlaneMap_mapsTo_punctures
      squareTriangleBRelativeClass = northPlanePositiveLocalZ := by
  let E := integralRelativeConnectingEquivOfContractible 1 (by decide)
    ({0}ᶜ : Set NorthEquatorPlaneZ)
  apply E.injective
  change integralRelativeConnecting 1 ({0}ᶜ : Set NorthEquatorPlaneZ)
      (integralRelativeHomologyMap 2 squareNorthPlaneMap squareNorthPlaneMap_mapsTo_punctures
        squareTriangleBRelativeClass) =
    integralRelativeConnecting 1 ({0}ᶜ : Set NorthEquatorPlaneZ) northPlanePositiveLocalZ
  exact squareNorthPlane_relativeImage_connecting_eq_positiveLocal_boundary

/-- The actual B image has coordinate 1 in the existing original local coordinates. -/
theorem squareNorthPlane_relativeImage_original_coordinate :
    northPlaneLocalCoordinatesZ
      (integralRelativeHomologyMap 2 squareNorthPlaneMap squareNorthPlaneMap_mapsTo_punctures
        squareTriangleBRelativeClass) = 1 := by
  rw [squareNorthPlane_relativeImage_eq_positiveLocal]
  exact northPlaneLocalCoordinatesZ_positive

#check northPlaneComplexMap_comp_squareComplexMap
#check squareNorthPlane_relativeImage_eq_composed
#check squareNorthPlane_relativeImage_connecting_eq_positiveLocal_boundary
#check squareNorthPlane_relativeImage_eq_positiveLocal
#check squareNorthPlane_relativeImage_original_coordinate
#print axioms northPlaneComplexMap_comp_squareComplexMap
#print axioms squareNorthPlane_relativeImage_eq_composed
#print axioms squareNorthPlane_relativeImage_connecting_eq_positiveLocal_boundary
#print axioms squareNorthPlane_relativeImage_eq_positiveLocal
#print axioms squareNorthPlane_relativeImage_original_coordinate
#print squareNorthPlane_relativeImage_connecting_eq_positiveLocal_boundary
#print squareNorthPlane_relativeImage_eq_positiveLocal
end KnotHolonomy.ProofExecution20261018.Task0302.SquarePositiveLocal
