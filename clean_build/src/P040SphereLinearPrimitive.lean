import P040SphereChartCoordinates
import P040ExplicitChartNorms
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
open PD04 PD05 DG01 DG01.RationalCap
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Handoff20261011 TargetLinkingGaussMap IntegralHurewiczSphereEquator
open IntegralHurewiczSphereLocalOrientation IntegralHurewiczSphereOutwardAtlas IntegralHurewiczChartCoherence

attribute [local instance] sphereNorthNormedSpace

theorem northToPlane_literal_linear :
 integralRelativeHomologyMap 2 (spherePositiveCoordinates:C(NorthEquatorPlaneZ,E2))
  (ExplicitNorm.linearZeroAvoid spherePositiveCoordinates) northPlanePositiveLocalZ = literalPlaneTwo := by
 rw [spherePositiveCoordinates]
 exact (ExplicitNorm.isometry_relativeMap_eq 2 planeToNorth.symm northToPlaneAvoid northPlanePositiveLocalZ).trans northToPlane_literal

theorem outward_local_coordinate (b : Bool) (p : Sphere2) (hp : p ∈ (sphereOutwardAtlasZ b).source)
 (a : integralLocalHomology 2 p)
 (positive : physicalChartToZero 2 (sphereOutwardAtlasZ b) p hp a = northPlanePositiveLocalZ) :
 physicalChartToZero 2 (convertChartModel spherePositiveCoordinates (sphereOutwardAtlasZ b))
  p ⟨hp,trivial⟩ a = literalPlaneTwo :=
 ExplicitNorm.physicalChart_positive_of_linear 2 (sphereOutwardAtlasZ b) p hp spherePositiveCoordinates
  a northPlanePositiveLocalZ literalPlaneTwo positive northToPlane_literal_linear

#print axioms northToPlane_literal_linear
#print axioms outward_local_coordinate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
