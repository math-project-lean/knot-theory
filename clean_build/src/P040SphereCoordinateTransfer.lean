import P040PhysicalInversePoint
import P040SphereNativePoint
import P040SphereLinearPrimitive
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
open PD04 PD05 DG01 DG01.RationalCap
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Handoff20261011 TargetLinkingGaussMap
open IntegralHurewiczChartCoherence IntegralHurewiczSphereChartCoherence
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation IntegralHurewiczSphereOutwardAtlas

attribute [local instance] sphereNorthNormedSpace

theorem sphere_coordinate_of_outward (p : Sphere2)
 (a : integralLocalHomology 2 p)
 (h : physicalChartToZero 2 (sphereOutwardAtlasZ (sphereChartIndex p)) p (sphereChart_native_source p) a = northPlanePositiveLocalZ) :
 physicalChartToZero 2 (spherePositiveChart p) p (spherePositiveChart_source p) a = literalPlaneTwo := by
 exact physical_positive_chart_congr 2
  (convertChartModel spherePositiveCoordinates (sphereOutwardAtlasZ (sphereChartIndex p)))
  (spherePositiveChart p) rfl p ⟨sphereChart_native_source p,trivial⟩ (spherePositiveChart_source p)
  a literalPlaneTwo (outward_local_coordinate (sphereChartIndex p) p (sphereChart_native_source p) a h)
#print axioms sphere_coordinate_of_outward
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
