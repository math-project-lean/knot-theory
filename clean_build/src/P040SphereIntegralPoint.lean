import P040SphereIntegralCoordinate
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

theorem sphere_integral_point (p : Sphere2) :
 integralAbsoluteToRelative 2 ({p}ᶜ) sphere2EquatorGeneratorZ =
  (actualPhysicalChartNormalizingIso 2 (spherePositiveChart p) p (spherePositiveChart_source p)).inv.hom
   literalPlaneTwo :=
 physical_inverse_of_coordinate 2 (spherePositiveChart p) p (spherePositiveChart_source p)
  (integralAbsoluteToRelative 2 ({p}ᶜ) sphere2EquatorGeneratorZ) literalPlaneTwo (sphere_integral_coordinate p)
#print axioms sphere_integral_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
