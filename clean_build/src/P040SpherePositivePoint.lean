import P040SphereIntegralPoint
import P040SphereCoefficientBridge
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

theorem sphere_positive_point (p : Sphere2) :
 (CT01LiteralIntegralRationalAbsolute.absoluteRestriction 2 ({p}:Set Sphere2)).hom
   DG08.currentPositiveSphereGenerator =
  primitivePointOrientation 2 literalPlaneTwo spherePositiveChart spherePositiveChart_source p := by
 rw [←sphere_positive_coefficient]
 exact (P040OriginalX.homologyCoefficientMap_restrict (TopCat.of Sphere2) 2 ({p}ᶜ) sphere2EquatorGeneratorZ).trans
  (congrArg (integerToRationalRelativeH ({p}ᶜ) 2).hom (sphere_integral_point p))

#print axioms sphere_positive_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
