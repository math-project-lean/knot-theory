import P040NativePositiveGlobal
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

theorem sphere_native_integral_coordinate (p : Sphere2) :
 physicalChartToZero 2 (sphereOutwardAtlasZ (sphereChartIndex p)) p (sphereChart_native_source p)
  (integralAbsoluteToRelative 2 ({p}ᶜ) sphere2EquatorGeneratorZ) = northPlanePositiveLocalZ := by
 run_tac do
  Lean.Elab.Tactic.withMainContext do
   let g ← Lean.Elab.Tactic.getMainGoal
   let target ← g.getType
   let pt := Lean.mkFVar (← Lean.Meta.getLocalDeclFromUserName `p).fvarId
   let pos := Lean.mkApp (Lean.mkConst ``sphereChart_native_positive) pt
   let posType ← Lean.Meta.inferType pos
   let pa := target.getAppArgs[1]!.getAppArgs[4]!.getAppArgs
   let ra := posType.getAppArgs[1]!.getAppArgs
   let proof := Lean.mkAppN (Lean.mkConst ``physical_global_of_native_positive)
    #[pa[0]!,pa[1]!,pa[2]!,ra[3]!,pa[3]!,pa[4]!,pa[5]!,pa[6]!,ra[5]!,ra[6]!,
      pa[7]!,pa[8]!,pa[9]!,pa[10]!,ra[11]!,posType.getAppArgs[2]!,pos]
   g.assign proof
#print axioms sphere_native_integral_coordinate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
