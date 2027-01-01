import DG11R1013SignedTarget
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1013
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 PD06 PD05 GC11
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

open Geometry.GP03
/-- SAME original PD06 Sigma orientation and positive absolute class feed the
actual ordered 2+2 chart corrections. No independent orientation is chosen. -/
theorem actual_sigma_product_supplier
 (n:ℕ) (S:ASDSetup.Raw.{u} d.disk n x.omega) :
 let G:=S.completion
 let Y:=OriginalSigma x d G
 letI:=originalSigmaChartedSpace x d G
 letI:=originalSigmaIsManifold x d G (actualGP01 x d n S)
 letI:=originalSigmaHausdorff x d G
 ∃O:SmoothOrientation (n:=2) Y,
 (∀q w,0<O.topForm q w↔actualSigmaRay x d G (actualGP01 x d n S) q w) ∧
 ∃w:AbsoluteH Y 2,
 (∀p:Y,(absoluteRestriction Y 2 {p}).hom w=
   trueTwoPointOrientation (surfacePointChart O) (surfacePointChart_source O) p) ∧
 CofinalSignedHulls 2 (Set.univ:Set Y) (trueTwoPointOrientation (surfacePointChart O) (surfacePointChart_source O)) ∧
 ∀p q:Y,
 (p,q)∈(sourceProductChart O O p q).source ∧
 0<LinearMap.det (sourceProductCorrection O O p q).toLinearMap *
   (physicalSurfaceChartCoefficient O p p*physicalSurfaceChartCoefficient O q q) ∧
 integralRelativeHomologyMap 4
   (sourceProductCorrection O O p q:C((Model 2)×(Model 2),(Model 2)×(Model 2)))
   (sourceProduct_puncture O O p q)=
 (SignType.sign (physicalSurfaceChartCoefficient O p p*physicalSurfaceChartCoefficient O q q):ℤ) • LinearMap.id := by
 let G:=S.completion
 let Y:=OriginalSigma x d G
 letI:=originalSigmaChartedSpace x d G
 letI:=originalSigmaIsManifold x d G (actualGP01 x d n S)
 letI:=originalSigmaHausdorff x d G
 obtain ⟨O,ray,w,pts,co,_⟩:=PD06.actual.{u}.originalClosedSurface x d n S
 refine ⟨O,ray,w,pts,co,?_⟩
 intro p q
 exact ⟨sourceProductChart_source O O p q,
   sourceProductCorrection_positive O O p q,sourceProduct_relative_action O O p q⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1013
