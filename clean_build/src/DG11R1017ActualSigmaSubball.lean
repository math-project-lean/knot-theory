import DG11R1017Jacobian
import DG11R1017Subball
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1017
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 PD06 PD05 GC11
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

open Geometry.GP03 DG11R1013
open KnotHolonomy.Dots.SharedGeometry
open Metric
/-- SAME original PD06 Sigma orientation and positive absolute class feed the
actual ordered 2+2 chart corrections. No independent orientation is chosen. -/
theorem actual_sigma_positive_subball_supplier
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
 ∀p q:Y,∀e:OpenPartialHomeomorph (Y×Y) E4,(p,q)∈e.source→
 ∀r:ℝ,0<r→∃δ:ℝ,0<δ ∧
 closedBall (sourceProductChart O O p q (p,q)) δ⊆(sourceProductChart O O p q).target ∧
 (sourceProductChart O O p q).symm '' closedBall (sourceProductChart O O p q (p,q)) δ⊆
 e.symm '' ball (e (p,q)) r := by
 let G:=S.completion
 let Y:=OriginalSigma x d G
 letI:=originalSigmaChartedSpace x d G
 letI:=originalSigmaIsManifold x d G (actualGP01 x d n S)
 letI:=originalSigmaHausdorff x d G
 obtain ⟨O,ray,w,pts,co,_⟩:=PD06.actual.{u}.originalClosedSurface x d n S
 refine ⟨O,ray,w,pts,co,?_⟩
 intro p q e he r hr
 exact new_chart_closed_subball e (sourceProductChart O O p q) (p,q) he
   (sourceProductChart_source O O p q) r hr
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1017
