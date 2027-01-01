import ZeroPatch036
import ScaledDerivative036
import P032TE05SurfaceReadback
import P032TE05CupReadback
import P032TE08CupBasisReceiver
import P032TE06OriginalPositiveProduct
import NormalCover036
import PostedDerivative
import OutgoingWindow
import InversePath036
import TestRegion036
import SubtypeRoots036
import OutsideRule
import RetainedLift
import CapGapOutside
import SourceMatch
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots
noncomputable section
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold unitInterval
namespace Knot036.Two
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG01 DG01.RationalCap P040SigmaModel P040DG11 P040DG11.Coefficient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 10000

open TE03.PureAW TE03.OriginalSurface TE05 TE06 TE08
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P040Sigma P040SigmaCup
open scoped TensorProduct
universe u
attribute [local implicit_reducible] OriginalRationalCocycle SigmaTop SurfaceProduct
local instance (X : TopCat.{0}) (r : ℕ) :
    CoeFun (RationalFunctional X r) (fun _ => (chainComplexQ X).X r → ℚ) :=
  ⟨fun a => (fun f : (chainComplexQ X).X r →ₗ[ℚ] ℚ => ⇑f) a⟩
local instance (D : SSet.{0}) (r : ℕ) : Zero (SC20Actual.Cochain D r) :=
  ⟨(0 : (D.chainComplex SC20Actual.rationalCoeff).X r ⟶ ModuleCat.of ℚ ℂ)⟩


open TE05.QuotientDuality
open KnotHolonomy.Geometry.SurfaceHomology

abbrev RF (X : TopCat.{0}) (p : ℕ) := (chainComplexQ X).X p →ₗ[ℚ] ℚ

theorem class_equivalence (X : TopCat.{0}) (a b : RF X 2)
    (ha : OriginalRationalCocycle X 2 a) (hb : OriginalRationalCocycle X 2 b)
    (h : ordinaryClassOfRationalCocycle X 2 a ha = ordinaryClassOfRationalCocycle X 2 b hb) :
    OriginalCohomologous X 2 a b := by
  let C := chainComplexQ X
  have hq : rationalCohomologyClass C 2 a ha = rationalCohomologyClass C 2 b hb := by
    have h1 := ordinaryClassOfRationalCocycle_readback X 2 a ha
    have h2 := ordinaryClassOfRationalCocycle_readback X 2 b hb
    rw [h] at h1
    k036_done h1.symm.trans h2
  let F := coboundaries (E:=rationalCoefficient) (previousDifferential C 2)
    (C.d 3 2).hom (chainDifferential_squared C 2)
  have ht := (Submodule.Quotient.eq F (x:=rationalCocycleLift C 2 a ha)
    (y:=rationalCocycleLift C 2 b hb )).mp (by k036_done hq)
  obtain ⟨g,hg⟩ := ht
  let u : RF X 1 := originalCoefficientEquiv.toLinearMap.comp g
  change ∃ k : RationalFunctional X 1, a - b = originalRationalDelta X 1 k
  refine ⟨u,?_⟩
  apply LinearMap.ext
  intro z
  have h' := congrArg (fun r : cocycles (E:=rationalCoefficient) (C.d 3 2).hom =>
    originalCoefficientEquiv (r.val z)) hg
  k036_done h'.symm
#print axioms RF
#print axioms class_equivalence
end Knot036.Two
end
