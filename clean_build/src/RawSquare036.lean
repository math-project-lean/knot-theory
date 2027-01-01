import P040SigmaTE12Call
import P032TE05SurfaceReadback
import P032TE05CupReadback
import P032TE08CupBasisReceiver
import P032TE06OriginalPositiveProduct
import PairSign036
import SplittingColumns036
import P040NE02SignedCount
import SectionCoordinates036
import NormalCover036
import CenterDerivative036
import PostedDerivative
import OutgoingWindow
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

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open CategoryTheory
open scoped TensorProduct
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace Knot036.Two
open KnotHolonomy.ContractRevision20261117.SourceForward0306 TE06 TE03.PureAW TE05
open KnotHolonomy.Topology.SingularLoopClass
attribute [local implicit_reducible] OriginalRationalCocycle
local instance (X : TopCat.{0}) (r : ℕ) :
    CoeFun (RationalFunctional X r) (fun _ => (chainComplexQ X).X r → ℚ) :=
  ⟨fun a => (fun f : (chainComplexQ X).X r →ₗ[ℚ] ℚ => ⇑f) a⟩


open KnotHolonomy.ContractRevision20261117.SourceForward0306
open TE03.PureAW TE06 TE08 TE05 TE03.OriginalSurface TE04.NormalizedProduct DG01 DG01.RationalCap

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S

private theorem surface_eval_of_graded
    (a b : RationalFunctional (SurfaceProduct x d n S) 4)
    (h : originalGradedCohomologous (SurfaceProduct x d n S) ⟨4, a⟩ ⟨4, b⟩) :
    b (surfaceSquareChain x d n S) = a (surfaceSquareChain x d n S) := by
  obtain ⟨_, hC⟩ := h
  change OriginalCohomologous (SurfaceProduct x d n S) 4 a b at hC
  exact (cohomologous_eval_on_closed (SurfaceProduct x d n S) 3 a b hC
    (surfaceSquareChain x d n S) (surfaceSquareChain_closed x d n S)).symm

private theorem surface_normalized_cross_other (c : Bidegree 4)
    (a : RationalFunctional Σ₀ c.val.1) (b : RationalFunctional Σ₀ c.val.2)
    (hd : (⟨(2, 2), rfl⟩ : Bidegree 4) ≠ c) :
    originalCrossAt Σ₀ Σ₀ 4 c a b (surfaceSquareChain x d n S) = 0 :=
  originalCrossAt_shuffle_other Σ₀ Σ₀ 4 c ⟨(2, 2), rfl⟩ a b hd
    ((surfaceRepresentative x d n S) ⊗ₜ[ℚ] (surfaceRepresentative x d n S))

theorem raw_square_40 (a : RationalFunctional Σ₀ 4) (b : RationalFunctional Σ₀ 0)
    (ha : OriginalRationalCocycle Σ₀ 4 a) (hb : OriginalRationalCocycle Σ₀ 0 b) :
    originalRawCrossFunctional Σ₀ Σ₀ 4 0 a b (surfaceSquareChain x d n S) = 0 := by
  let c : Bidegree 4 := ⟨(4, 0), rfl⟩
  have h := originalGradedNormalizedCross_cohomologous_raw Σ₀ Σ₀ ⟨4, a⟩ ⟨0, b⟩ ha hb
  have hRead := surface_eval_of_graded x d n S (originalCrossAt Σ₀ Σ₀ 4 c a b)
    (originalRawCrossFunctional Σ₀ Σ₀ 4 0 a b) h
  refine hRead.trans (surface_normalized_cross_other x d n S c a b ?_)
  intro he
  have hFirst : (2 : ℕ) = 4 := congrArg (fun k : Bidegree 4 => k.val.1) he
  omega

theorem raw_square_31 (a : RationalFunctional Σ₀ 3) (b : RationalFunctional Σ₀ 1)
    (ha : OriginalRationalCocycle Σ₀ 3 a) (hb : OriginalRationalCocycle Σ₀ 1 b) :
    originalRawCrossFunctional Σ₀ Σ₀ 3 1 a b (surfaceSquareChain x d n S) = 0 := by
  let c : Bidegree 4 := ⟨(3, 1), rfl⟩
  have h := originalGradedNormalizedCross_cohomologous_raw Σ₀ Σ₀ ⟨3, a⟩ ⟨1, b⟩ ha hb
  have hRead := surface_eval_of_graded x d n S (originalCrossAt Σ₀ Σ₀ 4 c a b)
    (originalRawCrossFunctional Σ₀ Σ₀ 3 1 a b) h
  refine hRead.trans (surface_normalized_cross_other x d n S c a b ?_)
  intro he
  have hFirst : (2 : ℕ) = 3 := congrArg (fun k : Bidegree 4 => k.val.1) he
  omega

theorem raw_square_22 (a b : RationalFunctional Σ₀ 2)
    (ha : OriginalRationalCocycle Σ₀ 2 a) (hb : OriginalRationalCocycle Σ₀ 2 b) :
    originalRawCrossFunctional Σ₀ Σ₀ 2 2 a b (surfaceSquareChain x d n S) =
      a (surfaceRepresentative x d n S) * b (surfaceRepresentative x d n S) := by
  let c : Bidegree 4 := ⟨(2, 2), rfl⟩
  have h := originalGradedNormalizedCross_cohomologous_raw Σ₀ Σ₀ ⟨2, a⟩ ⟨2, b⟩ ha hb
  have hRead := surface_eval_of_graded x d n S (originalCrossAt Σ₀ Σ₀ 4 c a b)
    (originalRawCrossFunctional Σ₀ Σ₀ 2 2 a b) h
  have hSame := originalCrossAt_shuffle_same Σ₀ Σ₀ 4 c a b
    ((surfaceRepresentative x d n S) ⊗ₜ[ℚ] (surfaceRepresentative x d n S))
  have h1 := originalFactorProjected_on_cycle Σ₀ 1 a ha _ (surfaceRepresentative_closed x d n S)
  have h2 := originalFactorProjected_on_cycle Σ₀ 1 b hb _ (surfaceRepresentative_closed x d n S)
  have h3 := tensorRationalFunctional_pure Σ₀ Σ₀ 2 2 a b
    ((originalAD07P Σ₀).f 2 (surfaceRepresentative x d n S))
    ((originalAD07P Σ₀).f 2 (surfaceRepresentative x d n S))
  k036_done hRead.trans (hSame.trans (h3.trans (congrArg₂ (· * ·) h1 h2)))

theorem raw_square_13 (a : RationalFunctional Σ₀ 1) (b : RationalFunctional Σ₀ 3)
    (ha : OriginalRationalCocycle Σ₀ 1 a) (hb : OriginalRationalCocycle Σ₀ 3 b) :
    originalRawCrossFunctional Σ₀ Σ₀ 1 3 a b (surfaceSquareChain x d n S) = 0 := by
  let c : Bidegree 4 := ⟨(1, 3), rfl⟩
  have h := originalGradedNormalizedCross_cohomologous_raw Σ₀ Σ₀ ⟨1, a⟩ ⟨3, b⟩ ha hb
  have hRead := surface_eval_of_graded x d n S (originalCrossAt Σ₀ Σ₀ 4 c a b)
    (originalRawCrossFunctional Σ₀ Σ₀ 1 3 a b) h
  refine hRead.trans (surface_normalized_cross_other x d n S c a b ?_)
  intro he
  have hFirst : (2 : ℕ) = 1 := congrArg (fun k : Bidegree 4 => k.val.1) he
  omega

theorem raw_square_04 (a : RationalFunctional Σ₀ 0) (b : RationalFunctional Σ₀ 4)
    (ha : OriginalRationalCocycle Σ₀ 0 a) (hb : OriginalRationalCocycle Σ₀ 4 b) :
    originalRawCrossFunctional Σ₀ Σ₀ 0 4 a b (surfaceSquareChain x d n S) = 0 := by
  let c : Bidegree 4 := ⟨(0, 4), rfl⟩
  have h := originalGradedNormalizedCross_cohomologous_raw Σ₀ Σ₀ ⟨0, a⟩ ⟨4, b⟩ ha hb
  have hRead := surface_eval_of_graded x d n S (originalCrossAt Σ₀ Σ₀ 4 c a b)
    (originalRawCrossFunctional Σ₀ Σ₀ 0 4 a b) h
  refine hRead.trans (surface_normalized_cross_other x d n S c a b ?_)
  intro he
  have hFirst : (2 : ℕ) = 0 := congrArg (fun k : Bidegree 4 => k.val.1) he
  omega

#print axioms raw_square_40
#print axioms raw_square_31
#print axioms raw_square_22
#print axioms raw_square_13
#print axioms raw_square_04

end Knot036.Two
end
