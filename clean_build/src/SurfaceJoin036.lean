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
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open TE06 PD04 

local instance (n : ℕ) : NormedAddCommGroup (PD04.V n) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin n)))
local instance (n : ℕ) : NormedSpace ℝ (PD04.V n) :=
  inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin n)))

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E4" => EuclideanSpace ℝ (Fin 4)

theorem block_to_join : originalBlockEquiv.symm = positiveProductCoordinates := by
  let J : (E2 × E2) ≃L[ℝ] E4 := positiveProductCoordinates
  let R : E4 ≃L[ℝ] (E2 × E2) := originalBlockEquiv
  have h : R = J.symm := by
    apply ContinuousLinearEquiv.ext
    funext v
    apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
  exact congrArg (fun L : E4 ≃L[ℝ] (E2 × E2) => L.symm) h
#print axioms block_to_join
end Knot036.Two
end
