import P040SigmaTE12Call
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
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

open Set CategoryTheory DifferentialGeometry.Topology

namespace Knot036.Two

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG01 DG01.RationalCap P040DG11 P040DG11.Coefficient P040SigmaModel

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

theorem two_linear_action (L : E₂ ≃L[ℝ] E₂) :
    (TopPair.singularHomologyMap L.complZeroPairIso.hom coeff 2).hom modelTwoCubeClass =
      (SignType.sign L.toLinearMap.det : ℤ) • modelTwoCubeClass := by
  let P : Set E₂ := {(0 : E₂)}
  let f : C(E₂, E₂) := L
  have hf : MapsTo f Pᶜ Pᶜ := by
    intro x hx
    change x ≠ 0 at hx
    change L x ≠ 0
    intro h
    exact hx (L.injective (h.trans (map_zero L).symm))
  let v : integralRelativeHomology 2 Pᶜ := PD04.literalPlaneTwo
  let i := integerToRationalRelativeH Pᶜ 2
  let Q := TopPair.singularHomologyMap L.complZeroPairIso.hom coeff 2
  let s : ℤ := SignType.sign L.toLinearMap.det
  have hDimension : Module.finrank ℝ E₂ = 2 := by simp
  have hLinear : integralRelativeHomologyMap 2 f hf = s • LinearMap.id := by
    let H (n : ℕ) := integralRelativeHomologyMap n f hf = s • LinearMap.id
    have h : H (Module.finrank ℝ E₂) := by
      k036_done integralRelativeHomologyMap_linearEquiv_eq_det_sign L
    exact (congrArg H hDimension).mp h
  have hAction : integralRelativeHomologyMap 2 f hf v = s • v := by
    rw [hLinear] <;> rfl
  have hNat : i.hom (integralRelativeHomologyMap 2 f hf v) = Q.hom (i.hom v) := by
    k036_done ConcreteCategory.congr_hom (integerToRationalRelativeH_natural f hf 2) v
  have hModel : i.hom v = modelTwoCubeClass := P040SigmaModel.literalPlane_rational_model
  rw [← hModel]
  change Q.hom (i.hom v) = s • i.hom v
  calc
    Q.hom (i.hom v) = i.hom (integralRelativeHomologyMap 2 f hf v) := hNat.symm
    _ = i.hom (s • v) := congrArg (fun u => i.hom u) hAction
    _ = s • i.hom v := map_zsmul i.hom s v

#print axioms two_linear_action

end Knot036.Two

end
