import SectorFinitePart
import CovariantDeck036
import NativeBlend
import LocalChange
import SignedChart
import SaturatedSets
import CoupledConjugate
import SpinProperties
import LocalCoefficient
import SeriesSector
import SeriesDiagonal
import SpinTransition036
import RecoverParallel036
import SymbolTransport036
import TravelRay036
import AxisMoments036
import FamilyTurns036
import SplitAction036
import KadFrame
import LocalCurvature
import ColourDirection
import EraseColour
import BlockTwist
import GermFrame036
import AxisEnvelope036
import AxisPlane036
import SpinTriangle036
import SpinValue036
import ActualResidual036
import CartanAngles036
import AreaCurl036
import AxisBlocks036
import ColourModelAction036
import PlainOff
import MixedPanel
import IntegralIndex
import PostedDerivative
import OutgoingWindow
import OutsideRule
import CapGapOutside
import RetainedEndIntegral
import CapCylinderIntegral
import CapClosedIntegral
import K036IncomingRetainedRegular
import OutgoingWeighted
import IncomingProjected
import OutgoingProjected
import IncomingWeighted
import K036IncomingRegularEstimate
import OutgoingBackEnergy
import K036AtlasHomAlgebra
import PhysicalTargetBack
import OutgoingCentre
import OrdinaryProjected
import FlatSlots
import IncomingSlots
import IncomingZone
import TubeContinuity
import TubeDecay
import EndSlots
import K036SelectedOutgoingFields
import OrdinarySlots
import K036SelectedIncomingFields
import IncomingReadPair
import OutgoingPoint
import PhysicalEscapes
import AddedBridge
import CapDiagonal
import OutgoingReadPair
import ReadConstant
import PhysicalUpper

noncomputable section

open scoped ContDiff

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def axisCoframe (R : Frame4) : Axis2 →L[ℝ] Axis2 :=
  firstBlock R.symm.toContinuousLinearMap

def axisNormalScale (R : Frame4) : ℝ := R (unit 2) 2

theorem axis_inverse (R : Frame4) (a : ℝ) (h : axisFrame R a) (v : Axis2) :
    firstBlock R.toContinuousLinearMap (axisCoframe R v) = v ∧
      axisCoframe R (firstBlock R.toContinuousLinearMap v) = v := by
  have hLeft : Function.LeftInverse (axisCoframe R) (firstBlock R.toContinuousLinearMap) := by
    intro u
    change planeFirst (R.symm (axisBase (firstBlock R.toContinuousLinearMap u))) = u
    rw [← (frame_blocks R a h u).1, ContinuousLinearEquiv.symm_apply_apply, planeFirst_left]
  have hSurj : Function.Surjective (firstBlock R.toContinuousLinearMap) :=
    LinearMap.surjective_of_injective (f := (firstBlock R.toContinuousLinearMap).toLinearMap)
      hLeft.injective
  constructor
  · obtain ⟨w, rfl⟩ := hSurj v
    rw [hLeft w]
  · exact hLeft v

theorem normalScale_read (R : Frame4) (a : ℝ) (h : axisFrame R a) : axisNormalScale R = a := by
  rw [axisNormalScale, h.2.1, PiLp.smul_apply]
  simp [unit, EuclideanSpace.single_apply, smul_eq_mul]

theorem axis_coframe_pos (R : Frame4) (a : ℝ) (h : axisFrame R a) (hp : 0 < axisDet R) :
    0 < (axisCoframe R).det := by
  let A := axisCoframe R
  let B := firstBlock R.toContinuousLinearMap
  have hId : A.comp B = ContinuousLinearMap.id ℝ Axis2 := by
    apply ContinuousLinearMap.ext
    intro v
    exact (axis_inverse R a h v).2
  have hProd : A.det * B.det = 1 := by
    calc
      _ = (A.comp B).det := (LinearMap.det_comp A.toLinearMap B.toLinearMap).symm
      _ = _ := (congrArg (fun L : Axis2 →L[ℝ] Axis2 => L.det) hId).trans LinearMap.det_id
  have hB : 0 < B.det := by simpa only [B, frame_first_det] using hp
  change 0 < A.det
  by_contra! hA
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg hA hB.le
  rw [hProd] at hnonpos
  exact (not_le_of_gt zero_lt_one) hnonpos

theorem axis_coframe_smooth (R : Plane → Frame4) (u : Axis2)
    (hR : ContDiffAt ℝ ∞ (frameInv R) (axisBase u)) :
    ContDiffAt ℝ ∞ (fun y => axisCoframe (R (axisBase y))) u := by
  have hB : ContDiffAt ℝ ∞ (fun y : Axis2 => frameInv R (axisBase y)) u :=
    hR.comp u inclAxis.contDiff.contDiffAt
  have hInner : ContDiffAt ℝ ∞ (fun y : Axis2 => (frameInv R (axisBase y)).comp inclAxis) u :=
    hB.clm_comp contDiffAt_const
  have hOuter : ContDiffAt ℝ ∞ (fun _ : Axis2 => planeFirst) u := contDiffAt_const
  exact hOuter.clm_comp hInner

theorem normal_scale_smooth (R : Plane → Frame4) (u : Axis2)
    (hR : ContDiffAt ℝ ∞ (frameMap R) (axisBase u)) :
    ContDiffAt ℝ ∞ (fun y => axisNormalScale (R (axisBase y))) u := by
  let coord : TangentMat →L[ℝ] ℝ :=
    (EuclideanSpace.proj (2 : Fin 4)).comp (ContinuousLinearMap.apply ℝ Plane (unit 2))
  have hB : ContDiffAt ℝ ∞ (fun y : Axis2 => frameMap R (axisBase y)) u :=
    hR.comp u inclAxis.contDiff.contDiffAt
  exact coord.contDiff.contDiffAt.comp u hB

#print axioms axisCoframe
#print axioms axisNormalScale
#print axioms axis_inverse
#print axioms normalScale_read
#print axioms axis_coframe_pos
#print axioms axis_coframe_smooth
#print axioms normal_scale_smooth

end Knot036.Chart

end

