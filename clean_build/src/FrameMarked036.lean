import FiniteBranch036
import ProjectedHomotopy036
import NeutralStrip036
import SC25RationalImageCycle
import OX07OrdinaryDRReadback
import OX07NativeComparison
import OX07FirstIntegration
import SC25BoundaryClockGerm
import SC25PositiveScalarLocal
import SC25CenteredCubeGeometry
import CutAtlas036
import KernelCount036
import RestoreCore036
import PointPDE036
import SmoothHarmonic036
import FlatTargetPosting036
import FlatPostedDerivative036
import RetainedLift
import FlatSourceMatch036
import FlatClosedSourceFrame036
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
import FlatClosedTargetFrame036
import FlatBothSlices036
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
set_option maxHeartbeats 2400000

open Set Filter Topology Manifold
open scoped Manifold ContDiff

namespace Knot036.Chart

open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09PhysicalNormal
open P040FourOrientation PD05

local notation "I₄" => 𝓘(ℝ, Plane)

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X] [IsManifold I₄ ∞ X]

theorem frame_marked (O : SmoothOrientation (n := 4) X)
    (e : PartialDiffeomorph I₄ I₄ Plane X ∞) (p : X) (hp : p ∈ e.target)
    (h : frameTest (O.topForm p) (show TangentMat from mfderiv I₄ I₄ e.symm p)) :
    PD05.physicalChartToZero 4 (fourPointChart O p) p (fourPointChart_source O p) =
      PD05.physicalChartToZero 4 e.toOpenPartialHomeomorph.symm p hp := by
  let f : OpenPartialHomeomorph X Plane := fourPointChart O p
  let g : OpenPartialHomeomorph X Plane := e.toOpenPartialHomeomorph.symm
  let D : TangentMat := mfderiv I₄ I₄ e.symm p
  let L : Frame4 := (fourPointCorrection O p).symm
  have hf : p ∈ f.source := fourPointChart_source O p
  have hg : p ∈ g.source := hp
  have hBase : f.symm (f p) = p := f.left_inv hf
  have hInv : HasMFDerivAt I₄ I₄ (f.symm : Plane → X) (f p) L.toContinuousLinearMap :=
    fourPointChart_inverse_derivative O p
  have hOuter : HasMFDerivAt I₄ I₄ (g : X → Plane) (f.symm (f p)) D := by
    rw [hBase]
    exact (e.symm.mdifferentiableAt (by simp) hp).hasMFDerivAt
  have hChain : HasMFDerivAt I₄ I₄ ((g : X → Plane) ∘ (f.symm : Plane → X))
      (f p) (D.comp L.toContinuousLinearMap) :=
    hOuter.comp (f p) hInv
  have hDeriv : HasFDerivAt (PD05.actualRelativeChartOverlap f g : Plane → Plane)
      (D.comp L.toContinuousLinearMap) (f p) :=
    hChain.hasFDerivAt
  have hFrame : 0 < O.topForm p (fun j => L (unit j)) := by
    simpa only [L, unit, EuclideanSpace.basisFun_apply] using fourPointChart_inverse_positive O p
  have hProduct := (frame_test_iff (O.topForm p) D L.toContinuousLinearMap L.bijective).mp h
  have hPositive : 0 < (D.comp L.toContinuousLinearMap).det :=
    (mul_pos_iff_of_pos_left hFrame).mp hProduct
  exact PD06.pointRead_eq_of_positive4 f g p hf hg hDeriv.differentiableAt
    (by rw [hDeriv.fderiv]; exact hPositive)

#print axioms frame_marked

end Knot036.Chart

end
