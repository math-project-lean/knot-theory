import FiniteBranch036
import SegmentPotential036
import ProjectedHomotopy036
import DualSpan036
import NeutralStrip036
import SC25RationalImageCycle
import OX07OrdinaryDRReadback
import OX07NativeComparison
import OX07FirstIntegration
import SC25BoundaryClockGerm
import SC25PositiveScalarLocal
import SC25CenteredCubeGeometry
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT03
import CutAtlas036
import KernelCount036
import RestoreCore036
import PointPDE036
import Portion036
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT07
import SmoothHarmonic036
import ChartConeLift036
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

open Set Function
open scoped ContDiff Matrix RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

namespace Knot036.Coh

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Knot036.Chart

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

local notation "OneC" => (Plane [⋀^Fin 1]→L[ℝ] ℂ)

private def testLine : OneC →L[ℝ] Plane →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Plane) (F := ℂ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem testLine_read (q : OneC) (v : Plane) : testLine q v = q ![v] := by
  let a := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Plane) (F := ℂ) (0 : Fin 1)
  have h := congrArg (fun c : OneC => c ![v]) (a.apply_symm_apply q)
  exact h

private def testMap (b : W) : OneC →L[ℝ] NativeOrdered 4 1 W :=
  let l := (ContinuousLinearMap.toSpanSingleton ℝ b).comp Complex.reCLM
  (continuousMultilinearCurryFin1 ℝ Plane W).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ Plane ℂ W l).comp testLine)

private theorem testMap_read (b : W) (q : OneC) (v : Plane) :
    testMap b q ![v] = (q ![v]).re • b := by
  let l := (ContinuousLinearMap.toSpanSingleton ℝ b).comp Complex.reCLM
  let a := continuousMultilinearCurryFin1 ℝ Plane W
  change a.symm (l.comp (testLine q)) ![v] = _
  rw [← Knot036.Cutoff.asLine_apply]
  change a (a.symm (l.comp (testLine q))) v = _
  rw [a.apply_symm_apply]
  change (testLine q v).re • b = _
  rw [testLine_read]

def testCoefficient (b : W) (α : Plane → OneC) : Plane → NativeOrdered 4 1 W :=
  testMap b ∘ α

theorem testCoefficient_apply (b : W) (α : Plane → OneC) (z v : Plane) :
    testCoefficient b α z ![v] = (α z ![v]).re • b :=
  testMap_read b (α z) v

theorem testCoefficient_smooth (b : W) (α : Plane → OneC) (ha : ContDiff ℝ ∞ α) :
    ContDiff ℝ ∞ (testCoefficient b α) :=
  (testMap b).contDiff.comp ha

theorem testCoefficient_support (b : W) (α : Plane → OneC) :
    tsupport (testCoefficient b α) ⊆ tsupport α := by
  apply closure_mono
  intro z hz
  change testMap b (α z) ≠ 0 at hz
  change α z ≠ 0
  intro h
  exact hz (by rw [h, map_zero])

theorem testCoefficient_alt (b : W) (α : Plane → OneC) (ha : ContDiff ℝ ∞ α)
    (hr : ∀ z v, (α z ![v]).im = 0) (U : Set Plane) (hu : IsOpen U) (z : Plane)
    (hz : z ∈ U) (u v : Plane) :
    fderiv ℝ (testCoefficient b α) z u ![v] - fderiv ℝ (testCoefficient b α) z v ![u] =
        (extDerivWithin α U z ![u, v]).re • b ∧
      (extDerivWithin α U z ![u, v]).im = 0 := by
  have hα : DifferentiableAt ℝ α z := ha.differentiable (by simp) z
  have hF : fderiv ℝ (testCoefficient b α) z = (testMap b).comp (fderiv ℝ α z) :=
    ((testMap b).hasFDerivAt.comp z hα.hasFDerivAt).fderiv
  have hCoeff (p q : Plane) :
      SC03.coeffDerivative 1 α U z p ![q] = fderiv ℝ α z p ![q] := by
    let ev := ContinuousAlternatingMap.apply ℝ Plane ℂ ![q]
    change fderivWithin ℝ (ev ∘ α) U z p = _
    rw [fderivWithin_of_isOpen hu hz, (ev.hasFDerivAt.comp z hα.hasFDerivAt).fderiv] <;> rfl
  have hSlot (p q : Plane) :
      fderiv ℝ (testCoefficient b α) z p ![q] =
        (SC03.coeffDerivative 1 α U z p ![q]).re • b := by
    rw [hF, hCoeff]
    exact testMap_read b (fderiv ℝ α z p) q
  have hImag (p q : Plane) : (SC03.coeffDerivative 1 α U z p ![q]).im = 0 := by
    let ev := Complex.imCLM.comp (ContinuousAlternatingMap.apply ℝ Plane ℂ ![q])
    have hZero : ev ∘ α = fun _ => (0 : ℝ) := funext fun y => hr y q
    have hD := congrArg (fun L : Plane →L[ℝ] ℝ => L p)
      (ev.hasFDerivAt.comp z hα.hasFDerivAt).fderiv
    change fderiv ℝ (ev ∘ α) z p = (fderiv ℝ α z p ![q]).im at hD
    rw [hZero, fderiv_const_apply] at hD
    rw [hCoeff]
    exact hD.symm
  have hExterior : extDerivWithin α U z ![u, v] =
      SC03.coeffDerivative 1 α U z u ![v] - SC03.coeffDerivative 1 α U z v ![u] :=
    SC03.extDerivWithin_apply_one_native α U z hα.differentiableWithinAt (hu.uniqueDiffOn z hz) ![u, v]
  constructor
  · rw [hSlot u v, hSlot v u, hExterior, Complex.sub_re, sub_smul]
  · rw [hExterior, Complex.sub_im, hImag u v, hImag v u, sub_self]

#print axioms testCoefficient
#print axioms testCoefficient_apply
#print axioms testCoefficient_smooth
#print axioms testCoefficient_support
#print axioms testCoefficient_alt

end Knot036.Coh
end
