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

open Set Filter Topology Function MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

namespace Knot036.Coh

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Knot036.Chart

private def testCoordinate (k : Fin 4) : Plane [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Plane) (F := ℂ)
    (0 : Fin 1) (Complex.ofRealCLM.comp (EuclideanSpace.proj k))

def testOne (k : Fin 4) (φ : Plane → ℝ) (z : Plane) : Plane [⋀^Fin 1]→L[ℝ] ℂ :=
  φ z • testCoordinate k

theorem testOne_apply (k : Fin 4) (φ : Plane → ℝ) (z : Plane) (w : Fin 1 → Plane) :
    testOne k φ z w = (↑(φ z * (w 0) k) : ℂ) := by
  change φ z • Complex.ofRealCLM ((w 0) k) = Complex.ofRealCLM (φ z * (w 0) k)
  exact (Complex.ofRealCLM.map_smul (φ z) ((w 0) k)).symm

theorem testOne_smooth (k : Fin 4) (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (testOne k φ) :=
  hφ.smul contDiff_const

theorem testOne_support (k : Fin 4) (φ : Plane → ℝ) :
    tsupport (testOne k φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro z hz
  apply subset_tsupport
  change φ z ≠ 0
  intro h
  exact hz (by apply ContinuousAlternatingMap.ext; intro w; rw [testOne_apply,h,zero_mul,Complex.ofReal_zero]; rfl)

theorem testOne_wedge (k : Fin 4) (φ : Plane → ℝ) (z : Plane)
    (t : Plane [⋀^Fin 3]→L[ℝ] ℂ) :
    (SC03.complexWedge₁ 3 (testOne k φ z) t unit).re =
      (-1 : ℝ) ^ k.val * (φ z * (t (Fin.removeNth k unit)).re) := by
  have hMain : testOne k φ z (fun _ => unit k) = (φ z : ℂ) := by
    rw [testOne_apply]
    simp [unit, EuclideanSpace.single_apply]
  have hOff (j : Fin 4) (hj : j ≠ k) :
      testOne k φ z (fun _ => unit j) = 0 := by
    rw [testOne_apply]
    simp [unit, EuclideanSpace.single_apply, hj, Ne.symm hj]
  rw [SC03.complexWedge₁_apply, Fintype.sum_eq_single k]
  · rw [hMain]
    fin_cases k <;>
      norm_num [neg_one_zsmul, neg_one_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_re] <;> ring
  · intro j hj
    rw [hOff j hj, zero_mul, smul_zero]

#print axioms testOne
#print axioms testOne_apply
#print axioms testOne_smooth
#print axioms testOne_support
#print axioms testOne_wedge

end Knot036.Coh
end
