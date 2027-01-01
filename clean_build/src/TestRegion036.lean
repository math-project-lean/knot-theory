import OrientationTest036
import NativeGradient
import RadialPositive
import RadialMetric
import CapGMatch
import PartialZero
import EndZone
import ReverseMatched
import SelectedOutput
import ChartCoefficient036
import OutgoingPosting
import FullEndStar
import NativePack
import ReadOperator
import IncomingPosting
import RegularDetection
import RegularEndExtension
import ZeroEnergy
import DualOnCover
import CylinderHodgeInverse
import PhysicalTrace
import OrdinaryFirst
import CylinderRanks
import AddedFirst
import CapCoefficients
import AllRanks
import PhysicalQuadrant
import PhysicalCapEnergy
import FixedInverse036
import EndRawFirst
import AddedStar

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
open KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09PhysicalNormal

local notation "I₄" => 𝓘(ℝ, Plane)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold I₄ ∞ X]

theorem frame_test_local (O : SmoothOrientation (n := 4) X)
    (e : PartialDiffeomorph I₄ I₄ Plane X ∞) (a : X) (ha : a ∈ e.target) :
    ∀ᶠ z in 𝓝 a, frameTest (O.topForm z) (show TangentMat from mfderiv I₄ I₄ e.symm z)
      ↔ frameTest (O.topForm a) (show TangentMat from mfderiv I₄ I₄ e.symm a) := by
  let L (z : X) : TangentMat := (chartDifferential (F := Plane) a z).inverse
  let D (z : X) : TangentMat := mfderiv I₄ I₄ e.symm z
  let M (z : X) : TangentMat := (D z).comp (L z)
  let coefficient (z : X) : ℝ := O.topForm z (fun i => L z (unit i))
  let score (z : X) : ℝ := coefficient z * (M z).det
  have haChart : a ∈ (chartAt Plane a).source := mem_chart_source Plane a
  have hL : Function.Bijective (L a) := chart_invertible a a haChart
  have hD : Function.Bijective (D a) := coarse_deriv_bijective e a ha
  have hM : Function.Bijective (M a) := hD.comp hL
  have hDet : (M a).det ≠ 0 :=
    (LinearEquiv.ofBijective (M a).toLinearMap hM).isUnit_det'.ne_zero
  have hMatrix : ContinuousAt M a := (fixed_change_smooth e a a haChart ha).continuousAt
  have hDetContinuous : ContinuousAt (fun z => (M z).det) a :=
    ContinuousLinearMap.continuous_det.continuousAt.comp hMatrix
  have hCoefficient : ContinuousAt coefficient a := coefficient_continuous O a
  have hScore : ContinuousAt score a := hCoefficient.mul hDetContinuous
  have hNonzero : score a ≠ 0 := mul_ne_zero (coefficient_nonzero O a) hDet
  have hSign : ∀ᶠ z in 𝓝 a, (0 < score z ↔ 0 < score a) := by
    rcases lt_or_gt_of_ne hNonzero with hneg | hpos
    · have hnear : ∀ᶠ z in 𝓝 a, score z ∈ Iio (0 : ℝ) :=
        hScore.tendsto.eventually (isOpen_Iio.eventually_mem hneg)
      filter_upwards [hnear] with z hz
      have hz' : score z < 0 := hz
      exact iff_of_false (not_lt_of_ge hz'.le) (not_lt_of_ge hneg.le)
    · have hnear : ∀ᶠ z in 𝓝 a, score z ∈ Ioi (0 : ℝ) :=
        hScore.tendsto.eventually (isOpen_Ioi.eventually_mem hpos)
      filter_upwards [hnear] with z hz
      exact iff_of_true hz hpos
  have hBase : frameTest (O.topForm a) (D a) ↔ 0 < score a :=
    frame_test_iff (O.topForm a) (D a) (L a) hL
  filter_upwards [(chartAt Plane a).open_source.eventually_mem haChart, hSign] with z hz hs
  have hzTest : frameTest (O.topForm z) (D z) ↔ 0 < score z :=
    frame_test_iff (O.topForm z) (D z) (L z) (chart_invertible a z hz)
  exact hzTest.trans (hs.trans hBase.symm)

#print axioms frame_test_local

end Knot036.Chart

end
