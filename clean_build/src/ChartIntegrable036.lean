import ScalarBound036
import SmoothSplit036
import TwoSupport036
import GradientSquare036
import SixResidual036
import DiffMultiply036
import CapRetract036
import SectorLift036
import ExtendClosed036
import SigmaCap036
import EntryCharts036
import ExitAct036
import OneBasis036
import EnergyBook036
import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import TrivialKernel036
import SlidePoint036
import SignedWedge036
import AngularLocations036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import OneTest036
import SurfaceJoin036
import CapColour036
import SectionPath036
import ClassEquivalence036
import ClockNormalization036
import ComposeGerms036
import ProjectedWedge036
import NativeChain036
import SurfaceRep036
import TestCoefficient036
import RawSquare036
import RawTest036
import TopPatch036
import TwoThom036
import OriginShift036
import ModelPairing036
import TwoLinearAction036
import PolarLifting036
import CrossInduction036
import CastTwo036
import FrameMarked036
import AngularLeg036
import UnitCup036
import ChartRay036
import ChartDivergence036
import StereoSlope036
import ExceptionalMatrix036
import RealTopCup036
import RationalAW036
import BallAngles036
import RatKronecker036
import ChannelLaws036
import LocalOrthogonal036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Knot036.Tail

open Set Function MeasureTheory Topology
open scoped ContDiff Topology
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306

/-- A continuous function on an open chart is integrable there if it
vanishes off a compact subset of the chart. -/
theorem interior_integrable (U : Set Plane) (hu : IsOpen U) (f : Plane → ℝ)
    (hf : ContinuousOn f U) (K : Set Plane) (hk : IsCompact K) (hs : K ⊆ U)
    (he : ∀ z ∈ U, z ∉ K → f z = 0) : IntegrableOn f U := by
  classical
  have hK : IntegrableOn f K := (hf.mono hs).integrableOn_compact hk
  have hi : Integrable (K.indicator f) := hK.integrable_indicator hk.measurableSet
  refine hi.integrableOn.congr_fun ?_ hu.measurableSet
  intro z hz
  by_cases hzk : z ∈ K
  · exact indicator_of_mem hzk _
  · rw [indicator_of_notMem hzk, he z hz hzk]

/-- The wedge coefficient is continuous on the chart and vanishes there
off the compact support of the test one-form. -/
theorem wedge_integrable (U : Set Plane) (hu : IsOpen U) (α : Plane → PE 1)
    (β : Plane → PE 2) (ha : ContDiff ℝ ∞ α) (hb : ContDiffOn ℝ ∞ β U)
    (hk : HasCompactSupport α) (hs : tsupport α ⊆ U) :
    IntegrableOn (fun z => (SC03.complexWedge₂₂ (extDerivWithin α U z) (β z) unit).re) U := by
  let Λ := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ Plane ℂ
  have hd : ContDiffOn ℝ ∞ (extDerivWithin α U) U := by
    have hD : ContDiffOn ℝ ∞ (Λ ∘ fderiv ℝ α) U :=
      Λ.contDiff.comp_contDiffOn (ha.contDiffOn.fderiv_of_isOpen (m := ∞) hu (by simp))
    exact hD.congr fun z hz => Knot036.Forms.d_open hu hz α
  have hf : ContinuousOn
      (fun z => (SC03.complexWedge₂₂ (extDerivWithin α U z) (β z) unit).re) U :=
    Complex.continuous_re.comp_continuousOn
      ((SC03.complexWedge₂₂_smooth hd hb).continuousOn.eval_const unit)
  refine interior_integrable U hu _ hf (tsupport α) hk hs ?_
  intro z hz hn
  have hzero : extDerivWithin α U z = 0 := by
    rw [Knot036.Forms.d_open hu hz α]
    change Λ (fderiv ℝ α z) = 0
    rw [fderiv_of_notMem_tsupport ℝ hn, map_zero]
  simp [hzero, SC03.complexWedge₂₂_apply]

#print axioms interior_integrable
#print axioms wedge_integrable

end Knot036.Tail
