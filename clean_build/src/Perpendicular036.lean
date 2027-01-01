import FiniteBranch036
import ChartProductDet036
import ZeroPatch036
import ScaledDerivative036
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
import P040SigmaTE12Call
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT03
import P032TE05SurfaceReadback
import P032TE05CupReadback
import P032TE08CupBasisReceiver
import P032TE06OriginalPositiveProduct
import CutAtlas036
import KernelCount036
import RestoreCore036
import PointPDE036
import ScalarDescent036
import ScalarGradient036
import LineField036
import InnerTrace036
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT07
import PairSign036
import SmoothHarmonic036
import TraceMetric036
import TraceDensity036
import SplittingColumns036
import ChartConeLift036
import FlatTargetPosting036
import FlatSourcePosting036
import FlatPostedDerivative036
import Helmholtz036
import P040NE02SignedCount
import NativeGradient
import RadialPositive
import RadialMetric
import ZeroTags036
import CapGMatch
import PartialZero
import EndZone
import ReverseMatched
import SelectedOutput
import SectionCoordinates036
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
import CenterDerivative036
import CapCoefficients
import AllRanks
import PhysicalQuadrant
import PhysicalCapEnergy
import FixedInverse036
import EndRawFirst
import AddedStar
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 335000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false

namespace Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace
open Knot036.Chart Knot036.Trivial Knot036.Forms OX07
open GG29Construction

universe u v

open P036OriginalTargetDensity P043NativeChannelCores P043ChannelMeasureTransport
variable (D : OriginalNativeAnalyticChannel.{u,v})
local notation "A" => D.atlas
local notation "C" => D.colour
local notation "Core0" => ActualNativeCores.Scalar (A) (C) D.adjoint (D.ordered 0)
local notation "Ins" => targetInsertionLinear D 0
local notation "Q₀" => zeroTwo D

theorem target_perp (t : D.TargetCore) (f : Core0) :
    inner ℝ ((Ins) t) ((Ins) ((Q₀) f)) =
    inner ℝ ((Ins) ((Q₀) t.1)) ((Ins) ((Q₀) f)) := by
  let s : D.TargetCore := (0,t.2)
  let a := (Q₀) f
  have hs : ∀ y, targetEnergy D 0 (s+a) y = targetEnergy D 0 (s+(Q₀) (-f)) y := by
    intro y
    obtain ⟨i,z,hz,rfl⟩ := (A).covers y
    rw [Knot036.Cutoff.target_zero_energy D (s+a) i z hz,Knot036.Cutoff.target_zero_energy D (s+(Q₀) (-f)) i z hz]
    have h1 : (s+a).1 = f := zero_add _
    have h2 : (s+(Q₀) (-f)).1 = -f := zero_add _
    have h3 : (s+a).2 = t.2 := add_zero _
    have h4 : (s+(Q₀) (-f)).2 = t.2 := add_zero _
    rw [h1,h2,h3,h4]
    change ‖f.val i z Fin.elim0‖ ^ 2 + _ = ‖-f.val i z Fin.elim0‖ ^ 2 + _
    rw [norm_neg]
  have heq : ‖(Ins) s + (Ins) a‖ ^ 2 = ‖(Ins) s - (Ins) a‖ ^ 2 := by
    have he : (Ins) s - (Ins) a = (Ins) (s + (Q₀) (-f)) := by
      rw [map_add,sub_eq_add_neg]
      exact congrArg (fun q => (Ins) s + q) (map_neg ((Ins).comp (Q₀)) f).symm
    rw [he, ← map_add]
    exact (target_norm_sq_integral D 0 (s+a)).trans
      ((congrArg (fun g => ∫ y, g y ∂D.measure) (funext hs)).trans
      (target_norm_sq_integral D 0 (s+(Q₀) (-f))).symm)
  rw [norm_add_sq_real,norm_sub_sq_real] at heq
  have hp : inner ℝ ((Ins) s) ((Ins) a) = 0 := by linarith
  have ht : (Q₀) t.1 + s = t := Prod.ext (add_zero _) (zero_add _)
  calc
    _ = inner ℝ ((Ins) ((Q₀) t.1 + s)) ((Ins) a) := by rw [ht]
    _ = _ := by rw [map_add,inner_add_left,hp,add_zero]

#print axioms target_perp
end Knot036.Coh
end
