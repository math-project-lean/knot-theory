import TransferGraph
import TailEntry
import WeightedMass
import SevenErrors
import TwoEndTests
import ChartGradient
import JetRepresentation
import Synthesis
import SectorFinitePart
import SlotMove
import CoarseDeriv036
import SquareBound
import SquareContinuous
import NaturalLine
import CoreArrow
import PostedInputs
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE09
import NativeSites036
import CalibratedInverse
import DeckCollapse
import FrameOutput
import OrderedPhysicalPair
import TargetPhysicalPair
import CovariantDeck036
import NativeBlend
import LocalChange
import PhysicalSlice
import SignedChart
import GridIsometry
import SaturatedSets
import LocalCoefficient
import SeriesSector
import SeriesDiagonal
import CoupledConjugate
import SpinProperties
import MetricSymbol
import RecoverParallel036
import SymbolTransport036
import TravelRay036
import AxisMoments036
import SheetPartition036
import P043WeightedCapCylinderMatching
import GlueSurface036
import P043WeightedCompactCapGeometry
import ActualSourcePieces036
import FamilyTurns036
import SheetFrame036
import SplitAction036
import SourceHue036
import ReferenceCount
import KadFrame
import ColourDirection
import LocalCurvature
import EraseColour
import BlockTwist
import OriginalTargetTail
import GermFrame036
import SpinValue036
import SpinTriangle036
import AxisPlane036
import AxisEnvelope036
import ActualResidual036
import CartanAngles036
import ColourModelAction036
import OrientationScalar036
import SelectedSign036
import RecoverAlternating
import SourcePosting
import TargetPosting
import AnchorCharts036
import WeightChart
import NativePairNorm
import PlainOff
import MixedPanel
import K036SourceInverse
import PanelAlgebra
import PulseTube
import CylinderTravelEscape
import WaveFamily
import IntegralIndex
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section

open Set Filter Function Manifold
open scoped Topology Manifold ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

local notation "I₄" => 𝓘(ℝ, Plane)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold I₄ ∞ X]

def fixed_change (e : PartialDiffeomorph I₄ I₄ Plane X ∞) (a : X) (z : Plane) : Plane :=
  e.symm ((extChartAt I₄ a).symm z)

theorem fixed_change_at (e : PartialDiffeomorph I₄ I₄ Plane X ∞) (a y : X)
    (hy : y ∈ (chartAt Plane a).source) (he : y ∈ e.target) :
    ContDiffAt ℝ ∞ (fixed_change e a) (extChartAt I₄ a y) ∧
      fderiv ℝ (fixed_change e a) (extChartAt I₄ a y) =
        (show TangentMat from mfderiv I₄ I₄ e.symm y).comp
          (TE09PhysicalNormal.chartDifferential (F := Plane) a y).inverse := by
  let χ := extChartAt I₄ a
  have hSource : y ∈ χ.source := by
    change y ∈ (extChartAt I₄ a).source
    rw [extChartAt_source]
    exact hy
  have hBase : χ.symm (χ y) = y := χ.left_inv hSource
  have hInv : ContMDiffAt I₄ I₄ ∞ (χ.symm : Plane → X) (χ y) :=
    (contMDiffOn_extChartAt_symm (I := I₄) (n := ∞) a).contMDiffAt
      ((isOpen_extChartAt_target (I := I₄) a).mem_nhds (χ.map_source hSource))
  have hE : ContMDiffAt I₄ I₄ ∞ (e.symm : X → Plane) y :=
    e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds he)
  have hSmooth : ContMDiffAt I₄ I₄ ∞ (fixed_change e a) (χ y) :=
    hE.comp_of_eq hInv hBase
  refine ⟨hSmooth.contDiffAt, ?_⟩
  have hMove : (show TangentMat from mfderiv I₄ I₄ e.symm (χ.symm (χ y))) =
      (show TangentMat from mfderiv I₄ I₄ e.symm y) :=
    congrArg (fun p : X => (show TangentMat from mfderiv I₄ I₄ e.symm p)) hBase
  have hBack : (TE09PhysicalNormal.chartDifferential (F := Plane) a y).inverse =
      (show TangentMat from mfderiv I₄ I₄ (χ.symm : Plane → X) (χ y)) :=
    TE09PhysicalNormal.chartDifferential_inverse (F := Plane) a y hy
  calc
    fderiv ℝ (fixed_change e a) (χ y) = mfderiv I₄ I₄ (fixed_change e a) (χ y) :=
      (mfderiv_eq_fderiv (f := fixed_change e a) (x := χ y)).symm
    _ = (show TangentMat from mfderiv I₄ I₄ e.symm (χ.symm (χ y))).comp
        (show TangentMat from mfderiv I₄ I₄ (χ.symm : Plane → X) (χ y)) :=
      mfderiv_comp_of_eq (hE.mdifferentiableAt (by simp)) (hInv.mdifferentiableAt (by simp)) hBase
    _ = _ := congrArg₂ (fun (A B : TangentMat) => A.comp B) hMove hBack.symm

theorem fixed_change_smooth (e : PartialDiffeomorph I₄ I₄ Plane X ∞) (a y : X)
    (hy : y ∈ (chartAt Plane a).source) (he : y ∈ e.target) :
    ContMDiffAt I₄ 𝓘(ℝ, TangentMat) ∞
      (fun z => (show TangentMat from mfderiv I₄ I₄ e.symm z).comp
        (TE09PhysicalNormal.chartDifferential (F := Plane) a z).inverse) y := by
  let χ := extChartAt I₄ a
  have hCoord : ContMDiffAt I₄ I₄ ∞ (χ : X → Plane) y :=
    (contMDiffOn_extChartAt (I := I₄) (n := ∞) (x := a)).contMDiffAt
      ((chartAt Plane a).open_source.mem_nhds hy)
  have hDeriv : ContDiffAt ℝ ∞ (fderiv ℝ (fixed_change e a)) (χ y) :=
    (fixed_change_at e a y hy he).1.fderiv_right (by simp)
  have hComp : ContMDiffAt I₄ 𝓘(ℝ, TangentMat) ∞
      (fun z => fderiv ℝ (fixed_change e a) (χ z)) y :=
    hDeriv.contMDiffAt.comp y hCoord
  apply hComp.congr_of_eventuallyEq
  filter_upwards [(chartAt Plane a).open_source.eventually_mem hy, e.open_target.eventually_mem he]
    with z hz hze
  exact (fixed_change_at e a z hz hze).2.symm

#print axioms fixed_change
#print axioms fixed_change_at
#print axioms fixed_change_smooth

end Knot036.Chart
end
