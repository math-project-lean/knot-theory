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
import SpinTransition036
import RecoverParallel036
import SymbolTransport036
import TravelRay036
import AxisMoments036
import SheetPartition036
import P043WeightedCapCylinderMatching
import PositiveZero036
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
import AxisBlocks036
import PhaseGauge036
import RecoverAlternating
import RegularizedBoundary036
import SourcePosting
import TargetPosting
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

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter Topology Manifold
open scoped Manifold ContDiff BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306

local instance : NormedAddCommGroup TE09.Plane := inferInstanceAs (NormedAddCommGroup Axis2)
local instance : NormedSpace ℝ TE09.Plane := inferInstanceAs (NormedSpace ℝ Axis2)
local instance : FiniteDimensional ℝ TE09.Plane := inferInstanceAs (FiniteDimensional ℝ Axis2)
local instance : CompleteSpace TE09.Plane := inferInstanceAs (CompleteSpace Axis2)

local notation "I₀" => 𝓘(ℝ, TE09.Plane)
local notation "I₂" => 𝓘(ℝ, Axis2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace TE09.Plane M]
  [IsManifold I₀ ∞ M]

def tag_back (k : TE09.SmoothBaseChart M) (y : M) : Axis2 ≃L[ℝ] Axis2 :=
  (k.tangentFrame y).symm

private theorem tag_chart_smooth (k : TE09.SmoothBaseChart M) (y : M) (hy : y ∈ k.val.source) :
    let a : OpenPartialHomeomorph M Axis2 := k.val
    ContMDiffAt I₂ I₀ ∞ (a.symm : Axis2 → M) (a y) := by
  have hk : k.val ∈ IsManifold.maximalAtlas I₀ ∞ M := k.tangentChart.base_smooth
  have hs := contMDiffAt_symm_of_mem_maximalAtlas (I := I₀) (e := k.val) hk (k.val.map_source hy)
  exact hs

theorem tag_derivative (k : TE09.SmoothBaseChart M) (W : M → Axis2) (y : M)
    (hy : y ∈ k.val.source) (hW : ContMDiffAt I₀ I₂ ∞ W y) (z : Axis2) :
    let a : OpenPartialHomeomorph M Axis2 := k.val
    fderiv ℝ (W ∘ a.symm) (a y) z =
      mfderiv I₀ I₂ W y (tag_back k y z) := by
  let a : OpenPartialHomeomorph M Axis2 := k.val
  have hInv := tag_chart_smooth k y hy
  have hBase : a.symm (a y) = y := a.left_inv hy
  let v := mfderiv I₂ I₀ (a.symm : Axis2 → M) (a y) z
  have hStd : mfderiv I₂ I₂ (W ∘ (a.symm : Axis2 → M)) (a y) z =
      fderiv ℝ (W ∘ (a.symm : Axis2 → M)) (a y) z :=
    DFunLike.congr_fun
      (mfderiv_eq_fderiv (f := W ∘ (a.symm : Axis2 → M)) (x := a y)) z
  have hChain : mfderiv I₂ I₂ (W ∘ (a.symm : Axis2 → M)) (a y) z =
      mfderiv I₀ I₂ W (a.symm (a y)) v :=
    DFunLike.congr_fun
      (mfderiv_comp_of_eq (hW.mdifferentiableAt (by simp))
        (hInv.mdifferentiableAt (by simp)) hBase) z
  have hMove : mfderiv I₀ I₂ W (a.symm (a y)) v = mfderiv I₀ I₂ W y v :=
    congrArg (fun p : M => (show Axis2 from mfderiv I₀ I₂ W p v)) hBase
  have hFrame : tag_back k y z = v :=
    congrArg (fun L : TE09.Plane →L[ℝ] TangentSpace I₀ y => (show Axis2 →L[ℝ] Axis2 from L) z) (k.tangentFrame_symm_eq hy)
  exact hStd.symm.trans
    (hChain.trans (hMove.trans (congrArg (fun w => mfderiv I₀ I₂ W y w) hFrame.symm)))

theorem tag_inverse (k : TE09.SmoothBaseChart M) (W : M → Axis2) (y : M)
    (hy : y ∈ k.val.source) (hW : ContMDiffAt I₀ I₂ ∞ W y)
    (hi : Function.Bijective (mfderiv I₀ I₂ W y)) :
    let a : OpenPartialHomeomorph M Axis2 := k.val
    ContDiffAt ℝ ∞ (W ∘ a.symm) (a y) ∧
      Function.Bijective (fderiv ℝ (W ∘ a.symm) (a y)) := by
  let a : OpenPartialHomeomorph M Axis2 := k.val
  have hBase : a.symm (a y) = y := a.left_inv hy
  have hSmooth : ContMDiffAt I₂ I₂ ∞ (W ∘ (a.symm : Axis2 → M)) (a y) :=
    hW.comp_of_eq (tag_chart_smooth k y hy) hBase
  have hRead : (⇑(fderiv ℝ (W ∘ (a.symm : Axis2 → M)) (a y)) : Axis2 → Axis2) =
      (fun z => mfderiv I₀ I₂ W y (tag_back k y z)) := by
    funext z
    exact tag_derivative k W y hy hW z
  have hBij : Function.Bijective (fun z : Axis2 => mfderiv I₀ I₂ W y (tag_back k y z)) :=
    hi.comp (tag_back k y).bijective
  exact ⟨hSmooth.contDiffAt, hRead.symm ▸ hBij⟩

#print axioms tag_back
#print axioms tag_derivative
#print axioms tag_inverse

end Knot036.Chart

end

