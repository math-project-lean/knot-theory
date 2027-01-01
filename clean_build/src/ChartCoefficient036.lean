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

local notation "I₄" => 𝓘(ℝ,Plane)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold I₄ ∞ X]

theorem chart_invertible (a y : X) (h : y ∈ (chartAt Plane a).source) :
    Function.Bijective (chartDifferential (F := Plane) a y).inverse := by
  have hy : y ∈ (extChartAt I₄ a).source := by simpa only [extChartAt_source] using h
  have ht : (chartDifferential (F := Plane) a y).IsInvertible :=
    isInvertible_mfderiv_extChartAt (I := I₄) hy
  exact ht.inverse.bijective

theorem coefficient_continuous (O : SmoothOrientation (n := 4) X) (a : X) :
    ContinuousAt (fun y : X => O.topForm y (fun i =>
      (chartDifferential (F := Plane) a y).inverse (unit i))) a := by
  let e := extChartAt I₄ a
  let F (z : Plane) : ℝ := O.topForm (e.symm z) (chartFrame a z)
  have hOn : ContinuousOn F e.target := (O.coefficients_smooth a).continuousOn
  have hCont : ContinuousAt F (e a) := hOn.continuousAt (extChartAt_target_mem_nhds (I := I₄) a)
  have hSource : ∀ᶠ y in 𝓝 a, y ∈ e.source := extChartAt_source_mem_nhds (I := I₄) a
  refine (hCont.comp (continuousAt_extChartAt (I := I₄) a)).congr_of_eventuallyEq ?_
  filter_upwards [hSource] with y hy
  have hy' : y ∈ (chartAt Plane a).source := by simpa only [e, extChartAt_source] using hy
  have hFrame : (fun i => (chartDifferential (F := Plane) a y).inverse (unit i)) =
      chartFrame a (e y) := by
    funext i
    rw [chartDifferential_inverse (F := Plane) a y hy'] <;>
      simp only [chartFrame, unit, EuclideanSpace.basisFun_apply] <;> rfl
  exact congrArg₂ (fun (q : X) (v : Fin 4 → Plane) => O.topForm q v)
    (e.left_inv hy).symm hFrame

theorem coefficient_nonzero (O : SmoothOrientation (n := 4) X) (a : X) :
    O.topForm a (fun i => (chartDifferential (F := Plane) a a).inverse (unit i)) ≠ 0 := by
  let L := (chartDifferential (F := Plane) a a).inverse
  have hL : Function.Bijective L := chart_invertible a a (mem_chart_source Plane a)
  let e : Plane ≃ₗ[ℝ] Plane := LinearEquiv.ofBijective L.toLinearMap hL
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map e
  have hBasis : (⇑b : Fin 4 → Plane) = fun i => L (unit i) := by
    funext i
    rw [show b i = e ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i) from
      Module.Basis.map_apply _ _ _]
    change L ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i) = L (unit i)
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, unit]
  intro hZero
  have hEval : (O.topForm a).toAlternatingMap b = 0 := by
    change O.topForm a (⇑b) = 0
    rw [hBasis]
    exact hZero
  have hTop := AlternatingMap.eq_smul_basis_det b (O.topForm a).toAlternatingMap
  have hAlt : (O.topForm a).toAlternatingMap = 0 := by
    exact ((O.topForm a).toAlternatingMap.map_basis_eq_zero_iff b).mp hEval
  apply O.nonvanishing a
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  exact hAlt

#print axioms chart_invertible
#print axioms coefficient_continuous
#print axioms coefficient_nonzero

end Knot036.Chart
