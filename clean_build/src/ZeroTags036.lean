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
set_option maxHeartbeats 2400000

open Set Filter Topology Manifold
open scoped Manifold ContDiff BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306

local instance : NormedAddCommGroup TE09.Plane := inferInstanceAs (NormedAddCommGroup Axis2)
local instance : NormedSpace ℝ TE09.Plane := inferInstanceAs (NormedSpace ℝ Axis2)
local instance : FiniteDimensional ℝ TE09.Plane := inferInstanceAs (FiniteDimensional ℝ Axis2)
local instance : CompleteSpace TE09.Plane := inferInstanceAs (CompleteSpace Axis2)


variable {M : Type*} [TopologicalSpace M] [ChartedSpace TE09.Plane M]
  [IsManifold 𝓘(ℝ,TE09.Plane) ∞ M] [hT2 : T2Space M] [hCompact : CompactSpace M]
  {E : M → Type*} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
  {A : TE09.OrientedBundleAtlas E}

def sectionSign (D : TE09Data A) (y : M) : ℝ := by
  classical
  exact if h : y ∈ D.Z then
    (if 0 < (D.verticalDerivative ⟨y,h⟩).det then 1 else -1) else 0

include hT2 hCompact in
theorem tag_read (D : TE09Data A) (y : M) (i : A.Index) (hi : y ∈ (A.chart i).base.source) :
    let G : Axis2 → Axis2 := (A.chart i).coefficient D.sectionValue
    let u : Axis2 := (A.chart i).base.toPartialEquiv.toFun y
    ContDiffAt ℝ ∞ G u ∧ (G u = 0 ↔ y ∈ D.zeros) ∧
      (G u = 0 → Function.Bijective (fderiv ℝ G u) ∧ jacSign G u = sectionSign D y) := by
  let G : Axis2 → Axis2 := (A.chart i).coefficient D.sectionValue
  let u : Axis2 := (A.chart i).base.toPartialEquiv.toFun y
  have hSmooth : ∀ j : A.Index,
      ContDiffOn ℝ ∞ ((A.chart j).coefficient D.sectionValue) (A.chart j).base.target := D.smooth
  have hG : ContDiffAt ℝ ∞ G u :=
    (hSmooth i).contDiffAt ((A.chart i).base.open_target.mem_nhds ((A.chart i).base.map_source hi))
  have hValue : G u = (A.chart i).frame y (D.sectionValue y) :=
    (A.chart i).coefficient_at D.sectionValue hi
  have hZero : G u = 0 ↔ D.sectionValue y = 0 := by
    rw [hValue]
    constructor
    · intro hz
      exact ((A.chart i).frame y).injective (hz.trans (map_zero ((A.chart i).frame y)).symm)
    · intro hz
      rw [hz, map_zero]
  refine ⟨hG, hZero.trans (D.mem_zeros y).symm, ?_⟩
  intro hz
  have hSec := hZero.mp hz
  have hZ : y ∈ D.Z := (D.mem_Z y).mpr hSec
  let z : ↥D.Z := ⟨y,hZ⟩
  have hReg : ∀ (j : A.Index), ∀ v ∈ (Set.univ : Set M),
      v ∈ (A.chart j).base.source → D.sectionValue v = 0 →
        Function.Bijective (fderiv ℝ ((A.chart j).coefficient D.sectionValue) ((A.chart j).base.toPartialEquiv.toFun v)) :=
    D.transverse
  refine ⟨hReg i y (mem_univ y) hi hSec, ?_⟩
  have hSign : SignType.sign (D.verticalDerivative z).det =
      SignType.sign (fderiv ℝ G u).det :=
    D.derivative_sign_independent z i hi
  have hPos : 0 < (fderiv ℝ G u).det ↔ 0 < (D.verticalDerivative z).det := by
    calc
      _ ↔ SignType.sign (fderiv ℝ G u).det = 1 := sign_eq_one_iff.symm
      _ ↔ SignType.sign (D.verticalDerivative z).det = 1 := by rw [hSign]
      _ ↔ _ := sign_eq_one_iff
  have hSection : sectionSign D y = (if 0 < (D.verticalDerivative z).det then 1 else -1) := by
    simp only [sectionSign, dif_pos hZ, z]
  rw [hSection]
  change jacSign G u = _
  unfold jacSign
  rw [if_congr hPos rfl rfl]

include hT2 hCompact in
theorem section_index (D : TE09Data A) :
    letI : Fintype ↥D.Z := D.finite_zeros.fintype
    (∑ y ∈ D.zeros, sectionSign D y) =
      ∑ z : ↥D.Z, (if 0 < (D.verticalDerivative z).det then (1 : ℝ) else -1) := by
  classical
  letI : Fintype ↥D.Z := D.finite_zeros.fintype
  have hMem (y : M) : y ∈ D.zeros ↔ y ∈ D.Z :=
    (D.mem_zeros y).trans (D.mem_Z y).symm
  let e : ↥D.zeros ≃ ↥D.Z :=
    { toFun := fun y => ⟨y.val, (hMem y.val).mp y.property⟩
      invFun := fun z => ⟨z.val, (hMem z.val).mpr z.property⟩
      left_inv := fun y => Subtype.ext rfl
      right_inv := fun z => Subtype.ext rfl }
  calc
    _ = ∑ y : ↥D.zeros, sectionSign D y := (Finset.sum_finset_coe (sectionSign D) D.zeros).symm
    _ = _ := Fintype.sum_equiv e _ _ (fun y => by
      have hy : y.val ∈ D.Z := (hMem y.val).mp y.property
      simp only [sectionSign, dif_pos hy, e] <;> rfl)

#print axioms sectionSign
#print axioms tag_read
#print axioms section_index

end Knot036.Chart
