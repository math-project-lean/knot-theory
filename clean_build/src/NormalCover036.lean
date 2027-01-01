import ChartPropagation036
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
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08OriginalSigmaEveryComponentSeed
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08IncomingPlanePhysicalOrientation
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
import PlaneClass036
import RestrictedAxis036
import NativeRotation036
import SplitDerivatives036
import SpinTurns036
import RecoverAlternating
import CoarseParity036
import SourcePosting
import TargetPosting
import ConeChange036
import FiniteCoordinates036
import WeightChart
import NativePairNorm
import CoarseGerm036
import PhasePower036
import PlainOff
import SiteAnchor036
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
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "A" => w.Q.D7.native
open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

open Gaussian
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 SourceActualTwoCapDivisor001




open Manifold
open scoped Manifold
open GP031050
local notation "I₄" => 𝓘(ℝ,Plane)
local notation "I₂" => 𝓘(ℝ,Axis2)
local notation "X₀" => ActualTwoCapAttachment x d S.completion
local notation "Σx" => OriginalSigma x d S.completion
local instance : ChartedSpace Plane (X₀) := GP031066SharedAtlas.actualPieceChartedSpace x d S.completion
local instance : IsManifold I₄ ∞ (X₀) := by
  k036_done GP031046.actual_original_ordinary_manifold x d n S
local instance : ChartedSpace Axis2 (Σx) := originalSigmaChartedSpace x d S.completion
local instance : IsManifold I₂ ∞ (Σx) := (GP031067.actual_closed_surface_law x d n S).2.1
local instance : CompactSpace (Σx) := (GP031067.actual_closed_surface_law x d n S).1

local notation "Nat0" => TE09ActualNormal.normalAtlas x d n S hn w.Q.D7

local instance : T2Space (Σx) := inferInstanceAs (T2Space ↥(GP031045Divisor.quotientPhysicalDivisor x d S.completion))
local instance : NormedAddCommGroup TE09.Plane := inferInstanceAs (NormedAddCommGroup Axis2)
local instance : NormedSpace ℝ TE09.Plane := inferInstanceAs (NormedSpace ℝ Axis2)
local instance : FiniteDimensional ℝ TE09.Plane := inferInstanceAs (FiniteDimensional ℝ Axis2)
local instance : CompleteSpace TE09.Plane := inferInstanceAs (CompleteSpace Axis2)

local instance : ChartedSpace TE09.Plane (Σx) := originalSigmaChartedSpace x d S.completion
local instance : IsManifold 𝓘(ℝ,TE09.Plane) ∞ (Σx) := (GP031067.actual_closed_surface_law x d n S).2.1
local instance (s : Σx) : AddCommGroup (GP041070.physicalNormalFiber x d n S s) :=
  inferInstanceAs (AddCommGroup (Plane ⧸ GP031067Consumer.actualTangentPlane x d n S s))
local instance (s : Σx) : Module ℝ (GP041070.physicalNormalFiber x d n S s) :=
  inferInstanceAs (Module ℝ (Plane ⧸ GP031067Consumer.actualTangentPlane x d n S s))


open TE09PhysicalNormal TE09NormalDensity GP041070 GP041071 GP041072 GP041073 GP031059
open Geometry.GP01
local notation "G₃" => GP03.actual x d n S hn w.Q.D7
local notation "L₀" => actualFrameCover x d n S hn w.Q.D7 (G₃)
local notation "Xf" => actualNormalForm x d n S hn w.Q.D7 (G₃)
local notation "Of" => actualSurfaceOrientation x d n S hn w.Q.D7 (G₃)
local notation "Pn" => physicalNormalProjection x d n S

local notation "Nc" => TE09.positiveBaseAtlas (Of)
local notation "hcont" => actualFrameCover_volume_continuous x d n S hn w.Q.D7 (G₃)

theorem normal_coordinates (j : (Nat0).Index) :
    ∃ z : Σx, ∃ Q : Axis2 →L[ℝ] Plane,
      ∀ y ∈ ((Nat0).chart j).base.source,
        y.val ∈ (chartAt Plane z.val).source ∧
        ∀ v, (((Nat0).chart j).frame y).symm v =
          (Pn) y ((chartDifferential (F := Plane) z.val y.val).inverse (Q v)) := by
  change (Nc).Index × (Σx) × Bool at j
  rcases j with ⟨i,z,b⟩
  let J : (Nat0).Index := ⟨i,z,b⟩
  let p := actualNormalPatch x d n S hn w.Q.D7 (G₃) z
  let R : Axis2 ≃L[ℝ] Axis2 := TE09.LocalFrame.correction b
  let Q : Axis2 →L[ℝ] Plane := (actualConstantComplement x d n S hn w.Q.D7 (G₃) z).comp
    R.symm.toContinuousLinearMap
  refine ⟨z,Q,?_⟩
  intro y hy
  have hs : y ∈ ((L₀).signedChart (Xf) (hcont) (Nc) i z b).base.source := hy
  rw [TE09.SmoothFrameCover.signedChart_source] at hs
  have hp : y ∈ p.source := (L₀).signedSource_subset (Xf) z b hs.2
  refine ⟨hp.1.2,?_⟩
  intro v
  k036_done p.frame_symm y hp (R.symm v)
#print axioms normal_coordinates
end Knot036.Chart
end
