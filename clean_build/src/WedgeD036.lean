import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import SliceGreen036
import CoordinateSymbol
import AddedMove
import AlignNorm036
import CapColour036
import CorrectedDet036
import CapGram036
import SupportedDeck036
import SignedGerm036
import CapExtension036
import InteriorPoint036
import SheetNeighbors036
import NegativeEither036
import AdjacentSign036
import NorthFrame036
import ClosedCoreDiagonal
import PeriodExact036
import PeriodSum036
import OrderedSlope036
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
import ChainSupport036
import ConeRegularSite036
import SurfaceMarks036
import TopAdditive036
import FinitePositive036
import CoherentSign036
import LiftIndependence036
import SmallPrism036
import PrismAffine036
import VolumeWitness036
import TestDensity036
import PairRepresentative036
import SquareRead036
import SheetOrigin036
import ReadSupport036
import SegmentEdge036
import LegGeometry036
import PolarSlide036
import TestStokes036
import NativeDifferential036
import PolePairs036
import NativeStokes036
import GaussDegree036
import ComplexForm036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

theorem wedge1_coord (a : NForm M 1) (b : NForm M k) (c : Patch M) :
    coord c (wedge1 a b).val =
      fun z => SC03.complexWedge₁ k (coord c a.val z) (coord c b.val z) :=
  funext fun z => raw_wedge1_face a b _ z

theorem wedge1_closed (a : NForm M 1) (b : NForm M 2) (hb : dForm b = 0) :
    dForm (wedge1 a b) = wedge22 (dForm a) b := by
  apply Subtype.ext
  apply coord_ext (mainPatch (M:=M)) (fun p => ⟨p,mem_chart_source _ _⟩)
  intro i z hz
  let c := mainPatch i
  change coord c _ z = coord c _ z
  have h : extDeriv (coord c b.val) z = 0 := by
    rw [← coord_d _ _ _ hz,hb]
    exact ContinuousAlternatingMap.ext fun _ => rfl
  have hw := SC03.localWedgeLeibniz₁₂ _ _ c.target z
    (coord_smooth a c) (coord_smooth b c) hz (c.open_target.uniqueDiffOn z hz)
  simp only [extDerivWithin,fderivWithin_of_isOpen c.open_target hz] at hw
  rw [coord_d _ _ _ hz,wedge22_coord,coord_d _ _ _ hz,wedge1_coord]
  have he : SC03.complexWedge₁ 3 (coord c a.val z) (extDeriv (coord c b.val) z) = 0 := by
    rw [h]
    apply ContinuousAlternatingMap.ext
    intro u
    simp [SC03.complexWedge₁_apply]
  rw [← sub_zero (SC03.complexWedge₂₂ _ _),← he]
  exact hw

theorem wedge1_support (a : NForm M 1) (b : NForm M k) :
    supportF (wedge1 a b) ⊆ supportF a := by
  refine closure_minimal (fun p hp => Classical.byContradiction fun hx => hp ?_) isClosed_closure
  letI : NormedAddCommGroup (TangentSpace (eu) p) := inferInstanceAs (NormedAddCommGroup Plane)
  letI : NormedSpace ℝ (TangentSpace (eu) p) := inferInstanceAs (NormedSpace ℝ Plane)
  change SC03.complexWedge₁ k (a.val p) (b.val p) = 0
  rw [zero_outside a hx]
  apply ContinuousAlternatingMap.ext
  intro v
  simp [SC03.complexWedge₁_apply]

#print axioms wedge1_coord
#print axioms wedge1_closed
#print axioms wedge1_support
end Knot036.Tail
end
