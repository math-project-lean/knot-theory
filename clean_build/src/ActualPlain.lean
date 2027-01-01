import K036ExplicitApplication
import P043OriginalProductOrders
import NeckBinding
import PhysicalReverse
import SevenErrors
import WeightedMass
import PhysicalQuadrant
import OutgoingMassRead
import OutgoingMass
import IncomingMass
import CapMassProduct
import RetainedMassRead
import RetainedMass
import RetainedMassProduct
import PhysicalSeven
import JetOutput
import OriginalProjection
import OriginalPhysicalProjection
import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import MetricSymbol
import ZeroEnergy
import PointGap
import K036GapIncoming
import K036GapOutgoing
import PhysicalEnergyLaw
import ProjectionMove
import ChartGradient
import NativeGradient
import PhysicalGradient
import PointSymbol
import PhysicalControls
import FullEndStar
import PhysicalTrace
import ProjectedTransfer
import RawProjection
import PullOne
import NaturalLine
import RegularCut
import CutBySlots
import CoreArrow
import CapClosedIntegral
import CapSelectedZero
import AddedFirst
import AddedWeight
import AddedStar
import SlotSymbol
import AddedData
import SlotLift
import AddedMove
import AddedBridge
import AddedRaw
import OrdinaryFirst
import OrdinaryRegion
import OrdinarySlots
import OrdinaryStarRead
import OrdinaryProjected
import OrdinarySymbol
import RetainedClosedIntegral
import RetainedClosedOutside
import RetainedClosedGap
import EndActiveWeight
import EndSlots
import EndZone
import RetainedEndIntegral
import CapCylinderIntegral
import CapGMatch
import RegularEndExtension
import EndRawFirst
import EndHodgeRead
import IncomingWeighted
import IncomingProjected
import IncomingEndpointSymbol
import IncomingEndGap
import OutgoingWeighted
import OutgoingProjected
import OutgoingEndpointSymbol
import OutgoingEndGap
import OutsideRule
import CapClosedOutside
import JetGap
import CutNaturality
import FlatSymbol
import FlatSlots
import AddedFlat
import AddedCapsRead
import CapCoefficients
import IncomingReadPair
import PhysicalCapEnergy
import IncomingCentre
import IncomingClosedSymbol
import IncomingClosedGap
import MatchedCapCharts
import CapSourceRead
import ScatterRead
import OutgoingScatter
import OutgoingField
import OutgoingReadPair
import OutgoingCentre
import OutgoingZone
import OutgoingWindow
import OutgoingClosedSymbol
import OutgoingClosedGap
import IncomingScatter
import IncomingPosting
import RadialPositive
import RadialMetric
import IncomingZone
import SlotMove
import IncomingSlots
import IncomingPoint
import CapGapOutside
import IncomingCapGap
import OutgoingPosting
import OutgoingSlots
import OutgoingPoint
import OutgoingCapGap
import SingleEstimate
import ReferenceCount
import PostedInputs
import WeightRead
import WeightChart
import WeightBounds
import TransferGraph
import Unweight
import PlainNeck
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 420000
set_option linter.unusedSectionVars false
namespace Knot036.Neck
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.P043OriginalWeight
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualReferencePairClosure ActualReferencePairFredholm
open P036OriginalTargetDensity P043OriginalProductCores
attribute [local instance] originalA07Add originalA07Module

open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P043NativeChannelCores P053N12OriginalCoreDefect
open Excision Excision.Piece
attribute [local instance] originalSourceAdd originalSourceModule originalTargetAdd originalTargetModule
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))
  (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
  (hD : actualGraphRealizes S 0 D0)

local notation "tau" => (capAttachmentAnchor x d).2
local notation "chosen26" => deck x d n S hS hAb pos anchor
local notation "ro" => GG29Construction.orderedData (originalNativeAtlas S)
  (OriginalNativeColour S) (originalNativeAdjoint S)
local notation "ra" => GG29Construction.alternatingData (originalNativeAtlas S)
  (OriginalNativeColour S) (originalNativeAdjoint S) 2
local notation "rate" => effectiveRate (reducible:=fun _ => True) (delta:=S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=chosen26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "C" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "D" => P043N01ActualChannels.cylinders (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=chosen26)
  (hphi:=hphi) (mu:=μ₀)
local notation "capBL" => P053N12OriginalActualDifferentials.capLaws
  x d n S hS hAb anchor hn w chosen26 (reducible := fun _ => True) μ₀
local notation "closedBL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi μ₀
local notation "cylBL" => P053N12OriginalActualDifferentials.cylinderLaws
  x d n S hS hAb anchor hn w chosen26 hphi μ₀
local notation "Caps" => (fun s : Bool => NativeGraph.piece (Cap s) (capBL s))
local notation "Cyl" => (fun s : Bool => NativeGraph.piece (D s) (cylBL s))

open Function
local notation "ic" => (((Caps) false).D.index + ((Caps) true).D.index)
local notation "closed" => k036_call (NativeGraph.graphPiece (C))
  [k036_call (NativeGraph.plain (C)) [(closedBL)]]
local notation "bulk" => Numbers.localNumber x d n hn S hS hAb pos anchor w hR

include hD in
theorem actual_plain
    (ha : (actualReferencePairOutput S D0).IsFredholm)
    (hb : (closed).D.IsFredholm) (hk : IsCompactOperator (closed).J) :
    (∀ i, Bijective ((Cyl) i).D ∧ ((Cyl) i).D.index = 0) ∧
    (∀ i, ((Caps) i).D.IsFredholm) ∧
    (closed).D.index = (actualReferencePairOutput S D0).index + (ic) := by
  k036_bind (plain_neck x d n S hS hAb pos anchor hn w hR) from_slots
    [tau, chosen26, hphi, ro 1, ro 0, ra, ro 2, D0, hD, ha, hb, hk]


#print axioms actual_plain
end Knot036.Neck
end