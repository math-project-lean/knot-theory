import P026GG29Whole
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096








namespace P026GG29CapReadout
open GG28Construction P026GG29Ordinary P026GG28CyclicAssociated P026GG28CapAssociated
open Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG08Reentry1041
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open Geometry.GG02.Incoming809
open SourceActualCapCyclicCover
variable {x d n S} {hS : S.GeometryConditions} {hAb : EndpointIndexContracts.AbelianBoundary S}
  {anchor : Circle} {hn : 0 < n} {D7 : GG07Data x d n S hn}
  {D28 : GG28Data x d n S hS hAb anchor hn D7}
  (D : GG29Data x d n S hS hAb anchor hn D7 D28)

def modelCoordinates (P : Patch D7) (y : ActualTwoCapComplement x d S.completion) :
    D.ordinaryBundle.Fiber y ≃ₗᵢ[ℝ] AdjointModel :=
  coordinateChange D.ordinary.family (D.ordinaryBundle.indexAt y) P y

theorem modelCoordinates_read (P : Patch D7) (y : ActualTwoCapComplement x d S.completion)
    (v : D.ordinaryBundle.Fiber y) :
    modelCoordinates D P y v = (D.ordinaryLocalTrivialization P ⟨y,v⟩).2 := rfl

theorem incoming_lift_regular (P : Patch D7) (a : incomingCapBall)
    (ha : D7.charts.finite.index P.index = .inr (.inl a))
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target) :
    incomingNormalCoordinate (incoming863InverseChart a (P.map.symm y)).val ≠ 0 := by
  have hu : P.map.symm y ∈ (incoming949Chart x d n S hn a).domain := by
    change P.map.symm y ∈ (normalized809Family x d n S hn D7.charts.beta (.inr (.inl a))).domain
    rw [← ha]
    exact P.source_subset (P.map.map_target hy)
  have hr : P026FullRegularity.Regular x d n S hn D7.charts.beta (.inr (.inl a)) (P.map.symm y) := by
    change (normalized809Family x d n S hn D7.charts.beta (.inr (.inl a))).projection
      (P.map.symm y) ∉ actualTwoCapDivisor x d S.completion
    rw [← ha]
    change D7.native.projection P.index (P.map.symm y) ∉ _
    rw [P.point_read y hy]
    exact y.property
  rw [(incoming949_chart_exact a).2.2 _ hu]
  exact P026FullRegularity.incoming_regular x d n S hn D7.charts.beta a _ hu hr

theorem outgoing_lift_regular (P : Patch D7) (q : actual962FullPiece x d n)
    (hq : D7.charts.finite.index P.index = .inl q)
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target) :
    ∃ e : CapCyclicComplementCover x d n, capCoverInclusion x d n e =
      P026GG28CapGlobalOutgoing.physicalLift x d n S hn q (P.map.symm y) := by
  have hu : P.map.symm y ∈ (outgoing809NormalizedChart x d n S hn q).domain := by
    change P.map.symm y ∈ (normalized809Family x d n S hn D7.charts.beta (.inl q)).domain
    rw [← hq]
    exact P.source_subset (P.map.map_target hy)
  have hr : (outgoing809NormalizedChart x d n S hn q).projection (P.map.symm y) ∉
      actualTwoCapDivisor x d S.completion := by
    change (normalized809Family x d n S hn D7.charts.beta (.inl q)).projection
      (P.map.symm y) ∉ actualTwoCapDivisor x d S.completion
    rw [← hq]
    change D7.native.projection P.index (P.map.symm y) ∉ _
    rw [P.point_read y hy]
    exact y.property
  exact (outgoing1041_actual_regular_piece x d n S hn q _ hu hr).1

variable [NeZero n] (pos : PositiveNormalConvention S) (D20 : GG20Data x d S anchor)

/-- The ordinary fibre above an incoming regular patch is genuinely the
original associated physical fibre, with explicit inverse and the same V. -/
def incomingReadout (P : Patch D7) (a : incomingCapBall)
    (ha : D7.charts.finite.index P.index = .inr (.inl a))
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target) :
    D.ordinaryBundle.Fiber y ≃ Fibre (incomingAction n hn)
      (originalRho hS hAb pos anchor D20) (incomingNativeBallMap n)
      (incomingAction_projection n hn) (incomingNativeBallMap n (incoming863InverseChart a (P.map.symm y))) :=
  ((modelCoordinates D P y).toEquiv.trans (initialFrame S hS hAb anchor).toEquiv).trans
    (incomingRegularFibreEquiv (hn := hn) hS hAb pos anchor D20
      (incoming863InverseChart a (P.map.symm y)) (incoming_lift_regular P a ha y hy))

def outgoingPoint (P : Patch D7) (q : actual962FullPiece x d n)
    (hq : D7.charts.finite.index P.index = .inl q)
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target) :
    CapCyclicComplementCover x d n := (outgoing_lift_regular P q hq y hy).choose

/-- The outgoing regular fibre is read in the actual original cyclic cover,
with a witness constructed from the unchanged ordinary patch itself. -/
def outgoingReadout (P : Patch D7) (q : actual962FullPiece x d n)
    (hq : D7.charts.finite.index P.index = .inl q)
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target) :
    D.ordinaryBundle.Fiber y ≃ Fibre (outgoingAction x d n hn)
      (originalRho hS hAb pos anchor D20) (capBranchedProjection x d n)
      (outgoingAction_projection x d n hn)
      (capBranchedProjection x d n (capCoverInclusion x d n (outgoingPoint P q hq y hy))) :=
  ((modelCoordinates D P y).toEquiv.trans (initialFrame S hS hAb anchor).toEquiv).trans
    (outgoingRegularFibreEquiv (hn := hn) hS hAb pos anchor D20 (outgoingPoint P q hq y hy))

theorem incomingReadout_read (P : Patch D7) (a : incomingCapBall)
    (ha : D7.charts.finite.index P.index = .inr (.inl a))
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target)
    (v : D.ordinaryBundle.Fiber y) :
    (incomingReadout D pos D20 P a ha y hy v).val =
      represented (incomingAction n hn) (originalRho hS hAb pos anchor D20)
        (incoming863InverseChart a (P.map.symm y))
        (initialFrame S hS hAb anchor ((D.ordinaryLocalTrivialization P ⟨y,v⟩).2)) := rfl

theorem outgoingReadout_read (P : Patch D7) (q : actual962FullPiece x d n)
    (hq : D7.charts.finite.index P.index = .inl q)
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target)
    (v : D.ordinaryBundle.Fiber y) :
    (outgoingReadout D pos D20 P q hq y hy v).val =
      represented (outgoingAction x d n hn) (originalRho hS hAb pos anchor D20)
        (P026GG28CapGlobalOutgoing.physicalLift x d n S hn q (P.map.symm y))
        (initialFrame S hS hAb anchor ((D.ordinaryLocalTrivialization P ⟨y,v⟩).2)) := by
  have he : capCoverInclusion x d n (outgoingPoint P q hq y hy) =
      P026GG28CapGlobalOutgoing.physicalLift x d n S hn q (P.map.symm y) :=
    (outgoing_lift_regular P q hq y hy).choose_spec
  exact congrArg (fun c => represented (outgoingAction x d n hn)
    (originalRho hS hAb pos anchor D20) c
    (initialFrame S hS hAb anchor (modelCoordinates D P y v))) he

/-- These are literal original initial-fibre values, read through the same
local trivialization used in the newly constructed ordinary bundle. -/
theorem incomingReadout_original (P : Patch D7) (a : incomingCapBall)
    (ha : D7.charts.finite.index P.index = .inr (.inl a))
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target)
    (v : selectedFibre x d n S hS hAb anchor hn D7 P.index) :
    (incomingReadout D pos D20 P a ha y hy (D.ordinaryFibreReadout P y v)).val =
      represented (incomingAction n hn) (originalRho hS hAb pos anchor D20)
        (incoming863InverseChart a (P.map.symm y))
        (initialFrame S hS hAb anchor (selectedCoordinates x d n S hS hAb anchor hn D7 P.index v)) := by
  rw [incomingReadout_read, D.ordinaryFibreReadout_coordinates P y hy v]

theorem outgoingReadout_original (P : Patch D7) (q : actual962FullPiece x d n)
    (hq : D7.charts.finite.index P.index = .inl q)
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target)
    (v : selectedFibre x d n S hS hAb anchor hn D7 P.index) :
    (outgoingReadout D pos D20 P q hq y hy (D.ordinaryFibreReadout P y v)).val =
      represented (outgoingAction x d n hn) (originalRho hS hAb pos anchor D20)
        (P026GG28CapGlobalOutgoing.physicalLift x d n S hn q (P.map.symm y))
        (initialFrame S hS hAb anchor (selectedCoordinates x d n S hS hAb anchor hn D7 P.index v)) := by
  rw [outgoingReadout_read, D.ordinaryFibreReadout_coordinates P y hy v]

#print axioms incomingReadout
#print axioms outgoingReadout
#print axioms incomingReadout_original
#print axioms outgoingReadout_original
end P026GG29CapReadout
end KnotHolonomy.ContractRevision20261117.SourceForward0306
