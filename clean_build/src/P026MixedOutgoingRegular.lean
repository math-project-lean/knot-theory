import P012WholeOriginal
import Outgoing1008NativeCenter

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingRegular
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Window812
open GG02.G5R812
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
attribute [local reducible] axisBox fullDisk punctBox axisPlane
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open GC03
open SourceActualIncomingBallNative001
open GG02.Reentry994 GG02.Reentry992 GG02.Reentry993 GG02.Reentry983 GG02.Reentry990
open GG06.Rescue809 GG02.OriginalFrame809 GG02.OriginalBeta809 GG02.Reentry984
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open GG02.Reentry996 GG02.Reentry993
open GG02.Reentry999 GG02.Reentry997
open GG02.Reentry995 GG02.G5R812
open GG02.Reentry1000

open GG02.Reentry1002 GG02.Reentry1007 GG02.Outgoing809 GG02.OriginalWeight809
open GG02.Reentry1008 GG02.Reentry995 P012Original

open GG26CanonicalFibre GG21PhysicalCoefficient

variable [NeZero n] (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle) (D20 : GG20Data x d S anchor)

/-- The outgoing regular frame is the original physical GG24 isometry in the
literal original adjoint fibre, with the exact GG26 initial normalization. -/
def regularFrame (b : regularInterior x d n) :
    V S hS hAb anchor ≃ₗᵢ[ℝ]
      Fiber S.bundle (actualGG24FromRegularSeam x d n S.completion b).val.2.val :=
  actualCanonicalPhysicalFrame x d S hS hAb anchor
    (actualGG24FromRegularSeam x d n S.completion b)

theorem regularFrame_original (b : regularInterior x d n) (v : V S hS hAb anchor) :
    HEq (outgoingFrame x d S hS hAb hPositive anchor D20 b.val v)
      (regularFrame x d n S hS hAb anchor b v) :=
  one_actual_frame_regular_readback x d S hS hAb hPositive anchor D20 b.val b.property v

theorem regularFrame_bracket (b : regularInterior x d n) (v w : V S hS hAb anchor) :
    regularFrame x d n S hS hAb anchor b (originalFibreBracket v w) =
      originalFibreBracket (regularFrame x d n S hS hAb anchor b v)
        (regularFrame x d n S hS hAb anchor b w) :=
  actualCanonicalPhysicalFrame_bracket x d S hS hAb anchor _ v w

theorem seam_deck_parameter (b : ActualOutgoingFilledSeam x d n) (j : ℕ) :
    ((actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[j] b).val.1 = b.val.1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change ((actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[j] b).val.1 = b.val.1
    exact ih

theorem seam_deck_cap (b : ActualOutgoingFilledSeam x d n) (j : ℕ) :
    ((actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[j] b).val.2 =
      (capFilledPositiveDeck x d n)^[j] b.val.2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change capFilledPositiveDeck x d n
      (((actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[j] b).val.2) = _
    rw [ih]

/-- Exact signed GG26 action under every positive physical clock, in the
same original regular fibres. -/
theorem full_frame_every_clock (b : regularInterior x d n) (j : ℕ)
    (v : V S hS hAb anchor) :
    HEq (outgoingFrame x d S hS hAb hPositive anchor D20
      ((actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[j] b.val)
      (rho S hS hAb anchor (j : ZMod n) v))
      (outgoingFrame x d S hS hAb hPositive anchor D20 b.val v) := by
  induction j with
  | zero =>
    simpa only [Function.iterate_zero_apply, Nat.cast_zero, rho_zero] using
      (HEq.rfl : HEq (outgoingFrame x d S hS hAb hPositive anchor D20 b.val v)
        (outgoingFrame x d S hS hAb hPositive anchor D20 b.val v))
  | succ j ih =>
    let b' : regularInterior x d n :=
      ⟨(actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[j] b.val, by
        rw [show ((actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[j] b.val).val.1 =
          b.val.val.1 from seam_deck_parameter x d n b.val j]
        exact b.property⟩
    have one := (GG26Data.ofActual x d S hS hAb hPositive anchor D20).regular_return b'
      (rho S hS hAb anchor (j : ZMod n) v)
    have sum : rho S hS hAb anchor ((j+1 : ℕ) : ZMod n) v =
        rho S hS hAb anchor 1 (rho S hS hAb anchor (j : ZMod n) v) := by
      rw [Nat.cast_add, Nat.cast_one, add_comm, rho_add]
    rw [Function.iterate_succ_apply', sum]
    exact one.trans ih

#print axioms regularFrame_original
#print axioms regularFrame_bracket
#print axioms full_frame_every_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingRegular
