import P026MixedOutgoingRegular
import P026GG28MixedPhysicalOutgoing

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingSelectedRead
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

open P026MixedOutgoingRegular P026GG28MixedPhysical GG26CanonicalFibre Filter

variable [NeZero n] (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle) (D20 : GG20Data x d S anchor)
  (T : TruePhysicalFrameChart x d S hS hAb anchor)
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ) (β : ℝ)
  (Q : SelectedOutgoingGG25Match x d n S hS hAb hPositive anchor D20 T g β)

/-- Recover the literal old fibre at the UNROTATED source point. The only
adjustment is the exact accumulated positive GG26 action; Q's fixed residue
is preserved rather than silently resetting its selected posting. -/
theorem selected_frame_source_read (m : ℕ) (q : axisBox T.a Q.radius)
    (reg : q.2.val ≠ 0) (v : V S hS hAb anchor) :
    ∃ z : OffAxisSource n (S.atlas.charts T.p).chart,
      z.val = boxPost q ∧
      HEq (outgoingFrame x d S hS hAb hPositive anchor D20
        ((actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[m]
          (Q.window.L (boxIncl Q.leWindow q))) v)
        (((S.atlas.charts T.p).fiberIsometry z).symm
          (outgoingOperator x d S hS hAb anchor T (boxPost q)
            ((rho S hS hAb anchor ((m+Q.residue : ℕ) : ZMod n)).symm v))) := by
  let qA := boxIncl Q.leFrame q
  let q' : punctBox (a := T.a) (R := T.A.r) :=
    (qA.1, ⟨qA.2.val, reg, qA.2.property⟩)
  let b₀ := T.X.F (boxIncl T.A.le (incDiskBox q'))
  have hreg : b₀.val.1.1 ∉ range d.representative := by
    intro h
    exact reg ((T.X.branch (boxIncl T.A.le (incDiskBox q'))).mp h)
  let b : regularInterior x d n := ⟨b₀, hreg⟩
  let j := m + Q.residue
  let R := rho S hS hAb anchor (j : ZMod n)
  have eq : (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[m]
      (Q.window.L (boxIncl Q.leWindow q)) =
      (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[j] b.val := by
    rw [← Q.fullMatch q, Function.iterate_add_apply]
    rfl
  have clock := full_frame_every_clock x d n S hS hAb hPositive anchor D20 b j (R.symm v)
  change HEq (outgoingFrame x d S hS hAb hPositive anchor D20
      ((actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[j] b.val) (R (R.symm v)))
    (outgoingFrame x d S hS hAb hPositive anchor D20 b.val (R.symm v)) at clock
  rw [R.apply_symm_apply, ← eq] at clock
  have read := outgoingOperator_physical_read x d S hS hAb anchor T hPositive D20 b₀ q'
    (R.symm v) rfl
  refine ⟨⟨origPunctPos q', T.X.off_axis (punctResize (T.A.le.trans T.X.le) q')⟩, rfl, ?_⟩
  exact clock.trans read

#print axioms selected_frame_source_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingSelectedRead
