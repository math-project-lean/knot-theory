import P026MixedOutgoingOperators
import P026MixedOutgoingSelectedRead

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingAxisRead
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


open P026MixedOutgoingSelectedRead P026MixedOutgoingOperators

theorem selected_box_source (t : Model 4) (ht : boxFits T.a Q.radius t) :
    t ∈ outgoingSource x d S hS hAb anchor T := by
  have h := (T.A.inside (boxIncl Q.leFrame (nativeBoxCoordinate T.a Q.positive t))).1
  change boxPost (nativeBoxCoordinate T.a Q.positive t) ∈ _ at h
  rw [nativeBoxCoordinate_post T.a Q.positive t ht] at h
  exact h

/-- Every actual regular physical seam with the selected cap-coordinate
readback has the exact original unrotated fibre coefficient. -/
theorem selected_regular_read (m : ℕ) (t : Model 4)
    (ht : boxFits T.a Q.radius t) (hr : normalProjection t ≠ 0)
    (z : OffAxisSource n (S.atlas.charts T.p).chart) (hz : z.val = t)
    (b : regularInterior x d n)
    (hb : b.val.val.2 = (capFilledPositiveDeck x d n)^[m]
      (Q.window.L (boxIncl Q.leWindow (nativeBoxCoordinate T.a Q.positive t))).val.2)
    (v : V S hS hAb anchor) :
    HEq (regularFrame x d n S hS hAb anchor b v)
      (((S.atlas.charts T.p).fiberIsometry z).symm
        (forward x d S hS hAb anchor T hPositive D20 g β Q m t v)) := by
  let q := nativeBoxCoordinate T.a Q.positive t
  have post : boxPost q = t := nativeBoxCoordinate_post T.a Q.positive t ht
  have reg : q.2.val ≠ 0 := by
    intro h
    apply hr
    rw [← post]
    exact (join_normproj (q.1.val,q.2.val)).trans h
  obtain ⟨z', hz', read⟩ := selected_frame_source_read x d n S hS hAb hPositive anchor D20 T g β Q m q reg v
  have ez : z' = z := Subtype.ext (hz'.trans (post.trans hz.symm))
  have eb : (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[m]
      (Q.window.L (boxIncl Q.leWindow q)) = b.val := by
    apply outgoing779_original_cap_component_injective x d n
    exact (seam_deck_cap x d n _ m).trans hb.symm
  rw [eb, ez, post] at read
  exact (regularFrame_original x d n S hS hAb hPositive anchor D20 b v).symm.trans read

#print axioms selected_regular_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingAxisRead
