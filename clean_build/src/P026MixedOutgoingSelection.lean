import P012WholeOriginal
import Outgoing1008NativeCenter

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingSelection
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

open GG25Axis PositiveWeightSupply Filter

/-- Construct a genuine original GG25 datum centered at the prescribed old
chart point. The source chart and its axis coordinate are preserved exactly. -/
theorem prescribed_frame_data [NeZero n]
    (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
    (hPositive : PositiveNormalConvention S) (anchor : Circle) (D20 : GG20Data x d S anchor)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (src : a.val ∈ uniformizingSource S.completion n (S.atlas.charts p).chart)
    (b : UnitS3 × capAttachmentTimeOpen x d)
    (point : (S.atlas.charts p).chart.chart a.val = originalCollarAmbient x d S.completion true b) :
    ∃ (strict : a.val ∈ actualStrictTail S p)
      (X : FullClockedPosting x d n (NeZero.pos n) S p a)
      (A : ChartFrameDatum x d S hS hAb anchor p a strict X),
      IsOpenEmbedding (X.F ∘ boxIncl (a := a) A.le) ∧
      uniformizingMap S.completion n (S.atlas.charts p).chart a.val ∈ actualEndOpen S.completion true := by
  have nu : normalUniformizingCoordinates n a.val = a.val :=
    normalUniformizingCoordinates_eq_self_of_axis n a.val a.property
  have ha : a.val ∈ (S.atlas.charts p).chart.chart.source := by
    change normalUniformizingCoordinates n a.val ∈ (S.atlas.charts p).chart.chart.source at src
    rwa [nu] at src
  have post : uniformizingMap S.completion n (S.atlas.charts p).chart a.val =
      originalCollarAmbient x d S.completion true b := by
    change (S.atlas.charts p).chart.chart (normalUniformizingCoordinates n a.val) = _
    rw [nu, point]
  have time : 1 < actualAttachedTime d.disk (originalCollarAmbient x d S.completion true b) := by
    change 1 < actualAttachedTime d.disk (openEndMap (d := d.disk) true (b.1,capAttachmentShift x d b.2))
    rw [actualAttachedTime_openEnd_all]
    change 1 < 2 + b.2.val
    linarith [b.2.property.1]
  have strict : a.val ∈ actualStrictTail S p := ⟨src, post.symm ▸ time⟩
  have out : uniformizingMap S.completion n (S.atlas.charts p).chart a.val ∈
      actualEndOpen S.completion true := post.symm ▸
    (actualEndDiffeomorph S.completion true (b.1,capAttachmentShift x d b.2)).property
  obtain ⟨X⟩ := actual_full_clocked_posting x d n S hS hPositive p a ha ⟨b, point.symm⟩
  obtain ⟨A⟩ := actualChartFrameDatum x d S hS hAb hPositive anchor D20 p a strict X
  obtain ⟨r, hr, leA, leX, emb⟩ := actual_full_posting_open_embedding x d n S hS hAb p a strict X A.r A.hr
  let B := restrictPhysicalDatum x d S hS hAb anchor A hr leA
  exact ⟨strict, X, B, emb, out⟩

/-- Axis incidence comes from the actual inverse certificate retained in N. -/
theorem window_center_axis (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ) (β : ℝ)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (N : OriginalOutgoing933Window x d n S hn g β p a) :
    (N.L (actual950AxisCenter a N.positive)).val.2 ∈ range (capBranchInclusion x d n) := by
  obtain ⟨R, hR, U, oU, E₀, le, W, oW, wU, F, agree, below, full, inv⟩ := N.originalPrefix
  apply (actual950_inverse_data_axis le U W E₀ F N.L
    (fun z : ActualOutgoingFilledSeam x d n => z.val.2) _ inv _).mpr
  rfl

/-- The same selected native forward map reads the supplied posting on ANY
smaller original full box, with no reselection of an L or fibre frame. -/
theorem window_forward_read [NeZero n]
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ) (β : ℝ)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (N : OriginalOutgoing933Window x d n S (NeZero.pos n) g β p a)
    (q₀ : axisBox a N.radius) {r : ℝ} (hr : 0 < r) (le : r ≤ N.radius)
    (t : Model 4) (ht : boxFits a r t)
    (hd : GG02.original891SourceFrame.symm t ∈ N.nativeDomain q₀) :
    N.retainedToCap q₀ t =
      (N.L (boxIncl le (nativeBoxCoordinate a hr t))).val.2 := by
  let es := GG02.original891SourceFrame
  let et := original891TargetFrame
  have four := N.nativeFourCoordinates q₀
  obtain ⟨q, coord, cap⟩ :=
    ((GG02.outgoing884_domains x d n (NeZero.pos n) a N.radius N.L N.embedding q₀ es et).1
      (es.symm t)).mp (four.2.2.1 hd)
  have post : originalBoxPos q = t := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using congrArg es coord
  have post' : originalBoxPos (boxIncl le (nativeBoxCoordinate a hr t)) = t :=
    nativeBoxCoordinate_post a hr t ht
  have eq : q = boxIncl le (nativeBoxCoordinate a hr t) :=
    (original786_fullBox_openEmbedding a N.radius).injective (post.trans post'.symm)
  have result := (GG02.outgoing884_forward x d n (NeZero.pos n) a N.radius N.L N.embedding
    q₀ es et q cap).2.2.1
  rw [coord, eq] at result
  exact result

#print axioms prescribed_frame_data
#print axioms window_center_axis
#print axioms window_forward_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingSelection
