import P026MixedOutgoingBase
import P026MixedOutgoingSelection
import P026MixedOutgoingCompare

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingReference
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

open P026MixedOutgoingBase P026MixedOutgoingSelection P026MixedOutgoingCompare
open GG02.Reentry1006 Filter GG25Axis

/-- At any axis point of ANY actual retained-to-outgoing arrow, a fixed
original GG25 frame and its SAME selected GG05 witness give the physical cap
lift, up to one actual constant positive deck iterate on a full open set. -/
theorem outgoing_axis_local_reference [NeZero n]
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S (NeZero.pos n) g β)
    (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
    (hPositive : PositiveNormalConvention S) (anchor : Circle) (D20 : GG20Data x d S anchor)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (q : actual962FullPiece x d n) (P : OpenPartialHomeomorph E4 E4)
    (smooth : ContDiffOn ℝ ∞ P P.source)
    (source : P.source ⊆ (retained809NormalizedChart x d n S (NeZero.pos n) β p bp).domain)
    (target : P.target ⊆ (outgoing809NormalizedChart x d n S (NeZero.pos n) q).domain)
    (projection : ∀ u ∈ P.source,
      (outgoing809NormalizedChart x d n S (NeZero.pos n) q).projection (P u) =
      (retained809NormalizedChart x d n S (NeZero.pos n) β p bp).projection u)
    (z : E4) (hz : z ∈ P.source)
    (axis : (retained809NormalizedChart x d n S (NeZero.pos n) β p bp).projection z ∈
      actualTwoCapDivisor x d S.completion) :
    let ga := retained950NativeGauge (retained984Weight x d n S p bp.val)
    let gb := retained950NativeGauge
      (actual950OutgoingWeight x d n (NeZero.pos n) q (outgoing809SignData x d n S (NeZero.pos n) q).center)
    ∃ (T : TruePhysicalFrameChart x d S hS hAb anchor), T.p = p ∧
      ∃ (Q : SelectedOutgoingGG25Match x d n S hS hAb hPositive anchor D20 T g β)
        (m : ℕ) (U : Set E4),
        IsOpen U ∧ z ∈ U ∧ U ⊆ P.source ∧
        (∀ u ∈ U, boxFits T.a Q.radius (ga.symm u)) ∧
        (∀ u ∈ U, actual962Chart x d n (NeZero.pos n) q (gb.symm (P u)) =
          (capFilledPositiveDeck x d n)^[m]
            (Q.window.L (boxIncl Q.leWindow (nativeBoxCoordinate T.a Q.positive (ga.symm u)))).val.2) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := capFilledChartedSpace x d n (NeZero.pos n)
  let := capFilledIsManifold x d n (NeZero.pos n)
  intro ga gb
  obtain ⟨a, az, src, b, below, point, _window, cover, _chartmem, full, gh⟩ :=
    outgoing1006_actual_window x d n S (NeZero.pos n) g β D5 p bp q z (P z)
      (source hz) (target (P.map_source hz)) (projection z hz).symm axis
  have ha : a.val ∈ (S.atlas.charts p).chart.chart.source := by
    have h : normalUniformizingCoordinates n a.val ∈ (S.atlas.charts p).chart.chart.source := src
    rwa [actual950_normal_coordinates_axis n a.val a.property] at h
  obtain ⟨strict, X, A, emb, outbound⟩ := prescribed_frame_data x d n S hS hAb hPositive anchor D20 p a src b point
  let T : TruePhysicalFrameChart x d S hS hAb anchor := ⟨p, a, strict, X, A, emb, outbound⟩
  let Q := select_actual_outgoing_once x d n S hS hAb hPositive anchor D20 T g β D5 ha b point below
  let N := Q.window
  let q₀ := actual950AxisCenter a N.positive
  let w := actual962Chart x d n (NeZero.pos n) q (gb.symm (P z))
  let ref : actual962FullPiece x d n := ⟨w, full⟩
  have refaxis : ref.val ∈ range (capBranchInclusion x d n) :=
    outgoing1007_normalized_axis_point x d n S (NeZero.pos n) q (P z)
      (target (P.map_source hz)) ((projection z hz).symm ▸ axis)
  have param : (N.L q₀).val.1 = b :=
    actual950_outgoing_center_parameter x d n S p a N.positive N.L N.post b point
  have matched : ref.val = (N.L q₀).val.2 :=
    actual950_outgoing_center_matches x d n a N.positive N.L b param
      (window_center_axis x d n S (NeZero.pos n) g β p a N) ref.val cover
  have va : ga a.val = z := by rw [az, ga.apply_symm_apply]
  obtain ⟨R, rs, _rsub, rtgt, _rfw, rbw, rproj, rread⟩ :=
    selection_reference x d n S (NeZero.pos n) g β p bp a N src gh ref matched refaxis
      (va.symm ▸ source hz)
  have zr : z ∈ R.source := va ▸ rs
  obtain ⟨m, near⟩ := maps_locally_physical_deck x d n S (NeZero.pos n) q ref P R smooth rbw
    target rtgt (fun u hu hr => (projection u hu).trans (rproj u hr).symm) z hz zr
  have za : ga.symm z = a.val := az.symm
  have qa : a.val ∈ Q.nativeOpenBox := by
    change boxFits a Q.radius a.val
    rw [← boxPost_center a Q.positive]
    exact boxFits_post _
  have nearQ : ∀ᶠ u in 𝓝 z, ga.symm u ∈ Q.nativeOpenBox :=
    (Q.nativeOpenBox_isOpen.preimage ga.symm.continuous).mem_nhds (by
      change ga.symm z ∈ Q.nativeOpenBox
      rw [za]
      exact qa)
  have centerNative : a.val ∈ GG02.original891SourceFrame '' N.nativeDomain q₀ := by
    refine ⟨GG02.original891SourceFrame.symm a.val, ?_, GG02.original891SourceFrame.apply_symm_apply _⟩
    have h : GG02.original891SourceFrame.symm (originalBoxPos q₀) ∈ N.nativeDomain q₀ :=
      (N.nativeFourCoordinates q₀).2.1
    have hp : originalBoxPos q₀ = a.val := actual950_axis_center a N.positive
    exact (congrArg (fun t : Model 4 => GG02.original891SourceFrame.symm t ∈ N.nativeDomain q₀) hp).mp h
  have nearNative : ∀ᶠ u in 𝓝 z, ga.symm u ∈ GG02.original891SourceFrame '' N.nativeDomain q₀ :=
    ((N.nativeOpenSource q₀).preimage ga.symm.continuous).mem_nhds
      ((congrArg (fun t : Model 4 => t ∈ GG02.original891SourceFrame '' N.nativeDomain q₀) za).mpr centerNative)
  have nearP : ∀ᶠ u in 𝓝 z, u ∈ P.source := P.open_source.mem_nhds hz
  have nearR : ∀ᶠ u in 𝓝 z, u ∈ R.source := R.open_source.mem_nhds zr
  obtain ⟨U, sub, oU, zU⟩ := mem_nhds_iff.mp
    (nearP.and (nearR.and (nearQ.and (nearNative.and near))))
  refine ⟨T, rfl, Q, m, U, oU, zU, fun _ hu => (sub hu).1,
    fun _ hu => (sub hu).2.2.1, ?_⟩
  intro u hu
  have hr := (sub hu).2.1
  have hd := (sub hu).2.2.2.2
  rw [rread u hr] at hd
  have hs : GG02.original891SourceFrame.symm (ga.symm u) ∈ N.nativeDomain q₀ := by
    obtain ⟨v, hv, he⟩ := (sub hu).2.2.2.1
    rw [← he, ContinuousLinearEquiv.symm_apply_apply]
    exact hv
  have read := window_forward_read x d n S g β p a N q₀ Q.positive Q.leWindow
    (ga.symm u) (sub hu).2.2.1 hs
  rw [read] at hd
  exact hd

#print axioms outgoing_axis_local_reference
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingReference
