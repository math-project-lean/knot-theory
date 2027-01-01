import P026MixedIncomingBase
import P026GG28MixedPhysicalIncoming
import P026GG28ArrowLocality
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingReference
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

open P026MixedIncomingBase P026GG28ArrowLocality P026GG28IncomingDeck
open ASDCharacteristicNumbers Filter
open Geometry.GG02.Incoming809

theorem selected_nativeForward_read
    (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
    (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
    (p : Completion.Surface d.disk) (a : axisPlane) (N : P012IncomingSelection x d S p a)
    (D : P012IncomingAxisFrame x d S hS anchor hR hAb p a N.radius N.L)
    (q₀ : axisBox a N.radius) (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius)
    (hp : GG02.original891SourceFrame.symm t ∈ (N.seamPair q₀).source) :
    N.nativeForward q₀ t = incoming773LiftPoint x d n
      (D.nativePoint x d S hS anchor hR hAb p t ht) := by
  have h := N.seam_actual_cap_of_source q₀ (D.selectedCoordinate N t ht)
    (by simpa only [D.selectedCoordinate_post N t ht] using hp)
  change N.nativeForward q₀ (originalBoxPos (D.selectedCoordinate N t ht)) =
    incoming773LiftPoint x d n (N.L (D.selectedCoordinate N t ht)) at h
  rw [D.selectedCoordinate_post N t ht, D.selectedCoordinate_native N t ht] at h
  exact h

/-- At every actual mixed axis arrow, one SAME original selected P012 frame
and one actual positive native deck describe its cap lift near the point. -/
theorem incoming_axis_local_reference
    (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S hn g β)
    (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
    (hPositive : PositiveNormalConvention S) (anchor : Circle)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (center : incomingCapBall) (P : OpenPartialHomeomorph E4 E4)
    (smooth : ContDiffOn ℝ ∞ P P.source)
    (source : P.source ⊆ (retained809NormalizedChart x d n S hn β p bp).domain)
    (target : P.target ⊆ (incoming949Chart x d n S hn center).domain)
    (projection : ∀ u ∈ P.source,
      (incoming949Chart x d n S hn center).projection (P u) =
      (retained809NormalizedChart x d n S hn β p bp).projection u)
    (z : E4) (hz : z ∈ P.source)
    (axis : (retained809NormalizedChart x d n S hn β p bp).projection z ∈
      actualTwoCapDivisor x d S.completion) :
    let ga := retained950NativeGauge (retained984Weight x d n S p bp.val)
    ∃ (a : axisPlane) (N : P012IncomingSelection x d S p a)
      (D : P012IncomingAxisFrame x d S hS anchor hR hAb p a N.radius N.L)
      (k : ZMod n) (U : Set E4),
      IsOpen U ∧ z ∈ U ∧ U ⊆ P.source ∧
      (∀ u ∈ U, ga.symm u ∈ Metric.ball (a : Model 4) D.radius) ∧
      (∀ u ∈ U, ∀ ht : ga.symm u ∈ Metric.ball (a : Model 4) D.radius,
        P u = actual958AmbientCLE n k
          (incoming773LiftPoint x d n
            (D.nativePoint x d S hS anchor hR hAb p (ga.symm u) ht)).val) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro ga
  obtain ⟨a, az, src, b, below, point, _window, _cover, _wval, gh⟩ :=
    incoming996_actual_window x d n S hn g β D5 p bp center z (P z)
      (source hz) (target (P.map_source hz)) (projection z hz).symm axis
  have ha : a.val ∈ (S.atlas.charts p).chart.chart.source := by
    have h : normalUniformizingCoordinates n a.val ∈ (S.atlas.charts p).chart.chart.source := src
    rwa [actual950_normal_coordinates_axis n a.val a.property] at h
  let N := P012IncomingSelection.ofD5 x d S hn g β D5 p a ha b point below
  let D := P012IncomingAxisFrame.ofNative x d S hS anchor hR hAb p hPositive
    a N.radius N.L N.certificate
  let q₀ := actual950AxisCenter a N.positive
  have va : ga a.val = z := by rw [az, ga.apply_symm_apply]
  obtain ⟨R, rs, _hit, _rsub, rtgt, _rfw, rbw, rproj, rread⟩ :=
    selection_reference x d n S hn β p bp a N src gh center (va.symm ▸ source hz)
  have zr : z ∈ R.source := va ▸ rs
  let C := incoming949Chart x d n S hn center
  obtain ⟨k, near⟩ := maps_locally_target_deck C P R smooth rbw target rtgt
    (fun u hu hr => (projection u hu).trans (rproj u hr).symm)
    (incoming_self_lift_locally_deck x d n S hn center) z hz zr
  have za : ga.symm z = a.val := az.symm
  have da : a.val ∈ Metric.ball (a : Model 4) D.radius := by simpa using D.positive
  have nearD : ∀ᶠ u in 𝓝 z, ga.symm u ∈ Metric.ball (a : Model 4) D.radius :=
    (Metric.isOpen_ball.preimage ga.symm.continuous).mem_nhds (za.symm ▸ da)
  have centerNative : a.val ∈ GG02.original891SourceFrame '' N.nativeDomain q₀ := by
    refine ⟨GG02.original891SourceFrame.symm a.val, ?_, GG02.original891SourceFrame.apply_symm_apply _⟩
    have h : GG02.original891SourceFrame.symm (originalBoxPos q₀) ∈ N.nativeDomain q₀ :=
      (N.nativeFourCoordinates q₀).2.1
    have hp : originalBoxPos q₀ = a.val := actual950_axis_center a N.positive
    exact (congrArg (fun t : Model 4 => GG02.original891SourceFrame.symm t ∈ N.nativeDomain q₀) hp).mp h
  have nearNative : ∀ᶠ u in 𝓝 z,
      ga.symm u ∈ GG02.original891SourceFrame '' N.nativeDomain q₀ :=
    ((N.nativeOpenSource q₀).preimage ga.symm.continuous).mem_nhds
      ((congrArg (fun t : Model 4 => t ∈ GG02.original891SourceFrame '' N.nativeDomain q₀) za).mpr centerNative)
  have nearP : ∀ᶠ u in 𝓝 z, u ∈ P.source := P.open_source.mem_nhds hz
  have nearR : ∀ᶠ u in 𝓝 z, u ∈ R.source := R.open_source.mem_nhds zr
  obtain ⟨U, sub, oU, zU⟩ := mem_nhds_iff.mp
    (nearP.and (nearR.and (nearD.and (nearNative.and near))))
  refine ⟨a, N, D, k, U, oU, zU, fun _ hu => (sub hu).1,
    fun _ hu => (sub hu).2.2.1, ?_⟩
  intro u hu ht
  have hr := (sub hu).2.1
  have hd := (sub hu).2.2.2.2
  change P u = actual958AmbientCLE n k (R u) at hd
  rw [rread u hr] at hd
  have hs : GG02.original891SourceFrame.symm (ga.symm u) ∈ N.nativeDomain q₀ := by
    obtain ⟨v, hv, he⟩ := (sub hu).2.2.2.1
    rw [← he, ContinuousLinearEquiv.symm_apply_apply]
    exact hv
  have hpair := (N.nativeFourCoordinates q₀).2.2.1 hs
  have read := selected_nativeForward_read x d n S hS hAb anchor hR p a N D q₀ (ga.symm u) ht hpair
  rw [read] at hd
  exact hd

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingReference
