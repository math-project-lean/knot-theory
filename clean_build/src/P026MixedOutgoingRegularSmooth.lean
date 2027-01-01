import P026MixedOutgoingPhysical
import P026MixedOutgoingRegularTopology
import P026RealAdjoint

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingRegularSmooth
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

open P026GG28RetainedGlobal Filter



open P026MixedOutgoingData P026MixedOutgoingPhysical P026MixedOutgoingRegularTopology
open P026MixedOutgoingRegular GG26CanonicalFibre GG13CoverLift GG28Construction GG22
variable {x d n S} {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {q : actual962FullPiece x d n}
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (hPositive : PositiveNormalConvention S) (D20 : GG20Data x d S anchor)
  (A : FixedArrow x d n S hn β p bp q)

local instance : NormedAddCommGroup (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace

def readerForward (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet) (u : E4) :
    V S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel :=
  let a := regularArgument A z hz hr u
  physicalForward hS hAb anchor A a.val (A.regularPair a.val a.property.1 a.property.2)

theorem readerForward_regular (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet)
    (u : E4) (hu : u ∈ A.base.source ∧ u ∈ A.regularSet) :
    readerForward hS hAb anchor A z hz hr u = (regularEquiv hS hAb anchor A u hu.1 hu.2).symm := by
  have ha : regularArgument A z hz hr u = ⟨u,hu⟩ :=
    Subtype.ext (regularArgument_read A z hz hr u hu)
  exact congrArg (fun a : {w : E4 // w ∈ A.base.source ∧ w ∈ A.regularSet} =>
    physicalForward hS hAb anchor A a.val (A.regularPair a.val a.property.1 a.property.2)) ha

private theorem frame_congr (e f : ActualPulledEndCover x d S) (he : e = f)
    (v : V S hS hAb anchor) :
    HEq (actualCanonicalPhysicalFrame x d S hS hAb anchor e v)
      (actualCanonicalPhysicalFrame x d S hS hAb anchor f v) := by
  cases he
  rfl

include hPositive D20 in
theorem readerForward_column_smoothAt
    (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet)
    (u : E4) (hu : u ∈ A.base.source ∧ u ∈ A.regularSet) (v : V S hS hAb anchor) :
    ContDiffAt ℝ ∞ (fun y => readerForward hS hAb anchor A z hz hr y v) u := by
  let γ := fun y => (sourceReader A z hz hr y).val
  have hoff (y) : γ y ∈ OffAxisSource n (S.atlas.charts p).chart :=
    (sourceReader A z hz hr y).property
  let Lift := fun y => actualGG24FromRegularSeam x d n S.completion (seamReader A z hz hr y)
  have pt (y) : actualNativeParameterPoint S p γ hoff y = (Lift y).val.2.val := by
    exact (A.regularPair (regularArgument A z hz hr y).val
      (regularArgument A z hz hr y).property.1 (regularArgument A z hz hr y).property.2).base_eq.symm
  have hend (y) : (actualNativeParameterPoint S p γ hoff y).val ∈ actualEndOpen S.completion true := by
    rw [pt y]
    exact (Lift y).val.2.property
  let L := fun y => (Lift y).val.1
  have endeq (y) : (⟨actualNativeParameterPoint S p γ hoff y, hend y⟩) = (Lift y).val.2 :=
    Subtype.ext (pt y)
  have hproj (y) : actualBoundaryCoverProjection x d n (L y) =
      actualPhysicalEndProjection S.completion true ⟨actualNativeParameterPoint S p γ hoff y,hend y⟩ := by
    rw [endeq y]
    exact (Lift y).property
  have lifteq (y) : actualNativeParameterLift x d S p γ hoff hend L hproj y = Lift y := by
    apply Subtype.ext
    exact Prod.ext rfl (endeq y)
  have read (y) : readerForward hS hAb anchor A z hz hr y v =
      actualNativeFrameParameter x d S hS hAb anchor p γ hoff hend L hproj v y := by
    let a := regularArgument A z hz hr y
    let r := A.regularPair a.val a.property.1 a.property.2
    apply ((S.atlas.charts p).fiberIsometry r.source).symm.injective
    have hf := physicalForward_read hS hAb anchor A a.val r v
    have hn : HEq (regularFrame x d n S hS hAb anchor r.seam v)
        (((S.atlas.charts p).fiberIsometry r.source).symm
          (actualNativeFrameParameter x d S hS hAb anchor p γ hoff hend L hproj v y)) := by
      change HEq (actualCanonicalPhysicalFrame x d S hS hAb anchor (Lift y) v)
        (((S.atlas.charts p).fiberIsometry r.source).symm
          ((S.atlas.charts p).fiberIsometry r.source
            (actualCanonicalPhysicalFrame x d S hS hAb anchor
              (actualNativeParameterLift x d S p γ hoff hend L hproj y) v)))
      rw [LinearIsometryEquiv.symm_apply_apply]
      exact frame_congr hS hAb anchor _ _ (lifteq y).symm v
    exact eq_of_heq (hf.symm.trans hn)
  have hLift : ContinuousAt Lift u :=
    (actualGG24FromRegularSeam_cont x d n S.completion).continuousAt.comp
      (seamReader_continuousAt A z hz hr u hu)
  have hL : ContinuousAt L u :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.comp hLift
  have hs := actualNativeFrameParameter_local_smoothAt x d S hS hAb hPositive anchor D20 p
    γ hoff hend L hproj v u hL (sourceReader_smoothAt A z hz hr u hu)
  exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall read)

include hPositive D20 in
theorem readerForward_smooth (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet) :
    ContDiffOn ℝ ∞ (fun y => (readerForward hS hAb anchor A z hz hr y).toContinuousLinearEquiv.toContinuousLinearMap)
      (A.base.source ∩ A.regularSet) := by
  intro u hu
  apply ContDiffAt.contDiffWithinAt
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro v
  exact (readerForward_column_smoothAt hS hAb anchor hPositive D20 A z hz hr u hu v).contDiffWithinAt

include hPositive D20 in
theorem local_regular_exists (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet) :
    ∃ G : LocalFibreExtension A.base.source A.regularSet (raw hS hAb anchor A) z,
      ContDiffOn ℝ ∞ (fun u => (G.equiv u).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        G.domain := by
  let F := readerForward hS hAb anchor A z hz hr
  let E := fun u => (F u).symm
  have hs := readerForward_smooth hS hAb anchor hPositive D20 A z hz hr
  have inv : ContDiffOn ℝ ∞ (fun y => (E y).toContinuousLinearEquiv.toContinuousLinearMap)
      (A.base.source ∩ A.regularSet) := by
    have h := P026MixedOperatorCalculus.adjoint_contDiffOn_general hs
    apply h.congr
    intro y hy
    exact (LinearIsometryEquiv.adjoint_eq_symm (F y)).symm
  refine ⟨⟨A.base.source ∩ A.regularSet, A.base.open_source.inter (regularSet_open A),
    ⟨hz,hr⟩, fun _ h => h.1, E, inv, ?_⟩, hs⟩
  intro u hu hreg
  rw [raw_regular hS hAb anchor A u hu.1 hreg]
  change (readerForward hS hAb anchor A z hz hr u).symm.toContinuousLinearEquiv.toContinuousLinearMap = _
  have huu : u ∈ A.base.source ∧ u ∈ A.regularSet := ⟨hu.1,hu.2⟩
  rw [readerForward_regular hS hAb anchor A z hz hr u huu]
  rfl

#print axioms readerForward_column_smoothAt
#print axioms local_regular_exists
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingRegularSmooth
