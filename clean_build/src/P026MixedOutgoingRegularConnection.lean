import P026MixedOutgoingRegularSmooth
import P026MixedOutgoingOrdinaryIncidence

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingRegularConnection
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


open P026MixedOutgoingRegularSmooth P026MixedOutgoingOrdinaryIncidence
private theorem frame_congr (e f : ActualPulledEndCover x d S) (he : e = f)
    (v : V S hS hAb anchor) :
    HEq (actualCanonicalPhysicalFrame x d S hS hAb anchor e v)
      (actualCanonicalPhysicalFrame x d S hS hAb anchor f v) := by
  cases he
  rfl

include hPositive D20 in
theorem readerForward_column_parallel
    (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet)
    (u : E4) (hu : u ∈ A.base.source ∧ u ∈ A.regularSet) (w : E4)
    (v : V S hS hAb anchor) :
    fderiv ℝ (fun y => readerForward hS hAb anchor A z hz hr y v) u w +
      actualReferenceCoverCoefficients S hS p (A.gauge.symm u) (A.gauge.symm w)
        (readerForward hS hAb anchor A z hz hr u v) = 0 := by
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
  have ht : 1 < actualAttachedTime d.disk (actualNativeParameterPoint S p γ hoff u).val := by
    rw [pt u]
    exact regular_seam_strict_end x d n S (seamReader A z hz hr u)
  have hd := actualNativeFrameParameter_fderiv x d S hS hAb hPositive anchor D20 p
    γ hoff hend L hproj v u w hL (sourceReader_smoothAt A z hz hr u hu) ht
  have eqf : (fun y => readerForward hS hAb anchor A z hz hr y v) =
      actualNativeFrameParameter x d S hS hAb anchor p γ hoff hend L hproj v := funext read
  have γeq : γ =ᶠ[𝓝 u] A.gauge.symm := by
    filter_upwards [(A.base.open_source.inter (regularSet_open A)).mem_nhds hu] with y hy
    exact sourceReader_value A z hz hr y hy
  have gd : fderiv ℝ γ u = A.gauge.symm.toContinuousLinearMap :=
    γeq.fderiv_eq.trans A.gauge.symm.toContinuousLinearMap.hasFDerivAt.fderiv
  have gu : γ u = A.gauge.symm u := sourceReader_value A z hz hr u hu
  rw [← eqf, gu, gd] at hd
  exact eq_neg_iff_add_eq_zero.mp hd

include hPositive D20 in
theorem readerInverse_parallel
    (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet)
    (u : E4) (hu : u ∈ A.base.source ∧ u ∈ A.regularSet) (w : E4) (v : AdjointModel) :
    fderiv ℝ (fun y => (readerForward hS hAb anchor A z hz hr y).symm.toContinuousLinearEquiv.toContinuousLinearMap) u w v =
      (readerForward hS hAb anchor A z hz hr u).symm
        (actualReferenceCoverCoefficients S hS p (A.gauge.symm u) (A.gauge.symm w) v) := by
  let E := fun y => (readerForward hS hAb anchor A z hz hr y).toContinuousLinearEquiv.toContinuousLinearMap
  let F := fun y => (readerForward hS hAb anchor A z hz hr y).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have oU := A.base.open_source.inter (regularSet_open A)
  have hs := readerForward_smooth hS hAb anchor hPositive D20 A z hz hr
  have hi : ContDiffOn ℝ ∞ F (A.base.source ∩ A.regularSet) := by
    apply (P026MixedOperatorCalculus.adjoint_contDiffOn_general hs).congr
    intro y hy
    exact (LinearIsometryEquiv.adjoint_eq_symm (readerForward hS hAb anchor A z hz hr y)).symm
  have he := (hs.contDiffAt (oU.mem_nhds hu)).differentiableAt (by simp)
  have hf := (hi.contDiffAt (oU.mem_nhds hu)).differentiableAt (by simp)
  exact P026MixedOperatorCalculus.inverse_parallel oU u hu E F he hf
    (fun y hy a => (readerForward hS hAb anchor A z hz hr y).symm_apply_apply a)
    (fun a => (readerForward hS hAb anchor A z hz hr u).apply_symm_apply a)
    (fun w => actualReferenceCoverCoefficients S hS p (A.gauge.symm u) (A.gauge.symm w))
    (readerForward_column_parallel hS hAb anchor hPositive D20 A z hz hr u hu) w v

#print axioms readerForward_column_parallel
#print axioms readerInverse_parallel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingRegularConnection
