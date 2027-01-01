import P012IncomingAxisCoordinates
import P012IncomingPhysicalChartReadback

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option Elab.async false
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance p012AxisReadback_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012AxisReadback_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012AxisReadback_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012AxisReadback_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012AxisReadback_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001


open GG01 GG25Canonical GG13 GG13CoverNative ASDNormalConventions

open GC03 GC06
open Geometry.GP01 KnotHolonomy.Geometry Completion
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013 ASDGeometry
open Geometry.GG17 Geometry.GG13CoverNative Geometry.GG20 Geometry.GG24
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
open KnotHolonomy.FullContracts20261013.ASDAdjoint KnotHolonomy.FullContracts20261013.ASDSectors
open Geometry.GP01
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm

open TopologicalSpace
open SourceActualIncomingRadialProjection001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001


open scoped Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCollarIdentification
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachmentSmooth001 SourceActualTwoCapAdjointParallelGauge
open SourceActualIncomingRadialProjection001 SourceActualIncomingBoundaryNative001 SourceActualIncomingBallNative001 SourceActualTwoCapComplement
open SourceActualIncomingNativeBoundaryLift001 SourceActualIncomingCapAdjoint001 SourceActualIncomingBoundaryGauge001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local instance p012AxisReadback_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
local notation "Ip" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "P" => IncomingPuncturedCollarParameters x d

open SourceActualTwoCapEndFrame SourceActualTwoCapEndFrameSmooth SourceActualTwoCapFrameConnection
open SourceActualTwoCapAdjointParallelGauge
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
local notation "Iu" => (𝓘(ℝ,Model 4))
set_option synthInstance.maxHeartbeats 85000
variable {n} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (theta : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (hAb : AbelianBoundary S)
variable (s : Completion.Surface d.disk)
local notation "Csel" => S.atlas.charts s

open Geometry.GG14 Geometry.GG16
local instance p012AxisReadback_local_7 : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance p012AxisReadback_local_8 : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace



variable {a : axisPlane} {δ : ℝ} {L : C(axisBox a δ, IncomingNativeFilledSeam x d n)}
  (D : P012IncomingAxisFrame x d S hS theta hR hAb s a δ L)

theorem P012IncomingAxisFrame.nativePoint_post (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) :
    originalCollarAmbient x d S.completion false
      (D.nativePoint x d S hS theta hR hAb s t ht).val.1 =
      uniformizingMap S.completion n (S.atlas.charts s).chart t := by
  have h := D.post (full778_shrink D.sourceLe (D.coordinate x d S hS theta hR hAb s t ht))
  rw [D.coordinate_post x d S hS theta hR hAb s t ht] at h
  exact h

theorem P012IncomingAxisFrame.source_mem (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) :
    t ∈ uniformizingSource S.completion n (S.atlas.charts s).chart := by
  have h := D.support (D.coordinate x d S hS theta hR hAb s t ht)
  rw [D.coordinate_post x d S hS theta hR hAb s t ht] at h
  exact h

theorem P012IncomingAxisFrame.normal_iff (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) :
    (D.nativePoint x d S hS theta hR hAb s t ht).val.2 ≠ 0 ↔ normalProjection t ≠ 0 :=
  originalGG07SelectedIncoming_root_ne_zero_iff_normalProjection x d S s
    (D.nativePoint x d S hS theta hR hAb s t ht) t
    (D.source_mem x d S hS theta hR hAb s t ht)
    (D.nativePoint_post x d S hS theta hR hAb s t ht)

theorem P012IncomingAxisFrame.nativeLift_readback (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius)
    (hr : (D.nativePoint x d S hS theta hR hAb s t ht).val.2 ≠ 0) :
    D.Q t = incoming773RegularLift x d n
      (D.nativePoint x d S hS theta hR hAb s t ht) hr := by
  have h := D.regularLift (D.coordinate x d S hS theta hR hAb s t ht) hr
  rw [D.coordinate_post x d S hS theta hR hAb s t ht] at h
  exact h

theorem P012IncomingAxisFrame.physicalPoint_post (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius)
    (hr : (D.nativePoint x d S hS theta hR hAb s t ht).val.2 ≠ 0) :
    (p012IncomingPhysicalPoint x d S (D.nativePoint x d S hS theta hR hAb s t ht) hr).val =
      uniformizingMap S.completion n (S.atlas.charts s).chart t := by
  rw [p012IncomingPhysicalPoint_post]
  have h := D.post (full778_shrink D.sourceLe (D.coordinate x d S hS theta hR hAb s t ht))
  rw [D.coordinate_post x d S hS theta hR hAb s t ht] at h
  exact h

/-- The original off-axis chart point at the same full native seam point. -/
def P012IncomingAxisFrame.offAxisPoint (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius)
    (hr : (D.nativePoint x d S hS theta hR hAb s t ht).val.2 ≠ 0) :
    ActualOriginalOffAxis S.bundle (S.atlas.charts s) :=
  ⟨t,by
    have h := D.support (D.coordinate x d S hS theta hR hAb s t ht)
    rw [D.coordinate_post x d S hS theta hR hAb s t ht] at h
    exact h,
  fun h => (p012IncomingPhysicalPoint x d S (D.nativePoint x d S hS theta hR hAb s t ht) hr).property
    ((D.physicalPoint_post x d S hS theta hR hAb s t ht hr).symm ▸ h)⟩

theorem P012IncomingAxisFrame.physicalPointEq (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius)
    (hr : (D.nativePoint x d S hS theta hR hAb s t ht).val.2 ≠ 0) :
    p012IncomingPhysicalPoint x d S (D.nativePoint x d S hS theta hR hAb s t ht) hr =
      coverPoint n (S.atlas.charts s).chart (D.offAxisPoint x d S hS theta hR hAb s t ht hr) :=
  Subtype.ext (D.physicalPoint_post x d S hS theta hR hAb s t ht hr)

/-- Actual physical-fibre interpretation of every regular native coordinate.
    Both the full selected subtype and its retained base point remain literal. -/
theorem P012IncomingAxisFrame.originalPhysicalReadback (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius)
    (hr : (D.nativePoint x d S hS theta hR hAb s t ht).val.2 ≠ 0) (A : AdjointModel) :
    D.iso x d S hS theta hR hAb s t ht A =
      (S.atlas.charts s).fiberIsometry (D.offAxisPoint x d S hS theta hR hAb s t ht hr)
        (Eq.ndrec (motive := fun p => Fiber S.bundle p)
          (p012IncomingPhysicalFrame x d S hS theta hR hAb
            (D.nativePoint x d S hS theta hR hAb s t ht) hr A)
          (D.physicalPointEq x d S hS theta hR hAb s t ht hr)) := by
  let w := D.nativePoint x d S hS theta hR hAb s t ht
  let p := p012IncomingRegularParameter x d n w hr
  have hEq := D.regular_eq (D.coordinate x d S hS theta hR hAb s t ht) hr
    (by rw [D.coordinate_post x d S hS theta hR hAb s t ht]; exact ht) A
  rw [D.coordinate_post x d S hS theta hR hAb s t ht] at hEq
  have hQ : D.Q t = incomingAttachmentComplementPoint x d p :=
    (D.nativeLift_readback x d S hS theta hR hAb s t ht hr).trans
      (p012IncomingRegularParameter_cap x d w hr).symm
  have hg : actualModelGaugeOperator (actualIncomingNativeCapGauge S hS theta hR hAb (D.Q t)) A =
      Geometry.P012IncomingFrame.frameOperator x d S hS theta hR hAb p A :=
    congrArg (fun q : incomingComplementOpen =>
      actualModelGaugeOperator (actualIncomingNativeCapGauge S hS theta hR hAb q) A) hQ
  have hLocal : D.X t A =
      actualEndToOriginalModelField S.bundle (S.atlas.charts s) false t
        (Geometry.P012IncomingFrame.frameOperator x d S hS theta hR hAb p A) :=
    hEq.trans (congrArg (actualEndToOriginalModelField S.bundle (S.atlas.charts s) false t) hg)
  have hChart := p012IncomingPhysicalChartReadback x d S hS theta hR hAb s w hr
    (D.offAxisPoint x d S hS theta hR hAb s t ht hr)
    (D.physicalPointEq x d S hS theta hR hAb s t ht hr) A
  calc
    D.iso x d S hS theta hR hAb s t ht A = D.X t A :=
      D.iso_apply x d S hS theta hR hAb s t ht A
    _ = actualEndToOriginalModelField S.bundle (S.atlas.charts s) false t
        (Geometry.P012IncomingFrame.frameOperator x d S hS theta hR hAb p A) := hLocal
    _ = _ := hChart



end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingAxisFrame.originalPhysicalReadback
