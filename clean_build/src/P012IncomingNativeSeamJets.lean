import P012IncomingFullPhysicalFrame
import P012IncomingAxisFrame
import P012IncomingNativeAccessors
import P012NativeChartSeamJets

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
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
local instance p012NativeJets_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012NativeJets_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012NativeJets_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012NativeJets_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012NativeJets_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
local instance p012NativeJets_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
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
local instance p012NativeJets_local_7 : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance p012NativeJets_local_8 : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace




namespace P012IncomingSelection
variable {x d S} {p : Completion.Surface d.disk} {a : axisPlane}
  (N : P012IncomingSelection x d S p a) (q₀ : axisBox a N.radius)

/-- The literal original native chart of the retained same-L selection. -/
def seamChart := incoming872CoordinateChart (incoming773LiftPoint x d n (N.L q₀))
  original891TargetFrame

/-- The same coordinate pair that occurs in the original native packet. -/
def seamPair :=
  coordinate880Partial q₀
    (fun q : axisBox a N.radius => original891SourceFrame.symm (originalBoxPos q))
    (original891SourceFrame.symm.toHomeomorph.isOpenEmbedding.comp
      (original786_fullBox_openEmbedding a N.radius))
    (fun q : axisBox a N.radius => incoming773LiftPoint x d n (N.L q))
    N.embedding (N.seamChart q₀)

theorem seam_actual_cap_of_source (q : axisBox a N.radius)
    (src : original891SourceFrame.symm (originalBoxPos q)∈(N.seamPair q₀).source) :
    N.seamChart q₀ (N.seamPair q₀ (original891SourceFrame.symm (originalBoxPos q)))=
      incoming773LiftPoint x d n (N.L q) := by
  let s₀ := fun q : axisBox a N.radius => original891SourceFrame.symm (originalBoxPos q)
  let hs₀ := original891SourceFrame.symm.toHomeomorph.isOpenEmbedding.comp
    (original786_fullBox_openEmbedding a N.radius)
  let t₀ := fun q : axisBox a N.radius => incoming773LiftPoint x d n (N.L q)
  obtain ⟨q',hq,ht⟩ := (coordinate880_source_iff q₀ s₀ hs₀ t₀ N.embedding
    (N.seamChart q₀) (s₀ q)).mp src
  have same : q'=q := hs₀.injective hq
  subst q'
  have read := coordinate880_forward_readback q₀ s₀ hs₀ t₀ N.embedding
    (N.seamChart q₀) q ht
  change (N.seamChart q₀)
    (coordinate880Partial q₀ s₀ hs₀ t₀ N.embedding (N.seamChart q₀) (s₀ q))=t₀ q
  exact (congrArg (N.seamChart q₀) read.2.1).trans ((N.seamChart q₀).right_inv ht)

theorem seam_actual_cap_center :
    N.seamChart q₀ (N.seamPair q₀ (original891SourceFrame.symm (originalBoxPos q₀)))=
      incoming773LiftPoint x d n (N.L q₀) :=
  N.seam_actual_cap_of_source q₀ q₀
    ((N.nativeFourCoordinates q₀).2.2.1 (N.nativeFourCoordinates q₀).2.1)

end P012IncomingSelection

section ActualNativeJets
variable {x d S hS theta hR hAb s}
  {a : axisPlane} (N : P012IncomingSelection x d S s a)
  (D : P012IncomingAxisFrame x d S hS theta hR hAb s a N.radius N.L)

namespace P012IncomingAxisFrame

/-- The point belongs to the already fixed original lift, restricted only by
its original proved full smooth ball. -/
def selectedCoordinate (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius) :
    axisBox a N.radius :=
  full778_shrink D.sourceLe (D.coordinate x d S hS theta hR hAb s t ht)

theorem selectedCoordinate_post (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) :
    originalBoxPos (D.selectedCoordinate N t ht)=t :=
  D.coordinate_post x d S hS theta hR hAb s t ht

theorem selectedCoordinate_native (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) :
    N.L (D.selectedCoordinate N t ht)=D.nativePoint x d S hS theta hR hAb s t ht := rfl

def originalNativeSeamSource (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) : Set (GC03.Coord 4) :=
  P012NativeChartSeam.sourceDomain original891SourceFrame
    (N.nativeDomain (D.selectedCoordinate N t ht)) (Metric.ball (a : Model 4) D.radius)

def originalNativeSeamTarget (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) : Set (GC03.Coord 4) :=
  P012NativeChartSeam.targetDomain original891SourceFrame (N.seamPair (D.selectedCoordinate N t ht))
    (N.nativeDomain (D.selectedCoordinate N t ht)) (Metric.ball (a : Model 4) D.radius)

def originalRetainedFrame : GC03.Coord 4 × AdjointModel → AdjointModel :=
  P012NativeChartSeam.retainedRepresentative original891SourceFrame
    (fun z : Model 4 × AdjointModel => D.X z.1 z.2)

def originalCapFrame (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius) :
    GC03.Coord 4 × AdjointModel → AdjointModel :=
  P012NativeChartSeam.capRepresentative original891SourceFrame
    (N.seamPair (D.selectedCoordinate N t ht)) (N.seamChart (D.selectedCoordinate N t ht))
    (fun z : Model 4 × AdjointModel => D.X z.1 z.2)

def originalCapFramePullback (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius) :
    GC03.Coord 4 × AdjointModel → AdjointModel :=
  P012NativeChartSeam.capPulledBack original891SourceFrame
    (N.seamPair (D.selectedCoordinate N t ht)) (N.seamChart (D.selectedCoordinate N t ht))
    (fun z : Model 4 × AdjointModel => D.X z.1 z.2)

def originalRetainedInverse : GC03.Coord 4 × AdjointModel → AdjointModel :=
  P012NativeChartSeam.retainedRepresentative original891SourceFrame
    (fun z : Model 4 × AdjointModel => D.inverseOperator x d S hS theta hR hAb s z.1 z.2)

def originalCapInverse (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius) :
    GC03.Coord 4 × AdjointModel → AdjointModel :=
  P012NativeChartSeam.capRepresentative original891SourceFrame
    (N.seamPair (D.selectedCoordinate N t ht)) (N.seamChart (D.selectedCoordinate N t ht))
    (fun z : Model 4 × AdjointModel => D.inverseOperator x d S hS theta hR hAb s z.1 z.2)

def originalCapInversePullback (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius) :
    GC03.Coord 4 × AdjointModel → AdjointModel :=
  P012NativeChartSeam.capPulledBack original891SourceFrame
    (N.seamPair (D.selectedCoordinate N t ht)) (N.seamChart (D.selectedCoordinate N t ht))
    (fun z : Model 4 × AdjointModel => D.inverseOperator x d S hS theta hR hAb s z.1 z.2)

theorem original_native_seam_center (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) :
    original891SourceFrame.symm t∈D.originalNativeSeamSource N t ht := by
  have four := N.nativeFourCoordinates (D.selectedCoordinate N t ht)
  constructor
  · simpa only [P012IncomingSelection.nativeDomain,D.selectedCoordinate_post N t ht] using four.2.1
  · change original891SourceFrame (original891SourceFrame.symm t)∈Metric.ball (a : Model 4) D.radius
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ht

theorem original_native_cap_center (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) :
    N.seamChart (D.selectedCoordinate N t ht)
      (N.seamPair (D.selectedCoordinate N t ht) (original891SourceFrame.symm t))=
        incoming773LiftPoint x d n (D.nativePoint x d S hS theta hR hAb s t ht) := by
  have h := N.seam_actual_cap_center (D.selectedCoordinate N t ht)
  have actual := h.trans (congrArg (incoming773LiftPoint x d n) (D.selectedCoordinate_native N t ht))
  simpa only [D.selectedCoordinate_post N t ht] using actual

/-- Every point in the native source uses the original selected whole lift. -/
theorem original_native_source_actual_cap (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) (u : GC03.Coord 4)
    (hu : u∈D.originalNativeSeamSource N t ht) :
    N.seamChart (D.selectedCoordinate N t ht)
      (N.seamPair (D.selectedCoordinate N t ht) u)=
        incoming773LiftPoint x d n
          (D.nativePoint x d S hS theta hR hAb s (original891SourceFrame u) hu.2) := by
  have src := (N.nativeFourCoordinates (D.selectedCoordinate N t ht)).2.2.1 hu.1
  have src' : u∈(N.seamPair (D.selectedCoordinate N t ht)).source := by
    simpa only [P012IncomingSelection.seamPair,P012IncomingSelection.seamChart] using src
  have read := N.seam_actual_cap_of_source (D.selectedCoordinate N t ht)
    (D.selectedCoordinate N (original891SourceFrame u) hu.2)
    (by simpa only [D.selectedCoordinate_post N,ContinuousLinearEquiv.symm_apply_apply] using src')
  have actual := read.trans (congrArg (incoming773LiftPoint x d n)
    (D.selectedCoordinate_native N (original891SourceFrame u) hu.2))
  simpa only [D.selectedCoordinate_post N,ContinuousLinearEquiv.symm_apply_apply] using actual

/-- The whole native target is an actual cap range of this same full L. -/
theorem original_native_target_actual_range (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) (v : GC03.Coord 4)
    (hv : v∈D.originalNativeSeamTarget N t ht) :
    ∃ (w : Model 4) (hw : w∈Metric.ball (a : Model 4) D.radius),
      N.seamChart (D.selectedCoordinate N t ht) v=
        incoming773LiftPoint x d n (D.nativePoint x d S hS theta hR hAb s w hw) := by
  rcases hv with ⟨u,hu,rfl⟩
  exact ⟨original891SourceFrame u,hu.2,D.original_native_source_actual_cap N t ht u hu⟩

/-- The original retained expression is a coordinate read of the one full
physical frame, including its genuine branch fibre at the axis. -/
theorem original_retained_reads_full_physical
    (hn : 0<n) (hPos : PositiveNormalConvention S)
    (g : ∀ _z : CapFilledCarrier x d n,KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S hn g β)
    (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS theta hR hAb s t ht).val.1.2.val<β)
    (A : AdjointModel) :
    (D.originalRetainedFrame N) (original891SourceFrame.symm t,A)=
      (D.registration x d S hS theta hR hAb s t ht).fullPhysicalCoordinates
        x d S hS theta hR hAb
        (P012IncomingFullFrame x d S hS theta hR hAb hn hPos g β D5
          (D.nativePoint x d S hS theta hR hAb s t ht) below A) := by
  change D.X (original891SourceFrame (original891SourceFrame.symm t)) A=_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ((D.registration x d S hS theta hR hAb s t ht).nativeIso_apply
    x d S hS theta hR hAb A).symm.trans
      (P012IncomingRegisteredChart.full_frame_native_read x d S hS theta hR hAb hn hPos g β D5
        (D.registration x d S hS theta hR hAb s t ht) below A).symm

theorem original_retained_inverse_reads_full_physical
    (hn : 0<n) (hPos : PositiveNormalConvention S)
    (g : ∀ _z : CapFilledCarrier x d n,KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S hn g β)
    (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS theta hR hAb s t ht).val.1.2.val<β)
    (A : AdjointModel) :
    (D.originalRetainedInverse N) (original891SourceFrame.symm t,A)=
      (P012IncomingFullFrame x d S hS theta hR hAb hn hPos g β D5
        (D.nativePoint x d S hS theta hR hAb s t ht) below).symm
        (((D.registration x d S hS theta hR hAb s t ht).fullPhysicalCoordinates
          x d S hS theta hR hAb).symm A) := by
  change D.inverseOperator x d S hS theta hR hAb s
    (original891SourceFrame (original891SourceFrame.symm t)) A=_
  rw [ContinuousLinearEquiv.apply_symm_apply,
    D.inverseOperator_apply x d S hS theta hR hAb s t ht]
  exact (P012IncomingRegisteredChart.full_inverse_native_read x d S hS theta hR hAb hn hPos g β D5
    (D.registration x d S hS theta hR hAb s t ht) below A).symm

theorem original_cap_reads_full_physical
    (hn : 0<n) (hPos : PositiveNormalConvention S)
    (g : ∀ _z : CapFilledCarrier x d n,KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S hn g β)
    (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius)
    (u : GC03.Coord 4) (hu : u∈D.originalNativeSeamSource N t ht)
    (below : (D.nativePoint x d S hS theta hR hAb s (original891SourceFrame u) hu.2).val.1.2.val<β)
    (A : AdjointModel) :
    D.originalCapFrame N t ht (N.seamPair (D.selectedCoordinate N t ht) u,A)=
      (D.registration x d S hS theta hR hAb s (original891SourceFrame u) hu.2).fullPhysicalCoordinates
        x d S hS theta hR hAb
        (P012IncomingFullFrame x d S hS theta hR hAb hn hPos g β D5
          (D.nativePoint x d S hS theta hR hAb s (original891SourceFrame u) hu.2) below A) := by
  have same := P012NativeChartSeam.same_on_overlap original891SourceFrame
    (N.seamPair (D.selectedCoordinate N t ht)) (N.seamChart (D.selectedCoordinate N t ht))
    _ _ (N.nativeLeftInv (D.selectedCoordinate N t ht))
    (fun z : Model 4 × AdjointModel => D.X z.1 z.2) (show (u,A)∈_ from ⟨hu,mem_univ _⟩)
  change D.originalCapFrame N t ht (N.seamPair (D.selectedCoordinate N t ht) u,A)=
    (D.originalRetainedFrame N) (u,A) at same
  have physical := D.original_retained_reads_full_physical N hn hPos g β D5
    (original891SourceFrame u) hu.2 below A
  simp only [ContinuousLinearEquiv.symm_apply_apply] at physical
  exact same.trans physical

theorem original_cap_inverse_reads_full_physical
    (hn : 0<n) (hPos : PositiveNormalConvention S)
    (g : ∀ _z : CapFilledCarrier x d n,KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S hn g β)
    (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius)
    (u : GC03.Coord 4) (hu : u∈D.originalNativeSeamSource N t ht)
    (below : (D.nativePoint x d S hS theta hR hAb s (original891SourceFrame u) hu.2).val.1.2.val<β)
    (A : AdjointModel) :
    D.originalCapInverse N t ht (N.seamPair (D.selectedCoordinate N t ht) u,A)=
      (P012IncomingFullFrame x d S hS theta hR hAb hn hPos g β D5
        (D.nativePoint x d S hS theta hR hAb s (original891SourceFrame u) hu.2) below).symm
        (((D.registration x d S hS theta hR hAb s (original891SourceFrame u) hu.2).fullPhysicalCoordinates
          x d S hS theta hR hAb).symm A) := by
  have same := P012NativeChartSeam.same_on_overlap original891SourceFrame
    (N.seamPair (D.selectedCoordinate N t ht)) (N.seamChart (D.selectedCoordinate N t ht))
    _ _ (N.nativeLeftInv (D.selectedCoordinate N t ht))
    (fun z : Model 4 × AdjointModel => D.inverseOperator x d S hS theta hR hAb s z.1 z.2)
    (show (u,A)∈_ from ⟨hu,mem_univ _⟩)
  change D.originalCapInverse N t ht (N.seamPair (D.selectedCoordinate N t ht) u,A)=
    (D.originalRetainedInverse N) (u,A) at same
  have physical := D.original_retained_inverse_reads_full_physical N hn hPos g β D5
    (original891SourceFrame u) hu.2 below A
  simp only [ContinuousLinearEquiv.symm_apply_apply] at physical
  exact same.trans physical

/-- C∞ frame and inverse on the actual original cap and retained open native
overlap, using the same native packet and same selected whole subtype. -/
theorem original_native_joint_smooth (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) :
    ContDiffOn ℝ ∞ (D.originalRetainedFrame N) (D.originalNativeSeamSource N t ht ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (D.originalCapFrame N t ht) (D.originalNativeSeamTarget N t ht ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (D.originalRetainedInverse N) (D.originalNativeSeamSource N t ht ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (D.originalCapInverse N t ht) (D.originalNativeSeamTarget N t ht ×ˢ univ) := by
  have four := N.nativeFourCoordinates (D.selectedCoordinate N t ht)
  have inv := N.nativeLeftInv (D.selectedCoordinate N t ht)
  have sm := D.joint_frame_smooth x d S hS theta hR hAb s
  have si := D.joint_inverse_smooth x d S hS theta hR hAb s
  exact ⟨P012NativeChartSeam.retained_joint_smooth original891SourceFrame _ _ _ sm,
    P012NativeChartSeam.cap_joint_smooth original891SourceFrame (N.seamPair (D.selectedCoordinate N t ht))
      (N.seamChart (D.selectedCoordinate N t ht)) _ _ four.2.2.1 four.2.2.2.2.1 inv _ sm,
    P012NativeChartSeam.retained_joint_smooth original891SourceFrame _ _ _ si,
    P012NativeChartSeam.cap_joint_smooth original891SourceFrame (N.seamPair (D.selectedCoordinate N t ht))
      (N.seamChart (D.selectedCoordinate N t ht)) _ _ four.2.2.1 four.2.2.2.2.1 inv _ si⟩

/-- All finite mixed derivatives of the actual frame on its original native
cap/retained overlap, at every full-axis point of the proved window. -/
theorem all_original_native_frame_jets (order : ℕ) (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) (A : AdjointModel) :
    ContDiffAt ℝ ∞ (D.originalCapFramePullback N t ht) (original891SourceFrame.symm t,A) ∧
    ContDiffAt ℝ ∞ (D.originalRetainedFrame N) (original891SourceFrame.symm t,A) ∧
    iteratedFDeriv ℝ order (D.originalCapFramePullback N t ht) (original891SourceFrame.symm t,A)=
      iteratedFDeriv ℝ order (D.originalRetainedFrame N) (original891SourceFrame.symm t,A) :=
  P012NativeChartSeam.all_mixed_jets original891SourceFrame (N.seamPair (D.selectedCoordinate N t ht))
    (N.seamChart (D.selectedCoordinate N t ht)) _ _
    (N.nativeFourCoordinates (D.selectedCoordinate N t ht)).1 Metric.isOpen_ball
    (N.nativeLeftInv (D.selectedCoordinate N t ht)) _ (D.joint_frame_smooth x d S hS theta hR hAb s)
    order _ (D.original_native_seam_center N t ht) A

theorem all_original_native_inverse_jets (order : ℕ) (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) (A : AdjointModel) :
    ContDiffAt ℝ ∞ (D.originalCapInversePullback N t ht) (original891SourceFrame.symm t,A) ∧
    ContDiffAt ℝ ∞ (D.originalRetainedInverse N) (original891SourceFrame.symm t,A) ∧
    iteratedFDeriv ℝ order (D.originalCapInversePullback N t ht) (original891SourceFrame.symm t,A)=
      iteratedFDeriv ℝ order (D.originalRetainedInverse N) (original891SourceFrame.symm t,A) :=
  P012NativeChartSeam.all_mixed_jets original891SourceFrame (N.seamPair (D.selectedCoordinate N t ht))
    (N.seamChart (D.selectedCoordinate N t ht)) _ _
    (N.nativeFourCoordinates (D.selectedCoordinate N t ht)).1 Metric.isOpen_ball
    (N.nativeLeftInv (D.selectedCoordinate N t ht)) _ (D.joint_inverse_smooth x d S hS theta hR hAb s)
    order _ (D.original_native_seam_center N t ht) A

end P012IncomingAxisFrame
end ActualNativeJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingAxisFrame.original_native_joint_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingAxisFrame.all_original_native_frame_jets
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingAxisFrame.all_original_native_inverse_jets
