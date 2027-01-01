import P012IncomingPhysicalPoint
import P012IncomingReplay.GG31OriginalIncomingFullAxisAllSignedDeckChartPacket

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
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
local instance p012AxisCore_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012AxisCore_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012AxisCore_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012AxisCore_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012AxisCore_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
local instance p012AxisCore_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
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
local instance p012AxisCore_local_7 : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance p012AxisCore_local_8 : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace



/-- Every original proof obligation of the same selected full incoming frame.
Only the data are record fields; this complete proposition is kept opaque while
Lean generates the record eliminators. No clause or hypothesis is dropped. -/
def P012IncomingAxisCertificate (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ, IncomingNativeFilledSeam x d n))
    (sourceRadius : ℝ) (sourceLe : sourceRadius ≤ δ)
    (radius : ℝ) (Q : Model 4 → incomingComplementOpen) (X : Model 4 → ActualModelEnd) : Prop :=
  (0 < δ) ∧
  IsOpenEmbedding (fun q => incoming773LiftPoint x d n (L q)) ∧
  (∃ hn : 0 < n, Incoming829DeckData x d n hn L) ∧
  GG31OriginalIncomingFullNativeCharts x d n S s a δ L ∧
  (∀ q, originalCollarAmbient x d S.completion false (L q).val.1 =
    uniformizingMap S.completion n (S.atlas.charts s).chart (originalBoxPos q)) ∧
  (0 < sourceRadius) ∧
  (∀ q : axisBox a sourceRadius, originalBoxPos (full778_shrink sourceLe q) ∈
    uniformizingSource S.completion n (S.atlas.charts s).chart) ∧
  (0 < radius) ∧
  (Metric.ball (a : Model 4) radius ⊆
    range (fun q : axisBox a sourceRadius => originalBoxPos (full778_shrink sourceLe q))) ∧
  (∀ (q : axisBox a sourceRadius) (hq : (L (full778_shrink sourceLe q)).val.2 ≠ 0),
    Q (originalBoxPos (full778_shrink sourceLe q)) =
      incoming773RegularLift x d n (L (full778_shrink sourceLe q)) hq) ∧
  ContDiffOn ℝ ∞ X (Metric.ball (a : Model 4) radius) ∧
  (∀ t ∈ Metric.ball (a : Model 4) radius, ∀ A, ‖X t A‖ = ‖A‖) ∧
  (∀ (q : axisBox a sourceRadius) (hq : (L (full778_shrink sourceLe q)).val.2 ≠ 0),
    originalBoxPos (full778_shrink sourceLe q) ∈ Metric.ball (a : Model 4) radius →
    ∀ A, X (originalBoxPos (full778_shrink sourceLe q)) A =
      actualEndToOriginalModelField S.bundle (S.atlas.charts s) false
        (originalBoxPos (full778_shrink sourceLe q))
        (actualModelGaugeOperator
          (actualIncomingNativeCapGauge S hS theta hR hAb
            (Q (originalBoxPos (full778_shrink sourceLe q)))) A)) ∧
  (∀ t ∈ Metric.ball (a : Model 4) radius, ∀ v A,
    fderiv ℝ (fun p => X p A) t v + referenceCoverCoefficients S hS s t v (X t A) = 0) ∧
  (∀ (j : ℤ) (t : Model 4), t ∈ Metric.ball (a : Model 4) radius →
    deckCoordinates n j t ∈ Metric.ball (a : Model 4) radius) ∧
  ∀ (j : ℤ) (t : Model 4), t ∈ Metric.ball (a : Model 4) radius → ∀ A,
    X (deckCoordinates n j t) ((S.atlas.charts s).isotropy j A) =
      (S.atlas.charts s).isotropy j (X t A)

section
attribute [local irreducible] P012IncomingAxisCertificate
/-- The same original full native frame, with its chosen delta/L held as
indices and every proof obligation retained in one complete certificate. -/
structure P012IncomingAxisFrame (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ, IncomingNativeFilledSeam x d n)) where
  sourceRadius : ℝ
  sourceLe : sourceRadius ≤ δ
  radius : ℝ
  Q : Model 4 → incomingComplementOpen
  X : Model 4 → ActualModelEnd
  certificate : P012IncomingAxisCertificate x d S hS theta hR hAb s a δ L
    sourceRadius sourceLe radius Q X
end

namespace P012IncomingAxisFrame
variable {x d S hS theta hR hAb s} {a : axisPlane} {δ : ℝ}
  {L : C(axisBox a δ, IncomingNativeFilledSeam x d n)}
  (D : P012IncomingAxisFrame x d S hS theta hR hAb s a δ L)
include D

theorem positiveDelta : 0 < δ := D.certificate.1
theorem embedding : IsOpenEmbedding (fun q => incoming773LiftPoint x d n (L q)) :=
  D.certificate.2.1
theorem deckData : ∃ hn : 0 < n, Incoming829DeckData x d n hn L := D.certificate.2.2.1
theorem nativeCharts : GG31OriginalIncomingFullNativeCharts x d n S s a δ L :=
  D.certificate.2.2.2.1
theorem post (q : axisBox a δ) :
    originalCollarAmbient x d S.completion false (L q).val.1 =
      uniformizingMap S.completion n (S.atlas.charts s).chart (originalBoxPos q) :=
  D.certificate.2.2.2.2.1 q
theorem sourcePositive : 0 < D.sourceRadius := D.certificate.2.2.2.2.2.1
theorem support (q : axisBox a D.sourceRadius) :
    originalBoxPos (full778_shrink D.sourceLe q) ∈
      uniformizingSource S.completion n (S.atlas.charts s).chart := D.certificate.2.2.2.2.2.2.1 q
theorem positive : 0 < D.radius := D.certificate.2.2.2.2.2.2.2.1
theorem inside : Metric.ball (a : Model 4) D.radius ⊆
    range (fun q : axisBox a D.sourceRadius => originalBoxPos (full778_shrink D.sourceLe q)) :=
  D.certificate.2.2.2.2.2.2.2.2.1
theorem regularLift (q : axisBox a D.sourceRadius)
    (hq : (L (full778_shrink D.sourceLe q)).val.2 ≠ 0) :
    D.Q (originalBoxPos (full778_shrink D.sourceLe q)) =
      incoming773RegularLift x d n (L (full778_shrink D.sourceLe q)) hq :=
  D.certificate.2.2.2.2.2.2.2.2.2.1 q hq
theorem smooth : ContDiffOn ℝ ∞ D.X (Metric.ball (a : Model 4) D.radius) :=
  D.certificate.2.2.2.2.2.2.2.2.2.2.1
theorem norm (t : Model 4) (ht : t ∈ Metric.ball (a : Model 4) D.radius) (A : AdjointModel) :
    ‖D.X t A‖ = ‖A‖ := D.certificate.2.2.2.2.2.2.2.2.2.2.2.1 t ht A
theorem regular_eq (q : axisBox a D.sourceRadius)
    (hq : (L (full778_shrink D.sourceLe q)).val.2 ≠ 0)
    (ht : originalBoxPos (full778_shrink D.sourceLe q) ∈ Metric.ball (a : Model 4) D.radius)
    (A : AdjointModel) :
    D.X (originalBoxPos (full778_shrink D.sourceLe q)) A =
      actualEndToOriginalModelField S.bundle (S.atlas.charts s) false
        (originalBoxPos (full778_shrink D.sourceLe q))
        (actualModelGaugeOperator (actualIncomingNativeCapGauge S hS theta hR hAb
          (D.Q (originalBoxPos (full778_shrink D.sourceLe q)))) A) :=
  D.certificate.2.2.2.2.2.2.2.2.2.2.2.2.1 q hq ht A
theorem referencePDE (t : Model 4) (ht : t ∈ Metric.ball (a : Model 4) D.radius)
    (v : Model 4) (A : AdjointModel) :
    fderiv ℝ (fun p => D.X p A) t v + referenceCoverCoefficients S hS s t v (D.X t A) = 0 :=
  D.certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht v A
theorem moved (j : ℤ) (t : Model 4) (ht : t ∈ Metric.ball (a : Model 4) D.radius) :
    deckCoordinates n j t ∈ Metric.ball (a : Model 4) D.radius :=
  D.certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j t ht
theorem signed (j : ℤ) (t : Model 4) (ht : t ∈ Metric.ball (a : Model 4) D.radius)
    (A : AdjointModel) :
    D.X (deckCoordinates n j t) ((S.atlas.charts s).isotropy j A) =
      (S.atlas.charts s).isotropy j (D.X t A) :=
  D.certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j t ht A
end P012IncomingAxisFrame

/-- This is the exact original axis proof, strengthened by keeping delta/L
    explicit all the way from D5's native charts to the full signed result. -/
def P012IncomingAxisFrame.ofNative (hPos : PositiveNormalConvention S)
    (a : axisPlane) (δ : ℝ) (L : C(axisBox a δ, IncomingNativeFilledSeam x d n))
    (D : OriginalGG07IncomingNativeReadbackWithD5DeckChartPacket x d n S s a δ L) :
    P012IncomingAxisFrame x d S hS theta hR hAb s a δ L :=
  Classical.choice (by
    let Dp := originalGG07IncomingParameterGerms_of_nativeReadbackWithD5DeckChartPacket
      x d n S s a δ L D
    let Dg := originalGG07IncomingGaugeGerms_of_parameterWithD5DeckChartPacket
      x d S hS theta hR hAb s a δ L Dp
    let Da := originalGG07IncomingAdjointGerms_of_gaugeGermsWithD5DeckChartPacket
      x d S hS theta hR hAb s a δ L Dg
    obtain ⟨hδ,hDeck,hCharts,hPost,ρ,hρ,hρδ,hSup,U,hU,hCenter,hUR,Q,hQ,hQs,X,hX,hEq,hNorm,hPDE,
      r,hr,hVU,hMoved,hSigned⟩ := originalGG07IncomingSelected_fullAxisSignedDeckOnBallChartPacket
        x d S hS theta hR hAb s hPos a δ L Da
    refine ⟨{ sourceRadius := ρ
              sourceLe := hρδ
              radius := r
              Q := Q
              X := X
              certificate := ⟨hδ,D.2.2.1,hDeck,hCharts,hPost,hρ,hSup,hr,
                (fun t ht => hUR (hVU ht)),hQ,hX.mono hVU,
                (fun t ht A => hNorm t (hVU ht) A),?_,
                (fun t ht v A => hPDE t (hVU ht) v A),hMoved,hSigned⟩ }⟩
    intro q hq ht A
    exact congrArg (fun T : ActualModelEnd => T A)
      (hEq ⟨hVU ht,⟨q,rfl,hq⟩⟩))



end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
