import P012IncomingNativePointAction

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
local instance p012ClockDomain_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012ClockDomain_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012ClockDomain_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012ClockDomain_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012ClockDomain_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
local instance p012ClockDomain_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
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
local instance p012ClockDomain_local_7 : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance p012ClockDomain_local_8 : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace



variable {a : axisPlane} {δ : ℝ} {L : C(axisBox a δ, IncomingNativeFilledSeam x d n)}
  (D : P012IncomingAxisFrame x d S hS theta hR hAb s a δ L)

/-- The coordinate map is the actual inverse of the original full-box
embedding, restricted to the already proved ball. -/
def P012IncomingAxisFrame.originalSelectedInput
    (t : Metric.ball (a : Model 4) D.radius) : axisBox a δ :=
  full778_shrink D.sourceLe (D.coordinate x d S hS theta hR hAb s t.val t.property)

theorem P012IncomingAxisFrame.originalSelectedInput_continuous :
    Continuous (D.originalSelectedInput x d S hS theta hR hAb s) := by
  apply (original786_fullBox_openEmbedding a δ).isEmbedding.isInducing.continuous_iff.mpr
  have h : (originalBoxPos ∘ D.originalSelectedInput x d S hS theta hR hAb s) =
      (fun t : Metric.ball (a : Model 4) D.radius => t.val) := by
    funext t
    exact D.coordinate_post x d S hS theta hR hAb s t.val t.property
  rw [h]
  exact continuous_subtype_val

theorem P012IncomingAxisFrame.nativePoint_continuous :
    Continuous (fun t : Metric.ball (a : Model 4) D.radius =>
      D.nativePoint x d S hS theta hR hAb s t.val t.property) :=
  L.continuous.comp (D.originalSelectedInput_continuous x d S hS theta hR hAb s)

/-- The literal original clock is continuous, including the original divisor. -/
theorem P012IncomingAxisFrame.originalClock_continuous :
    Continuous (fun t : Metric.ball (a : Model 4) D.radius =>
      (D.nativePoint x d S hS theta hR hAb s t.val t.property).val.1.2.val) := by
  have clock : Continuous (fun z : IncomingNativeFilledSeam x d n => z.val.1.2.val) :=
    continuous_subtype_val.fst.snd.subtype_val
  exact clock.comp (D.nativePoint_continuous x d S hS theta hR hAb s)

/-- Restriction to the original D5 clock bound inside the actual native ball. -/
def P012IncomingAxisFrame.originalClockDomain (β : ℝ) : Set (Model 4) :=
  {t | ∃ ht : t∈Metric.ball (a : Model 4) D.radius,
    (D.nativePoint x d S hS theta hR hAb s t ht).val.1.2.val<β}

private theorem p012OpenSubtypeClockDomain {E : Type*} [PseudoMetricSpace E] {U : Set E} (hU : IsOpen U)
    (clock : U → ℝ) (hc : Continuous clock) (β : ℝ) :
    IsOpen {t : E | ∃ ht : t∈U, clock ⟨t,ht⟩<β} := by
  have ho : IsOpen {t : U | clock t<β} := isOpen_lt hc continuous_const
  rw [Metric.isOpen_iff]
  rintro t ⟨ht,hb⟩
  obtain ⟨ε,hε,hεsub⟩ := Metric.isOpen_iff.mp ho ⟨t,ht⟩ hb
  obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.mp hU t ht
  refine ⟨min ε r,lt_min hε hr,?_⟩
  intro y hy
  have hyr : y∈Metric.ball t r := lt_of_lt_of_le hy (min_le_right ε r)
  have hyU := hrsub hyr
  refine ⟨hyU,?_⟩
  exact @hεsub ⟨y,hyU⟩ (show (⟨y,hyU⟩ : U)∈Metric.ball ⟨t,ht⟩ ε from
    lt_of_lt_of_le hy (min_le_left ε r))

theorem P012IncomingAxisFrame.originalClockDomain_isOpen (β : ℝ) :
    IsOpen (D.originalClockDomain x d S hS theta hR hAb s β) :=
  p012OpenSubtypeClockDomain Metric.isOpen_ball
    (fun t : Metric.ball (a : Model 4) D.radius =>
      (D.nativePoint x d S hS theta hR hAb s t.val t.property).val.1.2.val)
    (D.originalClock_continuous x d S hS theta hR hAb s) β

/-- Every point of the original beta collar has an ambient native germ on
which the whole physical frame is defined. No new clock bound is selected. -/
theorem P012IncomingAxisFrame.originalClockDomain_germ (β : ℝ) (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius)
    (hb : (D.nativePoint x d S hS theta hR hAb s t ht).val.1.2.val<β) :
    ∀ᶠ y in 𝓝 t, ∃ hy : y∈Metric.ball (a : Model 4) D.radius,
      (D.nativePoint x d S hS theta hR hAb s y hy).val.1.2.val<β :=
  (D.originalClockDomain_isOpen x d S hS theta hR hAb s β).mem_nhds ⟨ht,hb⟩

theorem P012IncomingAxisFrame.originalClockDomain_signed (β : ℝ) (k : ℤ)
    (t : Model 4) (ht : t∈D.originalClockDomain x d S hS theta hR hAb s β) :
    deckCoordinates n k t∈D.originalClockDomain x d S hS theta hR hAb s β := by
  obtain ⟨hball,hb⟩ := ht
  refine ⟨D.moved k t hball,?_⟩
  rw [D.nativePoint_signed_clock x d S hS theta hR hAb s k t hball]
  exact hb

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingAxisFrame.originalClockDomain_germ
