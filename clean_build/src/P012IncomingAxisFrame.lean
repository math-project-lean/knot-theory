import P012IncomingAxisPhysicalReadback
import P012IncomingAxisDensity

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
local instance p012AxisHelper_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012AxisHelper_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012AxisHelper_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012AxisHelper_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012AxisHelper_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
local instance p012AxisHelper_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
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
local instance p012AxisHelper_local_7 : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance p012AxisHelper_local_8 : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace



variable {a : axisPlane} {δ : ℝ} {L : C(axisBox a δ, IncomingNativeFilledSeam x d n)}
  (D : P012IncomingAxisFrame x d S hS theta hR hAb s a δ L)

/-- Completion of the actual native cap representative across its selected
    divisor. Its regular values are the original cap gauge in the original
    retained chart; its axis values are the smooth extension proved above. -/
def P012IncomingAxisFrame.capNativeOperator (t : Model 4) : ActualModelEnd := by
  classical
  exact if normalProjection t = 0 then D.X t else
    (actualEndToOriginalModelField S.bundle (S.atlas.charts s) false t).comp
      (actualModelGaugeOperator (actualIncomingNativeCapGauge S hS theta hR hAb (D.Q t)))

theorem P012IncomingAxisFrame.capNativeOperator_eq (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) :
    D.capNativeOperator x d S hS theta hR hAb s t = D.X t := by
  classical
  by_cases hz : normalProjection t = 0
  · simp only [P012IncomingAxisFrame.capNativeOperator,if_pos hz]
  · have hr := (D.normal_iff x d S hS theta hR hAb s t ht).mpr hz
    have he : D.X t =
        (actualEndToOriginalModelField S.bundle (S.atlas.charts s) false t).comp
          (actualModelGaugeOperator (actualIncomingNativeCapGauge S hS theta hR hAb (D.Q t))) := by
      apply ContinuousLinearMap.ext
      intro A
      have h := D.regular_eq (D.coordinate x d S hS theta hR hAb s t ht) hr
        (by rw [D.coordinate_post x d S hS theta hR hAb s t ht]; exact ht) A
      rw [D.coordinate_post x d S hS theta hR hAb s t ht] at h
      exact h
    simpa only [P012IncomingAxisFrame.capNativeOperator,if_neg hz] using he.symm

/-- The cap extension is uniquely forced by the original regular cap gauge;
no value at the divisor can be chosen independently. -/
theorem P012IncomingAxisFrame.cap_extension_unique (Y : Model 4 → ActualModelEnd)
    (hY : ContinuousOn Y (Metric.ball (a : Model 4) D.radius))
    (hYreg : ∀ t ∈ Metric.ball (a : Model 4) D.radius, normalProjection t ≠ 0 →
      Y t = (actualEndToOriginalModelField S.bundle (S.atlas.charts s) false t).comp
        (actualModelGaugeOperator (actualIncomingNativeCapGauge S hS theta hR hAb (D.Q t)))) :
    EqOn Y D.X (Metric.ball (a : Model 4) D.radius) := by
  apply p012Incoming_eqOn_of_regular_dense Metric.isOpen_ball hY D.smooth.continuousOn
  intro t ht
  rw [← D.capNativeOperator_eq x d S hS theta hR hAb s t ht.1]
  simp only [P012IncomingAxisFrame.capNativeOperator,if_neg ht.2]
  exact hYreg t ht.1 ht.2

theorem P012IncomingAxisFrame.capNativeOperator_smooth :
    ContDiffOn ℝ ∞ (D.capNativeOperator x d S hS theta hR hAb s)
      (Metric.ball (a : Model 4) D.radius) :=
  D.smooth.congr (fun t ht => D.capNativeOperator_eq x d S hS theta hR hAb s t ht)

def P012IncomingAxisFrame.capInverseOperator (t : Model 4) : ActualModelEnd :=
  ContinuousLinearMap.adjoint (D.capNativeOperator x d S hS theta hR hAb s t)

theorem P012IncomingAxisFrame.capInverseOperator_eq (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) :
    D.capInverseOperator x d S hS theta hR hAb s t =
      D.inverseOperator x d S hS theta hR hAb s t := by
  unfold P012IncomingAxisFrame.capInverseOperator P012IncomingAxisFrame.inverseOperator
  rw [D.capNativeOperator_eq x d S hS theta hR hAb s t ht]

theorem P012IncomingAxisFrame.joint_frame_smooth :
    ContDiffOn ℝ ∞ (fun z : Model 4 × AdjointModel => D.X z.1 z.2)
      (Metric.ball (a : Model 4) D.radius ×ˢ univ) :=
  (D.smooth.comp contDiff_fst.contDiffOn (fun _ h => h.1)).clm_apply contDiff_snd.contDiffOn

theorem P012IncomingAxisFrame.joint_inverse_smooth :
    ContDiffOn ℝ ∞
      (fun z : Model 4 × AdjointModel => D.inverseOperator x d S hS theta hR hAb s z.1 z.2)
      (Metric.ball (a : Model 4) D.radius ×ˢ univ) :=
  ((D.inverse_smooth x d S hS theta hR hAb s).comp contDiff_fst.contDiffOn
    (fun _ h => h.1)).clm_apply contDiff_snd.contDiffOn

/-- Every finite mixed native seam jet, including on the original divisor.
    The comparison is between the actual completed cap representative and
    the retained physical-frame representative in the same original chart. -/
theorem P012IncomingAxisFrame.all_native_mixed_seam_jets (m : ℕ)
    (t : Model 4) (ht : t ∈ Metric.ball (a : Model 4) D.radius) (A : AdjointModel) :
    iteratedFDeriv ℝ m
      (fun z : Model 4 × AdjointModel => D.capNativeOperator x d S hS theta hR hAb s z.1 z.2) (t,A) =
    iteratedFDeriv ℝ m (fun z : Model 4 × AdjointModel => D.X z.1 z.2) (t,A) := by
  have he : (fun z : Model 4 × AdjointModel => D.capNativeOperator x d S hS theta hR hAb s z.1 z.2)
      =ᶠ[𝓝 (t,A)] (fun z : Model 4 × AdjointModel => D.X z.1 z.2) := by
    filter_upwards [(Metric.isOpen_ball.prod isOpen_univ).mem_nhds (show (t,A) ∈
      Metric.ball (a : Model 4) D.radius ×ˢ (univ : Set AdjointModel) from ⟨ht,mem_univ _⟩)] with z hz
    rw [D.capNativeOperator_eq x d S hS theta hR hAb s z.1 hz.1]
  exact (Filter.EventuallyEq.iteratedFDeriv ℝ he m).eq_of_nhds

theorem P012IncomingAxisFrame.all_native_mixed_inverse_seam_jets (m : ℕ)
    (t : Model 4) (ht : t ∈ Metric.ball (a : Model 4) D.radius) (A : AdjointModel) :
    iteratedFDeriv ℝ m
      (fun z : Model 4 × AdjointModel => D.capInverseOperator x d S hS theta hR hAb s z.1 z.2) (t,A) =
    iteratedFDeriv ℝ m
      (fun z : Model 4 × AdjointModel => D.inverseOperator x d S hS theta hR hAb s z.1 z.2) (t,A) := by
  have he : (fun z : Model 4 × AdjointModel => D.capInverseOperator x d S hS theta hR hAb s z.1 z.2)
      =ᶠ[𝓝 (t,A)] (fun z : Model 4 × AdjointModel => D.inverseOperator x d S hS theta hR hAb s z.1 z.2) := by
    filter_upwards [(Metric.isOpen_ball.prod isOpen_univ).mem_nhds (show (t,A) ∈
      Metric.ball (a : Model 4) D.radius ×ˢ (univ : Set AdjointModel) from ⟨ht,mem_univ _⟩)] with z hz
    rw [D.capInverseOperator_eq x d S hS theta hR hAb s z.1 hz.1]
  exact (Filter.EventuallyEq.iteratedFDeriv ℝ he m).eq_of_nhds


/-- The through-axis signed law is the original GG26 finite action itself. -/
theorem P012IncomingAxisFrame.original_finite_signed (j : ℤ)
    (t : Model 4) (ht : t ∈ Metric.ball (a : Model 4) D.radius) (A : AdjointModel) :
    D.X (deckCoordinates n j t)
      (Geometry.GG26.originalFiniteIsometry S.bundle (S.atlas.charts s) (j : ZMod n) A) =
    Geometry.GG26.originalFiniteIsometry S.bundle (S.atlas.charts s) (j : ZMod n) (D.X t A) := by
  rw [Geometry.GG26.originalFiniteIsometry_intCast]
  exact D.signed j t ht A



end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
