/- P012 fixed-radius/fixed-L replay against the hash-locked current GG05 inputs. Old C0 resynthesis wrappers and unused unavailable imports are omitted. -/
import P012IncomingReplay.GG31SignedNativeGaugeGermsChartPacket
import P012IncomingReplay.GG31IncomingSelectedGaugeCurrent

noncomputable section
set_option autoImplicit false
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
local instance p012_GG31SignedNormalizedAdjointGermsChartPacket_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31SignedNormalizedAdjointGermsChartPacket_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31SignedNormalizedAdjointGermsChartPacket_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31SignedNormalizedAdjointGermsChartPacket_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31SignedNormalizedAdjointGermsChartPacket_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
local notation "P" => IncomingPuncturedCollarParameters x d
local instance p012_GG31SignedNormalizedAdjointGermsChartPacket_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
local notation "Ip" => (𝓡 3).prod 𝓘(ℝ,ℝ)

private theorem incomingWholePuncturedCapPosting_smooth :
    ContMDiff Ip (𝓡 4) ∞ (incomingAttachmentComplementPoint x d) := by
  apply (ContMDiff.subtypeVal_comp_iff incomingComplementOpen _).mp
  apply (ContMDiff.subtypeVal_comp_iff incomingCapBall _).mp
  have h1 : ContMDiff Ip (𝓡 3) ∞ (fun p : P => p.1) := contMDiff_fst
  have h2 : ContMDiff Ip 𝓘(ℝ,ℝ) ∞ (fun p : P => p.2) := contMDiff_snd
  have hp : ContMDiff Ip (𝓡 4) ∞ (fun p : P => (p.1.val : KnotHolonomy.Dots.SharedGeometry.E4)) :=
    (contMDiff_coe_sphere.comp (contMDiff_subtype_val (U := complementOpen unknotRepresentative))).comp h1
  have ht : ContMDiff Ip 𝓘(ℝ,ℝ) ∞ (fun p : P => p.2.val) :=
    (contMDiff_subtype_val (U := capAttachmentTimeOpen x d)).comp h2
  have hh : ContMDiff Ip 𝓘(ℝ,ℝ) ∞
      (fun p : P => p.2.val * (2 * capAttachmentWidth x d)⁻¹) :=
    ht.mul contMDiff_const
  have hl : ContMDiff Ip 𝓘(ℝ,ℝ) ∞
      (fun p : P => 1 - p.2.val / (2 * capAttachmentWidth x d)) := by
    simpa only [div_eq_mul_inv] using ((contMDiff_const (c := (1 : ℝ))).sub hh)
  have hs := hl.smul hp
  have he : (fun p : P => (incomingAttachmentComplementPoint x d p).val.val) =
      ((fun p : P => 1 - p.2.val / (2 * capAttachmentWidth x d)) •
        fun p : P => (p.1.val : KnotHolonomy.Dots.SharedGeometry.E4)) := by
    funext p
    change (incomingAttachmentComplementPoint x d p).val.val =
      (1 - p.2.val / (2 * capAttachmentWidth x d)) • (p.1.val : KnotHolonomy.Dots.SharedGeometry.E4)
    exact incomingComplementCollarPoint_value _ _ p
  change ContMDiff Ip (𝓡 4) ∞ (fun p : P => (incomingAttachmentComplementPoint x d p).val.val)
  rw [he]
  exact hs

open SourceActualTwoCapAdjointParallelGauge SourceActualTwoCapFrameConnection
open KnotHolonomy.Analysis.SU2AngularConnection (su2)
local notation "Iu" => (𝓘(ℝ,Model 4))

variable {n} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (theta : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (hAb : AbelianBoundary S)

private theorem currentSelectedAdjoint_exact
    (U : TopologicalSpace.Opens (Model 4)) (P₀ : U → P)
    (hP₀ : ContMDiff Iu Ip ∞ P₀) (y : U) (v : TangentSpace Iu y) (B : su2)
    (h : let Q := incomingAttachmentComplementPoint x d ∘ P₀
      mvfderiv Iu (fun r => (actualIncomingNativeCapGauge S hS theta hR hAb (Q r) :
          Matrix (Fin 2) (Fin 2) ℂ)) y v +
        (B : Matrix (Fin 2) (Fin 2) ℂ) *
          (actualIncomingNativeCapGauge S hS theta hR hAb (Q y) :
            Matrix (Fin 2) (Fin 2) ℂ) = 0)
    (A : AdjointModel) :
    let Q := incomingAttachmentComplementPoint x d ∘ P₀
    let g := fun r => actualIncomingNativeCapGauge S hS theta hR hAb (Q r)
    let E := fun r => actualModelGaugeOperator (g r) A
    mvfderiv Iu E y v + actualEndModelCoefficient B (E y) = 0 := by
  intro Q g E
  have hQ : ContMDiff Iu (𝓡 4) ∞ Q :=
    (incomingWholePuncturedCapPosting_smooth x d).comp hP₀
  have hg : MDifferentiableAt Iu 𝓘(ℝ,Matrix (Fin 2) (Fin 2) ℂ)
      (fun r => (g r : Matrix (Fin 2) (Fin 2) ℂ)) y := by
    exact (((actualIncomingNativeCapGauge_matrix_smooth S hS theta hR hAb).comp hQ) y).mdifferentiableAt (by simp)
  change mvfderiv Iu (fun r => (g r : Matrix (Fin 2) (Fin 2) ℂ)) y v +
    (B : Matrix (Fin 2) (Fin 2) ℂ) * (g y : Matrix (Fin 2) (Fin 2) ℂ) = 0 at h
  change mvfderiv Iu (fun r => actualModelGaugeOperator (g r) A) y v +
    actualEndModelCoefficient B (actualModelGaugeOperator (g y) A) = 0
  exact actualModelGauge_parallel Iu g hg B v h A


def OriginalGG07IncomingAdjointGermsWithD5DeckChartPacket
    (p : Completion.Surface d.disk) (a₀ : axisPlane) (δ : ℝ)
    (L : C(axisBox a₀ δ, IncomingNativeFilledSeam x d n)) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  0 < δ ∧
    (∃ hn : 0<n, KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming829DeckData x d n hn L) ∧
    GG31OriginalIncomingFullNativeCharts x d n S p a₀ δ L ∧
    IsOpenEmbedding (fun q => incoming773LiftPoint x d n (L q)) ∧
    (∀ q, originalCollarAmbient x d S.completion false (L q).val.1 =
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρ : ρ ≤ δ,
      (∀ q : axisBox a₀ ρ, originalBoxPos (full778_shrink hρ q) ∈
        uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
    ∀ q₀ : axisBox a₀ δ, (L q₀).val.2 ≠ 0 →
    ∃ U : TopologicalSpace.Opens (Model 4), originalBoxPos q₀ ∈ U ∧
      ∃ P₀ : U → P, ContMDiff Iu Ip ∞ P₀ ∧
        ∃ W : U → ASDGeometry.Complement S.completion,
          ContMDiff Iu (𝓡 4) ∞ W ∧
          (∀ y, (W y).val ∈ actualEndOpen S.completion false) ∧
          (∀ y, (W y).val = (actualIncomingOverlap x d S.completion
            (actualIncomingNativeCapProjection n (incomingAttachmentComplementPoint x d (P₀ y))).val).val) ∧
          (∀ (q : axisBox a₀ δ) (h : originalBoxPos q ∈ U),
            (incomingAttachmentComplementPoint x d (P₀ ⟨originalBoxPos q,h⟩)).val =
              incoming773LiftPoint x d n (L q) ∧
            (W ⟨originalBoxPos q,h⟩).val =
              uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
          ∀ (a : physicalEndOpen S.completion false) (y : U) (v : TangentSpace Iu y) (A : AdjointModel),
            let Q := incomingAttachmentComplementPoint x d ∘ P₀
            let g := fun q => actualIncomingNativeCapGauge S hS theta hR hAb (Q q)
            let b := endBoundary S.completion false a
            let z := b (W y)
            let u := mfderiv Iu (𝓡 3) (b ∘ W) y v
            let B : su2 := ⟨(S.boundary false).val z u,(S.boundary false).property.1 z u⟩
            let E := fun q => actualModelGaugeOperator (g q) A
            mvfderiv Iu E y v + actualEndModelCoefficient B (E y) = 0

theorem originalGG07IncomingAdjointGerms_of_gaugeGermsWithD5DeckChartPacket
    (p : Completion.Surface d.disk) (a₀ : axisPlane) (δ : ℝ)
    (L : C(axisBox a₀ δ, IncomingNativeFilledSeam x d n))
    (D : OriginalGG07IncomingGaugeGermsWithD5DeckChartPacket x d S hS theta hR hAb p a₀ δ L) :
    OriginalGG07IncomingAdjointGermsWithD5DeckChartPacket x d S hS theta hR hAb p a₀ δ L := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨hδ,keepDeck,keepCharts,hop,post,ρ,hρ,hρδ,hsupport,charts⟩ := D
  refine ⟨hδ,keepDeck,keepCharts,hop,post,ρ,hρ,hρδ,hsupport,?_⟩
  intro q₀ hq₀
  obtain ⟨U,hU,P₀,hP₀,W,hWs,hm,hvalue,hsame,hgauge⟩ := charts q₀ hq₀
  refine ⟨U,hU,P₀,hP₀,W,hWs,hm,hvalue,hsame,?_⟩
  intro a y v A
  let b := endBoundary S.completion false a
  let z := b (W y)
  let u := mfderiv Iu (𝓡 3) (b ∘ W) y v
  let B : su2 := ⟨(S.boundary false).val z u,(S.boundary false).property.1 z u⟩
  exact currentSelectedAdjoint_exact x d S hS theta hR hAb U P₀ hP₀ y v B (hgauge a y v) A

#print axioms originalGG07IncomingAdjointGerms_of_gaugeGermsWithD5DeckChartPacket
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
