/- P012 fixed-radius/fixed-L replay against the hash-locked current GG05 inputs. Old C0 resynthesis wrappers and unused unavailable imports are omitted. -/
import P012IncomingReplay.GG31SignedParameterGermsChartPacket
import P012IncomingReplay.GG31IncomingSelectedParameter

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
local instance p012_GG31SignedNativeGaugeGermsChartPacket_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31SignedNativeGaugeGermsChartPacket_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31SignedNativeGaugeGermsChartPacket_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31SignedNativeGaugeGermsChartPacket_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31SignedNativeGaugeGermsChartPacket_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
abbrev IncomingPuncturedCollarParametersWithD5DeckChartPacket := KnotHolonomy.Family.KnotComplement.Complement unknotRepresentative × capAttachmentTimeOpen x d
local instance p012_GG31SignedNativeGaugeGermsChartPacket_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
local notation "Ip" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "P" => IncomingPuncturedCollarParametersWithD5DeckChartPacket x d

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

private theorem originalIncomingNativeCapProjection_attachment (c : capAttachmentTimeOpen x d) (n : ℕ)
    (p : KnotHolonomy.Family.KnotComplement.Complement unknotRepresentative) :
    actualIncomingNativeCapProjection n (incomingAttachmentComplementPoint x d (p,c)) =
      incomingAttachmentComplementPoint x d (incomingNativeBoundaryMap n p,c) := by
  let b := capAttachmentWidth x d
  let l := 1 - c.val / (2*b)
  have hl : 0 < l := lt_trans (by norm_num)
    (incomingRadiusClock b (capAttachmentWidth_pos x d) c).property.1
  have ha (q : KnotHolonomy.Family.KnotComplement.Complement unknotRepresentative) : (incomingAttachmentComplementPoint x d (q,c)).val.val =
      l • (q.val : KnotHolonomy.Dots.SharedGeometry.E4) := incomingComplementCollarPoint_value b (capAttachmentWidth_pos x d) (q,c)
  apply Subtype.ext
  apply Subtype.ext
  calc
    _ = incomingNativeCover n ((incomingAttachmentComplementPoint x d (p,c)).val.val) :=
      actualIncomingNativeCapProjection_value n _
    _ = incomingNativeCover n (l • (p.val : KnotHolonomy.Dots.SharedGeometry.E4)) := congrArg (incomingNativeCover n) (ha p)
    _ = l • incomingNativeCover n (p.val : KnotHolonomy.Dots.SharedGeometry.E4) := incomingNativeCover_nonneg_smul n l hl.le _
    _ = l • ((incomingNativeBoundaryMap n p).val : KnotHolonomy.Dots.SharedGeometry.E4) :=
      congrArg (fun v : KnotHolonomy.Dots.SharedGeometry.E4 => l • v) (incomingNativeBoundaryMap_value n p).symm
    _ = _ := (ha (incomingNativeBoundaryMap n p)).symm

variable (n : ℕ) (G : Completion.Geometry d.disk)

/- The true downstairs overlap posting before attaching the proof that it
lies off the original surface. -/
private theorem incomingWholePuncturedRetainedPosting_value (p : P) :
    actualIncomingOverlap x d G
      ((actualIncomingNativeCapProjection n (incomingAttachmentComplementPoint x d p)).val) =
      incomingAttachmentOriginalPoint x d G ((incomingNativeBoundaryMap n p.1).val,p.2) := by
  obtain ⟨u,c⟩ := p
  rw [originalIncomingNativeCapProjection_attachment, incomingAttachmentComplementPoint_readback]
  exact actualIncomingOverlap_on x d G ((incomingNativeBoundaryMap n u).val,c)

private def incomingWholePuncturedRetainedPosting (p : P) : ASDGeometry.Complement G :=
  ⟨(actualIncomingOverlap x d G
      ((actualIncomingNativeCapProjection n (incomingAttachmentComplementPoint x d p)).val)).val, by
    rw [incomingWholePuncturedRetainedPosting_value x d n G p]
    exact fun h => (incomingNativeBoundaryMap n p.1).property
      ((actualEndDiffeomorph_divisor_iff G false
        ((incomingNativeBoundaryMap n p.1).val,capAttachmentShift x d p.2)).mp h)⟩

private theorem incomingWholePuncturedRetainedPosting_mem (p : P) :
    (incomingWholePuncturedRetainedPosting x d n G p).val ∈ actualEndOpen G false := by
  change (actualIncomingOverlap x d G
    ((actualIncomingNativeCapProjection n (incomingAttachmentComplementPoint x d p)).val)).val ∈ _
  rw [incomingWholePuncturedRetainedPosting_value x d n G p]
  exact (actualEndDiffeomorph G false
    ((incomingNativeBoundaryMap n p.1).val,capAttachmentShift x d p.2)).property

private theorem incomingWholePuncturedRetainedPosting_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff Ip (𝓡 4) ∞ (incomingWholePuncturedRetainedPosting x d n G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have h1 : ContMDiff Ip (𝓡 3) ∞ (fun p : P => p.1) := contMDiff_fst
  have h2 : ContMDiff Ip 𝓘(ℝ,ℝ) ∞ (fun p : P => p.2) := contMDiff_snd
  have hγ : ContMDiff Ip (𝓡 3) ∞ (fun p : P => (incomingNativeBoundaryMap n p.1).val) :=
    (contMDiff_subtype_val (U := complementOpen unknotRepresentative)).comp
      ((incomingNativeBoundaryMap_smooth n).comp h1)
  have hp : ContMDiff Ip SphereTimeModel ∞
      (fun p : P => ((incomingNativeBoundaryMap n p.1).val,p.2)) := hγ.prodMk h2
  have hv := (contMDiff_subtype_val (U := capAttachmentOriginalPiece x d G)).comp
    ((incomingAttachmentOriginalPoint_smooth x d G).comp hp)
  apply (ContMDiff.subtypeVal_comp_iff G.complementOpen _).mp
  have he : (fun p => (incomingWholePuncturedRetainedPosting x d n G p).val) =
      fun p => (incomingAttachmentOriginalPoint x d G ((incomingNativeBoundaryMap n p.1).val,p.2)).val :=
    funext (fun p => congrArg Subtype.val (incomingWholePuncturedRetainedPosting_value x d n G p))
  simpa only [Function.comp_def, he] using hv

private theorem incomingWholePuncturedRetainedPosting_endBoundary (a : physicalEndOpen G false) (p : P) :
    endBoundary G false a (incomingWholePuncturedRetainedPosting x d n G p) =
      incomingNativeBoundaryMap n p.1 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q := incomingWholePuncturedRetainedPosting x d n G p
  let e := actualEndDiffeomorph G false
  let y := ((incomingNativeBoundaryMap n p.1).val, capAttachmentShift x d p.2)
  have hq := incomingWholePuncturedRetainedPosting_mem x d n G p
  have hParam : endParameter G false a q = y := by
    apply e.injective
    apply Subtype.ext
    exact (endParameter_base G false a q hq).trans
      (congrArg Subtype.val (incomingWholePuncturedRetainedPosting_value x d n G p))
  apply Subtype.ext
  rw [endBoundary_eq G false a q hq]
  exact congrArg Prod.fst hParam


variable {n} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (theta : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (hAb : AbelianBoundary S)

local notation "Iu" => (𝓘(ℝ,Model 4))

private theorem currentSelectedIncomingGauge_parallel
    (U : TopologicalSpace.Opens (Model 4)) (P₀ : U → P)
    (hP₀ : ContMDiff Iu Ip ∞ P₀) (a : physicalEndOpen S.completion false)
    (y : U) (v : TangentSpace Iu y) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let W := incomingWholePuncturedRetainedPosting x d n S.completion ∘ P₀
    let Q := incomingAttachmentComplementPoint x d ∘ P₀
    let g := fun q => (actualIncomingNativeCapGauge S hS theta hR hAb q : Matrix (Fin 2) (Fin 2) ℂ)
    let B := endBoundary S.completion false a
    mvfderiv Iu (g ∘ Q) y v +
      (S.boundary false).val (B (W y)) (mfderiv Iu (𝓡 3) (B ∘ W) y v) * g (Q y) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro W Q g B
  let F := fun q : incomingComplementOpen =>
    incomingRadialProjection (actualIncomingNativeCapProjection n q)
  have hQ := (((incomingWholePuncturedCapPosting_smooth x d).comp hP₀) y).mdifferentiableAt (by simp)
  have hW := (((incomingWholePuncturedRetainedPosting_smooth x d n S.completion).comp hP₀) y).mdifferentiableAt (by simp)
  have hF := ((incomingRadialProjection_smooth.comp
    (actualIncomingNativeCapProjection_smooth n)) (Q y)).mdifferentiableAt (by simp)
  have hB := (endBoundary_contMDiffAt S.completion false a (W y)
    (incomingWholePuncturedRetainedPosting_mem x d n S.completion (P₀ y))).mdifferentiableAt (by simp)
  have hg := ((actualIncomingNativeCapGauge_matrix_smooth S hS theta hR hAb)
    (Q y)).mdifferentiableAt (by simp)
  have he : F ∘ Q = B ∘ W := by
    funext z
    change incomingRadialProjection (actualIncomingNativeCapProjection n
      (incomingAttachmentComplementPoint x d (P₀ z))) = endBoundary S.completion false a
        (incomingWholePuncturedRetainedPosting x d n S.completion (P₀ z))
    rw [actualIncomingNativeCapProjection_radial, incomingRadialProjection_attachment,
      incomingWholePuncturedRetainedPosting_endBoundary]
  have hd : mfderiv (𝓡 4) (𝓡 3) F (Q y) (mfderiv Iu (𝓡 4) Q y v) =
      mfderiv Iu (𝓡 3) (B ∘ W) y v := by
    calc
      _ = mfderiv Iu (𝓡 3) (F ∘ Q) y v := (mfderiv_comp_apply_of_eq y hF hQ rfl v).symm
      _ = _ := by rw [he]
  have hp := actualIncomingNativeCapGauge_parallel S hS theta hR hAb (Q y)
    (mfderiv Iu (𝓡 4) Q y v)
  change mvfderiv (𝓡 4) g (Q y) (mfderiv Iu (𝓡 4) Q y v) +
    (S.boundary false).val (F (Q y)) (mfderiv (𝓡 4) (𝓡 3) F (Q y)
      (mfderiv Iu (𝓡 4) Q y v)) * g (Q y) = 0 at hp
  have hb : F (Q y) = B (W y) := congrFun he y
  have hval := congrArg
    (fun z : KnotHolonomy.Family.KnotComplement.Complement unknotRepresentative =>
      (S.boundary false).val z (mfderiv Iu (𝓡 3) (B ∘ W) y v)) hb
  rw [hd] at hp
  rw [mvfderiv_comp_apply_of_eq y hg hQ rfl v, ← hval]
  exact hp

/- In the same actual selected chart and witnessed native parameter, the
original cap gauge is parallel for the literal retained boundary pullback.
The physical posting witness and gauge equation share precisely one P. -/
def OriginalGG07IncomingGaugeGermsWithD5DeckChartPacket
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
          ∀ (a : physicalEndOpen S.completion false) (y : U) (v : TangentSpace Iu y),
            let Q := incomingAttachmentComplementPoint x d ∘ P₀
            let g := fun q => (actualIncomingNativeCapGauge S hS theta hR hAb q : Matrix (Fin 2) (Fin 2) ℂ)
            let B := endBoundary S.completion false a
            mvfderiv Iu (g ∘ Q) y v +
              (S.boundary false).val (B (W y)) (mfderiv Iu (𝓡 3) (B ∘ W) y v) * g (Q y) = 0

theorem originalGG07IncomingGaugeGerms_of_parameterWithD5DeckChartPacket
    (p : Completion.Surface d.disk) (a₀ : axisPlane) (δ : ℝ)
    (L : C(axisBox a₀ δ, IncomingNativeFilledSeam x d n))
    (D : OriginalGG07IncomingParameterGermsWithD5DeckChartPacket x d n S p a₀ δ L) :
    OriginalGG07IncomingGaugeGermsWithD5DeckChartPacket x d S hS theta hR hAb p a₀ δ L := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨hδ,keepDeck,keepCharts,hop,post,ρ,hρ,hρδ,hsupport,charts⟩ := D
  refine ⟨hδ,keepDeck,keepCharts,hop,post,ρ,hρ,hρδ,hsupport,?_⟩
  intro q₀ hq₀
  obtain ⟨U,hU,P₀,hP₀,good⟩ := charts q₀ hq₀
  let W := incomingWholePuncturedRetainedPosting x d n S.completion ∘ P₀
  refine ⟨U,hU,P₀,hP₀,W,?_,?_,fun y => rfl,?_,?_⟩
  · exact (incomingWholePuncturedRetainedPosting_smooth x d n S.completion).comp hP₀
  · intro y
    exact incomingWholePuncturedRetainedPosting_mem x d n S.completion (P₀ y)
  · intro q h
    obtain ⟨_,_,hQ,hW⟩ := good q h
    exact ⟨hQ,hW⟩
  · intro a y v
    exact currentSelectedIncomingGauge_parallel x d S hS theta hR hAb U P₀ hP₀ a y v

#print axioms originalGG07IncomingGaugeGerms_of_parameterWithD5DeckChartPacket
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
