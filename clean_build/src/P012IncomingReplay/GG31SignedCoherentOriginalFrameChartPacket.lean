/- P012 fixed-radius/fixed-L replay against the hash-locked current GG05 inputs. Old C0 resynthesis wrappers and unused unavailable imports are omitted. -/
import P012IncomingReplay.GG31SignedNormalizedAdjointGermsChartPacket
import P012IncomingReplay.GG31IncomingSelectedAxisRoot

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
local instance p012_GG31SignedCoherentOriginalFrameChartPacket_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31SignedCoherentOriginalFrameChartPacket_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31SignedCoherentOriginalFrameChartPacket_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31SignedCoherentOriginalFrameChartPacket_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31SignedCoherentOriginalFrameChartPacket_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
local instance p012_GG31SignedCoherentOriginalFrameChartPacket_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
local notation "Ip" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "P" => IncomingPuncturedCollarParameters x d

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

open SourceActualTwoCapEndFrame SourceActualTwoCapEndFrameSmooth SourceActualTwoCapFrameConnection
open SourceActualTwoCapAdjointParallelGauge
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature

local notation "Iu" => (𝓘(ℝ,Model 4))
local notation "GM" => (AdjointModel →L[ℝ] AdjointModel)
local instance p012_GG31SignedCoherentOriginalFrameChartPacket_local_7 : NormedAddCommGroup GM := ContinuousLinearMap.toNormedAddCommGroup
local instance p012_GG31SignedCoherentOriginalFrameChartPacket_local_8 : NormedSpace ℝ GM := ContinuousLinearMap.toNormedSpace
set_option synthInstance.maxHeartbeats 85000

private theorem gg31CurrentSelected_evalDeriv {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : TopologicalSpace.Opens (Model 4)) (I : U → (X →L[ℝ] X)) (E : U → X) (y : U)
    (hI : MDifferentiableAt Iu 𝓘(ℝ,(X →L[ℝ] X)) I y) (hE : MDifferentiableAt Iu 𝓘(ℝ,X) E y)
    (v : TangentSpace Iu y) :
    mvfderiv Iu (fun r => I r (E r)) y v =
      (mvfderiv Iu I y v) (E y) + I y (mvfderiv Iu E y v) := by
  let V := fun r : U => (I r,E r)
  let ev := fun p : (X →L[ℝ] X) × X => p.1 p.2
  have hV : MDifferentiableAt Iu 𝓘(ℝ,(X →L[ℝ] X) × X) V y := hI.prodMk_space hE
  let L := ContinuousLinearMap.fst ℝ (X →L[ℝ] X) X
  let R := ContinuousLinearMap.snd ℝ (X →L[ℝ] X) X
  have h : DifferentiableAt ℝ ev (V y) :=
    (L.differentiableAt.clm_apply R.differentiableAt)
  have d1 := mvfderiv_comp_apply_of_eq y L.differentiableAt.mdifferentiableAt hV rfl v
  have d2 := mvfderiv_comp_apply_of_eq y R.differentiableAt.mdifferentiableAt hV rfl v
  have e1 : (mfderiv Iu 𝓘(ℝ,(X →L[ℝ] X) × X) V y v).1 = mvfderiv Iu I y v := by
    rw [mvfderiv_eq_fderiv, L.fderiv] at d1
    exact d1.symm
  have e2 : (mfderiv Iu 𝓘(ℝ,(X →L[ℝ] X) × X) V y v).2 = mvfderiv Iu E y v := by
    rw [mvfderiv_eq_fderiv, R.fderiv] at d2
    exact d2.symm
  have he := mvfderiv_comp_apply_of_eq y h.mdifferentiableAt hV rfl v
  rw [mvfderiv_eq_fderiv] at he
  change mvfderiv Iu (fun r => I r (E r)) y v =
    fderiv ℝ ev (V y) (mfderiv Iu 𝓘(ℝ,(X →L[ℝ] X) × X) V y v) at he
  have hh := (L.hasFDerivAt (x:=V y)).clm_apply (R.hasFDerivAt (x:=V y))
  have hf := congrArg (fun F : (X →L[ℝ] X) × X →L[ℝ] X =>
    F (mfderiv Iu 𝓘(ℝ,(X →L[ℝ] X) × X) V y v)) hh.fderiv
  rw [he]
  change fderiv ℝ ev (V y) _ = I y (mfderiv Iu 𝓘(ℝ,(X →L[ℝ] X) × X) V y v).2 +
      (mfderiv Iu 𝓘(ℝ,(X →L[ℝ] X) × X) V y v).1 (E y) at hf
  rw [e1,e2] at hf
  exact hf.trans (add_comm _ _)

variable {n} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (theta : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (hAb : AbelianBoundary S)
variable (s : Completion.Surface d.disk)
local notation "Csel" => S.atlas.charts s

/- The actual cap frame expressed in the exact original selected retained
frame has zero covariant derivative at every true supported regular
original root. The identical CP024 W and Q supply both terms. -/
private theorem gg31LocalRelativeFrameWithChartPacket
    (a₀ : axisPlane) (δ : ℝ)
    (L : C(axisBox a₀ δ, IncomingNativeFilledSeam x d n)) (D : OriginalGG07IncomingAdjointGermsWithD5DeckChartPacket x d S hS theta hR hAb s a₀ δ L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    0 < δ ∧
    (∃ hn : 0<n, KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming829DeckData x d n hn L) ∧
    GG31OriginalIncomingFullNativeCharts x d n S s a₀ δ L ∧
    (∀ q, originalCollarAmbient x d S.completion false (L q).val.1 =
      uniformizingMap S.completion n (Csel).chart (originalBoxPos q)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρ : ρ ≤ δ,
    (∀ q : axisBox a₀ ρ, originalBoxPos (full778_shrink hρ q) ∈
       uniformizingSource S.completion n (Csel).chart) ∧
    ∀ q₀ : axisBox a₀ ρ, (L (full778_shrink hρ q₀)).val.2 ≠ 0 →
      let q := full778_shrink hρ q₀
      ∃ U : TopologicalSpace.Opens (Model 4), ∃ hU : originalBoxPos q ∈ U,
      ∃ P₀ : U → P, ContMDiff Iu Ip ∞ P₀ ∧
      (∀ (r : axisBox a₀ δ) (hr : originalBoxPos r ∈ U),
        (incomingAttachmentComplementPoint x d (P₀ ⟨originalBoxPos r,hr⟩)).val =
          incoming773LiftPoint x d n (L r)) ∧
      ∃ z : ActualOriginalOffAxis S.bundle Csel, z.val = originalBoxPos q ∧
        (coverPoint n (Csel).chart z).val ∈ actualEndOpen S.completion false ∧
        ∀ (v : TangentSpace Iu (⟨originalBoxPos q,hU⟩ : U)) (A : AdjointModel),
          let y := (⟨originalBoxPos q,hU⟩ : U)
          let j := (Subtype.val : U → Model 4)
          let w := NormedSpace.fromTangentSpace (𝕜:=ℝ) z.val (mfderiv Iu Iu j y v)
          let Q := incomingAttachmentComplementPoint x d ∘ P₀
          let I := actualEndToOriginalModelField S.bundle Csel false
          let J := fun r : U => I (j r) (actualModelGaugeOperator
            (actualIncomingNativeCapGauge S hS theta hR hAb (Q r)) A)
          mvfderiv Iu J y v + referenceCoverCoefficients S hS s z.val w (J y) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨hδ,keepDeck,keepCharts,_hop,_post,ρ,hρ,hρδ,hsupport,charts⟩ := D
  refine ⟨hδ,keepDeck,keepCharts,_post,ρ,hρ,hρδ,hsupport,?_⟩
  intro q₀ hreg
  let q := full778_shrink hρδ q₀
  change (L q).val.2 ≠ 0 at hreg
  obtain ⟨U,hU,P₀,hP₀,W,hW,hm,hlit,hsame,hAdj⟩ := charts q hreg
  let y : U := ⟨originalBoxPos q,hU⟩
  let j : U → Model 4 := Subtype.val
  have post (r : axisBox a₀ δ) (hr : originalBoxPos r ∈ U) :
      (W ⟨originalBoxPos r,hr⟩).val = uniformizingMap S.completion n (Csel).chart (originalBoxPos r) :=
    (hsame r hr).2
  have hww : (W y).val = uniformizingMap S.completion n (Csel).chart (originalBoxPos q) := post q hU
  let z : ActualOriginalOffAxis S.bundle Csel :=
    ⟨originalBoxPos q,hsupport q₀,fun h => (W y).property (hww.symm ▸ h)⟩
  have hpt : W y = coverPoint n (Csel).chart z := Subtype.ext hww
  have hend : (coverPoint n (Csel).chart z).val ∈ actualEndOpen S.completion false :=
    hpt ▸ hm y
  let Q := incomingAttachmentComplementPoint x d ∘ P₀
  have eqQ : Q y = incoming773RegularLift x d n (L q) hreg :=
    Subtype.ext ((hsame q hU).1)
  have ePos : (W y).val = (incomingAttachmentOriginalPoint x d S.completion (L q).val.1).val := by
    have he := hlit y
    change (W y).val = (actualIncomingOverlap x d S.completion (actualIncomingNativeCapProjection n (Q y)).val).val at he
    rw [eqQ, incoming773RegularLift_projection, actualIncomingOverlap_on] at he
    exact he
  have hdeep : 1 < actualAttachedTime d.disk (coverPoint n (Csel).chart z).val := by
    rw [← hpt, ePos]
    change 1 < actualAttachedTime d.disk
      (ASDGeometry.openEndMap (d:=d.disk) false ((L q).val.1.1,capAttachmentShift x d (L q).val.1.2))
    rw [actualAttachedTime_openEnd_all]
    change 1 < 2 + (L q).val.1.2.val
    linarith [(L q).val.1.2.property.1]
  refine ⟨U,hU,P₀,hP₀,fun r hr => (hsame r hr).1,z,rfl,hend,?_⟩
  intro v A
  let w := NormedSpace.fromTangentSpace (𝕜:=ℝ) z.val (mfderiv Iu Iu j y v)
  let I₀ := actualEndToOriginalModelField S.bundle Csel false
  let I : U → GM := I₀ ∘ j
  let E : U → AdjointModel := fun r => actualModelGaugeOperator
    (actualIncomingNativeCapGauge S hS theta hR hAb (Q r)) A
  let J := fun r : U => I r (E r)
  have hdJ : ContMDiff Iu Iu ∞ j := contMDiff_subtype_val (U:=U)
  have hmj := (hdJ y).mdifferentiableAt (by simp)
  have hI₀ := (actualEndToOriginalModelField_contDiffAt S.bundle Csel false z hend).differentiableAt (by simp)
  have hI : MDifferentiableAt Iu 𝓘(ℝ,GM) I y := hI₀.mdifferentiableAt.comp y hmj
  have dI : mvfderiv Iu I y v = fderiv ℝ I₀ z.val w := by
    have h := mvfderiv_comp_apply_of_eq y hI₀.mdifferentiableAt hmj (show j y = z.val from rfl) v
    rw [mvfderiv_eq_fderiv] at h
    exact h
  have Qsmooth : ContMDiff Iu (𝓡 4) ∞ Q := (incomingWholePuncturedCapPosting_smooth x d).comp hP₀
  have gSmooth : ContMDiff Iu 𝓘(ℝ,GM) ∞
      (fun r : U => actualModelGaugeOperator (actualIncomingNativeCapGauge S hS theta hR hAb (Q r))) :=
    (actualIncomingNativeCapGauge_operator_smooth S hS theta hR hAb).comp Qsmooth
  have hE : MDifferentiableAt Iu 𝓘(ℝ,AdjointModel) E y :=
    ((gSmooth.clm_apply contMDiff_const) y).mdifferentiableAt (by simp)
  have dJ := gg31CurrentSelected_evalDeriv U I E y hI hE v
  let anchor : physicalEndOpen S.completion false :=
    ⟨W y,hm y⟩
  have hCoeff := originalGG07IncomingSelected_endCoefficient x d S s a₀ δ q U hU W hW post z rfl (hm y) anchor v
  have adjLaw : mvfderiv Iu E y v + originalEndTangentCoefficient S s false anchor z w (E y) = 0 := by
    rw [hCoeff]
    exact hAdj anchor y v A
  have dE : mvfderiv Iu E y v = -(originalEndTangentCoefficient S s false anchor z w (E y)) :=
    eq_neg_of_add_eq_zero_left adjLaw
  have invLaw := actualEndToOriginalModelField_referencePDE S hS s false anchor z hend hdeep w (E y)
  change mvfderiv Iu J y v + referenceCoverCoefficients S hS s z.val w (J y) = 0
  rw [dJ,dI,dE,map_neg]
  change (fderiv ℝ I₀ z.val w) (E y) + -(I₀ z.val (originalEndTangentCoefficient S s false anchor z w (E y))) +
    referenceCoverCoefficients S hS s z.val w (I₀ z.val (E y)) = 0
  calc
    _ = ((fderiv ℝ I₀ z.val w) (E y) +
        referenceCoverCoefficients S hS s z.val w (I₀ z.val (E y))) +
        -(I₀ z.val (originalEndTangentCoefficient S s false anchor z w (E y))) := by abel
    _ = 0 := by rw [invLaw,add_neg_cancel]

private theorem gg31ActualSubtypeTangent_surjective
    (U : TopologicalSpace.Opens (Model 4)) (y : U) (w : Model 4) :
    ∃ v : TangentSpace Iu y,
      (NormedSpace.fromTangentSpace (𝕜:=ℝ) y.val)
        (mfderiv Iu Iu (Subtype.val : U → Model 4) y v) = w := by
  classical
  let j : U → Model 4 := Subtype.val
  let r : Model 4 → U := fun t => if h : t ∈ U then ⟨t,h⟩ else y
  have hR : r (j y) = y := by simp [r,j,y.property]
  have hO : ∀ᶠ p in 𝓝 (j y), p ∈ U := U.isOpen.mem_nhds y.property
  have hg : j ∘ r =ᶠ[𝓝 (j y)] (id : Model 4 → Model 4) := by
    filter_upwards [hO] with p hp
    simp [j,r,hp]
  have hr : ContMDiffAt Iu Iu ∞ r (j y) :=
    (ContMDiffAt.subtypeVal_comp_iff U r (j y)).mp (contMDiffAt_id.congr_of_eventuallyEq hg)
  have hj : ContMDiff Iu Iu ∞ j := contMDiff_subtype_val (U:=U)
  have hj' : MDifferentiableAt Iu Iu j (r (j y)) :=
    hR.symm ▸ (hj y).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (j y) hj' (hr.mdifferentiableAt (by simp))
  have hc' : mfderiv Iu Iu (j ∘ r) (j y) =
      (mfderiv Iu Iu j y).comp (mfderiv Iu Iu r (j y)) := by
    rw [hR] at hc
    exact hc
  have e := Filter.EventuallyEq.mfderiv_eq (I:=Iu) (I':=Iu) hg
  rw [hc',mfderiv_id] at e
  let w' := (NormedSpace.fromTangentSpace (𝕜:=ℝ) (j y)).symm w
  refine ⟨mfderiv Iu Iu r (j y) w',?_⟩
  exact congrArg (fun F : TangentSpace Iu (j y) →L[ℝ] TangentSpace Iu (j y) =>
    (NormedSpace.fromTangentSpace (𝕜:=ℝ) (j y)) (F w')) e

/- A single exact frame on the actual supported punctured GG07 chart, not
independent pointwise choices of a differentiating map. The fallback in Q
is irrelevant off the genuine open domain. -/
theorem originalGG07IncomingSelected_globalRelativeFrameWithD5DeckChartPacket (a₀ : axisPlane) (δ : ℝ)
    (L : C(axisBox a₀ δ, IncomingNativeFilledSeam x d n))
    (D : OriginalGG07IncomingAdjointGermsWithD5DeckChartPacket x d S hS theta hR hAb s a₀ δ L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    0 < δ ∧
    (∃ hn : 0<n, KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming829DeckData x d n hn L) ∧
    GG31OriginalIncomingFullNativeCharts x d n S s a₀ δ L ∧
    (∀ q, originalCollarAmbient x d S.completion false (L q).val.1 =
      uniformizingMap S.completion n (Csel).chart (originalBoxPos q)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρ : ρ ≤ δ,
      (∀ q : axisBox a₀ ρ, originalBoxPos (full778_shrink hρ q) ∈
        uniformizingSource S.completion n (Csel).chart) ∧
    let k := fun q : axisBox a₀ ρ => originalBoxPos (full778_shrink hρ q)
    let O := {t : Model 4 | ∃ q : axisBox a₀ ρ, k q = t ∧
      (L (full778_shrink hρ q)).val.2 ≠ 0}
    IsOpen O ∧ ∀ t₀ ∈ O, ∃ Q : Model 4 → incomingComplementOpen,
      (∀ (q : axisBox a₀ ρ) (hq : (L (full778_shrink hρ q)).val.2 ≠ 0),
        Q (k q) = incoming773RegularLift x d n (L (full778_shrink hρ q)) hq) ∧
      (∀ t ∈ O, ContMDiffAt Iu (𝓡 4) ∞ Q t) ∧
      let I := actualEndToOriginalModelField S.bundle Csel false
      let J := fun t => (I t).comp (actualModelGaugeOperator
        (actualIncomingNativeCapGauge S hS theta hR hAb (Q t)))
      ContDiffOn ℝ ∞ J O ∧
      (∀ t ∈ O, ∀ A, ‖J t A‖ = ‖A‖) ∧
      (∀ t ∈ O, ∀ v A,
        fderiv ℝ (fun z => J z A) t v + referenceCoverCoefficients S hS s t v (J t A) = 0) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  classical
  obtain ⟨hδ,keepDeck,keepCharts,fullPost,ρ,hρ,hρδ,hsupport,loc⟩ :=
    gg31LocalRelativeFrameWithChartPacket x d S hS theta hR hAb s a₀ δ L D
  let b := fun q : axisBox a₀ ρ => full778_shrink hρδ q
  let k := fun q : axisBox a₀ ρ => originalBoxPos (b q)
  let R := range k
  let O := {t : Model 4 | ∃ q : axisBox a₀ ρ, k q = t ∧ (L (b q)).val.2 ≠ 0}
  have hKo : k = (originalBoxPos : axisBox a₀ ρ → Model 4) := by
    funext q
    rfl
  have hRange : IsOpen R := by
    change IsOpen (range k)
    rw [hKo]
    exact (original786_fullBox_openEmbedding a₀ ρ).isOpen_range
  have hkInj : Function.Injective k := by
    rw [hKo]
    exact (original786_fullBox_openEmbedding a₀ ρ).injective
  have hregIn (U : TopologicalSpace.Opens (Model 4)) (P₀ : U → P)
      (readback : ∀ (r : axisBox a₀ δ) (h : originalBoxPos r ∈ U),
        (incomingAttachmentComplementPoint x d (P₀ ⟨originalBoxPos r,h⟩)).val =
          incoming773LiftPoint x d n (L r))
      (q : axisBox a₀ ρ) (h : k q ∈ U) :
      (L (b q)).val.2 ≠ 0 := by
    intro hz
    let c := incomingAttachmentComplementPoint x d (P₀ ⟨k q,h⟩)
    have hq := readback (b q) h
    have e : incomingNormalCoordinate c.val.val = 0 := by
      change incomingNormalCoordinate (incomingAttachmentComplementPoint x d (P₀ ⟨k q,h⟩)).val.val = 0
      rw [hq,incoming773LiftPoint_normal,hz,map_zero]
    exact c.property ((incomingNormalCoordinate_zero_iff _).mp e)
  have hO : IsOpen O := by
    apply isOpen_iff_mem_nhds.2
    intro t ht
    obtain ⟨q,hq,hr⟩ := ht
    subst t
    obtain ⟨U,hU,P₀,hP₀,readback,z,hz,hend,hlaw⟩ := loc q hr
    apply Filter.mem_of_superset ((U.isOpen.inter hRange).mem_nhds ⟨hU,⟨q,rfl⟩⟩)
    intro t ht
    obtain ⟨r,hr⟩ := ht.2
    exact ⟨r,hr,hregIn U P₀ readback r (hr.symm ▸ ht.1)⟩
  refine ⟨hδ,keepDeck,keepCharts,fullPost,ρ,hρ,hρδ,hsupport,hO,?_⟩
  intro t₀ ht₀
  let q₀ : axisBox a₀ ρ := Classical.choose ht₀
  have hr₀ : (L (b q₀)).val.2 ≠ 0 := (Classical.choose_spec ht₀).2
  let Q : Model 4 → incomingComplementOpen := fun t =>
    if h : t ∈ O then
      incoming773RegularLift x d n (L (b (Classical.choose h))) (Classical.choose_spec h).2
    else incoming773RegularLift x d n (L (b q₀)) hr₀
  have qLiteral (q : axisBox a₀ ρ) (hq : (L (b q)).val.2 ≠ 0) :
      Q (k q) = incoming773RegularLift x d n (L (b q)) hq := by
    have h : k q ∈ O := ⟨q,rfl,hq⟩
    have e := hkInj ((Classical.choose_spec h).1)
    simp only [Q,dite_eq_left h]
    apply Subtype.ext
    exact congrArg (fun r => incoming773LiftPoint x d n (L (b r))) e
  let I := actualEndToOriginalModelField S.bundle Csel false
  let g := fun t => actualModelGaugeOperator (actualIncomingNativeCapGauge S hS theta hR hAb (Q t))
  let J := fun t => (I t).comp (g t)
  have localFacts (t : Model 4) (ht : t ∈ O) :
      ContMDiffAt Iu (𝓡 4) ∞ Q t ∧ ContDiffAt ℝ ∞ J t ∧
      (∀ A, ‖J t A‖ = ‖A‖) ∧ ∀ v A, fderiv ℝ (fun z => J z A) t v +
        referenceCoverCoefficients S hS s t v (J t A) = 0 := by
    obtain ⟨q,hq,hqr⟩ := ht
    subst t
    obtain ⟨U,hU,P₀,hP₀,readback,z,hz,hend,hlaw⟩ := loc q hqr
    let y : U := ⟨k q,hU⟩
    let j : U → Model 4 := Subtype.val
    let Qloc := incomingAttachmentComplementPoint x d ∘ P₀
    have jt : j y = z.val := hz.symm
    have hj : ContMDiff Iu Iu ∞ j := contMDiff_subtype_val (U:=U)
    have hQloc : ContMDiff Iu (𝓡 4) ∞ Qloc :=
      (incomingWholePuncturedCapPosting_smooth x d).comp hP₀
    have hN : j ⁻¹' R ∈ 𝓝 y := (hRange.preimage continuous_subtype_val).mem_nhds ⟨q,rfl⟩
    have he : Q ∘ j =ᶠ[𝓝 y] Qloc := by
      filter_upwards [hN] with t ht
      obtain ⟨r,hr⟩ := ht
      have h : k r ∈ U := hr.symm ▸ t.property
      have e : (⟨k r,h⟩ : U) = t := Subtype.ext hr
      have u : (L (b r)).val.2 ≠ 0 := hregIn U P₀ readback r h
      rw [← e]
      change Q (k r) = Qloc ⟨k r,h⟩
      rw [qLiteral r u]
      exact Subtype.ext (readback (b r) h).symm
    have hAt : ContMDiffAt Iu (𝓡 4) ∞ Q (k q) := by
      exact (contMDiffAt_subtype_iff (U:=U) (f:=Q) (x:=y)).mp
        ((hQloc y).congr_of_eventuallyEq he)
    have hZ : z.val = k q := hz
    have hI : ContDiffAt ℝ ∞ I (k q) := by
      rw [← hZ]
      exact actualEndToOriginalModelField_contDiffAt S.bundle Csel false z hend
    have hg : ContMDiffAt Iu 𝓘(ℝ,GM) ∞ g (k q) :=
      ((actualIncomingNativeCapGauge_operator_smooth S hS theta hR hAb) (Q (k q))).comp (k q) hAt
    have hJ : ContDiffAt ℝ ∞ J (k q) := (hI.contMDiffAt.clm_comp hg).contDiffAt
    have hnorm (A : AdjointModel) : ‖J (k q) A‖ = ‖A‖ := by
      change ‖I (k q) (g (k q) A)‖ = ‖A‖
      calc
        _ = ‖g (k q) A‖ := by
          rw [← hZ]
          exact actualEndToOriginalModelField_norm S.bundle Csel false z hend _
        _ = _ := actualModelGaugeOperator_norm _ A
    refine ⟨hAt,hJ,hnorm,?_⟩
    intro w A
    obtain ⟨v,ev⟩ := gg31ActualSubtypeTangent_surjective U y w
    let Jloc : U → AdjointModel := fun r => I (j r) (actualModelGaugeOperator
      (actualIncomingNativeCapGauge S hS theta hR hAb (Qloc r)) A)
    let Jacol : Model 4 → AdjointModel := fun r => J r A
    have eJ : Jacol ∘ j =ᶠ[𝓝 y] Jloc := by
      filter_upwards [he] with t ht
      change Q (j t) = Qloc t at ht
      change I (j t) (actualModelGaugeOperator (actualIncomingNativeCapGauge S hS theta hR hAb (Q (j t))) A) = _
      rw [ht]
    have atY : Jacol (k q) = Jloc y := eJ.eq_of_nhds
    have hA : ContDiffAt ℝ ∞ Jacol (k q) := hJ.clm_apply contDiffAt_const
    have hDiff := (hA.differentiableAt (by simp)).mdifferentiableAt
    have hDj := (hj y).mdifferentiableAt (by simp)
    have cd := mvfderiv_comp_apply_of_eq y hDiff hDj (show j y = k q from rfl) v
    rw [mvfderiv_eq_fderiv] at cd
    change mvfderiv Iu (Jacol ∘ j) y v = fderiv ℝ Jacol (k q) ((NormedSpace.fromTangentSpace (𝕜:=ℝ) y.val)
      (mfderiv Iu Iu j y v)) at cd
    rw [ev] at cd
    have md := Filter.EventuallyEq.mfderiv_eq (I:=Iu) (I':=𝓘(ℝ,AdjointModel)) eJ
    have me : mvfderiv Iu (Jacol ∘ j) y v = mvfderiv Iu Jloc y v :=
      congrArg (fun F : TangentSpace Iu y →L[ℝ] AdjointModel => F v) md
    have law := hlaw v A
    change mvfderiv Iu Jloc y v +
      referenceCoverCoefficients S hS s z.val
        ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z.val) (mfderiv Iu Iu j y v)) (Jloc y) = 0 at law
    rw [hz] at law
    change _ + referenceCoverCoefficients S hS s (k q)
      ((NormedSpace.fromTangentSpace (𝕜:=ℝ) y.val) (mfderiv Iu Iu j y v)) (Jloc y) = 0 at law
    rw [ev, ← me, cd, ← atY] at law
    exact law
  exact ⟨Q,qLiteral, fun t ht => (localFacts t ht).1,
    fun t ht => (localFacts t ht).2.1.contDiffWithinAt,
    fun t ht => (localFacts t ht).2.2.1, fun t ht => (localFacts t ht).2.2.2⟩

#print axioms originalGG07IncomingSelected_globalRelativeFrameWithD5DeckChartPacket
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
