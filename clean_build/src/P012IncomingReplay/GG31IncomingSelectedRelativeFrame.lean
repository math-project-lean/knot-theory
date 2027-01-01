/- P012 replay against the hash-locked current GG05 inputs. Old C0 resynthesis wrappers and unused unavailable imports are omitted. -/
import P012IncomingReplay.GG31IncomingSelectedTangentCurrent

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
local instance p012_GG31IncomingSelectedRelativeFrame_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31IncomingSelectedRelativeFrame_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31IncomingSelectedRelativeFrame_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31IncomingSelectedRelativeFrame_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31IncomingSelectedRelativeFrame_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
local instance p012_GG31IncomingSelectedRelativeFrame_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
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
local instance p012_GG31IncomingSelectedRelativeFrame_local_7 : NormedAddCommGroup GM := ContinuousLinearMap.toNormedAddCommGroup
local instance p012_GG31IncomingSelectedRelativeFrame_local_8 : NormedSpace ℝ GM := ContinuousLinearMap.toNormedSpace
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
theorem originalGG07IncomingSelected_relativeFrameParallel
    (a₀ : axisPlane) (D : OriginalGG07IncomingAdjointGerms x d S hS theta hR hAb s a₀) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : C(axisBox a₀ δ, IncomingNativeFilledSeam x d n),
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρ : ρ ≤ δ,
    ∀ q₀ : axisBox a₀ ρ, (L (full778_shrink hρ q₀)).val.2 ≠ 0 →
      let q := full778_shrink hρ q₀
      ∃ U : TopologicalSpace.Opens (Model 4), ∃ hU : originalBoxPos q ∈ U,
      ∃ P₀ : U → P, ContMDiff Iu Ip ∞ P₀ ∧
      (∀ (r : axisBox a₀ δ) (hr : originalBoxPos r ∈ U),
        (incomingAttachmentComplementPoint x d (P₀ ⟨originalBoxPos r,hr⟩)).val =
          incoming773LiftPoint x d n (L r)) ∧
      ∃ z : ActualOriginalOffAxis S.bundle Csel, z.val = originalBoxPos q ∧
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
  obtain ⟨δ,hδ,L,_hop,_post,ρ,hρ,hρδ,hsupport,charts⟩ := D
  refine ⟨δ,hδ,L,ρ,hρ,hρδ,?_⟩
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
  refine ⟨U,hU,P₀,hP₀,fun r hr => (hsame r hr).1,z,rfl,?_⟩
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

#print axioms originalGG07IncomingSelected_relativeFrameParallel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
