/- P012 replay: the same explicit delta/L are retained; source imports use only current hash-locked parents. -/
import P012IncomingReplay.GG31OriginalPositiveSelectedPosition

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
local instance p012_GG31OriginalIncomingFullAxisPositiveDeckChartPacket_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31OriginalIncomingFullAxisPositiveDeckChartPacket_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31OriginalIncomingFullAxisPositiveDeckChartPacket_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31OriginalIncomingFullAxisPositiveDeckChartPacket_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31OriginalIncomingFullAxisPositiveDeckChartPacket_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
local instance p012_GG31OriginalIncomingFullAxisPositiveDeckChartPacket_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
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
local instance p012_GG31OriginalIncomingFullAxisPositiveDeckChartPacket_local_7 : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance p012_GG31OriginalIncomingFullAxisPositiveDeckChartPacket_local_8 : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace


private theorem gg31Open_eq_on_closure {E H : Type*} [TopologicalSpace E] [TopologicalSpace H]
    [T2Space H] {U D : Set E} {f g : E → H} (hU : IsOpen U)
    (hD : U ⊆ closure D) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (heq : EqOn f g D) : EqOn f g U := by
  intro x hx
  by_contra hx'
  have hclosed : IsClosed {p : H × H | p.1 = p.2} :=
    isClosed_eq continuous_fst continuous_snd
  have hOpen : IsOpen (U ∩ (fun t => (f t,g t)) ⁻¹' {p : H × H | p.1 = p.2}ᶜ) :=
    (hf.prodMk hg).isOpen_inter_preimage hU hclosed.isOpen_compl
  have hxU : x ∈ (U ∩ (fun t => (f t,g t)) ⁻¹' {p : H × H | p.1 = p.2}ᶜ) := ⟨hx,hx'⟩
  obtain ⟨y,hy⟩ := mem_closure_iff.mp (hD hx) _ hOpen hxU
  exact hy.1.2 (heq hy.2)

/-- The actual full-axis normalized incoming frame has the literal original
positive deck law on the genuine selected overlap, including its original
axis center. Same signed D5 witness and full original retained PDE. -/
theorem originalGG07IncomingSelected_fullAxisPositiveDeckChartPacket
    (hPos : PositiveNormalConvention S) (a₀ : axisPlane) (δ : ℝ)
    (L : C(axisBox a₀ δ, IncomingNativeFilledSeam x d n))
    (D : OriginalGG07IncomingAdjointGermsWithD5DeckChartPacket x d S hS theta hR hAb s a₀ δ L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    0 < δ ∧
    (∃ hn : 0<n, Incoming829DeckData x d n hn L) ∧
    GG31OriginalIncomingFullNativeCharts x d n S s a₀ δ L ∧
    (∀ q, originalCollarAmbient x d S.completion false (L q).val.1 =
      uniformizingMap S.completion n (Csel).chart (originalBoxPos q)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρ : ρ ≤ δ,
    (∀ q : axisBox a₀ ρ, originalBoxPos (full778_shrink hρ q) ∈
      uniformizingSource S.completion n (Csel).chart) ∧
    let k := fun q : axisBox a₀ ρ => originalBoxPos (full778_shrink hρ q)
    let O := {t : Model 4 | ∃ q : axisBox a₀ ρ, k q = t ∧
      (L (full778_shrink hρ q)).val.2 ≠ 0}
    ∃ U : Set (Model 4), IsOpen U ∧ (a₀ : Model 4) ∈ U ∧ U ⊆ range k ∧
    ∃ Q : Model 4 → incomingComplementOpen,
    (∀ (q : axisBox a₀ ρ) (hq : (L (full778_shrink hρ q)).val.2 ≠ 0),
      Q (k q) = incoming773RegularLift x d n (L (full778_shrink hρ q)) hq) ∧
    (∀ t ∈ O, ContMDiffAt Iu (𝓡 4) ∞ Q t) ∧
    let I := actualEndToOriginalModelField S.bundle Csel false
    let J := fun t => (I t).comp (actualModelGaugeOperator
      (actualIncomingNativeCapGauge S hS theta hR hAb (Q t)))
    ∃ X : Model 4 → ActualModelEnd, ContDiffOn ℝ ∞ X U ∧
      EqOn X J (U ∩ O) ∧
      (∀ t ∈ U, ∀ A, ‖X t A‖ = ‖A‖) ∧
      (∀ t ∈ U, ∀ v A,
        fderiv ℝ (fun p => X p A) t v + referenceCoverCoefficients S hS s t v (X t A) = 0) ∧
      deckCoordinates n 1 (a₀ : Model 4) ∈ U ∧
      ∀ t ∈ U, deckCoordinates n 1 t ∈ U → ∀ A : AdjointModel,
        X (deckCoordinates n 1 t) ((Csel).isotropy 1 A) = (Csel).isotropy 1 (X t A) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  classical
  obtain ⟨hδ,deck,keepCharts,hPost,ρ,hρ,hρδ,hSup,U,hU,hz,hUR,Q,hQ,hQsmooth,X,hX,hEq,hNorm,hAll⟩ :=
    originalGG07IncomingSelected_relativeFrame_extendsAxisWithD5DeckChartPacket x d S hS theta hR hAb s a₀ δ L D
  obtain ⟨hn,hD⟩ := deck
  let b := fun q : axisBox a₀ ρ => full778_shrink hρδ q
  let k := fun q : axisBox a₀ ρ => originalBoxPos (b q)
  let O := {t : Model 4 | ∃ q : axisBox a₀ ρ, k q = t ∧ (L (b q)).val.2 ≠ 0}
  let J := fun t => (actualEndToOriginalModelField S.bundle Csel false t).comp
    (actualModelGaugeOperator (actualIncomingNativeCapGauge S hS theta hR hAb (Q t)))
  let T := deckCoordinates n 1
  let V := U ∩ T ⁻¹' U
  have hT : Continuous T := gg31ActualDeckCoordinates_continuous n 1
  have hV : IsOpen V := hU.inter (hU.preimage hT)
  have hfix : T (a₀ : Model 4) = a₀ := by
    let c := boxCenter a₀ hρ
    have hc : c.2.val = 0 := rfl
    have e := gg31OriginalBoxPos_fullPositive_deckCoordinates n a₀ ρ c
    rw [full779_positive,dite_eq_left hc] at e
    have hc' : originalBoxPos c = a₀ := boxPost_center a₀ hρ
    rw [hc'] at e
    exact e.symm
  have ht0 : T (a₀ : Model 4) ∈ U := by rw [hfix]; exact hz
  have hReg (t : Model 4) (ht : t ∈ V) (htn : normalProjection t ≠ 0) (A : AdjointModel) :
      X (T t) ((Csel).isotropy 1 A) = (Csel).isotropy 1 (X t A) := by
    obtain ⟨q,rfl⟩ := hUR ht.1
    let q' := full779_positive n q
    have hq : (L (b q)).val.2 ≠ 0 :=
      (originalGG07SelectedIncoming_root_ne_zero_iff_normalProjection x d S s
        (L (b q)) (k q) (hSup q) (hPost (b q))).mpr htn
    have hqpos : k q' = T (k q) :=
      gg31OriginalBoxPos_fullPositive_deckCoordinates n a₀ ρ q
    have hb' : b q' = full779_positive n (b q) :=
      gg31FullShrink_fullPositive_commute n a₀ ρ δ hρδ q
    obtain ⟨hq',eQ⟩ := originalGG07SignedIncoming_selectedRegularLift_positive x d hn a₀ δ L hD (b q) hq
    have hqr' : (L (b q')).val.2 ≠ 0 := hb'.symm ▸ hq'
    have hFirst : k q ∈ O := ⟨q,rfl,hq⟩
    have hSecond : T (k q) ∈ O := ⟨q',hqpos,hqr'⟩
    have hQpos : Q (T (k q)) = actualIncomingNativeCapRotation (deckCircle n 1) (Q (k q)) := by
      rw [← hqpos,hQ q' hqr',hQ q hq]
      apply Subtype.ext
      change incoming773LiftPoint x d n (L (b q')) =
        (actualIncomingNativeCapRotation (deckCircle n 1)
          (incoming773RegularLift x d n (L (b q)) hq)).val
      rw [hb']
      exact congrArg Subtype.val eQ
    obtain ⟨z',hz',hen⟩ := originalGG07SignedIncoming_actualOffAxis_endFromSameSeam x d S s
      (L (b q)) (k q) (hSup q) hq (hPost (b q))
    have hJ := originalGG07IncomingSelected_currentRelativeAt_deck x d S hS theta hR hAb s
      hPos z' hen (Q (k q)) 1 A
    change actualEndToOriginalModelField S.bundle Csel false (deckCoordinates n 1 z'.val)
      (actualModelGaugeOperator (actualIncomingNativeCapGauge S hS theta hR hAb
        (actualIncomingNativeCapRotation (deckCircle n 1) (Q (k q)))) ((Csel).isotropy 1 A)) =
      (Csel).isotropy 1 (actualEndToOriginalModelField S.bundle Csel false z'.val
        (actualModelGaugeOperator (actualIncomingNativeCapGauge S hS theta hR hAb (Q (k q))) A)) at hJ
    rw [hz',← hQpos] at hJ
    have h1 : X (k q) = J (k q) := hEq ⟨ht.1,hFirst⟩
    have h2 : X (T (k q)) = J (T (k q)) := hEq ⟨ht.2,hSecond⟩
    rw [h2,h1]
    exact hJ
  let Vreg := V ∩ {t : Model 4 | normalProjection t ≠ 0}
  have hDense : V ⊆ closure Vreg := by
    intro t ht
    by_cases h : normalProjection t = 0
    · obtain ⟨r,hr,hr₁,hN,htN,hNV,hShift,hClock,hClock₃,hAt,hSlice,hLines,hClosure⟩ :=
        gg31OriginalFourthSlice t h V hV ht 1 (by norm_num)
      have hm : (fixedNativeBox t r ∩ {w : Model 4 | w (2 : Fin 4) ≠ 0}) ⊆ Vreg := by
        intro w hw
        refine ⟨hNV hw.1,?_⟩
        intro hzero
        apply hw.2
        rw [← (gg31NativeNormalCoords w).1, hzero]
        rfl
      exact closure_mono hm (hClosure htN)
    · exact subset_closure ⟨ht,h⟩
  have hDeckOn (A : AdjointModel) :
      EqOn (fun t => X (T t) ((Csel).isotropy 1 A))
        (fun t => (Csel).isotropy 1 (X t A)) V := by
    have h1 : ContinuousOn (X ∘ T) V := hX.continuousOn.comp hT.continuousOn inter_subset_right
    have h2 : ContinuousOn (fun t => X t A) V :=
      (hX.continuousOn.mono inter_subset_left).clm_apply continuousOn_const
    refine gg31Open_eq_on_closure hV hDense (h1.clm_apply continuousOn_const)
      (((Csel).isotropy 1).continuous.comp_continuousOn h2) ?_
    intro t ht
    exact hReg t ht.1 ht.2 A
  refine ⟨hδ,⟨hn,hD⟩,keepCharts,hPost,ρ,hρ,hρδ,hSup,U,hU,hz,hUR,Q,hQ,hQsmooth,
    X,hX,hEq,hNorm,hAll,ht0,?_⟩
  intro t ht htD A
  exact hDeckOn A ⟨ht,htD⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
