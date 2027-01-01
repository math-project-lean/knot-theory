/- P012 fixed-radius/fixed-L replay against the hash-locked current GG05 inputs. Old C0 resynthesis wrappers and unused unavailable imports are omitted. -/
import P012IncomingReplay.GG31SignedCoherentOriginalFrameChartPacket
import P012IncomingReplay.GG31OriginalFourthSliceGeometry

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
local instance p012_GG31SignedFullAxisExtensionChartPacket_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31SignedFullAxisExtensionChartPacket_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31SignedFullAxisExtensionChartPacket_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31SignedFullAxisExtensionChartPacket_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31SignedFullAxisExtensionChartPacket_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
local instance p012_GG31SignedFullAxisExtensionChartPacket_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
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
local instance p012_GG31SignedFullAxisExtensionChartPacket_local_7 : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance p012_GG31SignedFullAxisExtensionChartPacket_local_8 : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace

private theorem gg31EqOn_of_open_dense {E H : Type*} [TopologicalSpace E] [TopologicalSpace H]
    [T2Space H] {U D : Set E} {f g : E → H} (hU : IsOpen U)
    (hD : U ⊆ closure D) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (heq : EqOn f g D) : EqOn f g U := by
  intro x hx
  by_contra hx'
  have hclosed : IsClosed {p : H × H | p.1 = p.2} :=
    isClosed_eq continuous_fst continuous_snd
  have hOpen : IsOpen (U ∩ (fun t => (f t,g t)) ⁻¹' {p : H × H | p.1 = p.2}ᶜ) :=
    (hf.prodMk hg).isOpen_inter_preimage hU hclosed.isOpen_compl
  have hxU : x ∈ (U ∩ (fun t => (f t,g t)) ⁻¹' {p : H × H | p.1 = p.2}ᶜ) :=
    ⟨hx,hx'⟩
  obtain ⟨y,hy⟩ := mem_closure_iff.mp (hD hx) _ hOpen hxU
  exact hy.1.2 (heq hy.2)

private theorem gg31ActionSmooth {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (M : Model 4 → H →L[ℝ] H) (U : Set (Model 4)) (A : H) (hP : ContDiffOn ℝ ∞ M U) :
    ContDiffOn ℝ ∞ (fun z => M z A) U :=
  hP.clm_apply contDiffOn_const

private theorem gg31CoefficientActionContinuous {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : Model 4 → Model 4 →L[ℝ] (H →L[ℝ] H)) (M : Model 4 → H)
    (U : Set (Model 4)) (v : Model 4) (hB : ContinuousOn B U) (hP : ContinuousOn M U) :
    ContinuousOn (fun z => B z v (M z)) U :=
  (hB.clm_apply continuousOn_const).clm_apply hP

/- The actual incoming selected relative frame, with the same original root and
ambient posting, admits a smooth through-axis extension on an original smaller
native box. It remains isometric and solves the literal original retained
reference connection in every native tangent direction, including on-axis. -/
theorem originalGG07IncomingSelected_relativeFrame_extendsAxisWithD5DeckChartPacket (a₀ : axisPlane) (δ : ℝ)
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
        fderiv ℝ (fun p => X p A) t v + referenceCoverCoefficients S hS s t v (X t A) = 0) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  classical
  obtain ⟨hδ,keepDeck,keepCharts,hPost,ρ,hρ,hρδ,hSupport,hO,driver⟩ :=
    originalGG07IncomingSelected_globalRelativeFrameWithD5DeckChartPacket x d S hS theta hR hAb s a₀ δ L D
  let k := fun q : axisBox a₀ ρ => originalBoxPos (full778_shrink hρδ q)
  let R := range k
  let O := {t : Model 4 | ∃ q : axisBox a₀ ρ, k q = t ∧
      (L (full778_shrink hρδ q)).val.2 ≠ 0}
  have hk : k = (originalBoxPos : axisBox a₀ ρ → Model 4) := rfl
  have hRopen : IsOpen R := by
    change IsOpen (range k)
    rw [hk]
    exact (original786_fullBox_openEmbedding a₀ ρ).isOpen_range
  let z : Model 4 := a₀
  have hzN : normalProjection z = 0 := a₀.property
  have hzR : z ∈ R := ⟨boxCenter a₀ hρ,boxPost_center a₀ hρ⟩
  have hSupports (t : Model 4) (ht : t ∈ R) :
      t ∈ uniformizingSource S.completion n (Csel).chart := by
    obtain ⟨q,rfl⟩ := ht
    exact hSupport q
  let C := GG14Data.ofActual S hS s z (hSupports z hzR)
  have hreg (t : Model 4) (ht : t ∈ R) (hn : normalProjection t ≠ 0) : t ∈ O := by
    obtain ⟨q,rfl⟩ := ht
    refine ⟨q,rfl,?_⟩
    exact (originalGG07SelectedIncoming_root_ne_zero_iff_normalProjection x d S s
      (L (full778_shrink hρδ q)) (k q) (hSupport q) (hPost _)).mpr hn
  obtain ⟨r,hr,hrC,hU,hzU,hUR,hShiftSmooth,hClock,hClock3,hAt,hShift,hLine,hDense⟩ :=
    gg31OriginalFourthSlice z hzN R hRopen hzR C.clockRadius C.clockRadius_pos
  let U := fixedNativeBox z r
  let y := fun t v => nativeClockHomeomorph z
    (Function.update ((nativeClockHomeomorph z).symm t) (3 : Fin 4) v)
  let φ := fun t => y t (r/2)
  let F := actualLocalColourField S hS s z
  have hPhiO : MapsTo φ U O := fun t ht =>
    hreg (φ t) (hUR (hShift t ht).1) (hShift t ht).2
  obtain ⟨Q,hQ,hQsmooth,hJ,hJnorm,hPDE⟩ := driver (φ z) (hPhiO hzU)
  let I := actualEndToOriginalModelField S.bundle Csel false
  let J := fun t => (I t).comp (actualModelGaugeOperator
    (actualIncomingNativeCapGauge S hS theta hR hAb (Q t)))
  let X := fun t => (F t).comp
    ((gg31RealAdjoint (H := AdjointModel) (F (φ t))).comp (J (φ t)))
  have hClockSmall : fixedClockBox r ⊆ fixedClockBox C.clockRadius :=
    Metric.ball_subset_ball hrC
  have hUN : U ⊆ fixedNativeBox z C.clockRadius := image_mono hClockSmall
  have hFs : ContDiffOn ℝ ∞ F U :=
    (actualLocalColourField_smooth S hS s z (hSupports z hzR)).mono hUN
  have hPhiU : MapsTo φ U U := fun t ht => (hShift t ht).1
  have hFp : ContDiffOn ℝ ∞ (F ∘ φ) U := hFs.comp hShiftSmooth.contDiffOn hPhiU
  have hJp : ContDiffOn ℝ ∞ (J ∘ φ) U := hJ.comp hShiftSmooth.contDiffOn hPhiO
  have hAdj : ContDiffOn ℝ ∞ (fun t => gg31RealAdjoint (H := AdjointModel) (F (φ t))) U :=
    (gg31RealAdjoint (H := AdjointModel)).contDiff.comp_contDiffOn hFp
  have hXs : ContDiffOn ℝ ∞ X U := hFs.clm_comp (hAdj.clm_comp hJp)
  let A₂ := U ∩ {t : Model 4 | t (2 : Fin 4) ≠ 0}
  have hA₂O : A₂ ⊆ U ∩ O := by
    intro t ht
    have hp := hLine t ht.1 ht.2 (((nativeClockHomeomorph z).symm t) 3) (hClock3 t ht.1)
    rw [hAt] at hp
    exact ⟨ht.1,hreg t (hUR ht.1) hp.2⟩
  have hAgreeGood : EqOn X J A₂ := by
    intro t ht
    let a := (nativeClockHomeomorph z).symm t
    have hP : Ioo (-r) r ⊆ Ioo (-2*C.clockRadius) (2*C.clockRadius) := by
      intro b hb
      rcases hb with ⟨hl,hh⟩
      exact ⟨by linarith [C.clockRadius_pos],by linarith [C.clockRadius_pos]⟩
    have hLineN (b : ℝ) (hb : b ∈ Ioo (-r) r) : y t b ∈ fixedNativeBox z C.clockRadius :=
      hUN (hLine t ht.1 ht.2 b hb).1
    have hLineO (b : ℝ) (hb : b ∈ Ioo (-r) r) : y t b ∈ O :=
      hreg _ (hUR (hLine t ht.1 ht.2 b hb).1) (hLine t ht.1 ht.2 b hb).2
    have hPDEline (b : ℝ) (hb : b ∈ Ioo (-r) r) :
        DifferentiableAt ℝ J (y t b) ∧
        ∀ A, fderiv ℝ (fun v => J v A) (y t b) ((EuclideanSpace.basisFun (Fin 4) ℝ) 3) +
          referenceCoverCoefficients S hS s (y t b) ((EuclideanSpace.basisFun (Fin 4) ℝ) 3)
            (J (y t b) A) = 0 :=
      ⟨(hJ.contDiffAt (hO.mem_nhds (hLineO b hb))).differentiableAt (by norm_num),
       hPDE (y t b) (hLineO b hb) _⟩
    have hConst := originalGG07IncomingSelected_metricRelativeFourthConst x d S hS s z
      (hSupports z hzR) a (hClockSmall (hClock t ht.1)) J (-r) r (a 3) (r/2)
      (hClock3 t ht.1) ⟨by linarith,by linarith⟩ hP hLineN hPDEline
    apply ContinuousLinearMap.ext
    intro A
    have he := hConst A
    change J (y t (a 3)) A = F (y t (a 3))
      (ContinuousLinearMap.adjoint (F (φ t)) (J (φ t) A)) at he
    rw [show y t (a 3) = t from hAt t] at he
    exact he.symm
  have hEq : EqOn X J (U ∩ O) :=
    gg31EqOn_of_open_dense (hU.inter hO) (fun t ht => hDense ht.1)
      (hXs.continuousOn.mono inter_subset_left) (hJ.continuousOn.mono inter_subset_right) hAgreeGood
  have hNorm (t : Model 4) (ht : t ∈ U) (A : AdjointModel) : ‖X t A‖ = ‖A‖ := by
    have hcont : ContinuousOn (fun p => ‖X p A‖) U :=
      (gg31ActionSmooth X U A hXs).continuousOn.norm
    apply gg31EqOn_of_open_dense hU hDense hcont continuousOn_const _ ht
    intro p hp
    change ‖X p A‖ = ‖A‖
    rw [hEq (hA₂O hp)]
    exact hJnorm p (hA₂O hp).2 A
  have hCoeff : ContDiffOn ℝ ∞ (referenceCoverCoefficients S hS s) U := by
    have h0 : ContDiffOn ℝ ∞ (referenceCoverCoefficients S hS s)
        (uniformizingSource S.completion n (Csel).chart) := by
      exact actualReferenceCoverCoefficients_smooth S hS s
    exact h0.mono (fun p hp => hSupports p (hUR hp))
  have hAll (t : Model 4) (ht : t ∈ U) (v : Model 4) (A : AdjointModel) :
      fderiv ℝ (fun p => X p A) t v + referenceCoverCoefficients S hS s t v (X t A) = 0 := by
    have hAX := gg31ActionSmooth X U A hXs
    have hContD : ContinuousOn (fun p => fderiv ℝ (fun w => X w A) p v) U :=
      (hAX.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const
    have hContB := gg31CoefficientActionContinuous (referenceCoverCoefficients S hS s)
      (fun p => X p A) U v hCoeff.continuousOn hAX.continuousOn
    apply gg31EqOn_of_open_dense hU hDense (hContD.add hContB) continuousOn_const _ ht
    intro p hp
    have hpp := hA₂O hp
    have he : (fun w => X w A) =ᶠ[𝓝 p] (fun w => J w A) := by
      filter_upwards [(hU.inter hO).mem_nhds hpp] with q hq
      change X q A = J q A
      rw [hEq hq]
    change fderiv ℝ (fun w => X w A) p v +
      referenceCoverCoefficients S hS s p v (X p A) = 0
    rw [he.fderiv_eq,hEq hpp]
    exact hPDE p hpp.2 v A
  exact ⟨hδ,keepDeck,keepCharts,hPost,ρ,hρ,hρδ,hSupport,U,hU,hzU,hUR,Q,hQ,hQsmooth,
    X,hXs,hEq,hNorm,hAll⟩

#print axioms originalGG07IncomingSelected_relativeFrame_extendsAxisWithD5DeckChartPacket
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
