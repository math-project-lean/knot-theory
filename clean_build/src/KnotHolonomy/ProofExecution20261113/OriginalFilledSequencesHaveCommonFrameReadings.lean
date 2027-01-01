import KnotHolonomy.ProofExecution20261113.OriginalChartPullbacksEvaluateOnTheLiftedFrame
import KnotHolonomy.ProofExecution20261113.OriginalShortChartSectionsShareAPositiveFrame
import K036IncomingRetainedTensor
import KnotHolonomy.ProofExecution20261113.OriginalPositiveNativeFramesPreserveAllThreeLocalReadings
import KnotHolonomy.ProofExecution20261113.OriginalFilledSequencesUseOneRegularSection

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart Knot036.Trivial Knot036.Clear Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness P043NativeChannelCores
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace GG29Construction
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open SourceActualTwoCapSmooth001 SourceActualCapAttachment SourceOpenCollarGluing SourceActualTwoCapDivisor001
open Geometry.GG06 Geometry.GG06.Rescue809 OriginalFrame809 NormalizedFamily809

open Manifold KnotHolonomy.Unknotting.KnotType
open scoped Manifold
open KnotHolonomy.Dots.Development.SingularAnalysis

open OX07 SC24 SC22R1 SC25 Knot036.Forms Knot036.Pairing
open Geometry.GG41Original
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

open GG08Reentry1029 GG08Reentry1032

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential P039OriginalChannelDensity P043ChannelMeasureTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalFilledSequencesHaveCommonFrameReadings

universe u

/- Outside the short region the native frame is sufficient. Neither
   the section nor a chart derivative at that section is used here. -/
set_option maxHeartbeats 600000 in
private theorem lateReadings
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (β : V [⋀^Fin 2]→L[ℝ] ℝ)
    (E : Fin 4 → V) (e : Fin 4 → Model 4)
    (A : Model 4 [⋀^Fin 2]→L[ℝ] ℂ)
    (B : Model 4 [⋀^Fin 3]→L[ℝ] ℂ)
    (C : Model 4 [⋀^Fin 3]→L[ℝ] ℂ) (U : Fin 4 → Model 4)
    (hβ : β = 0) (ha : A = 0) (hb : B = 0) :
    (WithLp.toLp 2 (fun j => (A ![e (pairFirst j), e (pairSecond j)]).re) :
        EuclideanSpace ℝ (Fin 6)) =
      WithLp.toLp 2 (fun j => β ![E (pairFirst j), E (pairSecond j)]) ∧
    (∑ a : Fin 4, ‖B (a.removeNth e)‖ ^ 2) ≤
      ∑ a : Fin 4, ‖C (a.removeNth U)‖ ^ 2 := by
  subst β A B
  constructor
  · rfl
  · refine Finset.sum_le_sum fun a _ => ?_
    change ‖(0 : ℂ)‖ ^ 2 ≤ ‖C (a.removeNth U)‖ ^ 2
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

set_option maxHeartbeats 1850000 in

theorem filledSequencesHaveCommonFrameReadings :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    letI : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
      Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
    letI : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
    letI : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let _X := ActualTwoCapAttachment x d S.completion
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    letI := S.completion.ambientCharts
    let T := CC.atlas
    let _D := range (Completion.surfaceMap d.disk)
    let P := ASDGeometry.Complement S.completion
    P →
    ∀ β : ℕ → (∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    (∀ m, CovariantSobolev.SmoothTensor ℝ (fun q => (β m q).toContinuousMultilinearMap)) →
    ∀ lift : ℕ → Completion.Surface d.disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ m p, ContDiffOn ℝ ∞ (lift m p)
      (uniformizingSource S.completion n (S.atlas.charts p).chart)) →
    (∀ m p, let C := (S.atlas.charts p).chart
          ∀ z : OffAxisSource n C, ∀ v : Fin 2 → Model 4,
            lift m p z.val v = β m (coverPoint n C z) (fun j => coverTangent n C z (v j))) →
    (∀ m (q : P), 7 / 4 < actualAttachedTime d.disk q.val → β m q = 0) →
    (∀ m p, let C := (S.atlas.charts p).chart
          ∀ z ∈ uniformizingSource S.completion n C,
            7 / 4 < actualAttachedTime d.disk (uniformizingMap S.completion n C z) →
              lift m p z = 0) →
    ∀ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
    (∀ q a b, S.metricData.metric.tensor q (E q a) (E q b) = if a = b then 1 else 0) →
    (∀ q, 0 < ASDGeometry.orientationForm S.completion q (E q)) →
    let u := fun (m : ℕ) (q : P) =>
      (WithLp.toLp 2 (fun j => β m q ![E q (pairFirst j), E q (pairSecond j)]) :
        EuclideanSpace ℝ (Fin 6))
    let err := fun (m : ℕ) (q : P) =>
      let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
        fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β m p)
      let c := chartAt (Model 4) q
      let b := SC01.nativeCoordinate (𝓡 4) 2 α q
      let U := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E q j) : Model 4)
      ∑ a : Fin 4, ‖extDeriv b (c q) (a.removeNth U)‖ ^ 2
    ∃ β' : ℕ → InvariantForm T 2,
      (∀ m i, ∀ z ∈ T.domain i, T.projection i z ∉ range inc →
        (β' m).coefficient i z = 0 ∧ (derivForm (β' m)).coefficient i z = 0) ∧
      ∀ (q : P) r, g r = q.val →
        ∀ (i : T.Chart) (z : Model 4), z ∈ T.domain i → T.projection i z = inc r →
          ∃ e : Fin 4 → Model 4,
            (∀ a b, CC.metric.tensor i z (e a) (e b) = if a = b then 1 else 0) ∧
            0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det e ∧
            ∀ m,
              (WithLp.toLp 2 (fun j => ((β' m).coefficient i z
                ![e (pairFirst j), e (pairSecond j)]).re) :
                EuclideanSpace ℝ (Fin 6)) = u m q ∧
              (∑ a : Fin 4, ‖(derivForm (β' m)).coefficient i z
                (a.removeNth e)‖ ^ 2) ≤ err m q := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu
    _X inc g CC T _D P p₀ β hβ lift hl hr hzβ hzl E hE hpos u err
  let := originalNativeFilledAttachmentTopology x d S.completion
  let := S.completion.ambientCharts
  let : IsManifold (𝓡 4) ∞ P := ASDGeometry.complementManifold S.completion
  have hshort :=
    KnotHolonomy.ProofExecution20261113.OriginalShortChartSectionsShareAPositiveFrame.shortChartSectionsShareAPositiveFrame
      x d n S hS hAb pos anchor hn w hR hphi mu
  have hlate :=
    KnotHolonomy.ProofExecution20261113.OriginalPositiveNativeFramesPreserveAllThreeLocalReadings.positive_native_frames_preserve_all_three_local_readings
      x d n S hS hAb pos anchor hn w hR hphi mu
  have hfill :=
    KnotHolonomy.ProofExecution20261113.OriginalFilledSequencesUseOneRegularSection.filledSequencesUseOneRegularSection
      x d n S hS hAb pos anchor hn w hR hphi mu p₀ β hβ lift hl hr hzβ hzl
  obtain ⟨σ, β', hs, hread⟩ := hfill
  refine ⟨β', fun m => (hread m).1, ?_⟩
  intro q r hq i z hz he
  by_cases ht : actualAttachedTime d.disk (g r) ≤ 7 / 4
  · have hreg : g r ∉ _D := hq.symm ▸ (show q.val ∉ _D from q.property)
    have hex := hshort (fun _ => σ) (fun _ => hs)
      q r hq ht i z hz he (E q) (hE q) (hpos q)
    let e := hex.choose
    have hortho := hex.choose_spec.1
    have hdet := hex.choose_spec.2.1
    have hJ := hex.choose_spec.2.2
    refine ⟨e, hortho, hdet, ?_⟩
    intro m
    let f : Model 4 → P := σ ∘ T.projection i
    have hfq : f z = q := (hJ m).1
    have hc : f z ∈ (chartAt (Model 4) q).source := by
      rw [hfq]
      exact ChartedSpace.mem_chart_source q
    have hface := ((hread m).2.2 r hreg ht).2 i z hz he
    have h :=
      KnotHolonomy.ProofExecution20261113.OriginalChartPullbacksEvaluateOnTheLiftedFrame.chartPullbacksEvaluateOnTheLiftedFrame
        (β m) f z q (E q) e ((β' m).coefficient i z)
        ((derivForm (β' m)).coefficient i z) hfq (hJ m).2 hface.1 hface.2.1 (hface.2.2 q hc).2.2.2
    exact ⟨h.1, h.2.le⟩
  · have hlarge := lt_of_not_ge ht
    have hlarge' : 7 / 4 < actualAttachedTime d.disk q.val := hq ▸ hlarge
    have hframe := hlate i z hz
    let e := fun a : Fin 4 =>
      Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z
        (Fin.cast CC.dimension_four.symm a)
    refine ⟨e, hframe.2.1, hframe.1, ?_⟩
    intro m
    have hzero := (hread m).2.1 r hlarge i z hz he
    let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β m p)
    let c := chartAt (Model 4) q
    let b := SC01.nativeCoordinate (𝓡 4) 2 α q
    let U := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E q j) : Model 4)
    exact lateReadings (β m q) (E q) e ((β' m).coefficient i z)
      ((derivForm (β' m)).coefficient i z) (extDeriv b (c q)) U
      (hzβ m q hlarge') hzero.1 hzero.2

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    letI : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
      Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
    letI : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
    letI : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let _X := ActualTwoCapAttachment x d S.completion
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    letI := S.completion.ambientCharts
    let T := CC.atlas
    let _D := range (Completion.surfaceMap d.disk)
    let P := ASDGeometry.Complement S.completion
    P →
    ∀ β : ℕ → (∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    (∀ m, CovariantSobolev.SmoothTensor ℝ (fun q => (β m q).toContinuousMultilinearMap)) →
    ∀ lift : ℕ → Completion.Surface d.disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ m p, ContDiffOn ℝ ∞ (lift m p)
      (uniformizingSource S.completion n (S.atlas.charts p).chart)) →
    (∀ m p, let C := (S.atlas.charts p).chart
          ∀ z : OffAxisSource n C, ∀ v : Fin 2 → Model 4,
            lift m p z.val v = β m (coverPoint n C z) (fun j => coverTangent n C z (v j))) →
    (∀ m (q : P), 7 / 4 < actualAttachedTime d.disk q.val → β m q = 0) →
    (∀ m p, let C := (S.atlas.charts p).chart
          ∀ z ∈ uniformizingSource S.completion n C,
            7 / 4 < actualAttachedTime d.disk (uniformizingMap S.completion n C z) →
              lift m p z = 0) →
    ∀ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
    (∀ q a b, S.metricData.metric.tensor q (E q a) (E q b) = if a = b then 1 else 0) →
    (∀ q, 0 < ASDGeometry.orientationForm S.completion q (E q)) →
    let u := fun (m : ℕ) (q : P) =>
      (WithLp.toLp 2 (fun j => β m q ![E q (pairFirst j), E q (pairSecond j)]) :
        EuclideanSpace ℝ (Fin 6))
    let err := fun (m : ℕ) (q : P) =>
      let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
        fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β m p)
      let c := chartAt (Model 4) q
      let b := SC01.nativeCoordinate (𝓡 4) 2 α q
      let U := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E q j) : Model 4)
      ∑ a : Fin 4, ‖extDeriv b (c q) (a.removeNth U)‖ ^ 2
    ∃ β' : ℕ → InvariantForm T 2,
      (∀ m i, ∀ z ∈ T.domain i, T.projection i z ∉ range inc →
        (β' m).coefficient i z = 0 ∧ (derivForm (β' m)).coefficient i z = 0) ∧
      ∀ (q : P) r, g r = q.val →
        ∀ (i : T.Chart) (z : Model 4), z ∈ T.domain i → T.projection i z = inc r →
          ∃ e : Fin 4 → Model 4,
            (∀ a b, CC.metric.tensor i z (e a) (e b) = if a = b then 1 else 0) ∧
            0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det e ∧
            ∀ m,
              (WithLp.toLp 2 (fun j => ((β' m).coefficient i z
                ![e (pairFirst j), e (pairSecond j)]).re) :
                EuclideanSpace ℝ (Fin 6)) = u m q ∧
              (∑ a : Fin 4, ‖(derivForm (β' m)).coefficient i z
                (a.removeNth e)‖ ^ 2) ≤ err m q := filledSequencesHaveCommonFrameReadings.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFilledSequencesHaveCommonFrameReadings
