import KnotHolonomy.ProofExecution20261113.OriginalShortChartLiftsAPositivePhysicalFrame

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
open Knot036.Chart
open Knot036.Trivial
open Knot036.Clear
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

open Geometry.GG41Original
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

open GG08Reentry1029 GG08Reentry1032

namespace KnotHolonomy.ProofExecution20261113.OriginalShortChartSectionsShareAPositiveFrame

universe u

local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) :=
  originalNativeFilledAttachmentTopology x d G

/- There is a single open neighbourhood on which all the sections
   are prescribed. The time cutoff is only a condition at the centre. -/
private theorem common_window
    {R X Y : Type*} [TopologicalSpace R] [TopologicalSpace X] [TopologicalSpace Y]
    (inc : R → X) (g : R → Y) (D : Set Y)
    (hi : IsOpenEmbedding inc) (hg : Continuous g) (hD : IsClosed D)
    (p : Model 4 → X) (z : Model 4) (hp : ContinuousAt p z)
    (r : R) (hr : p z = inc r) (hreg : g r ∉ D) :
    ∀ᶠ y in 𝓝 z, ∃ s, p y = inc s ∧ g s ∉ D := by
  have hopen : IsOpen (inc '' (g ⁻¹' Dᶜ)) :=
    hi.isOpenMap _ (hD.isOpen_compl.preimage hg)
  have hz : p z ∈ inc '' (g ⁻¹' Dᶜ) := ⟨r, hreg, hr.symm⟩
  have h : ∀ᶠ y in 𝓝 z, p y ∈ inc '' (g ⁻¹' Dᶜ) :=
    hp (hopen.mem_nhds hz)
  filter_upwards [h] with y hy
  obtain ⟨s, hs, he⟩ := hy
  exact ⟨s, he.symm, hs⟩

private theorem section_germs
    {R X Y P : Type*}
    (inc : R → X) (g : R → Y) (D : Set Y)
    (v : P → Y) (hv : Injective v)
    (p : Model 4 → X) (z : Model 4)
    (hw : ∀ᶠ y in 𝓝 z, ∃ s, p y = inc s ∧ g s ∉ D)
    (σ : ℕ → X → P)
    (hs : ∀ m s, g s ∉ D → v (σ m (inc s)) = g s) :
    (∀ᶠ y in 𝓝 z, ∃ s, p y = inc s ∧ g s = v (σ 0 (p y))) ∧
    ∀ m, σ m ∘ p =ᶠ[𝓝 z] σ 0 ∘ p := by
  constructor
  · filter_upwards [hw] with y hy
    obtain ⟨s, he, hreg⟩ := hy
    exact ⟨s, he, by rw [he, hs 0 s hreg]⟩
  · intro m
    filter_upwards [hw] with y hy
    obtain ⟨s, he, hreg⟩ := hy
    apply hv
    change v (σ m (p y)) = v (σ 0 (p y))
    rw [he, hs m s hreg, hs 0 s hreg]

/- As in mfderiv_congr, both tangent fibres are definitionally the
   model space. We retain the equality of base points separately. -/
private theorem same_differential
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (f g : Model 4 → P) (z : Model 4)
    (h : f =ᶠ[𝓝 z] g) (v : Model 4) :
    @Eq (Model 4)
      (mfderiv (𝓡 4) (𝓡 4) f z ((NormedSpace.fromTangentSpace z).symm v))
      (mfderiv (𝓡 4) (𝓡 4) g z ((NormedSpace.fromTangentSpace z).symm v)) := by
  have hd := h.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  rw [hd]
  rfl

/- All the readings at this physical point can use one chart frame. -/
set_option maxHeartbeats 1500000 in

theorem shortChartSectionsShareAPositiveFrame :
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
    let P := ASDGeometry.Complement S.completion
    let D := range (Completion.surfaceMap d.disk)
    ∀ σ : ℕ → _X → P,
      (∀ m r', g r' ∉ D → (σ m (inc r')).val = g r') →
      ∀ (q : P) r, g r = q.val → actualAttachedTime d.disk (g r) ≤ 7 / 4 →
      ∀ (i : T.Chart) (z : Model 4), z ∈ T.domain i → T.projection i z = inc r →
      ∀ E : Fin 4 → TangentSpace (𝓡 4) q,
        (∀ a b, S.metricData.metric.tensor q (E a) (E b) = if a = b then 1 else 0) →
        0 < ASDGeometry.orientationForm S.completion q E →
        ∃ e : Fin 4 → Model 4,
          (∀ a b, CC.metric.tensor i z (e a) (e b) = if a = b then 1 else 0) ∧
          0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det e ∧
          ∀ m,
            let f : Model 4 → P := σ m ∘ T.projection i
            let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
            f z = q ∧ ∀ a, @Eq (TangentSpace (𝓡 4) q) (J (e a)) (E a) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu
    _X inc g CC T P D σ hs q r hq ht i z hz he E hGram hΩ
  have hreg : g r ∉ D := hq.symm ▸ (show q.val ∉ D from q.property)
  have hp := (T.projection_continuous i).continuousAt ((T.domain_open i).mem_nhds hz)
  have hw := common_window inc g D
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion w.B.gamma)
    (retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion w.B.gamma).continuous
    S.completion.surfaceClosed (T.projection i) z hp r he hreg
  obtain ⟨hf, hsame⟩ :=
    section_germs inc g D (fun y : P => y.val) Subtype.val_injective
      (T.projection i) z hw σ hs
  let f₀ : Model 4 → P := σ 0 ∘ T.projection i
  have hbase : f₀ z = q := by
    apply Subtype.ext
    change (σ 0 (T.projection i z)).val = q.val
    rw [he, hs 0 r hreg, hq]
  have ht' : actualAttachedTime d.disk (g r) ≤ 2 := ht.trans (by norm_num)
  obtain ⟨e, hG, hdet, hE⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalShortChartLiftsAPositivePhysicalFrame.shortChartLiftsAPositivePhysicalFrame
      x d n S hS hAb pos anchor hn w hR hphi mu i z hz r he ht' f₀ hf q hbase E hGram hΩ
  refine ⟨e, hG, hdet, ?_⟩
  intro m f J
  refine ⟨(hsame m).eq_of_nhds.trans hbase, ?_⟩
  intro a
  exact (same_differential f f₀ z (hsame m) (e a)).trans (hE a)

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
    let P := ASDGeometry.Complement S.completion
    let D := range (Completion.surfaceMap d.disk)
    ∀ σ : ℕ → _X → P,
      (∀ m r', g r' ∉ D → (σ m (inc r')).val = g r') →
      ∀ (q : P) r, g r = q.val → actualAttachedTime d.disk (g r) ≤ 7 / 4 →
      ∀ (i : T.Chart) (z : Model 4), z ∈ T.domain i → T.projection i z = inc r →
      ∀ E : Fin 4 → TangentSpace (𝓡 4) q,
        (∀ a b, S.metricData.metric.tensor q (E a) (E b) = if a = b then 1 else 0) →
        0 < ASDGeometry.orientationForm S.completion q E →
        ∃ e : Fin 4 → Model 4,
          (∀ a b, CC.metric.tensor i z (e a) (e b) = if a = b then 1 else 0) ∧
          0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det e ∧
          ∀ m,
            let f : Model 4 → P := σ m ∘ T.projection i
            let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
            f z = q ∧ ∀ a, @Eq (TangentSpace (𝓡 4) q) (J (e a)) (E a) := shortChartSectionsShareAPositiveFrame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalShortChartSectionsShareAPositiveFrame
