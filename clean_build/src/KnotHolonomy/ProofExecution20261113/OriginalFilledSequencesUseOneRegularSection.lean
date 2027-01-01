import K036CylinderIncoming
import KnotHolonomy.ProofExecution20261113.OriginalFilledReadingsKeepTheEntireRegularSection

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

namespace KnotHolonomy.ProofExecution20261113.OriginalFilledSequencesUseOneRegularSection

universe u

/- Equality on the whole regular set is needed here. In particular,
   neighbourhoods of points at time 7/4 can meet the late region. -/
private theorem section_germ
    {R X Y P : Type*} [TopologicalSpace R] [TopologicalSpace X] [TopologicalSpace Y]
    (inc : R → X) (g : R → Y) (D : Set Y)
    (hi : IsOpenEmbedding inc) (hg : Continuous g) (hD : IsClosed D)
    (v : P → Y) (hv : Injective v)
    (σ τ : X → P)
    (hs : ∀ r, g r ∉ D → v (σ (inc r)) = g r)
    (ht : ∀ r, g r ∉ D → v (τ (inc r)) = g r)
    (p : Model 4 → X) (z : Model 4) (hp : ContinuousAt p z)
    (r : R) (hr : p z = inc r) (hreg : g r ∉ D) :
    σ ∘ p =ᶠ[𝓝 z] τ ∘ p := by
  have hopen : IsOpen (inc '' (g ⁻¹' Dᶜ)) :=
    hi.isOpenMap _ (hD.isOpen_compl.preimage hg)
  have hz : p z ∈ inc '' (g ⁻¹' Dᶜ) := ⟨r, hreg, hr.symm⟩
  have h : ∀ᶠ y in 𝓝 z, p y ∈ inc '' (g ⁻¹' Dᶜ) :=
    hp (hopen.mem_nhds hz)
  filter_upwards [h] with y hy
  obtain ⟨s, hreg', he⟩ := hy
  apply hv
  change v (σ (p y)) = v (τ (p y))
  rw [← he, hs s hreg', ht s hreg']

private theorem face_congr
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (α : ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℂ)
    (f g : Model 4 → P) (z : Model 4) (h : f =ᶠ[𝓝 z] g) :
    let face := fun (k : Model 4 → P) =>
      (α (k z)).compContinuousLinearMap
        ((mfderiv (𝓡 4) (𝓡 4) k z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
    face f = face g := by
  intro face
  let pull := fun (q : P) (L : TangentSpace (𝓡 4) z →L[ℝ] Model 4) =>
    (α q).compContinuousLinearMap
      (L.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
  change pull (f z) (mfderiv (𝓡 4) (𝓡 4) f z) = pull (g z) (mfderiv (𝓡 4) (𝓡 4) g z)
  rw [h.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4), h.eq_of_nhds]
  exact congrArg (pull (g z)) (ContinuousLinearMap.ext fun _ => rfl)

private theorem chart_congr
    {P : Type*} (c : P → Model 4)
    (f g : Model 4 → P) (z : Model 4) (h : f =ᶠ[𝓝 z] g) :
    (c ∘ f) z = (c ∘ g) z ∧ fderiv ℝ (c ∘ f) z = fderiv ℝ (c ∘ g) z := by
  have he : c ∘ f =ᶠ[𝓝 z] c ∘ g := h.fun_comp c
  exact ⟨he.eq_of_nhds, he.fderiv_eq⟩

set_option maxHeartbeats 2000000 in

theorem filledSequencesUseOneRegularSection :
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
    let X := ActualTwoCapAttachment x d S.completion
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    letI := S.completion.ambientCharts
    let T := CC.atlas
    let D := range (Completion.surfaceMap d.disk)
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
    ∃ (σ : X → P) (β' : ℕ → InvariantForm T 2),
      (∀ r, g r ∉ D → (σ (inc r)).val = g r) ∧
      ∀ m,
      let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
        fun q => Complex.ofRealCLM.compContinuousAlternatingMap (β m q)
      let face := fun (f : Model 4 → P) (z : Model 4) =>
        (α (f z)).compContinuousLinearMap
          ((mfderiv (𝓡 4) (𝓡 4) f z).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
      (∀ i, ∀ z ∈ T.domain i, T.projection i z ∉ range inc →
        (β' m).coefficient i z = 0 ∧ (derivForm (β' m)).coefficient i z = 0) ∧
      (∀ r, 7 / 4 < actualAttachedTime d.disk (g r) →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
          (β' m).coefficient i z = 0 ∧ (derivForm (β' m)).coefficient i z = 0) ∧
      ∀ r, g r ∉ D → actualAttachedTime d.disk (g r) ≤ 7 / 4 →
        (σ (inc r)).val = g r ∧
        ∀ i, ∀ z : Model 4, z ∈ T.domain i → T.projection i z = inc r →
          let f : Model 4 → P := σ ∘ T.projection i
          ContMDiffAt (𝓡 4) (𝓡 4) ∞ f z ∧
          (β' m).coefficient i z = face f z ∧
          ∀ q : P, f z ∈ (chartAt (Model 4) q).source →
            let ψ := (chartAt (Model 4) q) ∘ f
            let b := SC01.nativeCoordinate (𝓡 4) 2 α q
            ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ b (ψ z) ∧
            (β' m).coefficient i z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) ∧
            (derivForm (β' m)).coefficient i z =
              (extDeriv b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu
    X inc g CC T D P p₀ β hβ lift hl hr hzβ hzl
  let := originalNativeFilledAttachmentTopology x d S.completion
  let := S.completion.ambientCharts
  have hfamily := fun m : ℕ =>
    KnotHolonomy.ProofExecution20261113.OriginalFilledReadingsKeepTheEntireRegularSection.filledReadingsKeepTheEntireRegularSection
      x d n S hS hAb pos anchor hn w hR hphi mu p₀
        (β m) (hβ m) (lift m) (hl m) (hr m) (hzβ m) (hzl m)
  choose σ β' hs hout hlate hread using hfamily
  refine ⟨σ 0, β', hs 0, ?_⟩
  intro m α face
  refine ⟨hout m, hlate m, ?_⟩
  intro r hoff ht
  refine ⟨hs 0 r hoff, ?_⟩
  intro i z hz he f
  have hp := (T.projection_continuous i).continuousAt ((T.domain_open i).mem_nhds hz)
  let k : Model 4 → P := σ m ∘ T.projection i
  have hk : k =ᶠ[𝓝 z] f := section_germ inc g D
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion w.B.gamma)
    (retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion w.B.gamma).continuous
    S.completion.surfaceClosed (fun y : P => y.val) Subtype.val_injective
    (σ m) (σ 0) (hs m) (hs 0) (T.projection i) z hp r he hoff
  have h₀ := (hread 0 r hoff ht).2 i z hz he
  have hm := (hread m r hoff ht).2 i z hz he
  refine ⟨h₀.1, hm.2.1.trans (face_congr α k f z hk), ?_⟩
  intro q hq ψ b
  have hq' : k z ∈ (chartAt (Model 4) q).source := hk.eq_of_nhds.symm ▸ hq
  have hval := (hm.2.2 q hq').2
  obtain ⟨heq, hd⟩ := chart_congr (chartAt (Model 4) q) k f z hk
  refine ⟨(h₀.2.2 q hq).1, ?_⟩
  dsimp only [ψ]
  rw [← heq, ← hd]
  exact hval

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
    let X := ActualTwoCapAttachment x d S.completion
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    letI := S.completion.ambientCharts
    let T := CC.atlas
    let D := range (Completion.surfaceMap d.disk)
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
    ∃ (σ : X → P) (β' : ℕ → InvariantForm T 2),
      (∀ r, g r ∉ D → (σ (inc r)).val = g r) ∧
      ∀ m,
      let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
        fun q => Complex.ofRealCLM.compContinuousAlternatingMap (β m q)
      let face := fun (f : Model 4 → P) (z : Model 4) =>
        (α (f z)).compContinuousLinearMap
          ((mfderiv (𝓡 4) (𝓡 4) f z).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
      (∀ i, ∀ z ∈ T.domain i, T.projection i z ∉ range inc →
        (β' m).coefficient i z = 0 ∧ (derivForm (β' m)).coefficient i z = 0) ∧
      (∀ r, 7 / 4 < actualAttachedTime d.disk (g r) →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
          (β' m).coefficient i z = 0 ∧ (derivForm (β' m)).coefficient i z = 0) ∧
      ∀ r, g r ∉ D → actualAttachedTime d.disk (g r) ≤ 7 / 4 →
        (σ (inc r)).val = g r ∧
        ∀ i, ∀ z : Model 4, z ∈ T.domain i → T.projection i z = inc r →
          let f : Model 4 → P := σ ∘ T.projection i
          ContMDiffAt (𝓡 4) (𝓡 4) ∞ f z ∧
          (β' m).coefficient i z = face f z ∧
          ∀ q : P, f z ∈ (chartAt (Model 4) q).source →
            let ψ := (chartAt (Model 4) q) ∘ f
            let b := SC01.nativeCoordinate (𝓡 4) 2 α q
            ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ b (ψ z) ∧
            (β' m).coefficient i z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) ∧
            (derivForm (β' m)).coefficient i z =
              (extDeriv b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) := filledSequencesUseOneRegularSection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFilledSequencesUseOneRegularSection
