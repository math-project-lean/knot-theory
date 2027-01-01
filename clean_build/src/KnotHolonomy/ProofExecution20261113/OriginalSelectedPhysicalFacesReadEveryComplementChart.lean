import KnotHolonomy.ProofExecution20261113.OriginalOffAxisComplexPullbacksReadTheSmoothRealLift
import KnotHolonomy.ProofExecution20261113.OriginalSelectedShortTimeChartsHavePhysicalCoordinates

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalFacesReadEveryComplementChart

universe u

section Retained

variable {R X Y : Type} [TopologicalSpace R] [TopologicalSpace X]
  [TopologicalSpace Y] (inc : R → X) (g : R → Y) (D : Set Y)

/- On the regular region the ambient representative is unique. Extend
   arbitrarily elsewhere, without imposing a boundary value on the axis. -/
private theorem choose_section
    (hi : IsOpenEmbedding inc) (hg : IsOpenEmbedding g) (hD : IsClosed D)
    (p₀ : ↥(Dᶜ : Set Y)) :
    let V := inc '' (g ⁻¹' Dᶜ)
    IsOpen V ∧ ∃ σ : X → ↥(Dᶜ : Set Y),
      (∀ r, g r ∉ D → (σ (inc r)).val = g r) ∧ ContinuousOn σ V := by
  classical
  intro V
  have hv : IsOpen V := hi.isOpenMap _ (hD.isOpen_compl.preimage hg.continuous)
  let f := fun r => if h : g r ∉ D then (⟨g r, h⟩ : ↥(Dᶜ : Set Y)) else p₀
  let σ := Function.extend inc f (fun _ => p₀)
  have hs : ∀ r, g r ∉ D → (σ (inc r)).val = g r := by
    intro r hr
    dsimp only [σ]
    rw [hi.injective.extend_apply]
    simp only [f, dite_eq_left hr]
  refine ⟨hv, σ, hs, (continuousOn_open_iff hv).mpr ?_⟩
  intro W hW
  let val : ↥(Dᶜ : Set Y) → Y := Subtype.val
  have ho : IsOpen (val '' W) :=
    hD.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap W hW
  have he : V ∩ σ ⁻¹' W = inc '' (g ⁻¹' (val '' W)) := by
    ext y
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, hw⟩
      exact ⟨r, ⟨σ (inc r), hw, hs r hr⟩, rfl⟩
    · rintro ⟨r, ⟨q, hq, heq⟩, rfl⟩
      have hr : g r ∉ D := by rw [← heq]; exact q.property
      have h : σ (inc r) = q := Subtype.ext ((hs r hr).trans heq.symm)
      exact ⟨⟨r, hr, rfl⟩, show σ (inc r) ∈ W from h.symm ▸ hq⟩
  rw [he]
  exact hi.isOpenMap _ (ho.preimage hg.continuous)

variable {P : Type} (ρ : P → Y) (σ : X → P)

/- At a regular parameter, one coordinate identity on a neighbourhood
   suffices. No smoothness of the extension outside V is used. -/
omit [TopologicalSpace R] [TopologicalSpace Y] in
private theorem representative_germ
    (hi : Injective inc)
    (hs : ∀ r, g r ∉ D → ρ (σ (inc r)) = g r)
    (π : Model 4 → X) (w : Model 4 → Y) (z : Model 4)
    (hπ : ContinuousAt π z)
    (hv : IsOpen (inc '' (g ⁻¹' Dᶜ)))
    (hz : π z ∈ inc '' (g ⁻¹' Dᶜ))
    (hw : ∀ᶠ y in 𝓝 z, ∃ r, π y = inc r ∧ g r = w y) :
    (fun y => ρ (σ (π y))) =ᶠ[𝓝 z] w := by
  filter_upwards [hπ.eventually (hv.eventually_mem hz), hw] with y hy h
  obtain ⟨r, hr, he⟩ := h
  obtain ⟨s, hs', hsy⟩ := hy
  have hsr := hi (hsy.trans hr)
  subst s
  rw [hr, hs r hs', he]

end Retained

/- The coordinate supplied by the selected atlas remains in force at
   every sufficiently close point, even when the centre is on the axis. -/
private theorem move_centre {E : Type} [TopologicalSpace E] {z : E}
    {F G : E → Prop} (h : ∀ᶠ y in 𝓝 z, F y ∧ G y) :
    ∀ᶠ y in 𝓝 z, F y ∧ ∀ᶠ t in 𝓝 y, G t := by
  filter_upwards [h, h.eventually_nhds] with y hy h'
  exact ⟨hy.1, h'.mono fun _ ht => ht.2⟩

theorem selected_physical_faces_read_every_complement_chart :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
    (A : GG06Data x d n S hn),
    letI := originalNativeFilledAttachmentTopology x d S.completion
    letI := S.completion.ambientCharts
    let X := ActualTwoCapAttachment x d S.completion
    let T := Reentry1023.selected1023Atlas x d n S hn A
    let g := retainedOriginalAmbientPoint x d S.completion A.beta
    let inc := retainedOriginalInclusion x d S.completion A.beta
    let D := range (Completion.surfaceMap d.disk)
    let V := inc '' (g ⁻¹' Dᶜ)
    let P := ASDGeometry.Complement S.completion
    P →
    ∀ β : (∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    CovariantSobolev.SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
    ∀ lift : Completion.Surface d.disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ p, ContDiffOn ℝ ∞ (lift p)
      (uniformizingSource S.completion n (S.atlas.charts p).chart)) →
    (∀ p, let C := (S.atlas.charts p).chart
          ∀ z : OffAxisSource n C, ∀ v : Fin 2 → Model 4,
            lift p z.val v = β (coverPoint n C z) (fun j => coverTangent n C z (v j))) →
    let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun q => Complex.ofRealCLM.compContinuousAlternatingMap (β q)
    let face := fun (f : Model 4 → P) (z : Model 4) =>
      (α (f z)).compContinuousLinearMap
        ((mfderiv (𝓡 4) (𝓡 4) f z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
    IsOpen V ∧ ∃ σ : X → P,
      (∀ r, g r ∉ D → (σ (inc r)).val = g r) ∧ ContinuousOn σ V ∧
      (∀ i, ∀ z : Model 4, z ∈ T.domain i → ∀ r, T.projection i z = inc r →
        g r ∉ D → actualAttachedTime d.disk (g r) ≤ 2 →
        let f : Model 4 → P := σ ∘ T.projection i
        ContMDiffAt (𝓡 4) (𝓡 4) ∞ f z ∧ ContDiffAt ℝ ∞ (face f) z ∧
        ∀ q : P, f z ∈ (chartAt (Model 4) q).source →
          let ψ := (chartAt (Model 4) q) ∘ f
          let b := SC01.nativeCoordinate (𝓡 4) 2 α q
          ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ b (ψ z) ∧
            face f z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) ∧
            face f =ᶠ[𝓝 z] fun y => (b (ψ y)).compContinuousLinearMap (fderiv ℝ ψ y)) ∧
      ∀ i, ∀ z : Model 4, z ∈ T.domain i → ∀ p (L : Model 4 ≃L[ℝ] Model 4),
        let C := (S.atlas.charts p).chart
        (∀ᶠ y in 𝓝 z, L y ∈ uniformizingSource S.completion n C ∧
          ∃ r, T.projection i y = inc r ∧ g r = uniformizingMap S.completion n C (L y)) →
        let B := fun y =>
          (Complex.ofRealCLM.compContinuousAlternatingMap (lift p (L y))).compContinuousLinearMap
            L.toContinuousLinearMap
        ContDiffAt ℝ ∞ B z ∧
          ∀ᶠ y in 𝓝 z, T.projection i y ∈ V → B y = face (σ ∘ T.projection i) y := by
  intro x d n S hn A X T g inc D V P p₀ β hβ lift hl hr α face
  let : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    originalNativeFilledAttachmentTopology x d S.completion
  let := S.completion.ambientCharts
  have hi : IsOpenEmbedding inc :=
    retainedOriginalInclusion_isOpenEmbedding x d S.completion A.beta
  have hg : IsOpenEmbedding g :=
    retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion A.beta
  obtain ⟨hv, σ, hs, hc⟩ :=
    choose_section inc g D hi hg S.completion.surfaceClosed p₀
  obtain ⟨_, hreads, hamb, hcover⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalOffAxisComplexPullbacksReadTheSmoothRealLift.off_axis_complex_pullbacks_read_the_smooth_real_lift S.completion β hβ
  have hcoord' :=
    KnotHolonomy.ProofExecution20261113.OriginalSelectedShortTimeChartsHavePhysicalCoordinates.selectedShortTimePhysicalCoordinates x d n S hn A
  have hπ : ∀ i, ∀ z : Model 4, z ∈ T.domain i → ContinuousAt (T.projection i) z :=
    fun i _ hz => (T.projection_continuous i).continuousAt ((T.domain_open i).mem_nhds hz)
  have hpoint := representative_germ inc g D (P := P) Subtype.val σ hi.injective hs
  refine ⟨hv, σ, hs, hc, ?_, ?_⟩
  · intro i z hz r he hoff ht f
    have hvz : T.projection i z ∈ V := ⟨r, hoff, he.symm⟩
    have hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f z := by
      rcases hcoord' i z hz r he ht with ⟨p, L, hL⟩ | ⟨_, b, L, hL⟩
      · let C := (S.atlas.charts p).chart
        have h := hcover n C (lift p) (hl p) (hr p) L
        have heq := hpoint (T.projection i) (uniformizingMap S.completion n C ∘ L)
          z (hπ i z hz) hv hvz (hL.mono fun _ hy => hy.2)
        exact (h.2.2 f z hL.self_of_nhds.1 heq).1
      · have heq := hpoint (T.projection i) ((chartAt (Model 4) b).symm ∘ L)
          z (hπ i z hz) hv hvz (by
            filter_upwards [hL] with y hy
            obtain ⟨_, s, hys, hgs, _⟩ := hy
            exact ⟨s, hys, hgs⟩)
        exact hamb b L f z hL.self_of_nhds.1 heq
    exact ⟨hf, hreads f z hf⟩
  · intro i z hz p L C hL B
    obtain ⟨ho, hd, heq⟩ := hcover n C (lift p) (hl p) (hr p) L
    refine ⟨hd.contDiffAt (ho.mem_nhds hL.self_of_nhds.1), ?_⟩
    filter_upwards [move_centre hL, (T.domain_open i).eventually_mem hz] with y hy hdy
    intro hyv
    have hw := hpoint (T.projection i) (uniformizingMap S.completion n C ∘ L)
      y (hπ i y hdy) hv hyv hy.2
    exact (heq (σ ∘ T.projection i) y hy.1 hw).2.1.symm

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
    (A : GG06Data x d n S hn),
    letI := originalNativeFilledAttachmentTopology x d S.completion
    letI := S.completion.ambientCharts
    let X := ActualTwoCapAttachment x d S.completion
    let T := Reentry1023.selected1023Atlas x d n S hn A
    let g := retainedOriginalAmbientPoint x d S.completion A.beta
    let inc := retainedOriginalInclusion x d S.completion A.beta
    let D := range (Completion.surfaceMap d.disk)
    let V := inc '' (g ⁻¹' Dᶜ)
    let P := ASDGeometry.Complement S.completion
    P →
    ∀ β : (∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    CovariantSobolev.SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
    ∀ lift : Completion.Surface d.disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ p, ContDiffOn ℝ ∞ (lift p)
      (uniformizingSource S.completion n (S.atlas.charts p).chart)) →
    (∀ p, let C := (S.atlas.charts p).chart
          ∀ z : OffAxisSource n C, ∀ v : Fin 2 → Model 4,
            lift p z.val v = β (coverPoint n C z) (fun j => coverTangent n C z (v j))) →
    let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun q => Complex.ofRealCLM.compContinuousAlternatingMap (β q)
    let face := fun (f : Model 4 → P) (z : Model 4) =>
      (α (f z)).compContinuousLinearMap
        ((mfderiv (𝓡 4) (𝓡 4) f z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
    IsOpen V ∧ ∃ σ : X → P,
      (∀ r, g r ∉ D → (σ (inc r)).val = g r) ∧ ContinuousOn σ V ∧
      (∀ i, ∀ z : Model 4, z ∈ T.domain i → ∀ r, T.projection i z = inc r →
        g r ∉ D → actualAttachedTime d.disk (g r) ≤ 2 →
        let f : Model 4 → P := σ ∘ T.projection i
        ContMDiffAt (𝓡 4) (𝓡 4) ∞ f z ∧ ContDiffAt ℝ ∞ (face f) z ∧
        ∀ q : P, f z ∈ (chartAt (Model 4) q).source →
          let ψ := (chartAt (Model 4) q) ∘ f
          let b := SC01.nativeCoordinate (𝓡 4) 2 α q
          ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ b (ψ z) ∧
            face f z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) ∧
            face f =ᶠ[𝓝 z] fun y => (b (ψ y)).compContinuousLinearMap (fderiv ℝ ψ y)) ∧
      ∀ i, ∀ z : Model 4, z ∈ T.domain i → ∀ p (L : Model 4 ≃L[ℝ] Model 4),
        let C := (S.atlas.charts p).chart
        (∀ᶠ y in 𝓝 z, L y ∈ uniformizingSource S.completion n C ∧
          ∃ r, T.projection i y = inc r ∧ g r = uniformizingMap S.completion n C (L y)) →
        let B := fun y =>
          (Complex.ofRealCLM.compContinuousAlternatingMap (lift p (L y))).compContinuousLinearMap
            L.toContinuousLinearMap
        ContDiffAt ℝ ∞ B z ∧
          ∀ᶠ y in 𝓝 z, T.projection i y ∈ V → B y = face (σ ∘ T.projection i) y := selected_physical_faces_read_every_complement_chart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalFacesReadEveryComplementChart
