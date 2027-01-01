import KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalFacesReadEveryComplementChart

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothRealLiftsSupplyRetainedPhysicalReadings

universe u

section Windows

variable {R X Y P : Type} [TopologicalSpace R] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace P]
  (inc : R → X) (g : R → Y) (D : Set Y) (t : Y → ℝ)

/- Both windows are defined in the retained space, so neither the time
   function nor the ambient representative must extend over the caps. -/
private theorem short_window
    (hi : IsOpenEmbedding inc) (hg : IsOpenEmbedding g) (ht : Continuous t)
    (σ : X → P) (V : Set X) (hv : IsOpen V) (hc : ContinuousOn σ V)
    (W : Set P) (hw : IsOpen W) :
    IsOpen ((V ∩ σ ⁻¹' W) ∩ inc '' {r | t (g r) < 2}) := by
  have h : IsOpen {r | t (g r) < 2} :=
    isOpen_lt (ht.comp hg.continuous) continuous_const
  exact (hc.isOpen_inter_preimage hv hw).inter (hi.isOpenMap _ h)

private theorem late_window
    (hi : IsOpenEmbedding inc) (hg : IsOpenEmbedding g) (ht : Continuous t)
    (V : Set X) (hv : IsOpen V) :
    IsOpen (V ∩ inc '' {r | 7 / 4 < t (g r)}) := by
  have h : IsOpen {r | 7 / 4 < t (g r)} :=
    isOpen_lt continuous_const (ht.comp hg.continuous)
  exact hv.inter (hi.isOpenMap _ h)

omit [TopologicalSpace R] [TopologicalSpace X] [TopologicalSpace Y] in
private theorem regular_of_mem (hi : Injective inc) (r : R)
    (h : inc r ∈ inc '' (g ⁻¹' Dᶜ)) : g r ∉ D := by
  obtain ⟨s, hs, he⟩ := h
  have hsr := hi he
  subst s
  exact hs

omit [TopologicalSpace R] [TopologicalSpace X] [TopologicalSpace Y] in
private theorem late_of_exterior (r : R) (y : X) (he : y = inc r)
    (h : y ∈ (inc '' {s | t (g s) ≤ 7 / 4})ᶜ) : 7 / 4 < t (g r) := by
  exact lt_of_not_ge fun ht => h ⟨r, ht, he.symm⟩

end Windows

/- This also applies at an axis point, since the argument here uses
   only the given lift and the linear chart change. -/
private theorem zero_complex_pullback
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : E [⋀^Fin 2]→L[ℝ] ℝ) (L : Model 4 →L[ℝ] E) (hb : b = 0) :
    (Complex.ofRealCLM.compContinuousAlternatingMap b).compContinuousLinearMap L = 0 := by
  subst b
  apply ContinuousAlternatingMap.ext
  intro v
  exact Complex.ofReal_zero

private theorem zero_reading (a : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ)
    (z : Model 4) (hz : a z = 0) :
    let ψ := fun _ : Model 4 => (0 : Model 4)
    let b := fun _ : Model 4 => (0 : Model 4 [⋀^Fin 2]→L[ℝ] ℂ)
    ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ b (ψ z) ∧
      a z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) := by
  intro ψ b
  refine ⟨contDiffAt_const, contDiffAt_const, ?_⟩
  rw [hz]
  exact ContinuousAlternatingMap.ext fun _ => rfl

theorem smooth_real_lifts_supply_retained_physical_readings :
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
    (∀ q : P, 7 / 4 < actualAttachedTime d.disk q.val → β q = 0) →
    (∀ p, let C := (S.atlas.charts p).chart
          ∀ z ∈ uniformizingSource S.completion n C,
            7 / 4 < actualAttachedTime d.disk (uniformizingMap S.completion n C z) →
              lift p z = 0) →
    let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun q => Complex.ofRealCLM.compContinuousAlternatingMap (β q)
    let face := fun (f : Model 4 → P) (z : Model 4) =>
      (α (f z)).compContinuousLinearMap
        ((mfderiv (𝓡 4) (𝓡 4) f z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
    let K := inc '' {r | actualAttachedTime d.disk (g r) ≤ 7 / 4}
    let U := Kᶜ
    ∃ σ : X → P,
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
      let a : T.Chart → T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ :=
        fun i => face (σ ∘ T.projection i)
      let Reads := fun (W : Set X) (φ : X → T.Model)
          (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ) =>
        ∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ W →
          let ψ := φ ∘ T.projection i
          ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ b (ψ z) ∧
            a i z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)
      (∀ q : P, let c := chartAt (Model 4) q
        let W := (V ∩ σ ⁻¹' c.source) ∩ inc '' {r | actualAttachedTime d.disk (g r) < 2}
        IsOpen W ∧ W ⊆ V ∧ Reads W (c ∘ σ) (SC01.nativeCoordinate (𝓡 4) 2 α q)) ∧
      (∀ r, g r ∉ D → ∃ (W : Set X) (φ : X → T.Model)
        (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ),
        IsOpen W ∧ inc r ∈ W ∧ W ⊆ V ∧ Reads W φ b) ∧
      (∀ r, g r ∉ D → 7 / 4 < actualAttachedTime d.disk (g r) →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r → a i z = 0) ∧
      (∀ r, g r ∈ D → actualAttachedTime d.disk (g r) ≤ 7 / 4 →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
          ∃ b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
            ∀ᶠ y in 𝓝 z, (T.projection i y ∈ V → b y = a i y) ∧
              (T.projection i y ∈ U → b y = 0)) := by
  intro x d n S hn A X T g inc D V P p₀ β hβ lift hl hr hzβ hzl α face K U
  let : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    originalNativeFilledAttachmentTopology x d S.completion
  let := S.completion.ambientCharts
  have hi : IsOpenEmbedding inc :=
    retainedOriginalInclusion_isOpenEmbedding x d S.completion A.beta
  have hg : IsOpenEmbedding g :=
    retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion A.beta
  let t := actualAttachedTime d.disk
  have ht : Continuous t := actualAttachedTime_continuous d.disk
  obtain ⟨hv, σ, hs, hc, hall, haxis⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalFacesReadEveryComplementChart.selected_physical_faces_read_every_complement_chart x d n S hn A p₀ β hβ lift hl hr
  refine ⟨σ, hs, hc, hall, ?_⟩
  intro a Reads
  have hreg := regular_of_mem inc g D hi.injective
  have hshort : ∀ q : P, let c := chartAt (Model 4) q
      let W := (V ∩ σ ⁻¹' c.source) ∩ inc '' {r | t (g r) < 2}
      IsOpen W ∧ W ⊆ V ∧ Reads W (c ∘ σ) (SC01.nativeCoordinate (𝓡 4) 2 α q) := by
    intro q c W
    refine ⟨short_window inc g t hi hg ht σ V hv hc c.source c.open_source,
      fun _ h => h.1.1, ?_⟩
    intro i z hz hw
    obtain ⟨⟨hV, hq⟩, r, htr, he⟩ := hw
    have hoff := hreg r (he.symm ▸ hV)
    have h := (hall i z hz r he.symm hoff (le_of_lt htr)).2.2 q hq
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hzero : ∀ r, g r ∉ D → 7 / 4 < t (g r) →
      ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r → a i z = 0 := by
    intro r hoff htr i z _ he
    let f : Model 4 → P := σ ∘ T.projection i
    have hval : (f z).val = g r := by
      change (σ (T.projection i z)).val = g r
      rw [he, hs r hoff]
    have htz : 7 / 4 < actualAttachedTime d.disk (f z).val := by
      rw [hval]
      exact htr
    apply ContinuousAlternatingMap.ext
    intro v
    let w := fun j => mfderiv (𝓡 4) (𝓡 4) f z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (v j))
    change Complex.ofRealCLM (β (f z) w) = 0
    rw [hzβ (f z) htz]
    exact Complex.ofReal_zero
  refine ⟨hshort, ?_, hzero, ?_⟩
  · intro r hoff
    have hrV : inc r ∈ V := ⟨r, hoff, rfl⟩
    rcases le_or_gt (t (g r)) (7 / 4) with hearly | hlate
    · let q := σ (inc r)
      have h2 : t (g r) < 2 := hearly.trans_lt (by norm_num)
      obtain ⟨ho, hsub, hrw⟩ := hshort q
      exact ⟨_, _, _, ho, ⟨⟨hrV, mem_chart_source (Model 4) q⟩, r, h2, rfl⟩, hsub, hrw⟩
    · let W := V ∩ inc '' {s | 7 / 4 < t (g s)}
      refine ⟨W, fun _ => 0, fun _ => 0, late_window inc g t hi hg ht V hv,
        ⟨hrV, r, hlate, rfl⟩, fun _ h => h.1, ?_⟩
      intro i z hz hw
      obtain ⟨hV, s, hts, he⟩ := hw
      exact zero_reading (a i) z (hzero s (hreg s (he.symm ▸ hV)) hts i z hz he.symm)
  · intro r hon hearly i z hz he
    have h2 : t (g r) ≤ 2 := hearly.trans (by norm_num)
    have hcoord' :=
      KnotHolonomy.ProofExecution20261113.OriginalSelectedShortTimeChartsHavePhysicalCoordinates.selectedShortTimePhysicalCoordinates x d n S hn A i z hz r he h2
    rcases hcoord' with ⟨p, L, hL⟩ | ⟨hoff, _⟩
    · let C := (S.atlas.charts p).chart
      let B := fun y =>
        (Complex.ofRealCLM.compContinuousAlternatingMap (lift p (L y))).compContinuousLinearMap
          L.toContinuousLinearMap
      obtain ⟨hd, hvb⟩ := haxis i z hz p L hL
      refine ⟨B, hd, ?_⟩
      filter_upwards [hvb, hL] with y hy hLy
      refine ⟨hy, ?_⟩
      intro hyU
      obtain ⟨hLy', s, hes, hgs⟩ := hLy
      have hts := late_of_exterior inc g t s (T.projection i y) hes hyU
      have htL : 7 / 4 < t (uniformizingMap S.completion n C (L y)) := by
        rw [← hgs]
        exact hts
      exact zero_complex_pullback _ L.toContinuousLinearMap (hzl p (L y) hLy' htL)
    · exact False.elim (hoff hon)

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
    (∀ q : P, 7 / 4 < actualAttachedTime d.disk q.val → β q = 0) →
    (∀ p, let C := (S.atlas.charts p).chart
          ∀ z ∈ uniformizingSource S.completion n C,
            7 / 4 < actualAttachedTime d.disk (uniformizingMap S.completion n C z) →
              lift p z = 0) →
    let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun q => Complex.ofRealCLM.compContinuousAlternatingMap (β q)
    let face := fun (f : Model 4 → P) (z : Model 4) =>
      (α (f z)).compContinuousLinearMap
        ((mfderiv (𝓡 4) (𝓡 4) f z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
    let K := inc '' {r | actualAttachedTime d.disk (g r) ≤ 7 / 4}
    let U := Kᶜ
    ∃ σ : X → P,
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
      let a : T.Chart → T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ :=
        fun i => face (σ ∘ T.projection i)
      let Reads := fun (W : Set X) (φ : X → T.Model)
          (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ) =>
        ∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ W →
          let ψ := φ ∘ T.projection i
          ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ b (ψ z) ∧
            a i z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)
      (∀ q : P, let c := chartAt (Model 4) q
        let W := (V ∩ σ ⁻¹' c.source) ∩ inc '' {r | actualAttachedTime d.disk (g r) < 2}
        IsOpen W ∧ W ⊆ V ∧ Reads W (c ∘ σ) (SC01.nativeCoordinate (𝓡 4) 2 α q)) ∧
      (∀ r, g r ∉ D → ∃ (W : Set X) (φ : X → T.Model)
        (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ),
        IsOpen W ∧ inc r ∈ W ∧ W ⊆ V ∧ Reads W φ b) ∧
      (∀ r, g r ∉ D → 7 / 4 < actualAttachedTime d.disk (g r) →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r → a i z = 0) ∧
      (∀ r, g r ∈ D → actualAttachedTime d.disk (g r) ≤ 7 / 4 →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
          ∃ b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
            ∀ᶠ y in 𝓝 z, (T.projection i y ∈ V → b y = a i y) ∧
              (T.projection i y ∈ U → b y = 0)) := smooth_real_lifts_supply_retained_physical_readings.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSmoothRealLiftsSupplyRetainedPhysicalReadings
