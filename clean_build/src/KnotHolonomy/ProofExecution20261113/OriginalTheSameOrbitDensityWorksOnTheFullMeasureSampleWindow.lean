import KnotHolonomy.ProofExecution20261113.OriginalTheChosenMeasureReadingHasTheSameFiniteOrbitAndPositiveDensity

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 950000
set_option synthInstance.maxSize 8100

open KnotHolonomy.Analysis.SU2AngularConnection
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameOrbitDensityWorksOnTheFullMeasureSampleWindow

universe u

theorem the_same_orbit_density_works_on_the_full_measure_sample_window :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
        (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      let P₀ := ASDGeometry.Complement G
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      letI : MeasurableSpace P₀ := borel P₀
      ∀ (_hG : S.GeometryConditions), 1 < ν →
      ∀ (i : P₀ ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : P₀ => extChartAt (𝓡 4) a
        let T := fun a : P₀ => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
        let ctr := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let valid := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => (X a).target ∩ ((X a).symm ⁻¹' (T a).baseSet))
          (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) j
        let c := ctr i
        let Ω := Metric.ball c R
        let W : Set P₀ := Sum.elim
          (fun a : P₀ => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : P₀ | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c < R}) i
        let D := Sum.elim (fun a : P₀ => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
        let d := Sum.elim (fun a : P₀ => AdjointCoordinateDensity.density G S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i

        let ord := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim (fun _ => 1) (fun _ => ν) j
        let _above := fun (j : P₀ ⊕ Completion.Surface disk) (z : Model 4) (q : P₀) =>
          Sum.elim (fun a : P₀ => (X a).symm z = q)
            (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              ASDAdjoint.coverPoint ν (charts s).chart ⟨z, hz⟩ = q) j
        0 < R → Metric.closedBall c R ⊆ valid i →
        (∀ s, i = .inr s → ASDGeometry.normalProjection c = 0) →
        ∀ (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ), 0 < t →
        ∀ α : Model 4 ≃ₜ Model 4,
        (∀ z, α z = L (L.symm c + t • z)) →
        (∀ k z, α (integerDeck (ord i) k z) = c + integerDeck (ord i) k (α z - c)) →
        ∀ U : Set (Model 4), 0 ∈ U → α '' U ⊆ Ω →
        let _Z := {z : Model 4 | ASDGeometry.normalProjection z = 0}
        let _e₄ := S4StereographicMetric.basis
        ∀ q₀ q : Model 4 → P₀,
          (Sum.elim (fun a : P₀ => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) →
          Set.EqOn q q₀ D →
        AEMeasurable d (volume.restrict Ω) ∧
        (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, 0 ≤ d y) ∧
        ContinuousOn d (Metric.closedBall c (R / 2)) ∧
        (∀ y ∈ Metric.closedBall c (R / 2), 0 < d y) ∧
        MeasurableSet W ∧ (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
          ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
            letI : Fintype Γ := hfin
            let O := fun γ : Γ => γ.val.1.toHomeomorph
            (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
            (∀ δ, MeasurePreserving (O δ) volume volume) ∧
            (∀ δ, O δ '' Ω = Ω) ∧
            (∀ δ, MapsTo (O δ) D D) ∧
            (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
            let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((O δ).symm (α z))
            let ρ := fun z => D₁ z / D₁ 0
            (∀ δ, ContDiffOn ℝ ∞ (fun z => d ((O δ).symm (α z))) U) ∧
            0 < D₁ 0 ∧ ρ 0 = 1 ∧ ContDiffOn ℝ ∞ ρ U ∧ (∀ z ∈ U, 0 < ρ z) ∧
            ∀ U₀ V : Set (Model 4), U₀ ⊆ U → V ⊆ U₀ →
            (volume : Measure (Model 4)).restrict V = volume.restrict U₀ →
            α '' V ⊆ D → IsOpen V →
            ∀ (ξ : P₀ → ℝ × Model 3) (W' : Set P₀),
            Set.InjOn ξ W' → Set.MapsTo (q ∘ α) V W' →
            let χ := ξ ∘ q ∘ α
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
            (∀ δ, ContinuousOn (fun z => d ((O δ).symm (α z))) V) ∧
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) ∧
            (∀ᵐ z ∂(volume : Measure (Model 4)).restrict U₀,
              0 < ρ z ∧ z ∈ V ∧ α z ∈ D ∧ q (α z) ∈ W') := by
  classical
  intro K disk ν omega S G P₀
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P₀ := borel P₀
  intro hG hν i R charts X T ctr valid c Ω W D d ord above hR hvalid hc
    L t ht α ha hd U hzero hU Z e₄ q₀ q hraw hEq
  have hparent :=
    OriginalTheChosenMeasureReadingHasTheSameFiniteOrbitAndPositiveDensity.the_chosen_measure_reading_has_the_same_finite_orbit_and_positive_density
      S hG hν i R hR hvalid hc L t ht α ha hd U hzero hU q₀ q hraw hEq
  obtain ⟨hmeas, hnn, hcont, hpos, hW, hflat, Γ, hfin, hmul, hpres, hball,
    hstable, horbit, hterm, hden, hone, hsmooth, hpositive, hread⟩ := hparent
  let _ : Fintype Γ := hfin
  refine ⟨hmeas, hnn, hcont, hpos, hW, hflat, Γ, hfin, hmul, hpres, hball,
    hstable, horbit, hterm, hden, hone, hsmooth, hpositive, ?_⟩
  intro U₀ V hU₀ hV hvol hD hVopen ξ W' hinj hmap χ κ
  have hVU : V ⊆ U := hV.trans hU₀
  have hχ : ∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ q (α x) = q (α y) := by
    intro x hx y hy
    constructor
    · intro he
      exact hinj (hmap hx) (hmap hy) he
    · intro he
      exact congrArg ξ he
  obtain ⟨hdiff, hprod, hfibers⟩ := hread V hVU hD χ hχ
  refine ⟨?_, hdiff, hprod, hfibers, ?_⟩
  · intro δ
    exact (hterm δ).continuousOn.mono hVU
  · have hsample : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict U₀, z ∈ V := by
      rw [← hvol]
      exact ae_restrict_mem hVopen.measurableSet
    filter_upwards [hsample] with z hz
    exact ⟨hpositive z (hVU hz), hz, hD ⟨z, hz, rfl⟩, hmap hz⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
        (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      let P₀ := ASDGeometry.Complement G
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      letI : MeasurableSpace P₀ := borel P₀
      ∀ (_hG : S.GeometryConditions), 1 < ν →
      ∀ (i : P₀ ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : P₀ => extChartAt (𝓡 4) a
        let T := fun a : P₀ => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
        let ctr := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let valid := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => (X a).target ∩ ((X a).symm ⁻¹' (T a).baseSet))
          (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) j
        let c := ctr i
        let Ω := Metric.ball c R
        let W : Set P₀ := Sum.elim
          (fun a : P₀ => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : P₀ | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c < R}) i
        let D := Sum.elim (fun a : P₀ => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
        let d := Sum.elim (fun a : P₀ => AdjointCoordinateDensity.density G S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i

        let ord := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim (fun _ => 1) (fun _ => ν) j
        let _above := fun (j : P₀ ⊕ Completion.Surface disk) (z : Model 4) (q : P₀) =>
          Sum.elim (fun a : P₀ => (X a).symm z = q)
            (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              ASDAdjoint.coverPoint ν (charts s).chart ⟨z, hz⟩ = q) j
        0 < R → Metric.closedBall c R ⊆ valid i →
        (∀ s, i = .inr s → ASDGeometry.normalProjection c = 0) →
        ∀ (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ), 0 < t →
        ∀ α : Model 4 ≃ₜ Model 4,
        (∀ z, α z = L (L.symm c + t • z)) →
        (∀ k z, α (integerDeck (ord i) k z) = c + integerDeck (ord i) k (α z - c)) →
        ∀ U : Set (Model 4), 0 ∈ U → α '' U ⊆ Ω →
        let _Z := {z : Model 4 | ASDGeometry.normalProjection z = 0}
        let _e₄ := S4StereographicMetric.basis
        ∀ q₀ q : Model 4 → P₀,
          (Sum.elim (fun a : P₀ => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) →
          Set.EqOn q q₀ D →
        AEMeasurable d (volume.restrict Ω) ∧
        (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, 0 ≤ d y) ∧
        ContinuousOn d (Metric.closedBall c (R / 2)) ∧
        (∀ y ∈ Metric.closedBall c (R / 2), 0 < d y) ∧
        MeasurableSet W ∧ (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
          ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
            letI : Fintype Γ := hfin
            let O := fun γ : Γ => γ.val.1.toHomeomorph
            (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
            (∀ δ, MeasurePreserving (O δ) volume volume) ∧
            (∀ δ, O δ '' Ω = Ω) ∧
            (∀ δ, MapsTo (O δ) D D) ∧
            (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
            let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((O δ).symm (α z))
            let ρ := fun z => D₁ z / D₁ 0
            (∀ δ, ContDiffOn ℝ ∞ (fun z => d ((O δ).symm (α z))) U) ∧
            0 < D₁ 0 ∧ ρ 0 = 1 ∧ ContDiffOn ℝ ∞ ρ U ∧ (∀ z ∈ U, 0 < ρ z) ∧
            ∀ U₀ V : Set (Model 4), U₀ ⊆ U → V ⊆ U₀ →
            (volume : Measure (Model 4)).restrict V = volume.restrict U₀ →
            α '' V ⊆ D → IsOpen V →
            ∀ (ξ : P₀ → ℝ × Model 3) (W' : Set P₀),
            Set.InjOn ξ W' → Set.MapsTo (q ∘ α) V W' →
            let χ := ξ ∘ q ∘ α
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
            (∀ δ, ContinuousOn (fun z => d ((O δ).symm (α z))) V) ∧
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) ∧
            (∀ᵐ z ∂(volume : Measure (Model 4)).restrict U₀,
              0 < ρ z ∧ z ∈ V ∧ α z ∈ D ∧ q (α z) ∈ W') := the_same_orbit_density_works_on_the_full_measure_sample_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameOrbitDensityWorksOnTheFullMeasureSampleWindow
