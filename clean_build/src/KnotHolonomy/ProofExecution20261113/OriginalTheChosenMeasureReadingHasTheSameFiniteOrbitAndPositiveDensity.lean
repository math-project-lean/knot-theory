import KnotHolonomy.ProofExecution20261113.OriginalTheSameChosenAffineChartHasTheActualDensityAndAllRegularReadings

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheChosenMeasureReadingHasTheSameFiniteOrbitAndPositiveDensity

universe u

theorem the_chosen_measure_reading_has_the_same_finite_orbit_and_positive_density :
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
            ∀ V ⊆ U, α '' V ⊆ D → ∀ χ : Model 4 → ℝ × Model 3,
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ q (α x) = q (α y)) →
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) := by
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
    OriginalTheSameChosenAffineChartHasTheActualDensityAndAllRegularReadings.the_same_chosen_affine_chart_has_the_actual_density_and_all_regular_readings
      S hG hν i R hR hvalid hc L t ht α ha hd U hzero hU
  obtain ⟨_P, _hP, _heq, _hder, _hentries, _hcomm, _hinside, _haxis, _hreg,
    _himage, _hpoint, hmeas, hnn, hcont, hpos, hW, hflat, r₀, r, hr₀, hr,
    _hrmeas, _hmap, _hsame, Γ, hfin, hmul, hpres, hball, hstable, horbit,
    hterm, hden, hone, hsmooth, hpositive, hread⟩ := hparent
  let _ : Fintype Γ := hfin
  let O := fun γ : Γ => γ.val.1.toHomeomorph

  -- Neither extension has a prescribed value outside the regular domain.
  have agree (j : P₀ ⊕ Completion.Surface disk)
      (hqj : Sum.elim (fun a : P₀ => q₀ = (X a).symm)
        (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
          q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) j)
      (hrj : Sum.elim (fun a : P₀ => r₀ = (X a).symm)
        (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
          r₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) j) :
      Set.EqOn q₀ r₀ (Sum.elim (fun a : P₀ => (X a).target)
        (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) j) := by
    cases j with
    | inl a =>
      have hqa : q₀ = (X a).symm := hqj
      have hra : r₀ = (X a).symm := hrj
      intro y _hy
      exact congrFun (hqa.trans hra.symm) y
    | inr s =>
      change ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
        q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z at hqj
      change ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
        r₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z at hrj
      intro y hy
      exact (hqj ⟨y, hy⟩).trans (hrj ⟨y, hy⟩).symm
  have hbase : Set.EqOn q₀ r₀ D := agree i hraw hr₀
  have hext : Set.EqOn q r D := by
    intro y hy
    exact (hEq hy).trans ((hbase hy).trans (hr hy).symm)
  have hchosen (y : Model 4) (hy : y ∈ D) (z : Model 4) (hz : z ∈ D) :
      q y = q z ↔ ∃ δ : Γ, O δ y = z := by
    rw [hext hy, hext hz]
    exact horbit y hy z hz

  refine ⟨hmeas, hnn, hcont, hpos, hW, hflat, Γ, hfin, hmul, hpres, hball,
    hstable, hchosen, hterm, hden, hone, hsmooth, hpositive, ?_⟩
  intro V _hVU hVD χ κ hχ
  -- The first two assertions concern the global conjugated action.
  have hempty : ∀ x ∈ (∅ : Set (Model 4)), ∀ y ∈ (∅ : Set (Model 4)),
      χ x = χ y ↔ r (α x) = r (α y) := by
    intro x hx
    exact False.elim hx
  obtain ⟨hdiff, hprod, _⟩ :=
    hread ∅ (Set.empty_subset _) χ hempty
  refine ⟨hdiff, hprod, ?_⟩
  intro x hx y hy
  have hdx : α x ∈ D := hVD ⟨x, hx, rfl⟩
  have hdy : α y ∈ D := hVD ⟨y, hy, rfl⟩
  refine (hχ x hx y hy).trans ((hchosen _ hdx _ hdy).trans ?_)
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨δ, ?_⟩
    change α.symm (O δ (α x)) = y
    rw [hδ, α.symm_apply_apply]
  · rintro ⟨δ, hδ⟩
    refine ⟨δ, ?_⟩
    change α.symm (O δ (α x)) = y at hδ
    exact (α.apply_symm_apply (O δ (α x))).symm.trans (congrArg α hδ)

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
            ∀ V ⊆ U, α '' V ⊆ D → ∀ χ : Model 4 → ℝ × Model 3,
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ q (α x) = q (α y)) →
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) := the_chosen_measure_reading_has_the_same_finite_orbit_and_positive_density.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheChosenMeasureReadingHasTheSameFiniteOrbitAndPositiveDensity
