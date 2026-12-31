import KnotHolonomy.ProofExecution20261113.OriginalTheSameConjugatedDeckActsOnEverySmallRegularPhysicalWindow
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume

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


namespace KnotHolonomy.ProofExecution20261113.OriginalOneMeasureAndOneRegularOrbitCoverBothKindsOfPhysicalCenters

universe u

/-- The bottom subgroup acts trivially in both factors.  Its orbits on the
regular domain therefore detect equality for every injective regular read. -/
private theorem ordinaryDeck
    {P : Type*} (Ω D : Set (Model 4)) (q : Model 4 → P) (hinj : InjOn q D) :
    ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
            letI : Fintype Γ := hfin
            let O := fun γ : Γ => γ.val.1.toHomeomorph
            (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
            (∀ δ, MeasurePreserving (O δ) volume volume) ∧
            (∀ δ, O δ '' Ω = Ω) ∧
            (∀ δ, MapsTo (O δ) D D) ∧
            (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
          ∀ (b : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
              (V : Set (Model 4)) (χ : Model 4 → ℝ × Model 3),
            let α := actualAffineCoordinateEquiv b L
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
            α '' V ⊆ D →
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ q (α x) = q (α y)) →
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) := by
  classical
  let Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)) := ⊥
  let _ : Fintype Γ := Subgroup.fintypeBot
  let O := fun γ : Γ => γ.val.1.toHomeomorph
  have hval (δ : Γ) : δ.val = 1 :=
    Subgroup.mem_bot.mp δ.property
  have hfix (δ : Γ) (y : Model 4) : O δ y = y := by
    change δ.val.1 y = y
    exact congrArg (fun e : ((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
        (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) => e.1 y) (hval δ)
  have hfun (δ : Γ) : ⇑(O δ) = id :=
    funext (hfix δ)
  have hmul (δ γ : Γ) (y : Model 4) : O δ (O γ y) = O (δ * γ) y := by
    rw [hfix δ, hfix γ, hfix (δ * γ)]
  have hpres (δ : Γ) : MeasurePreserving (O δ) volume volume := by
    rw [hfun δ]
    exact MeasurePreserving.id volume
  have hball (δ : Γ) : O δ '' Ω = Ω := by
    rw [hfun δ, Set.image_id]
  have hstable (δ : Γ) : MapsTo (O δ) D D := by
    intro y hy
    rw [hfix δ]
    exact hy
  have horbit (y : Model 4) (hy : y ∈ D) (z : Model 4) (hz : z ∈ D) :
      q y = q z ↔ ∃ δ, O δ y = z := by
    constructor
    · intro h
      exact ⟨1, (hfix 1 y).trans (hinj hy hz h)⟩
    · rintro ⟨δ, hδ⟩
      exact congrArg q ((hfix δ y).symm.trans hδ)
  refine ⟨Γ, inferInstance, hmul, hpres, hball, hstable, horbit, ?_⟩
  intro b L V χ α κ hV hχ
  have hk (δ : Γ) (x : Model 4) : κ δ x = x := by
    change α.symm (O δ (α x)) = x
    rw [hfix δ, α.symm_apply_apply]
  have hmem (x : Model 4) (hx : x ∈ V) : α x ∈ D :=
    hV ⟨x, hx, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro δ
    rw [show κ δ = id from funext (hk δ)]
    exact contDiff_id
  · intro δ γ x
    rw [hk δ, hk γ, hk (δ * γ)]
  · intro x hx y hy
    refine (hχ x hx y hy).trans ?_
    constructor
    · intro h
      have he : α x = α y := hinj (hmem x hx) (hmem y hy) h
      exact ⟨1, (hk 1 x).trans (α.injective he)⟩
    · rintro ⟨δ, he⟩
      exact congrArg (fun t => q (α t)) ((hk δ x).symm.trans he)

/-- Push the coordinate density back along the measurable extension.
Only values in the chart target are needed for inversion and injectivity. -/
private theorem ordinaryMeasure
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (μ : ASDGeometry.VolumeMeasure G) (hvol : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    ∀ (a : P) (Ω : Set (Model 4)), IsOpen Ω →
      let X := extChartAt (𝓡 4) a
      let W := X.source ∩ X ⁻¹' Ω
      let D := X.target
      let d := AdjointCoordinateDensity.density G g a
      Ω ⊆ D →
      ContDiffOn ℝ ∞ d Ω ∧ (∀ y ∈ Ω, 0 < d y) ∧
      MeasurableSet W ∧ (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
      ∃ q : Model 4 → P,
        EqOn q X.symm D ∧ Measurable q ∧
        Measure.map q ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal (d z))) =
          μ.restrict W ∧ InjOn q D := by
  classical
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro a Ω hΩ X W D d hD
  let q := D.piecewise X.symm (fun _ => a)
  let η := ((volume : Measure (Model 4)).restrict Ω).withDensity
    (fun y => ENNReal.ofReal (d y))
  have hd : ContDiffOn ℝ ∞ d Ω :=
    (AdjointCoordinateDensity.density_contDiffOn g a).mono hD
  have hpos (y : Model 4) (hy : y ∈ Ω) : 0 < d y :=
    AdjointCoordinateDensity.density_pos g a y (hD hy)
  have hW : MeasurableSet W :=
    ((continuousOn_extChartAt a).isOpen_inter_preimage
      (isOpen_extChartAt_source a) hΩ).measurableSet
  have hflat : ∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    exact hD hy
  have hq : Measurable q :=
    (continuousOn_extChartAt_symm a).measurable_piecewise
      continuousOn_const (isOpen_extChartAt_target a).measurableSet
  have heq : EqOn q X.symm D := Set.piecewise_eqOn D X.symm (fun _ => a)
  have hright (y : Model 4) (hy : y ∈ D) : X (q y) = y := by
    rw [heq hy]
    exact X.right_inv hy
  have hinj : InjOn q D := by
    intro y hy z hz h
    exact (hright y hy).symm.trans ((congrArg X h).trans (hright z hz))
  have hChart : Measure.map X (μ.restrict W) = η :=
    MetricVolumeChartRestriction.metricVolume_map_restrict_open g a μ hvol Ω hΩ hD
  have hc : AEMeasurable X (μ.restrict W) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
      (Measure.restrict_mono Set.inter_subset_left le_rfl)
  have hId : q ∘ X =ᵐ[μ.restrict W] id := by
    filter_upwards [ae_restrict_mem hW] with p hp
    exact (heq (X.map_source hp.1)).trans (X.left_inv hp.1)
  have hMap : η.map q = μ.restrict W := by
    rw [← hChart, AEMeasurable.map_map_of_aemeasurable hq.aemeasurable hc,
      Measure.map_congr hId, Measure.map_id]
  exact ⟨hd, hpos, hW, hflat, q, heq, hq, hMap, hinj⟩

theorem one_measure_and_one_regular_orbit_cover_both_kinds_of_physical_centers :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
        (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      letI : MeasurableSpace P := borel P
      ∀ (_hG : S.GeometryConditions), 0 < ν →
      ∀ (i : P ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : P => extChartAt (𝓡 4) a
        let T := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
        let ctr := fun j : P ⊕ Completion.Surface disk => Sum.elim
          (fun a : P => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let valid := fun j : P ⊕ Completion.Surface disk => Sum.elim
          (fun a : P => (X a).target ∩ ((X a).symm ⁻¹' (T a).baseSet))
          (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) j
        let c := ctr i
        let Ω := Metric.ball c R
        let W : Set P := Sum.elim
          (fun a : P => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : P | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c < R}) i
        let D := Sum.elim (fun a : P => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
        let d := Sum.elim (fun a : P => AdjointCoordinateDensity.density G S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i
        0 < R → Metric.closedBall c R ⊆ valid i →
        ContDiffOn ℝ ∞ d Ω ∧ (∀ y ∈ Ω, 0 < d y) ∧
        MeasurableSet W ∧ (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
        ∃ q₀ q : Model 4 → P,
          (Sum.elim (fun a : P => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) ∧
          Set.EqOn q q₀ D ∧ Measurable q ∧
          Measure.map q ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal (d z))) =
            S.measure.restrict W ∧
          ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
            letI : Fintype Γ := hfin
            let O := fun γ : Γ => γ.val.1.toHomeomorph
            (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
            (∀ δ, MeasurePreserving (O δ) volume volume) ∧
            (∀ δ, O δ '' Ω = Ω) ∧
            (∀ δ, MapsTo (O δ) D D) ∧
            (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
          ∀ (b : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
              (V : Set (Model 4)) (χ : Model 4 → ℝ × Model 3),
            let α := actualAffineCoordinateEquiv b L
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
            α '' V ⊆ D →
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ q (α x) = q (α y)) →
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro hG hν i R charts X T ctr valid
  cases i with
  | inl a =>
    intro c Ω W D d _hR hvalid
    have hD : Ω ⊆ (X a).target := by
      intro y hy
      have h : y ∈ (X a).target ∩ ((X a).symm ⁻¹' (T a).baseSet) :=
        hvalid (Metric.ball_subset_closedBall hy)
      exact h.1
    obtain ⟨hd, hpos, hW, hflat, q, heq, hq, hmap, hinj⟩ :=
      ordinaryMeasure G S.metricData.metric S.measure hG.volume a Ω Metric.isOpen_ball hD
    refine ⟨hd, hpos, hW, hflat, (X a).symm, q, ?_, heq, hq, hmap, ?_⟩
    · rfl
    · exact ordinaryDeck Ω D q hinj
  | inr s =>
    intro c Ω W D d hR hvalid
    obtain ⟨_, hd, hpos, hW, hflat, q, hq, hmap, hpoint, Γ, hfin,
        hmul, hpres, hball, hstable, horbit, hconj⟩ :=
      OriginalTheSameConjugatedDeckActsOnEverySmallRegularPhysicalWindow.the_same_conjugated_deck_acts_on_every_small_regular_physical_window
        S hG s R hν hR hvalid
    let _ : Fintype Γ := hfin
    have hreg (z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) :
        q z.val = ASDAdjoint.coverPoint ν (charts s).chart z :=
      hpoint z.val z.property
    have hsmooth : ContDiffOn ℝ ∞ d Ω := hd.contDiffOn
    have hpositive (y : Model 4) (_hy : y ∈ Ω) : 0 < d y := hpos y
    refine ⟨hsmooth, hpositive, hW, hflat, q, q, hreg, ?_, hq, hmap,
      Γ, hfin, hmul, hpres, hball, hstable, horbit, ?_⟩
    · intro _ _
      rfl
    · intro b L V χ α κ hV hχ
      obtain ⟨hk, hcomp, hfiber, _, _⟩ := hconj b L V χ hV hχ
      exact ⟨hk, hcomp, hfiber⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
        (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      letI : MeasurableSpace P := borel P
      ∀ (_hG : S.GeometryConditions), 0 < ν →
      ∀ (i : P ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : P => extChartAt (𝓡 4) a
        let T := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
        let ctr := fun j : P ⊕ Completion.Surface disk => Sum.elim
          (fun a : P => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let valid := fun j : P ⊕ Completion.Surface disk => Sum.elim
          (fun a : P => (X a).target ∩ ((X a).symm ⁻¹' (T a).baseSet))
          (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) j
        let c := ctr i
        let Ω := Metric.ball c R
        let W : Set P := Sum.elim
          (fun a : P => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : P | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c < R}) i
        let D := Sum.elim (fun a : P => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
        let d := Sum.elim (fun a : P => AdjointCoordinateDensity.density G S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i
        0 < R → Metric.closedBall c R ⊆ valid i →
        ContDiffOn ℝ ∞ d Ω ∧ (∀ y ∈ Ω, 0 < d y) ∧
        MeasurableSet W ∧ (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
        ∃ q₀ q : Model 4 → P,
          (Sum.elim (fun a : P => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) ∧
          Set.EqOn q q₀ D ∧ Measurable q ∧
          Measure.map q ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal (d z))) =
            S.measure.restrict W ∧
          ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
            letI : Fintype Γ := hfin
            let O := fun γ : Γ => γ.val.1.toHomeomorph
            (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
            (∀ δ, MeasurePreserving (O δ) volume volume) ∧
            (∀ δ, O δ '' Ω = Ω) ∧
            (∀ δ, MapsTo (O δ) D D) ∧
            (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
          ∀ (b : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
              (V : Set (Model 4)) (χ : Model 4 → ℝ × Model 3),
            let α := actualAffineCoordinateEquiv b L
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
            α '' V ⊆ D →
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ q (α x) = q (α y)) →
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) := one_measure_and_one_regular_orbit_cover_both_kinds_of_physical_centers.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneMeasureAndOneRegularOrbitCoverBothKindsOfPhysicalCenters
