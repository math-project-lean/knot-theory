import KnotHolonomy.ProofExecution20261113.OriginalTheSameScaledCenterPreservesTheAxisAndTheActualRegularDomain
import KnotHolonomy.ProofExecution20261113.OriginalTheSameSmallAffineBallSuppliesThePositiveNormalizedPhysicalDensity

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameChosenAffineChartHasTheActualDensityAndAllRegularReadings

universe u

theorem the_same_chosen_affine_chart_has_the_actual_density_and_all_regular_readings :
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
        let above := fun (j : P₀ ⊕ Completion.Surface disk) (z : Model 4) (q : P₀) =>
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
        let Z := {z : Model 4 | ASDGeometry.normalProjection z = 0}
        let e₄ := S4StereographicMetric.basis
        ∃ P : Model 4 ≃L[ℝ] Model 4,
          (∀ z, P z = t • L z) ∧
          α = actualAffineCoordinateEquiv c P ∧
          (∀ z, HasFDerivAt α P.toContinuousLinearMap z) ∧
          (∀ a j : Fin 4, (P (e₄ j)).ofLp a = t * (L (e₄ j)).ofLp a) ∧
          (∀ k z, P (integerDeck (ord i) k z) = integerDeck (ord i) k (P z)) ∧
          (∀ z ∈ U, α z ∈ valid i) ∧
          (∀ s, i = .inr s → ∀ z, α z ∈ Z ↔ z ∈ Z) ∧
          (∀ z ∈ U, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z)) ∧
          α '' (U \ Z) ⊆ D ∧
          (∀ z ∈ U \ Z, ∃ q : P₀, above i (α z) q) ∧
        AEMeasurable d (volume.restrict Ω) ∧
        (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, 0 ≤ d y) ∧
        ContinuousOn d (Metric.closedBall c (R / 2)) ∧
        (∀ y ∈ Metric.closedBall c (R / 2), 0 < d y) ∧
        MeasurableSet W ∧ (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
        ∃ q₀ q : Model 4 → P₀,
          (Sum.elim (fun a : P₀ => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) ∧
          Set.EqOn q q₀ D ∧ Measurable q ∧
          Measure.map q ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal (d z))) =
            S.measure.restrict W ∧
          (∀ z ∈ U \ Z, above i (α z) (q (α z)) ∧
            ∀ q', above i (α z) q' → q (α z) = q') ∧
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
            ∀ V ⊆ U \ Z, ∀ χ : Model 4 → ℝ × Model 3,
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
    L t ht α ha hd U hzero hU Z e₄
  obtain ⟨P, hP, heq, hder, hentries, hcomm, hinside, haxis, hreg, himage, hpoint⟩ :=
    OriginalTheSameScaledCenterPreservesTheAxisAndTheActualRegularDomain.the_same_scaled_center_preserves_the_axis_and_the_actual_regular_domain
      S hG hν i R hR hvalid hc L t ht α ha hd U hU
  refine ⟨P, hP, heq, hder, hentries, hcomm, hinside, haxis, hreg, himage, hpoint, ?_⟩
  subst α
  let α := actualAffineCoordinateEquiv c P
  have hmeasure :=
    OriginalTheSameSmallAffineBallSuppliesThePositiveNormalizedPhysicalDensity.the_same_small_affine_ball_supplies_the_positive_normalized_physical_density
      S hG (Nat.zero_lt_of_lt hν) i R hR hvalid P U hzero hU
  obtain ⟨hmeas, hnn, hcont, hpos, hW, hflat, q₀, q, hraw, hEqOn, hq, hmap, Γ, hfin,
    hmul, hpres, hball, hstable, horbit, hterm, hden, hone, hsmooth, hpositive, hread⟩ :=
    hmeasure
  let _ : Fintype Γ := hfin
  have identify (j : P₀ ⊕ Completion.Surface disk)
      (hr : Sum.elim (fun a : P₀ => q₀ = (X a).symm)
        (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
          q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) j)
      (y : Model 4) (p : P₀) (hp : above j y p) : q₀ y = p := by
    cases j with
    | inl a =>
      have h : q₀ = (X a).symm := hr
      rw [h]
      exact hp
    | inr s =>
      change ∃ hy : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
        ASDAdjoint.coverPoint ν (charts s).chart ⟨y, hy⟩ = p at hp
      obtain ⟨hy, he⟩ := hp
      change ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
        q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z at hr
      exact (hr ⟨y, hy⟩).trans he
  have hsame (z : Model 4) (hz : z ∈ U \ Z) :
      above i (α z) (q (α z)) ∧ ∀ q', above i (α z) q' → q (α z) = q' := by
    have hy : α z ∈ D := himage ⟨z, hz, rfl⟩
    have hunique (p : P₀) (hp : above i (α z) p) : q (α z) = p :=
      (hEqOn hy).trans (identify i hraw (α z) p hp)
    obtain ⟨p, hp⟩ := hpoint z hz
    refine ⟨?_, hunique⟩
    rw [hunique p hp]
    exact hp
  refine ⟨hmeas, hnn, hcont, hpos, hW, hflat, q₀, q, hraw, hEqOn, hq, hmap, hsame,
    Γ, hfin, hmul, hpres, hball, hstable, horbit, hterm, hden, hone, hsmooth,
    hpositive, ?_⟩
  intro V hV χ κ hχ
  have hVU : V ⊆ U := fun _ hz => (hV hz).1
  have hVD : α '' V ⊆ D := (Set.image_mono hV).trans himage
  exact hread V hVU χ hVD hχ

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
        let above := fun (j : P₀ ⊕ Completion.Surface disk) (z : Model 4) (q : P₀) =>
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
        let Z := {z : Model 4 | ASDGeometry.normalProjection z = 0}
        let e₄ := S4StereographicMetric.basis
        ∃ P : Model 4 ≃L[ℝ] Model 4,
          (∀ z, P z = t • L z) ∧
          α = actualAffineCoordinateEquiv c P ∧
          (∀ z, HasFDerivAt α P.toContinuousLinearMap z) ∧
          (∀ a j : Fin 4, (P (e₄ j)).ofLp a = t * (L (e₄ j)).ofLp a) ∧
          (∀ k z, P (integerDeck (ord i) k z) = integerDeck (ord i) k (P z)) ∧
          (∀ z ∈ U, α z ∈ valid i) ∧
          (∀ s, i = .inr s → ∀ z, α z ∈ Z ↔ z ∈ Z) ∧
          (∀ z ∈ U, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z)) ∧
          α '' (U \ Z) ⊆ D ∧
          (∀ z ∈ U \ Z, ∃ q : P₀, above i (α z) q) ∧
        AEMeasurable d (volume.restrict Ω) ∧
        (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, 0 ≤ d y) ∧
        ContinuousOn d (Metric.closedBall c (R / 2)) ∧
        (∀ y ∈ Metric.closedBall c (R / 2), 0 < d y) ∧
        MeasurableSet W ∧ (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
        ∃ q₀ q : Model 4 → P₀,
          (Sum.elim (fun a : P₀ => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) ∧
          Set.EqOn q q₀ D ∧ Measurable q ∧
          Measure.map q ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal (d z))) =
            S.measure.restrict W ∧
          (∀ z ∈ U \ Z, above i (α z) (q (α z)) ∧
            ∀ q', above i (α z) q' → q (α z) = q') ∧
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
            ∀ V ⊆ U \ Z, ∀ χ : Model 4 → ℝ × Model 3,
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ q (α x) = q (α y)) →
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) := the_same_chosen_affine_chart_has_the_actual_density_and_all_regular_readings.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameChosenAffineChartHasTheActualDensityAndAllRegularReadings
