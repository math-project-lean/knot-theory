import KnotHolonomy.ProofExecution20261113.OriginalOneMeasureAndOneRegularOrbitCoverBothKindsOfPhysicalCenters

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


namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameSmallAffineBallSuppliesThePositiveNormalizedPhysicalDensity

universe u

theorem the_same_small_affine_ball_supplies_the_positive_normalized_physical_density :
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
        ∀ L : Model 4 ≃L[ℝ] Model 4,
        let α := actualAffineCoordinateEquiv c L
        ∀ U : Set (Model 4), 0 ∈ U → α '' U ⊆ Ω →
        AEMeasurable d (volume.restrict Ω) ∧
        (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, 0 ≤ d y) ∧
        ContinuousOn d (Metric.closedBall c (R / 2)) ∧
        (∀ y ∈ Metric.closedBall c (R / 2), 0 < d y) ∧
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
            let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((O δ).symm (α z))
            let ρ := fun z => D₁ z / D₁ 0
            (∀ δ, ContDiffOn ℝ ∞ (fun z => d ((O δ).symm (α z))) U) ∧
            0 < D₁ 0 ∧ ρ 0 = 1 ∧ ContDiffOn ℝ ∞ ρ U ∧ (∀ z ∈ U, 0 < ρ z) ∧
            ∀ V ⊆ U, ∀ χ : Model 4 → ℝ × Model 3,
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
  intro hG hν i R charts X T ctr valid c Ω W D d hR hvalid L α U hzero hU
  obtain ⟨hd, hpos, hW, hflat, q₀, q, hraw, heq, hq, hmap, Γ, hfin,
      hmul, hpres, hball, hstable, horbit, hconj⟩ :=
    OriginalOneMeasureAndOneRegularOrbitCoverBothKindsOfPhysicalCenters.one_measure_and_one_regular_orbit_cover_both_kinds_of_physical_centers
      S hG hν i R hR hvalid
  let _ : Fintype Γ := hfin
  let O := fun γ : Γ => γ.val.1.toHomeomorph
  have hΩ : MeasurableSet Ω := Metric.isOpen_ball.measurableSet
  have hmeas : AEMeasurable d (volume.restrict Ω) :=
    hd.continuousOn.aemeasurable hΩ
  have hnn : ∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, 0 ≤ d y := by
    filter_upwards [ae_restrict_mem hΩ] with y hy
    exact (hpos y hy).le
  have hsmall : Metric.closedBall c (R / 2) ⊆ Ω :=
    Metric.closedBall_subset_ball (half_lt_self hR)
  have hα : ContDiff ℝ ∞ α := by
    change ContDiff ℝ ∞ (fun x : Model 4 => c + L x)
    exact contDiff_const.add L.contDiff
  have hback (δ : Γ) : MapsTo (fun z => (O δ).symm (α z)) U Ω := by
    intro z hz
    have him : α z ∈ O δ '' Ω := by
      rw [show O δ '' Ω = Ω from hball δ]
      exact hU ⟨z, hz, rfl⟩
    obtain ⟨y, hy, he⟩ := him
    change (O δ).symm (α z) ∈ Ω
    rw [← he, (O δ).symm_apply_apply]
    exact hy
  have hterm (δ : Γ) : ContDiffOn ℝ ∞ (fun z => d ((O δ).symm (α z))) U := by
    have hδ : ContDiff ℝ ∞ (O δ).symm :=
      δ.val.1.symm.toContinuousLinearEquiv.contDiff
    exact hd.comp (hδ.comp hα).contDiffOn (hback δ)
  let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((O δ).symm (α z))
  have hsum : ContDiffOn ℝ ∞ D₁ U := by
    change ContDiffOn ℝ ∞ (fun z : Model 4 => ∑ δ : Γ, d ((O δ).symm (α z))) U
    exact ContDiffOn.sum fun δ _ => hterm δ
  have hsumPos (z : Model 4) (hz : z ∈ U) : 0 < D₁ z := by
    change 0 < ∑ δ : Γ, d ((O δ).symm (α z))
    exact Finset.sum_pos (fun δ _ => hpos _ (hback δ hz)) ⟨1, Finset.mem_univ _⟩
  have hden : 0 < D₁ 0 := hsumPos 0 hzero
  refine ⟨hmeas, hnn, hd.continuousOn.mono hsmall, fun y hy => hpos y (hsmall hy),
    hW, hflat, q₀, q, hraw, heq, hq, hmap, Γ, hfin,
    hmul, hpres, hball, hstable, horbit, hterm, hden, div_self hden.ne',
    hsum.div_const (D₁ 0), fun z hz => div_pos (hsumPos z hz) hden, ?_⟩
  intro V _hV χ κ hD hχ
  exact hconj c L V χ hD hχ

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
        ∀ L : Model 4 ≃L[ℝ] Model 4,
        let α := actualAffineCoordinateEquiv c L
        ∀ U : Set (Model 4), 0 ∈ U → α '' U ⊆ Ω →
        AEMeasurable d (volume.restrict Ω) ∧
        (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, 0 ≤ d y) ∧
        ContinuousOn d (Metric.closedBall c (R / 2)) ∧
        (∀ y ∈ Metric.closedBall c (R / 2), 0 < d y) ∧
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
            let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((O δ).symm (α z))
            let ρ := fun z => D₁ z / D₁ 0
            (∀ δ, ContDiffOn ℝ ∞ (fun z => d ((O δ).symm (α z))) U) ∧
            0 < D₁ 0 ∧ ρ 0 = 1 ∧ ContDiffOn ℝ ∞ ρ U ∧ (∀ z ∈ U, 0 < ρ z) ∧
            ∀ V ⊆ U, ∀ χ : Model 4 → ℝ × Model 3,
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
            α '' V ⊆ D →
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ q (α x) = q (α y)) →
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) := the_same_small_affine_ball_supplies_the_positive_normalized_physical_density.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameSmallAffineBallSuppliesThePositiveNormalizedPhysicalDensity
