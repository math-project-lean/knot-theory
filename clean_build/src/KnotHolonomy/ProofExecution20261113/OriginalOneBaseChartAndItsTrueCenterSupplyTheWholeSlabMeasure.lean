import KnotHolonomy.ProofExecution20261113.OriginalOneUncutClockPaysBothWeakTestsAndEveryShiftAtOnce
import KnotHolonomy.ProofExecution20261113.OriginalBothRawChartsGiveTheActualInvertibleDerivativeAndOneAffineGram
import KnotHolonomy.ProofExecution20261113.OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold ENNReal Classical
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false

local notation "E4" => AffineSpace4
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalOneUncutClockPaysBothWeakTestsAndEveryShiftAtOnce
open OriginalBothRawChartsGiveTheActualInvertibleDerivativeAndOneAffineGram
open private centered_radius from
  KnotHolonomy.ProofExecution20261113.OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBaseChartAndItsTrueCenterSupplyTheWholeSlabMeasure

universe u

/-- The chart value on the regular locus fixes both its topology and
its physical radius.  No claim on the arbitrary measurable extension is
needed here. -/
private theorem regular_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (i : (NativeP S) ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : (NativeP S) => extChartAt (𝓡 4) a
        let ctr := fun j : (NativeP S) ⊕ Completion.Surface disk => Sum.elim
          (fun a : (NativeP S) => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let c₀ := ctr i
        let Ω := Metric.ball c₀ R
        let W : Set (NativeP S) := Sum.elim
          (fun a : (NativeP S) => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : (NativeP S) | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
        let D := Sum.elim (fun a : (NativeP S) => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart) i
        (∀ s, i = .inr s → ASDGeometry.normalProjection c₀ = 0) →
        ∀ q₀ : E4 → NativeP S,
          (Sum.elim (fun a : (NativeP S) => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) →
          ContinuousOn q₀ D ∧ MapsTo q₀ (D ∩ Ω) W := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro i
  cases i with
  | inl p =>
    intro R charts X ctr c₀ Ω W D _haxis q₀ hread
    change q₀ = (X p).symm at hread
    let g := ASDGeometry.chartMetricGram S.completion S.metricData.metric p
    have hraw :=
      both_raw_charts_give_the_actual_invertible_derivative_and_one_affine_gram
        S hG q₀ D g (.inl ⟨p, hread, rfl, rfl⟩)
    refine ⟨hraw.2.1.continuousOn, ?_⟩
    intro z hz
    have ht : z ∈ (X p).target := hz.1
    rw [hread]
    exact ⟨(X p).map_target ht, show X p ((X p).symm z) ∈ Ω by
      rw [(X p).right_inv ht]
      exact hz.2⟩
  | inr s =>
    intro R charts X ctr c₀ Ω W D haxis q₀ hread
    let C := (charts s).chart
    change ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C,
      q₀ z.val = ASDAdjoint.coverPoint ν C z at hread
    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
    let g := CovariantSobolev.metricGram gc
    have hraw :=
      both_raw_charts_give_the_actual_invertible_derivative_and_one_affine_gram
        S hG q₀ D g (.inr ⟨s, rfl, hread, rfl⟩)
    refine ⟨hraw.2.1.continuousOn, ?_⟩
    intro z hz
    have hD : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν C := hz.1
    have hval : q₀ z = ASDAdjoint.coverPoint ν C ⟨z, hD⟩ :=
      hread ⟨z, hD⟩
    have hsrc : ASDGeometry.normalUniformizingCoordinates ν z ∈ C.chart.source :=
      hD.1
    rw [hval]
    change C.chart (ASDGeometry.normalUniformizingCoordinates ν z) ∈ C.chart.target ∧
      dist (C.chart.symm (C.chart (ASDGeometry.normalUniformizingCoordinates ν z))) c₀ < R
    refine ⟨C.chart.map_source hsrc, ?_⟩
    rw [C.chart.left_inv hsrc, centered_radius ν c₀ z (haxis s rfl)]
    exact Metric.mem_ball.mp hz.2

theorem one_base_chart_and_its_true_center_supply_the_whole_slab_measure :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.GeometryConditions → 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let d := endTimeProduct K e
      let U := nativeEndRegion S.completion e
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = d x) ∧
        IsOpen U ∧ ContinuousOn θ U ∧
        ∀ (i : (NativeP S) ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : (NativeP S) => extChartAt (𝓡 4) a
        let ctr := fun j : (NativeP S) ⊕ Completion.Surface disk => Sum.elim
          (fun a : (NativeP S) => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let c₀ := ctr i
        let Ω := Metric.ball c₀ R
        let W : Set (NativeP S) := Sum.elim
          (fun a : (NativeP S) => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : (NativeP S) | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
        let D := Sum.elim (fun a : (NativeP S) => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart) i
        let ρ := Sum.elim (fun a : (NativeP S) => AdjointCoordinateDensity.density S.completion S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i

        (∀ s, i = .inr s → ASDGeometry.normalProjection c₀ = 0) →
        0 < R →
        ContinuousOn ρ (Metric.closedBall c₀ (R / 2)) →
        (∀ x ∈ Metric.closedBall c₀ (R / 2), 0 < ρ x) →
        MeasurableSet W →
        ∀ L : E4 ≃L[ℝ] E4,
          let α := actualAffineCoordinateEquiv c₀ L
          let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ x))
          ∀ q₀ q : E4 → NativeP S,
            (Sum.elim (fun a : (NativeP S) => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) →
            Set.EqOn q q₀ D → Measurable q → η.map q = S.measure.restrict W →
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧ ∀ (s a b : ℝ) (V : Set E4),
              let τ := fun p : ℝ × EndBase K e => (p.1 + s, p.2)
              let ξ := τ ∘ θ
              let slabMeasure := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
              let W' := W ∩ (U ∩ ξ ⁻¹' (Icc a b ×ˢ univ))
              let Q := q ∘ α
              let endRead := ξ ∘ Q
              α '' V ⊆ Metric.ball c₀ (R / 2) → α '' V ⊆ D →
              MapsTo Q V U → (∀ x ∈ V, (endRead x).1 ∈ Ioo a b) →
              MapsTo Q V W ∧ ContinuousOn Q V ∧
              MeasurableSet W' ∧ W' ⊆ W ∧ Measurable ξ ∧ InjOn ξ W' ∧
              MapsTo Q V W' ∧ Measurable endRead ∧ ContinuousOn endRead V ∧
              MapsTo endRead V (Ioo a b ×ˢ univ) ∧
              Measure.map endRead (volume.restrict V) ≤ C • slabMeasure ∧
              Measure.map ξ (S.measure.restrict W') = slabMeasure.restrict (ξ '' W') ∧
              Measure.QuasiMeasurePreserving Q (volume.restrict V) S.measure ∧
              ∀ (U : Set (NativeP S)) (R : (NativeP S) → Prop), IsOpen U →
                (∀ p ∈ U, ∃ (a : (NativeP S)) (O : Set (Model 4)) (α : Model 4 → Model 4),
                  let c := extChartAt (𝓡 4) a
                  IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
                  α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
                  (∀ᵐ z ∂volume.restrict O, R (c.symm (α z)))) →
                ∀ (D T : Set (NativeP S)) (f : (NativeP S) → (NativeP S)),
                  let push : (NativeP S) → NativeP S := by classical exact D.piecewise f id
                  MeasurePreserving push (S.measure.restrict D) (S.measure.restrict T) →
                  ∀ᵐ z ∂volume.restrict V,
                    (Q z ∈ U → R (Q z)) ∧
                    (Q z ∈ D → f (Q z) ∈ U → R (f (Q z))) := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hG hν e c hc j d U
  obtain ⟨θ, hm, hθ, hU, hcont, hcharts⟩ :=
    one_uncut_clock_pays_both_weak_tests_and_every_shift_at_once S hG hν e c hc
  refine ⟨θ, hm, hθ, hU, hcont, ?_⟩
  intro i R charts X ctr c₀ Ω W D ρ haxis hR hρ hpos hW L α η q₀ q hread heq hq hqmap
  obtain ⟨hc₀, hW₀⟩ := regular_read S hG i R haxis q₀ hread
  have hcq : ContinuousOn q D := hc₀.congr heq
  obtain ⟨C, hC, hslabs⟩ :=
    hcharts c₀ R ρ c₀ L hR hρ hpos q W hq hqmap hW
  refine ⟨C, hC, ?_⟩
  intro s a b V τ ξ slabMeasure W' Q endRead hball hD hQU ht
  have hαD : MapsTo α V D := by
    intro x hx
    exact hD ⟨x, hx, rfl⟩
  have hαΩ : MapsTo α V Ω := by
    intro x hx
    have hsmall : dist (α x) c₀ < R / 2 :=
      Metric.mem_ball.mp (hball ⟨x, hx, rfl⟩)
    exact Metric.mem_ball.mpr (hsmall.trans (half_lt_self hR))
  have hQW : MapsTo Q V W := by
    intro x hx
    change q (α x) ∈ W
    rw [heq (hαD hx)]
    exact hW₀ ⟨hαD hx, hαΩ hx⟩
  have hQ : ContinuousOn Q V := hcq.comp α.continuous.continuousOn hαD
  exact ⟨hQW, hQ, hslabs s a b V hball hQW hQU hQ ht⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.GeometryConditions → 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let d := endTimeProduct K e
      let U := nativeEndRegion S.completion e
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = d x) ∧
        IsOpen U ∧ ContinuousOn θ U ∧
        ∀ (i : (NativeP S) ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : (NativeP S) => extChartAt (𝓡 4) a
        let ctr := fun j : (NativeP S) ⊕ Completion.Surface disk => Sum.elim
          (fun a : (NativeP S) => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let c₀ := ctr i
        let Ω := Metric.ball c₀ R
        let W : Set (NativeP S) := Sum.elim
          (fun a : (NativeP S) => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : (NativeP S) | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
        let D := Sum.elim (fun a : (NativeP S) => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart) i
        let ρ := Sum.elim (fun a : (NativeP S) => AdjointCoordinateDensity.density S.completion S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i

        (∀ s, i = .inr s → ASDGeometry.normalProjection c₀ = 0) →
        0 < R →
        ContinuousOn ρ (Metric.closedBall c₀ (R / 2)) →
        (∀ x ∈ Metric.closedBall c₀ (R / 2), 0 < ρ x) →
        MeasurableSet W →
        ∀ L : E4 ≃L[ℝ] E4,
          let α := actualAffineCoordinateEquiv c₀ L
          let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ x))
          ∀ q₀ q : E4 → NativeP S,
            (Sum.elim (fun a : (NativeP S) => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) →
            Set.EqOn q q₀ D → Measurable q → η.map q = S.measure.restrict W →
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧ ∀ (s a b : ℝ) (V : Set E4),
              let τ := fun p : ℝ × EndBase K e => (p.1 + s, p.2)
              let ξ := τ ∘ θ
              let slabMeasure := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
              let W' := W ∩ (U ∩ ξ ⁻¹' (Icc a b ×ˢ univ))
              let Q := q ∘ α
              let endRead := ξ ∘ Q
              α '' V ⊆ Metric.ball c₀ (R / 2) → α '' V ⊆ D →
              MapsTo Q V U → (∀ x ∈ V, (endRead x).1 ∈ Ioo a b) →
              MapsTo Q V W ∧ ContinuousOn Q V ∧
              MeasurableSet W' ∧ W' ⊆ W ∧ Measurable ξ ∧ InjOn ξ W' ∧
              MapsTo Q V W' ∧ Measurable endRead ∧ ContinuousOn endRead V ∧
              MapsTo endRead V (Ioo a b ×ˢ univ) ∧
              Measure.map endRead (volume.restrict V) ≤ C • slabMeasure ∧
              Measure.map ξ (S.measure.restrict W') = slabMeasure.restrict (ξ '' W') ∧
              Measure.QuasiMeasurePreserving Q (volume.restrict V) S.measure ∧
              ∀ (U : Set (NativeP S)) (R : (NativeP S) → Prop), IsOpen U →
                (∀ p ∈ U, ∃ (a : (NativeP S)) (O : Set (Model 4)) (α : Model 4 → Model 4),
                  let c := extChartAt (𝓡 4) a
                  IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
                  α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
                  (∀ᵐ z ∂volume.restrict O, R (c.symm (α z)))) →
                ∀ (D T : Set (NativeP S)) (f : (NativeP S) → (NativeP S)),
                  let push : (NativeP S) → NativeP S := by classical exact D.piecewise f id
                  MeasurePreserving push (S.measure.restrict D) (S.measure.restrict T) →
                  ∀ᵐ z ∂volume.restrict V,
                    (Q z ∈ U → R (Q z)) ∧
                    (Q z ∈ D → f (Q z) ∈ U → R (f (Q z))) := one_base_chart_and_its_true_center_supply_the_whole_slab_measure.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneBaseChartAndItsTrueCenterSupplyTheWholeSlabMeasure
