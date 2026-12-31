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

open OriginalTheSameChosenAffineChartHasTheActualDensityAndAllRegularReadings

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCenteredEndChartSuppliesItsPhysicalDensityAndAllMiddlePoints

universe u

/-- Work on the entire domain of the raw inverse. In particular an
ordinary centre has no exceptional locus in its target. -/
private theorem representative_graph :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let X := fun a : P => extChartAt (𝓡 4) a
    let C := fun s => (S.atlas.charts s).chart
    ∀ (i : P ⊕ Completion.Surface disk) (q₀ q : Model 4 → P),
    let D := Sum.elim (fun a : P => (X a).target)
      (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s)) i
    (Sum.elim (fun a : P => q₀ = (X a).symm)
      (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s),
        q₀ z.val = ASDAdjoint.coverPoint ν (C s) z) i) →
    Set.EqOn q q₀ D →
    ∀ y ∈ D,
      Sum.elim (fun a : P => (X a).symm y = q y)
        (fun s => ∃ hy : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s),
          ASDAdjoint.coverPoint ν (C s) ⟨y, hy⟩ = q y) i := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro X C i q₀ q D hraw hsame y hy
  have he : q₀ y = q y := (hsame hy).symm
  cases i with
  | inl a =>
    have ha : q₀ = (X a).symm := hraw
    change (X a).symm y = q y
    exact (congrFun ha.symm y).trans he
  | inr s =>
    have hs : ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s),
        q₀ z.val = ASDAdjoint.coverPoint ν (C s) z := hraw
    have hsource : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s) := hy
    change ∃ h : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s),
        ASDAdjoint.coverPoint ν (C s) ⟨y, h⟩ = q y
    exact ⟨hsource, (hs ⟨y, hsource⟩).symm.trans he⟩

/-- Recover the positive cylinder time from the actual height of a
complement point, without choosing a global inverse to the end map. -/
private theorem lift_in_end
    {K : Representative} {disk : ImmersedDisk K}
    (e : Bool) (p : Completion.Ambient disk)
    (hrange : p ∈ Set.range (ASDGeometry.openEndMap (d := disk) e))
    (hcut : 1 < actualCompletedHeight disk p) :
    ∃ v : UnitS3 × Completion.PositiveTime,
      1 < v.2.val ∧ ASDGeometry.openEndMap (d := disk) e v = p := by
  obtain ⟨v, hv⟩ := hrange
  have htime : actualCompletedHeight disk p = v.2.val :=
    (congrArg (actualCompletedHeight disk) hv.symm).trans
      (actualCompletedHeight_openEnd disk e v)
  exact ⟨v, lt_of_lt_of_eq hcut htime, hv⟩

/-- The subtraction in the shift takes place in the naturals.
The lower endpoint uses only the weaker bound two. -/
private theorem middle_shift
    (h : ℝ) (hlo : 5 / 2 < h) (hhi : h < 129 / 32)
    (k : ℕ) (hk : 3 ≤ k) :
    h + ((k - 3 : ℕ) : ℝ) ∈ Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 2) := by
  have hcast : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
    rw [Nat.cast_sub hk]
    norm_num
  rw [hcast]
  constructor
  · linarith only [hlo]
  · linarith only [hhi]

/-- Restrict the whole physical image and every lift to the same small set.
The assumed image containment is for the unit ball and does not depend
on the later choice of the radius of an open sample window. -/
private theorem restrict_lifts
    {P : Type u} (α : Model 4 ≃ₜ Model 4)
    (Ω : Set (Model 4)) (above : Model 4 → P → Prop)
    (mid : Set P)
    (hball : α '' Metric.closedBall (0 : Model 4) 1 ⊆ Ω)
    (hall : ∀ z ∈ Metric.closedBall (0 : Model 4) 1, ∀ p, above (α z) p → p ∈ mid)
    (T : Set (Model 4))
    (hT : T ⊆ Metric.closedBall (0 : Model 4) (1 / 4)) :
    α '' T ⊆ Ω ∧ ∀ z ∈ T, ∀ p, above (α z) p → p ∈ mid := by
  have hsmall : T ⊆ Metric.closedBall (0 : Model 4) 1 :=
    hT.trans (Metric.closedBall_subset_closedBall (by norm_num))
  exact ⟨(Set.image_mono hsmall).trans hball, fun z hz => hall z (hsmall hz)⟩

/-- The two quantifiers on lifts have different scopes. The end
description applies to every possible point over the small set.
The translated height belongs to the chosen measurable representative
only where the chart has an actual inverse. -/
private theorem read_small_window
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool)
    (α : Model 4 ≃ₜ Model 4)
    (T D : Set (Model 4))
    (above : Model 4 → ASDGeometry.Complement G → Prop)
    (q : Model 4 → ASDGeometry.Complement G)
    (hgraph : ∀ y ∈ D, above y (q y)) :
    let mid := {p : ASDGeometry.Complement G |
      (p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
        1 < actualCompletedHeight disk p.val) ∧
      5 / 2 < actualCompletedHeight disk p.val ∧
      actualCompletedHeight disk p.val < 129 / 32}
    (∀ z ∈ T, ∀ p, above (α z) p → p ∈ mid) →
    (∀ z ∈ T, ∀ p, above (α z) p →
      ∃ (side : Bool) (v : UnitS3 × Completion.PositiveTime),
        1 < v.2.val ∧ ASDGeometry.openEndMap (d := disk) side v = p.val) ∧
    (∀ z ∈ T, α z ∈ D →
      above (α z) (q (α z)) ∧ q (α z) ∈ mid ∧
      ∀ k : ℕ, 3 ≤ k →
        actualCompletedHeight disk (q (α z)).val + ((k - 3 : ℕ) : ℝ) ∈
          Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 2)) := by
  intro mid hmid
  constructor
  · intro z hz p hp
    have hm : p ∈ mid := hmid z hz p hp
    exact ⟨e, lift_in_end (disk := disk) e p.val hm.1.1 hm.1.2⟩
  · intro z hz hy
    have hp : above (α z) (q (α z)) := hgraph (α z) hy
    have hm : q (α z) ∈ mid := hmid z hz (q (α z)) hp
    exact ⟨hp, hm, middle_shift _ hm.2.1 hm.2.2⟩

theorem the_centered_end_chart_supplies_its_physical_density_and_all_middle_points :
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
      ∀ (e : Bool) (i : P₀ ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : P₀ => extChartAt (𝓡 4) a
        let trivAt := fun a : P₀ => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
        let ctr := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let valid := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => (X a).target ∩ ((X a).symm ⁻¹' (trivAt a).baseSet))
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
        α '' Metric.closedBall (0 : Model 4) 1 ⊆ Ω →
        let mid := {p : P₀ |
          (p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
            1 < actualCompletedHeight disk p.val) ∧
          5 / 2 < actualCompletedHeight disk p.val ∧
          actualCompletedHeight disk p.val < 129 / 32}
        (∀ z ∈ Metric.closedBall (0 : Model 4) 1, ∀ p, above i (α z) p → p ∈ mid) →
        ∀ T : Set (Model 4), 0 ∈ T → T ⊆ Metric.closedBall 0 (1 / 4) →
        let Z := {z : Model 4 | ASDGeometry.normalProjection z = 0}
        ∃ Pscale : Model 4 ≃L[ℝ] Model 4,
          (∀ z, Pscale z = t • L z) ∧
          α = actualAffineCoordinateEquiv c Pscale ∧
          α '' T ⊆ Ω ∧
          (∀ z ∈ T, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z)) ∧
        ContinuousOn d (Metric.closedBall c (R / 2)) ∧
        (∀ y ∈ Metric.closedBall c (R / 2), 0 < d y) ∧
        MeasurableSet W ∧
        ∃ q₀ q : Model 4 → P₀,
          (Sum.elim (fun a : P₀ => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) ∧
          Set.EqOn q q₀ D ∧ Measurable q ∧
          Measure.map q ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal (d z))) =
            S.measure.restrict W ∧
          (∀ z ∈ T, ∀ p, above i (α z) p →
            ∃ (side : Bool) (v : UnitS3 × Completion.PositiveTime),
              1 < v.2.val ∧ ASDGeometry.openEndMap (d := disk) side v = p.val) ∧
          (∀ z ∈ T, α z ∈ D →
            above i (α z) (q (α z)) ∧ q (α z) ∈ mid ∧
            ∀ k : ℕ, 3 ≤ k →
              actualCompletedHeight disk (q (α z)).val + ((k - 3 : ℕ) : ℝ) ∈
                Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 2)) := by
  classical
  intro K disk ν omega S G P₀
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P₀ := borel P₀
  intro hG hν e i R charts X trivAt ctr valid c Ω W D d ord above hR hvalid
    haxis L t ht α hα hdeck hball mid hmid T hzero hT Z
  obtain ⟨himage, hall⟩ :=
    restrict_lifts α Ω (above i) mid hball hmid T hT
  obtain ⟨Pscale, htL, heq, _hder, _hentries, _hcomm, _hinside, _haxis,
      hsource, _himage, _hpoint, _hmeas, _hnn, hcont, hpos, hW, _hflat,
      q₀, q, hraw, hEqOn, hq, hmap, _htail⟩ :=
    the_same_chosen_affine_chart_has_the_actual_density_and_all_regular_readings
      S hG hν i R hR hvalid haxis L t ht α hα hdeck T hzero himage
  have hgraph : ∀ y ∈ D, above i y (q y) :=
    representative_graph S i q₀ q hraw hEqOn
  refine ⟨Pscale, htL, heq, himage, hsource, hcont, hpos, hW,
    q₀, q, hraw, hEqOn, hq, hmap, ?_⟩
  exact read_small_window G e α T D (above i) q hgraph hall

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
      ∀ (e : Bool) (i : P₀ ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : P₀ => extChartAt (𝓡 4) a
        let trivAt := fun a : P₀ => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
        let ctr := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let valid := fun j : P₀ ⊕ Completion.Surface disk => Sum.elim
          (fun a : P₀ => (X a).target ∩ ((X a).symm ⁻¹' (trivAt a).baseSet))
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
        α '' Metric.closedBall (0 : Model 4) 1 ⊆ Ω →
        let mid := {p : P₀ |
          (p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
            1 < actualCompletedHeight disk p.val) ∧
          5 / 2 < actualCompletedHeight disk p.val ∧
          actualCompletedHeight disk p.val < 129 / 32}
        (∀ z ∈ Metric.closedBall (0 : Model 4) 1, ∀ p, above i (α z) p → p ∈ mid) →
        ∀ T : Set (Model 4), 0 ∈ T → T ⊆ Metric.closedBall 0 (1 / 4) →
        let Z := {z : Model 4 | ASDGeometry.normalProjection z = 0}
        ∃ Pscale : Model 4 ≃L[ℝ] Model 4,
          (∀ z, Pscale z = t • L z) ∧
          α = actualAffineCoordinateEquiv c Pscale ∧
          α '' T ⊆ Ω ∧
          (∀ z ∈ T, α z ∈ D ↔ ((∃ a, i = .inl a) ∨ z ∉ Z)) ∧
        ContinuousOn d (Metric.closedBall c (R / 2)) ∧
        (∀ y ∈ Metric.closedBall c (R / 2), 0 < d y) ∧
        MeasurableSet W ∧
        ∃ q₀ q : Model 4 → P₀,
          (Sum.elim (fun a : P₀ => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) ∧
          Set.EqOn q q₀ D ∧ Measurable q ∧
          Measure.map q ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal (d z))) =
            S.measure.restrict W ∧
          (∀ z ∈ T, ∀ p, above i (α z) p →
            ∃ (side : Bool) (v : UnitS3 × Completion.PositiveTime),
              1 < v.2.val ∧ ASDGeometry.openEndMap (d := disk) side v = p.val) ∧
          (∀ z ∈ T, α z ∈ D →
            above i (α z) (q (α z)) ∧ q (α z) ∈ mid ∧
            ∀ k : ℕ, 3 ≤ k →
              actualCompletedHeight disk (q (α z)).val + ((k - 3 : ℕ) : ℝ) ∈
                Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 2)) := the_centered_end_chart_supplies_its_physical_density_and_all_middle_points.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheCenteredEndChartSuppliesItsPhysicalDensityAndAllMiddlePoints
