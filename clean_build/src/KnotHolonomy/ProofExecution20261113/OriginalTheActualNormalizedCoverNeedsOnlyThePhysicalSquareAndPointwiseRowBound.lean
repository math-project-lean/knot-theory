import KnotHolonomy.ProofExecution20261113.OriginalAWeightedPhysicalSquareDominatesAllFourRowsOnTheSameCoverBall
import KnotHolonomy.ProofExecution20261113.OriginalOneMeasurableExtensionAndTheActualFiniteGroupReadEveryRegularOrbit

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
  KnotHolonomy.FullContracts20261013
  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
  KnotHolonomy.Dots.Development.ImmersedCobordism
  KnotHolonomy.Dots.Development.SingularAnalysis
  KnotHolonomy.Analysis.SU2AngularConnection
  KnotHolonomy.ProofExecution20261113
  KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
  KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000


open private cover_gram_is_metric_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualNormalizedCoverNeedsOnlyThePhysicalSquareAndPointwiseRowBound

universe u

theorem the_actual_normalized_cover_needs_only_the_physical_square_and_pointwise_row_bound :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s);
      let _μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let _W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U →
      let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
      let g := CovariantSobolev.metricGram gc;
      ∀ F : P → ℝ, Integrable F S.measure → (∀ p, 0 ≤ F p) →
      ∀ X : Model 4 → Fin 4 → ℝ,
        (∀ i, AEStronglyMeasurable (fun z => X z i) (volume.restrict Ω)) →
        (∀ᵐ z ∂volume.restrict Ω, ∀ h : z ∈ D, ∀ i,
          X z i ^ 2 ≤ g z i i * F (ASDAdjoint.coverPoint ν C ⟨z,h⟩)) →
        ∀ i, MemLp (fun z => X z i) 2 (volume.restrict Ω) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hG s R C c U D Ω ρ μρ W hν hR hU gc g F hF hp X hm hs
  obtain ⟨_, hρ, hpos, _, hD, q, hq, hmap, hread, _⟩ :=
    OriginalOneMeasurableExtensionAndTheActualFiniteGroupReadEveryRegularOrbit.one_measurable_extension_and_the_actual_finite_group_read_every_regular_orbit
      S hG s R hν hR hU
  have hdiag (i : Fin 4) : Continuous (fun z => g z i i) := by
    let e := S4StereographicMetric.basis
    have he : (fun z => g z i i) = (fun z => gc.tensor z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (e i))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (e i))) := by
      funext z
      exact (congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i i)
        (cover_gram_is_metric_gram gc z)).symm
    rw [he]
    exact (original_cover_metric_pairing_smooth gc (e i) (e i)).continuous
  have hbound : ∀ᵐ z ∂volume.restrict Ω, ∀ i, X z i ^ 2 ≤ g z i i * F (q z) := by
    filter_upwards [hD, hs] with z hz hrow
    change z ∈ D at hz
    intro i
    rw [hread z hz]
    exact hrow hz i
  exact OriginalAWeightedPhysicalSquareDominatesAllFourRowsOnTheSameCoverBall.a_weighted_physical_square_dominates_all_four_rows_on_the_same_cover_ball
    P S.measure W c R q ρ hq hmap hρ.continuous hpos F hF hp
    (fun z i => g z i i) hdiag X hm hbound

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s);
      let _μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let _W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U →
      let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
      let g := CovariantSobolev.metricGram gc;
      ∀ F : P → ℝ, Integrable F S.measure → (∀ p, 0 ≤ F p) →
      ∀ X : Model 4 → Fin 4 → ℝ,
        (∀ i, AEStronglyMeasurable (fun z => X z i) (volume.restrict Ω)) →
        (∀ᵐ z ∂volume.restrict Ω, ∀ h : z ∈ D, ∀ i,
          X z i ^ 2 ≤ g z i i * F (ASDAdjoint.coverPoint ν C ⟨z,h⟩)) →
        ∀ i, MemLp (fun z => X z i) 2 (volume.restrict Ω) := the_actual_normalized_cover_needs_only_the_physical_square_and_pointwise_row_bound.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualNormalizedCoverNeedsOnlyThePhysicalSquareAndPointwiseRowBound
