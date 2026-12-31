import KnotHolonomy.ProofExecution20261113.OriginalEveryOffAxisCoverVectorGivesBothThePhysicalSquareAndTheDivergencePair
import KnotHolonomy.ProofExecution20261113.OriginalTheActualNormalizedCoverNeedsOnlyThePhysicalSquareAndPointwiseRowBound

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEachMeasurableAxisRowAlreadyHasTheRequiredSquareIntegrability

universe u

theorem each_measurable_axis_row_already_has_the_required_square_integrability :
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
      let _g := CovariantSobolev.metricGram gc;
      ∀ β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      let F := fun q => ∑ k : Fin 4, β q (CovariantSobolev.metricFrame S.metricData.metric q k) ^ 2;
      Integrable F S.measure →
      ∀ X : Model 4 → Fin 4 → ℝ,
        (∀ i, AEStronglyMeasurable (fun z => X z i) (volume.restrict Ω)) →
        let φ : D → P := ASDAdjoint.coverPoint ν C;
        let j := ASDAdjoint.coverTangent ν C;
        let b := EuclideanSpace.basisFun (Fin 4) ℝ;
        (∀ᵐ z ∂volume.restrict Ω, ∀ h : z ∈ D, ∀ i,
          X z i = β (φ ⟨z,h⟩) (j ⟨z,h⟩ (b i))) →
        ∀ i, MemLp (fun z => X z i) 2 (volume.restrict Ω) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hG s R C c U D Ω ρ μρ W hν hR hU gc g β F hF X hm φ j b hx
  have hpos (p : P) : 0 ≤ F p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbound : ∀ᵐ z ∂volume.restrict Ω, ∀ h : z ∈ D, ∀ i,
      X z i ^ 2 ≤ g z i i * F (φ ⟨z,h⟩) := by
    filter_upwards [hx] with z hz
    intro h i
    rw [hz h i]
    exact (OriginalEveryOffAxisCoverVectorGivesBothThePhysicalSquareAndTheDivergencePair.every_off_axis_cover_vector_gives_both_the_physical_square_and_the_divergence_pair
      S hG s ⟨z,h⟩ (β (φ ⟨z,h⟩))).1 i
  exact OriginalTheActualNormalizedCoverNeedsOnlyThePhysicalSquareAndPointwiseRowBound.the_actual_normalized_cover_needs_only_the_physical_square_and_pointwise_row_bound
    S hG s R hν hR hU F hF hpos X hm hbound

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
      let _g := CovariantSobolev.metricGram gc;
      ∀ β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      let F := fun q => ∑ k : Fin 4, β q (CovariantSobolev.metricFrame S.metricData.metric q k) ^ 2;
      Integrable F S.measure →
      ∀ X : Model 4 → Fin 4 → ℝ,
        (∀ i, AEStronglyMeasurable (fun z => X z i) (volume.restrict Ω)) →
        let φ : D → P := ASDAdjoint.coverPoint ν C;
        let j := ASDAdjoint.coverTangent ν C;
        let b := EuclideanSpace.basisFun (Fin 4) ℝ;
        (∀ᵐ z ∂volume.restrict Ω, ∀ h : z ∈ D, ∀ i,
          X z i = β (φ ⟨z,h⟩) (j ⟨z,h⟩ (b i))) →
        ∀ i, MemLp (fun z => X z i) 2 (volume.restrict Ω) := each_measurable_axis_row_already_has_the_required_square_integrability.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEachMeasurableAxisRowAlreadyHasTheRequiredSquareIntegrability
