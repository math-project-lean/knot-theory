import KnotHolonomy.ProofExecution20261113.OriginalEveryRegularAffineReadDescendsDirectlyToTheUnmeasuredPhysicalPredicate
import KnotHolonomy.ProofExecution20261113.OriginalOneSmallPhysicalWindowHasTheSameAffineDensityBound
import KnotHolonomy.ProofExecution20261113.OriginalOneNativeChartBoundWorksForEveryShiftedPhysicalTestWindow

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold ENNReal Classical
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalOneSmallPhysicalWindowHasTheSameAffineDensityBound
open OriginalOneNativeChartBoundWorksForEveryShiftedPhysicalTestWindow
open OriginalEveryRegularAffineReadDescendsDirectlyToTheUnmeasuredPhysicalPredicate
open private push_bound from
  KnotHolonomy.ProofExecution20261113.OriginalOneNativeChartBoundWorksForEveryShiftedPhysicalTestWindow
local notation "E4" => AffineSpace4

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalPredicateHoldsInBothActualAffineReadsAfterTranslation

universe u

/-- Retain the precise pushforward equality on W until after applying
the affine estimate. The resulting absolute continuity is with respect
to the full physical volume. -/
private theorem physical_read
    {X : Type} [MeasurableSpace X]
    (α : E4 → E4)
    (q : E4 → X)
    (V : Set E4)
    (W : Set X)
    (η : Measure E4)
    (μ : Measure X)
    (C : ℝ≥0∞)
    (hα : Measurable α)
    (hq : Measurable q)
    (hη : η.map q = μ.restrict W)
    (hbound : Measure.map α (volume.restrict V) ≤ C • η) :
    Measure.QuasiMeasurePreserving (q ∘ α) (volume.restrict V) μ := by
  have hcomp : Measure.map (q ∘ α) (volume.restrict V) ≤ C • μ.restrict W := by
    rw [← Measure.map_map hq hα, ← hη]
    exact push_bound hq hbound
  refine ⟨hq.comp hα, ?_⟩
  exact (Measure.absolutelyContinuous_of_le_smul hcomp).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- The same affine read pulls back both physical implications. The
measure-preserving assumption is on the extension, while the conclusion
uses the original function at the actual point. -/
theorem the_same_physical_predicate_holds_in_both_actual_affine_reads_after_translation :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    S.GeometryConditions →
    ∀ (c : E4) (r : ℝ) (d : E4 → ℝ) (b : E4) (L : E4 ≃L[ℝ] E4),
      0 < r →
      ContinuousOn d (Metric.closedBall c (r / 2)) →
      (∀ x ∈ Metric.closedBall c (r / 2), 0 < d x) →
      let α := actualAffineCoordinateEquiv b L
      let Ω := Metric.ball c r
      let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d x))
      ∀ (q : E4 → P) (W : Set P),
        Measurable q → η.map q = S.measure.restrict W →
        ∀ V : Set E4, α '' V ⊆ Metric.ball c (r / 2) →
          let Q := q ∘ α
          Measure.QuasiMeasurePreserving Q (volume.restrict V) μ ∧
          ∀ (U : Set P) (R : P → Prop), IsOpen U →
            (∀ p ∈ U, ∃ (a : P) (O : Set (Model 4)) (α : Model 4 → Model 4),
              let c := extChartAt (𝓡 4) a
              IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
              α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
              (∀ᵐ z ∂volume.restrict O, R (c.symm (α z)))) →
            ∀ (D T : Set P) (f : P → P),
              let push : P → P := by classical exact D.piecewise f id
              MeasurePreserving push (μ.restrict D) (μ.restrict T) →
              ∀ᵐ z ∂volume.restrict V,
                (Q z ∈ U → R (Q z)) ∧
                (Q z ∈ D → f (Q z) ∈ U → R (f (Q z))) := by
  intro K disk ν omega S G
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro P
  letI : MeasurableSpace P := borel _
  intro μ hG c r d b L hr hd hp α Ω η q W hq hη V hV Q
  obtain ⟨C, _, hbound⟩ :=
    one_small_physical_window_has_the_same_affine_density_bound c r d b L hr hd hp
  have hα : Measurable α := α.continuous.measurable
  have hQ : Measure.QuasiMeasurePreserving Q (volume.restrict V) μ :=
    physical_read α q V W η μ C hα hq hη (hbound V hV)
  refine ⟨hQ, ?_⟩
  intro U R hU hlocal D T f push hpush
  obtain ⟨_, hbefore, hafter⟩ :=
    every_regular_affine_read_descends_directly_to_the_unmeasured_physical_predicate
      S hG U R hU hlocal
  have hshift : ∀ᵐ p ∂μ, p ∈ D → f p ∈ U → R (f p) :=
    hafter D T f hpush
  exact hQ.ae (hbefore.and hshift)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    S.GeometryConditions →
    ∀ (c : E4) (r : ℝ) (d : E4 → ℝ) (b : E4) (L : E4 ≃L[ℝ] E4),
      0 < r →
      ContinuousOn d (Metric.closedBall c (r / 2)) →
      (∀ x ∈ Metric.closedBall c (r / 2), 0 < d x) →
      let α := actualAffineCoordinateEquiv b L
      let Ω := Metric.ball c r
      let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d x))
      ∀ (q : E4 → P) (W : Set P),
        Measurable q → η.map q = S.measure.restrict W →
        ∀ V : Set E4, α '' V ⊆ Metric.ball c (r / 2) →
          let Q := q ∘ α
          Measure.QuasiMeasurePreserving Q (volume.restrict V) μ ∧
          ∀ (U : Set P) (R : P → Prop), IsOpen U →
            (∀ p ∈ U, ∃ (a : P) (O : Set (Model 4)) (α : Model 4 → Model 4),
              let c := extChartAt (𝓡 4) a
              IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
              α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
              (∀ᵐ z ∂volume.restrict O, R (c.symm (α z)))) →
            ∀ (D T : Set P) (f : P → P),
              let push : P → P := by classical exact D.piecewise f id
              MeasurePreserving push (μ.restrict D) (μ.restrict T) →
              ∀ᵐ z ∂volume.restrict V,
                (Q z ∈ U → R (Q z)) ∧
                (Q z ∈ D → f (Q z) ∈ U → R (f (Q z))) := the_same_physical_predicate_holds_in_both_actual_affine_reads_after_translation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalPredicateHoldsInBothActualAffineReadsAfterTranslation
