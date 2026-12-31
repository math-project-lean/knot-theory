import KnotHolonomy.ProofExecution20261113.OriginalOneClosedChartRepresentativeAndTheActualAxisLiftsProduceThePhysicalPrimitive

noncomputable section
open Set Filter Function Manifold
open scoped Classical _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open MeasureTheory KnotHolonomy.FullContracts20261013.CovariantSobolev

namespace KnotHolonomy.ProofExecution20261113.OriginalOneAndTheSameFrameReadingIsExactAlmostEverywhere

universe u

theorem one_and_the_same_frame_reading_is_exact_almost_everywhere :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ q : P,
      let c := extChartAt (𝓡 4) q
      ∃ (W : Set (Model 4)) (a : Model 4 → Model 4 →L[ℝ] ℝ),
        IsOpen W ∧ c q ∈ W ∧ W ⊆ c.target ∧ ContDiffOn ℝ ∞ a W ∧
        (∀ x ∈ W, ∀ v w, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
        (∀ z ∈ W, ∀ v : Model 4, a z v = α (c.symm z)
          (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) c.symm z v))) →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let D := ASDAdjoint.OffAxisSource (G := G) ν C
      let φ : D → P := ASDAdjoint.coverPoint ν C
      let j := ASDAdjoint.coverTangent ν C
      let deck := ASDAdjoint.deckCoordinates ν
      let E := Model 4
      let x₀ := C.chart.symm (Completion.surfaceMap disk s)
      ∃ r₁ : ℝ, 0 < r₁ ∧
      let W := Metric.ball x₀ r₁
      ∃ a : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ a W ∧
        (∀ x ∈ W, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
        (∀ (k : ℤ) (x : E), x ∈ W → ∀ v : E, a (deck k x) (deck k v) = a x v) ∧
        (∀ z : D, z.val ∈ W → ∀ v : E, a z.val v = α (φ z) (j z v))) →
    letI : MeasurableSpace P := borel P
    ∀ (r : P → Fin 4 → ℝ),
      (∀ᵐ q ∂S.measure, ∀ i, α q (metricFrame S.metricData.metric q i) = r q i) →
      ∃ Φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧
        (∀ᵐ q ∂S.measure, ∀ i, mvfderiv (𝓡 4) Φ q (metricFrame S.metricData.metric q i) = r q i) := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hν α hChart hAxis
  let _ : MeasurableSpace P := borel P
  intro r hr
  obtain ⟨Φ, hΦ, hd⟩ :=
    OriginalOneClosedChartRepresentativeAndTheActualAxisLiftsProduceThePhysicalPrimitive.one_closed_chart_representative_and_the_actual_axis_lifts_produce_the_physical_primitive.{u}
      S hν α hChart hAxis
  refine ⟨Φ, hΦ, ?_⟩
  filter_upwards [hr] with q hq
  intro i
  exact (DFunLike.congr_fun (hd q) (metricFrame S.metricData.metric q i)).trans (hq i)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ q : P,
      let c := extChartAt (𝓡 4) q
      ∃ (W : Set (Model 4)) (a : Model 4 → Model 4 →L[ℝ] ℝ),
        IsOpen W ∧ c q ∈ W ∧ W ⊆ c.target ∧ ContDiffOn ℝ ∞ a W ∧
        (∀ x ∈ W, ∀ v w, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
        (∀ z ∈ W, ∀ v : Model 4, a z v = α (c.symm z)
          (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) c.symm z v))) →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let D := ASDAdjoint.OffAxisSource (G := G) ν C
      let φ : D → P := ASDAdjoint.coverPoint ν C
      let j := ASDAdjoint.coverTangent ν C
      let deck := ASDAdjoint.deckCoordinates ν
      let E := Model 4
      let x₀ := C.chart.symm (Completion.surfaceMap disk s)
      ∃ r₁ : ℝ, 0 < r₁ ∧
      let W := Metric.ball x₀ r₁
      ∃ a : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ a W ∧
        (∀ x ∈ W, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
        (∀ (k : ℤ) (x : E), x ∈ W → ∀ v : E, a (deck k x) (deck k v) = a x v) ∧
        (∀ z : D, z.val ∈ W → ∀ v : E, a z.val v = α (φ z) (j z v))) →
    letI : MeasurableSpace P := borel P
    ∀ (r : P → Fin 4 → ℝ),
      (∀ᵐ q ∂S.measure, ∀ i, α q (metricFrame S.metricData.metric q i) = r q i) →
      ∃ Φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧
        (∀ᵐ q ∂S.measure, ∀ i, mvfderiv (𝓡 4) Φ q (metricFrame S.metricData.metric q i) = r q i) := one_and_the_same_frame_reading_is_exact_almost_everywhere.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneAndTheSameFrameReadingIsExactAlmostEverywhere
