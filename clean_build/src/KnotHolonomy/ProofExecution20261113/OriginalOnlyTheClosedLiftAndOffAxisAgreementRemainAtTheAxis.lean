import KnotHolonomy.ProofExecution20261113.OriginalOffAxisAgreementAlreadyForcesDeckCovarianceOnTheWholeBall
import KnotHolonomy.ProofExecution20261113.OriginalOneAndTheSameFrameReadingIsExactAlmostEverywhere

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOnlyTheClosedLiftAndOffAxisAgreementRemainAtTheAxis

universe u

theorem only_the_closed_lift_and_off_axis_agreement_remain_at_the_axis :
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
      let E := Model 4
      let x₀ := C.chart.symm (Completion.surfaceMap disk s)
      ∃ r₁ : ℝ, 0 < r₁ ∧
      let W := Metric.ball x₀ r₁
      ∃ a : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ a W ∧
        (∀ x ∈ W, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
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
  refine OriginalOneAndTheSameFrameReadingIsExactAlmostEverywhere.one_and_the_same_frame_reading_is_exact_almost_everywhere.{u}
    S hν α hChart ?_ r hr
  intro s C D φ j deck E x₀
  obtain ⟨r₁, hr₁, a, ha, hClosed, hRead⟩ := hAxis s
  let U := ASDGeometry.uniformizingSource G ν C
  have hCenter :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck.{u}
      S s
  have hx : x₀ ∈ U := hCenter.1
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp
    (S.atlas.charts s).uniformizing_open x₀ hx
  let ρ := min r₁ ε
  have hρ : 0 < ρ := lt_min hr₁ hε
  let B := Metric.ball x₀ ρ
  have hBW : B ⊆ Metric.ball x₀ r₁ := Metric.ball_subset_ball (min_le_left r₁ ε)
  have hBU : B ⊆ U := (Metric.ball_subset_ball (min_le_right r₁ ε)).trans hεU
  have hReadB (z : D) (hz : z.val ∈ B) (v : E) :
      a z.val v = α (φ z) (j z v) := hRead z (hBW hz) v
  have hDeck : ∀ (k : ℤ) (x : E), x ∈ B → ∀ v : E, a (deck k x) (deck k v) = a x v :=
    OriginalOffAxisAgreementAlreadyForcesDeckCovarianceOnTheWholeBall.off_axis_agreement_already_forces_deck_covariance_on_the_whole_ball.{u}
      S hν α s ρ hρ a hBU (ha.continuousOn.mono hBW) hReadB
  exact ⟨ρ, hρ, a, ha.mono hBW, fun x hxB => hClosed x (hBW hxB), hDeck, hReadB⟩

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
      let E := Model 4
      let x₀ := C.chart.symm (Completion.surfaceMap disk s)
      ∃ r₁ : ℝ, 0 < r₁ ∧
      let W := Metric.ball x₀ r₁
      ∃ a : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ a W ∧
        (∀ x ∈ W, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
        (∀ z : D, z.val ∈ W → ∀ v : E, a z.val v = α (φ z) (j z v))) →
    letI : MeasurableSpace P := borel P
    ∀ (r : P → Fin 4 → ℝ),
      (∀ᵐ q ∂S.measure, ∀ i, α q (metricFrame S.metricData.metric q i) = r q i) →
      ∃ Φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧
        (∀ᵐ q ∂S.measure, ∀ i, mvfderiv (𝓡 4) Φ q (metricFrame S.metricData.metric q i) = r q i) := only_the_closed_lift_and_off_axis_agreement_remain_at_the_axis.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnlyTheClosedLiftAndOffAxisAgreementRemainAtTheAxis
