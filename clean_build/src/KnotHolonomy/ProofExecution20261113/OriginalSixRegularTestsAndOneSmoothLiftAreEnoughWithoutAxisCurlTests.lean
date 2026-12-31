import KnotHolonomy.ProofExecution20261113.OriginalLocalPhysicalPrimitivesForceTheSameLiftToBeClosedEvenOnTheAxis
import KnotHolonomy.ProofExecution20261113.OriginalOnlyTheClosedLiftAndOffAxisAgreementRemainAtTheAxis
import KnotHolonomy.ProofExecution20261113.OriginalOneClosedChartRepresentativeAndTheActualAxisLiftsProduceThePhysicalPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalAllSixWeakRowsForceTheDifferentialOfTheSameLocalRepresentativeToBeSymmetric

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

open private chart_primitive from KnotHolonomy.ProofExecution20261113.OriginalOneClosedChartRepresentativeAndTheActualAxisLiftsProduceThePhysicalPrimitive

namespace KnotHolonomy.ProofExecution20261113.OriginalSixRegularTestsAndOneSmoothLiftAreEnoughWithoutAxisCurlTests

universe u

theorem six_regular_tests_and_one_smooth_lift_are_enough_without_axis_curl_tests :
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
        (let e := EuclideanSpace.basisFun (Fin 4) ℝ;
          ∀ ψ : (EuclideanSpace ℝ (Fin 4)) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
            ∀ i j : Fin 4,
              (∫ z, a z (e j) * fderiv ℝ ψ z (e i)) =
              (∫ z, a z (e i) * fderiv ℝ ψ z (e j))) ∧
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
  have hClosedChart :
      (∀ q : P,
        let c := extChartAt (𝓡 4) q
        ∃ (W : Set (Model 4)) (a : Model 4 → Model 4 →L[ℝ] ℝ),
          IsOpen W ∧ c q ∈ W ∧ W ⊆ c.target ∧ ContDiffOn ℝ ∞ a W ∧
          (∀ x ∈ W, ∀ v w, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
          (∀ z ∈ W, ∀ v : Model 4, a z v = α (c.symm z)
            (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) c.symm z v))) := by
    intro q c
    obtain ⟨W, a, ho, hq, ht, ha, hw, hread⟩ := hChart q
    have hs :=
      OriginalAllSixWeakRowsForceTheDifferentialOfTheSameLocalRepresentativeToBeSymmetric.all_six_weak_rows_force_the_differential_of_the_same_local_representative_to_be_symmetric
        W ho a ha hw
    exact ⟨W, a, ho, hq, ht, ha, hs, hread⟩
  have hLoc : ∀ q : P, ∃ (V : Set P) (f : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ f x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) f x = α x := by
    intro q
    obtain ⟨W, a, ho, hq, ht, ha, hs, hread⟩ := hClosedChart q
    exact chart_primitive α q W a ho hq ht ha hs hread
  refine OriginalOnlyTheClosedLiftAndOffAxisAgreementRemainAtTheAxis.only_the_closed_lift_and_off_axis_agreement_remain_at_the_axis.{u}
    S hν α hClosedChart ?_ r hr
  intro s C D φ j E x₀
  obtain ⟨r₁, hr₁, a, ha, hRead⟩ := hAxis s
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
  have hClosed :=
    OriginalLocalPhysicalPrimitivesForceTheSameLiftToBeClosedEvenOnTheAxis.local_physical_primitives_force_the_same_lift_to_be_closed_even_on_the_axis.{u}
      S hν α hLoc s ρ hρ a hBU (ha.mono hBW) hReadB
  exact ⟨ρ, hρ, a, ha.mono hBW, hClosed, hReadB⟩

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
        (let e := EuclideanSpace.basisFun (Fin 4) ℝ;
          ∀ ψ : (EuclideanSpace ℝ (Fin 4)) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
            ∀ i j : Fin 4,
              (∫ z, a z (e j) * fderiv ℝ ψ z (e i)) =
              (∫ z, a z (e i) * fderiv ℝ ψ z (e j))) ∧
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
        (∀ z : D, z.val ∈ W → ∀ v : E, a z.val v = α (φ z) (j z v))) →
    letI : MeasurableSpace P := borel P
    ∀ (r : P → Fin 4 → ℝ),
      (∀ᵐ q ∂S.measure, ∀ i, α q (metricFrame S.metricData.metric q i) = r q i) →
      ∃ Φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧
        (∀ᵐ q ∂S.measure, ∀ i, mvfderiv (𝓡 4) Φ q (metricFrame S.metricData.metric q i) = r q i) := six_regular_tests_and_one_smooth_lift_are_enough_without_axis_curl_tests.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSixRegularTestsAndOneSmoothLiftAreEnoughWithoutAxisCurlTests
