import KnotHolonomy.ProofExecution20261113.OriginalSmoothRepresentativesOfTheFourRowsGiveOneActualPhysicalCovector
import KnotHolonomy.ProofExecution20261113.OriginalTheActualSixWeakTestsPassToTheSamePhysicalRepresentative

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheScalarCartanRowsRequireOnlyRegularSmoothnessAndAnAxisExtension

universe u

theorem the_scalar_cartan_rows_require_only_regular_smoothness_and_an_axis_extension :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let c := fun p : P => extChartAt (𝓡 4) p;
    ∀ β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ p : P, ∃ H : Model 4 → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) (c p).target) ∧
      (∀ᵐ w ∂volume.restrict (c p).target, ∀ i, H w i = β ((c p).symm w)
        (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i))) →
    0 < ν →
    (∀ a₀ : P,
      let c := extChartAt (𝓡 4) a₀
      let row := fun (i : Fin 4) (z : Model 4) =>
        β (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame a₀ z i)
      let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
        ∀ i j : Fin 4,
          (∫ z, row j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, row i z * fderiv ℝ ψ z (e₀ j))) →
    (∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
      (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((c p).symm z)).comp
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (c p).symm z)) (c p).target) →
      ∀ s : Completion.Surface disk,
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
    let r := fun (q : P) (i : Fin 4) => β q (metricFrame S.metricData.metric q i)
    ∃ Φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧
      (∀ᵐ q ∂S.measure, ∀ i, mvfderiv (𝓡 4) Φ q (metricFrame S.metricData.metric q i) = r q i) := by
  intro K disk ν omega S hS hFrames G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro c β hrows hν hWeak hAxis r
  obtain ⟨α, he, hsmooth⟩ :=
    OriginalSmoothRepresentativesOfTheFourRowsGiveOneActualPhysicalCovector.smooth_representatives_of_the_four_rows_give_one_actual_physical_covector.{u}
      S hS hFrames β hrows
  refine OriginalTheActualSixWeakTestsPassToTheSamePhysicalRepresentative.the_actual_six_weak_tests_pass_to_the_same_physical_representative.{u}
    S hS hFrames hν α (fun q v => β q v) he hWeak ?_ (hAxis α he hsmooth)
  intro q d
  refine ⟨d.target, fun z => (α (d.symm z)).comp
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) d.symm z), isOpen_extChartAt_target q,
    d.map_source (mem_extChartAt_source (I := 𝓡 4) q), Subset.rfl, hsmooth q, ?_⟩
  intro z _ v
  rfl

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let c := fun p : P => extChartAt (𝓡 4) p;
    ∀ β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ p : P, ∃ H : Model 4 → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) (c p).target) ∧
      (∀ᵐ w ∂volume.restrict (c p).target, ∀ i, H w i = β ((c p).symm w)
        (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i))) →
    0 < ν →
    (∀ a₀ : P,
      let c := extChartAt (𝓡 4) a₀
      let row := fun (i : Fin 4) (z : Model 4) =>
        β (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame a₀ z i)
      let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
        ∀ i j : Fin 4,
          (∫ z, row j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, row i z * fderiv ℝ ψ z (e₀ j))) →
    (∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
      (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((c p).symm z)).comp
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (c p).symm z)) (c p).target) →
      ∀ s : Completion.Surface disk,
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
    let r := fun (q : P) (i : Fin 4) => β q (metricFrame S.metricData.metric q i)
    ∃ Φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧
      (∀ᵐ q ∂S.measure, ∀ i, mvfderiv (𝓡 4) Φ q (metricFrame S.metricData.metric q i) = r q i) := the_scalar_cartan_rows_require_only_regular_smoothness_and_an_axis_extension.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheScalarCartanRowsRequireOnlyRegularSmoothnessAndAnAxisExtension
