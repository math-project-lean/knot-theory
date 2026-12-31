import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalNullSetsInEveryRegularChart
import KnotHolonomy.ProofExecution20261113.OriginalSixRegularTestsAndOneSmoothLiftAreEnoughWithoutAxisCurlTests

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSixWeakTestsPassToTheSamePhysicalRepresentative

universe u

private theorem transfer_test_integral
    (W : Set (Model 4)) (ho : IsOpen W)
    (f g : Model 4 → ℝ) (he : ∀ᵐ z ∂volume.restrict W, f z = g z)
    (ψ : Model 4 → ℝ) (hψ : tsupport ψ ⊆ W) (v : Model 4) :
    (∫ z, f z * fderiv ℝ ψ z v) = (∫ z, g z * fderiv ℝ ψ z v) := by
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mp he] with z hz
  by_cases h : z ∈ W
  · exact congrArg (fun t : ℝ => t * fderiv ℝ ψ z v) (hz h)
  · have hzero : z ∉ tsupport ψ := fun ht => h (hψ ht)
    simp [fderiv_of_notMem_tsupport ℝ hzero]

theorem the_actual_six_weak_tests_pass_to_the_same_physical_representative :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    letI : MeasurableSpace P := borel P
    ∀ β : ∀ q : P, TangentSpace (𝓡 4) q → ℝ,
    (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
    (∀ a₀ : P,
      let c := extChartAt (𝓡 4) a₀
      let row := fun (i : Fin 4) (z : Model 4) =>
        β (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame a₀ z i)
      let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
        ∀ i j : Fin 4,
          (∫ z, row j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, row i z * fderiv ℝ ψ z (e₀ j))) →
    (∀ q : P,
      let c := extChartAt (𝓡 4) q
      ∃ (W : Set (Model 4)) (a : Model 4 → Model 4 →L[ℝ] ℝ),
        IsOpen W ∧ c q ∈ W ∧ W ⊆ c.target ∧ ContDiffOn ℝ ∞ a W ∧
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
    let r := fun (q : P) (i : Fin 4) => β q (metricFrame S.metricData.metric q i)
    ∃ Φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧
      (∀ᵐ q ∂S.measure, ∀ i, mvfderiv (𝓡 4) Φ q (metricFrame S.metricData.metric q i) = r q i) := by
  intro K disk ν omega S hGeom hFrame G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hν α
  let _ : MeasurableSpace P := borel P
  intro β he hWeak hChart hAxis r
  have hr : ∀ᵐ q ∂S.measure, ∀ i, α q (metricFrame S.metricData.metric q i) = r q i := by
    filter_upwards [he] with q hq
    exact fun i => hq (metricFrame S.metricData.metric q i)
  refine OriginalSixRegularTestsAndOneSmoothLiftAreEnoughWithoutAxisCurlTests.six_regular_tests_and_one_smooth_lift_are_enough_without_axis_curl_tests.{u}
    S hν α ?_ hAxis r hr
  intro q c
  obtain ⟨W, a, ho, hq, ht, ha, hread⟩ := hChart q
  refine ⟨W, a, ho, hq, ht, ha, ?_, hread⟩
  intro e ψ hψ hc hs i j
  let J := fun x : P => ∀ v, α x v = β x v
  have hsrc : ∀ᵐ x ∂S.measure.restrict c.source, J x := ae_restrict_of_ae he
  have htarget : ∀ᵐ z ∂volume.restrict c.target, J (c.symm z) :=
    ((OriginalTheSamePhysicalNullSetsInEveryRegularChart.the_same_physical_null_sets_in_every_regular_chart.{u}
      S hGeom hFrame q).2.1 J).mp hsrc
  have hW : ∀ᵐ z ∂volume.restrict W, J (c.symm z) :=
    ae_restrict_of_ae_restrict_of_subset ht htarget
  let row := fun (k : Fin 4) (z : Model 4) =>
    β (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame q z k)
  have hrow (k : Fin 4) : ∀ᵐ z ∂volume.restrict W, a z (e k) = row k z := by
    filter_upwards [hW, ae_restrict_mem ho.measurableSet] with z hz hzW
    exact (hread z hzW (e k)).trans
      (hz (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame q z k))
  have htransfer (l k : Fin 4) :
      (∫ z, a z (e k) * fderiv ℝ ψ z (e l)) =
      (∫ z, row k z * fderiv ℝ ψ z (e l)) :=
    transfer_test_integral W ho (fun z => a z (e k)) (row k) (hrow k) ψ hs (e l)
  exact (htransfer i j).trans ((hWeak q ψ hψ hc (hs.trans ht) i j).trans (htransfer j i).symm)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    letI : MeasurableSpace P := borel P
    ∀ β : ∀ q : P, TangentSpace (𝓡 4) q → ℝ,
    (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
    (∀ a₀ : P,
      let c := extChartAt (𝓡 4) a₀
      let row := fun (i : Fin 4) (z : Model 4) =>
        β (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame a₀ z i)
      let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
        ∀ i j : Fin 4,
          (∫ z, row j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, row i z * fderiv ℝ ψ z (e₀ j))) →
    (∀ q : P,
      let c := extChartAt (𝓡 4) q
      ∃ (W : Set (Model 4)) (a : Model 4 → Model 4 →L[ℝ] ℝ),
        IsOpen W ∧ c q ∈ W ∧ W ⊆ c.target ∧ ContDiffOn ℝ ∞ a W ∧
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
    let r := fun (q : P) (i : Fin 4) => β q (metricFrame S.metricData.metric q i)
    ∃ Φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧
      (∀ᵐ q ∂S.measure, ∀ i, mvfderiv (𝓡 4) Φ q (metricFrame S.metricData.metric q i) = r q i) := the_actual_six_weak_tests_pass_to_the_same_physical_representative.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSixWeakTestsPassToTheSamePhysicalRepresentative
