import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCartanTestIsExactlyOneLocalDensityDivergence
import KnotHolonomy.ProofExecution20261113.OriginalTheSmoothPositiveInverseMetricDensityIsTheOnlyRegularChartCoefficient

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Classical _root_.Topology Manifold ContDiff BigOperators Matrix MatrixOrder Matrix.Norms.Elementwise
open scoped InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 80000000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalScalarCartanRowIsRegularInTheActualMetricChart

universe u

theorem every_physical_scalar_cartan_row_is_regular_in_the_actual_metric_chart :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    ∀ (β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
        let T := fun q => ∑ k : Fin 4, mvfderiv (𝓡 4) χ q (e q k) * β q (e q k);
        Integrable T μ ∧ (∫ q, T q ∂μ) = 0) →
    let row := fun (i : Fin 4) (z : Model 4) =>
      β (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z i)
    let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
    ((∀ K₀ : Set (Model 4), IsCompact K₀ → K₀ ⊆ c.target →
        ∀ i, MemLp (row i) 2 (volume.restrict K₀)) ∧
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
        ∀ i j : Fin 4, Integrable (fun z => row j z * fderiv ℝ ψ z (e₀ i)) ∧
          (∫ z, row j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, row i z * fderiv ℝ ψ z (e₀ j))) →
    ∀ x ∈ c.target, ∃ O : Set (Model 4),
      IsOpen O ∧ x ∈ O ∧ O ⊆ c.target ∧
      ∃ H : Model 4 → Fin 4 → ℝ,
        (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) O) ∧
        (∀ᵐ w ∂volume.restrict O, ∀ i, H w i = β (c.symm w)
          (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i)) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ e hGeom hFrame p c β htest row e₀ hrows x hx
  obtain ⟨r, hr, hW, hdiv⟩ :=
    OriginalThePhysicalCartanTestIsExactlyOneLocalDensityDivergence.the_physical_cartan_test_is_exactly_one_local_density_divergence.{u}
      S hGeom hFrame p x hx
  let W := Metric.closedBall x r
  let A := ASDGeometry.chartMetricGram G g p
  let ρ := fun w => Real.sqrt (A w).det
  let X := fun (w : Model 4) (i : Fin 4) => row i w
  have hA : ContDiffOn ℝ ∞ A W := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    exact (g.coefficients_smooth p i j).mono hW
  have hpos : ∀ w ∈ W, (A w).PosDef :=
    fun w hw => ChartLeviCivita.chartMetric_posDef g p w (hW hw)
  have hρ : ContDiffOn ℝ ∞ ρ W :=
    (AdjointCoordinateDensity.density_contDiffOn (G := G) g p).mono hW
  have hρx : 0 < ρ x :=
    AdjointCoordinateDensity.density_pos (G := G) g p x hx
  have hX : ∀ i, MemLp (fun w => X w i) 2 (volume.restrict W) :=
    hrows.1 W (isCompact_closedBall x r) hW
  have hs := OriginalTheSmoothPositiveInverseMetricDensityIsTheOnlyRegularChartCoefficient.the_smooth_positive_inverse_metric_density_is_the_only_regular_chart_coefficient
    x r hr A ρ hA hpos hρ hρx X hX
  have hlocal : ∃ O : Set (Model 4), IsOpen O ∧ x ∈ O ∧ O ⊆ W ∧
      ∃ H : Model 4 → Fin 4 → ℝ,
        (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) O) ∧
        H =ᵐ[volume.restrict O] X := by
    apply hs
    intro ψ hψ hc ht
    exact ⟨hrows.2 ψ hψ hc (ht.trans hW), hdiv β htest ψ hψ hc ht⟩
  obtain ⟨O, hO, hxO, hOW, H, hH, heq⟩ := hlocal
  refine ⟨O, hO, hxO, hOW.trans hW, H, hH, ?_⟩
  filter_upwards [heq] with w hw
  exact fun i => congrFun hw i

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    ∀ (β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
        let T := fun q => ∑ k : Fin 4, mvfderiv (𝓡 4) χ q (e q k) * β q (e q k);
        Integrable T μ ∧ (∫ q, T q ∂μ) = 0) →
    let row := fun (i : Fin 4) (z : Model 4) =>
      β (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z i)
    let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
    ((∀ K₀ : Set (Model 4), IsCompact K₀ → K₀ ⊆ c.target →
        ∀ i, MemLp (row i) 2 (volume.restrict K₀)) ∧
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
        ∀ i j : Fin 4, Integrable (fun z => row j z * fderiv ℝ ψ z (e₀ i)) ∧
          (∫ z, row j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, row i z * fderiv ℝ ψ z (e₀ j))) →
    ∀ x ∈ c.target, ∃ O : Set (Model 4),
      IsOpen O ∧ x ∈ O ∧ O ⊆ c.target ∧
      ∃ H : Model 4 → Fin 4 → ℝ,
        (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) O) ∧
        (∀ᵐ w ∂volume.restrict O, ∀ i, H w i = β (c.symm w)
          (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i)) := every_physical_scalar_cartan_row_is_regular_in_the_actual_metric_chart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalScalarCartanRowIsRegularInTheActualMetricChart
