import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalScalarCovectorHasTheSameMetricDivergenceInOneRegularChart
import KnotHolonomy.ProofExecution20261113.OriginalTheSameRegularDensityReturnsBothIntegrablePhysicalMoments

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
open scoped InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalACompactWindowTransfersScalarDivergenceWithItsActualCovector

universe u

theorem a_compact_window_transfers_scalar_divergence_with_its_actual_covector :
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
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F := fun (z : Model 4) (i : Fin 4) => j (c.symm z) (e (c.symm z) i);
    let ρ := fun w => Real.sqrt (ASDGeometry.chartMetricGram G g p w).det;
    let A := ASDGeometry.chartMetricGram G g p;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
      let K := Metric.closedBall z r;
      K ⊆ c.target ∧
      ∀ (β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (ψ : Model 4 → ℝ) (T : P → ℝ),
        Integrable T μ → (∫ q, T q ∂μ) = 0 →
        (∀ q, q ∉ c.symm '' K → T q = 0) →
        (∀ w ∈ K, T (c.symm w) =
          ∑ k : Fin 4, fderiv ℝ ψ w (F w k) * β (c.symm w) (e (c.symm w) k)) →
        let X := fun w i => β (c.symm w)
          (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i);
        let J := fun w => ρ w * (∑ i : Fin 4, ∑ j : Fin 4,
          (A w)⁻¹ i j * X w j * fderiv ℝ ψ w (b i));
        Integrable J (volume.restrict K) ∧ (∫ w in K, J w) = 0 := by
  intro K₀ disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ e hS hFrames p c j F ρ A b z hz
  obtain ⟨r, hr, hsub, _, _, _, _, _, _, _, _, htransfer, _⟩ :=
    OriginalTheSameRegularDensityReturnsBothIntegrablePhysicalMoments.the_same_regular_density_returns_both_integrable_physical_moments
      S hS hFrames p z hz
  refine ⟨r, hr, ?_⟩
  intro K
  refine ⟨hsub, ?_⟩
  intro β ψ T hT hzero hoff htest X J
  have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  obtain ⟨hint, heq⟩ := htransfer K (Set.Subset.refl K) hK T hT
  have hagree : (fun w => ρ w * T (c.symm w)) =ᵐ[volume.restrict K] J := by
    filter_upwards [ae_restrict_mem hK] with w hw
    rw [htest w hw]
    exact congrArg (fun x : ℝ => ρ w * x)
      (OriginalEveryPhysicalScalarCovectorHasTheSameMetricDivergenceInOneRegularChart.every_physical_scalar_covector_has_the_same_metric_divergence_in_one_regular_chart
        S hS hFrames p w (hsub hw) (β (c.symm w)) (fderiv ℝ ψ w))
  refine ⟨hint.congr hagree, ?_⟩
  calc
    (∫ w in K, J w) = ∫ w in K, ρ w * T (c.symm w) := integral_congr_ae hagree.symm
    _ = ∫ q in c.symm '' K, T q ∂μ := heq.symm
    _ = ∫ q, T q ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero hoff
    _ = 0 := hzero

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
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F := fun (z : Model 4) (i : Fin 4) => j (c.symm z) (e (c.symm z) i);
    let ρ := fun w => Real.sqrt (ASDGeometry.chartMetricGram G g p w).det;
    let A := ASDGeometry.chartMetricGram G g p;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
      let K := Metric.closedBall z r;
      K ⊆ c.target ∧
      ∀ (β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (ψ : Model 4 → ℝ) (T : P → ℝ),
        Integrable T μ → (∫ q, T q ∂μ) = 0 →
        (∀ q, q ∉ c.symm '' K → T q = 0) →
        (∀ w ∈ K, T (c.symm w) =
          ∑ k : Fin 4, fderiv ℝ ψ w (F w k) * β (c.symm w) (e (c.symm w) k)) →
        let X := fun w i => β (c.symm w)
          (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i);
        let J := fun w => ρ w * (∑ i : Fin 4, ∑ j : Fin 4,
          (A w)⁻¹ i j * X w j * fderiv ℝ ψ w (b i));
        Integrable J (volume.restrict K) ∧ (∫ w in K, J w) = 0 := a_compact_window_transfers_scalar_divergence_with_its_actual_covector.{u}

end KnotHolonomy.ProofExecution20261113.OriginalACompactWindowTransfersScalarDivergenceWithItsActualCovector
