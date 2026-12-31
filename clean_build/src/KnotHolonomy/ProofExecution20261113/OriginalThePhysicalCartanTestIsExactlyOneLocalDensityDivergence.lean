import KnotHolonomy.ProofExecution20261113.OriginalOneRegularScalarProbeSuppliesAnActualPhysicalDivergenceTest
import KnotHolonomy.ProofExecution20261113.OriginalACompactWindowTransfersScalarDivergenceWithItsActualCovector

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Classical _root_.Topology Manifold ContDiff BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
open scoped InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCartanTestIsExactlyOneLocalDensityDivergence

universe u

theorem the_physical_cartan_test_is_exactly_one_local_density_divergence :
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
    let ρ := fun w => Real.sqrt (ASDGeometry.chartMetricGram G g p w).det;
    let A := ASDGeometry.chartMetricGram G g p;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
      let K := Metric.closedBall z r;
      K ⊆ c.target ∧
      ∀ (β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
        (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
          let T := fun q => ∑ k : Fin 4, mvfderiv (𝓡 4) χ q (e q k) * β q (e q k);
          Integrable T μ ∧ (∫ q, T q ∂μ) = 0) →
        ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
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
  intro g μ e hS hFrames p c ρ A b z hz
  obtain ⟨r, hr, hsub, htransfer⟩ :=
    OriginalACompactWindowTransfersScalarDivergenceWithItsActualCovector.a_compact_window_transfers_scalar_divergence_with_its_actual_covector
      S hS hFrames p z hz
  refine ⟨r, hr, ?_⟩
  intro K
  refine ⟨hsub, ?_⟩
  intro β hphysical ψ hd hc hs
  have hK : IsCompact K := isCompact_closedBall z r
  let χ := fun q : P => if q ∈ c.source then ψ (c q) else 0
  obtain ⟨hsmooth, hcompact, hoff, hon⟩ :=
    OriginalOneRegularScalarProbeSuppliesAnActualPhysicalDivergenceTest.one_regular_scalar_probe_supplies_an_actual_physical_divergence_test
      S hS hFrames p K hK hsub ψ hd hc hs
  let T := fun q => ∑ k : Fin 4, mvfderiv (𝓡 4) χ q (e q k) * β q (e q k)
  obtain ⟨hint, hzero⟩ := hphysical χ hsmooth hcompact
  refine htransfer β ψ T hint hzero ?_ ?_
  · intro q hq
    unfold T
    apply Finset.sum_eq_zero
    intro k _
    exact (congrArg (fun x : ℝ => x * β q (e q k)) (hoff q hq k)).trans (zero_mul _)
  · intro w hw
    unfold T
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun x : ℝ => x * β (c.symm w) (e (c.symm w) k)) (hon w hw k)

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
    let ρ := fun w => Real.sqrt (ASDGeometry.chartMetricGram G g p w).det;
    let A := ASDGeometry.chartMetricGram G g p;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
      let K := Metric.closedBall z r;
      K ⊆ c.target ∧
      ∀ (β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
        (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
          let T := fun q => ∑ k : Fin 4, mvfderiv (𝓡 4) χ q (e q k) * β q (e q k);
          Integrable T μ ∧ (∫ q, T q ∂μ) = 0) →
        ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
        let X := fun w i => β (c.symm w)
          (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i);
        let J := fun w => ρ w * (∑ i : Fin 4, ∑ j : Fin 4,
          (A w)⁻¹ i j * X w j * fderiv ℝ ψ w (b i));
        Integrable J (volume.restrict K) ∧ (∫ w in K, J w) = 0 := the_physical_cartan_test_is_exactly_one_local_density_divergence.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCartanTestIsExactlyOneLocalDensityDivergence
