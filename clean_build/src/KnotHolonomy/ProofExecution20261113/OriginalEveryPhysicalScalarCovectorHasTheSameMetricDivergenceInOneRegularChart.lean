import KnotHolonomy.ProofExecution20261113.OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalScalarCovectorHasTheSameMetricDivergenceInOneRegularChart

universe u

private theorem recover_chart_values
    (D A : Matrix (Fin 4) (Fin 4) ℝ) (hGram : Dᵀ * A * D = 1)
    (X : Fin 4 → ℝ) (y : Model 4)
    (hy : ∀ k, y k = ∑ i : Fin 4, D i k * X i) :
    (fun i => ∑ k : Fin 4, D⁻¹ k i * y k) = X := by
  have hleft : D⁻¹ * D = 1 := by
    rw [Matrix.inv_eq_left_inv hGram, hGram]
  have hright : D * D⁻¹ = 1 := mul_eq_one_comm.mp hleft
  have htranspose : (D⁻¹)ᵀ * Dᵀ = 1 := by
    rw [← Matrix.transpose_mul, hright, Matrix.transpose_one]
  have hvec : y.ofLp = Dᵀ *ᵥ X := funext hy
  change (D⁻¹)ᵀ *ᵥ y.ofLp = X
  rw [hvec, Matrix.mulVec_mulVec, htranspose, Matrix.one_mulVec]

private theorem physical_frame_read
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (p : ASDGeometry.Complement G) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) p).target) :
    let c := extChartAt (𝓡 4) p;
    let q := c.symm z;
    let j : TangentSpace (𝓡 4) q →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) c q;
    ∀ (β : TangentSpace (𝓡 4) q →L[ℝ] ℝ) (k : Fin 4),
      β (CovariantSobolev.metricFrame g q k) =
        ∑ i : Fin 4, (j (CovariantSobolev.metricFrame g q k)).ofLp i *
          β (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z i) := by
  intro c q j β k
  let Y := fun y => CovariantSobolev.metricFrame g y k
  have hrecon := (FirstCovariantTensor.chartFrame_reconstruct (n := 4) p Y z hz).symm
  have hread := congrArg β hrecon
  simp only [map_sum, map_smul, smul_eq_mul] at hread
  exact hread

private theorem sum_as_inner (y : Model 4) (t : Fin 4 → ℝ) :
    (∑ k : Fin 4, t k * y k) = ⟪y, (WithLp.toLp 2 t : Model 4)⟫_ℝ := by
  have hinner (v : Model 4) : ⟪y, v⟫_ℝ = ∑ k : Fin 4, y k * v k := by
    simp only [PiLp.inner_apply, Real.inner_apply]
  rw [hinner]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm (t k) (y k)

theorem every_physical_scalar_covector_has_the_same_metric_divergence_in_one_regular_chart :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
    let A := ASDGeometry.chartMetricGram G g p;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    ∀ z ∈ c.target,
      let q := c.symm z;
      ∀ (β : TangentSpace (𝓡 4) q →L[ℝ] ℝ) (h : Model 4 →L[ℝ] ℝ),
        let X := fun i : Fin 4 => β (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z i);
        (∑ k : Fin 4, h (F z k) * β (e q k)) =
          ∑ i : Fin 4, ∑ j : Fin 4, (A z)⁻¹ i j * X j * h (b i) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g e hS hFrames p c j F A b z hz q β h X
  obtain ⟨r, hr, _, _, _, hball⟩ :=
    OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow.one_metric_chart_reads_the_selected_covector_and_every_cyclic_row
      S hS hFrames p z hz
  obtain ⟨_, _, hGram, hreads⟩ := hball z (Metric.mem_closedBall_self hr.le)
  let D : Matrix (Fin 4) (Fin 4) ℝ := fun i k => (F z k).ofLp i
  let y : Model 4 := WithLp.toLp 2 (fun k => β (e q k))
  have hy : ∀ k, y k = ∑ i : Fin 4, D i k * X i :=
    physical_frame_read G g p z hz β
  have hX := recover_chart_values D (A z) hGram X y hy
  obtain ⟨_, _, _, _, hpair, _⟩ := hreads y
  calc
    (∑ k : Fin 4, h (F z k) * β (e q k)) =
        ⟪y, (WithLp.toLp 2 (fun k => h (F z k)) : Model 4)⟫_ℝ :=
      sum_as_inner y (fun k => h (F z k))
    _ = ∑ i : Fin 4, ∑ l : Fin 4, (A z)⁻¹ i l * X l * h (b i) := by
      rw [← hX]
      exact hpair h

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
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
    let A := ASDGeometry.chartMetricGram G g p;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    ∀ z ∈ c.target,
      let q := c.symm z;
      ∀ (β : TangentSpace (𝓡 4) q →L[ℝ] ℝ) (h : Model 4 →L[ℝ] ℝ),
        let X := fun i : Fin 4 => β (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z i);
        (∑ k : Fin 4, h (F z k) * β (e q k)) =
          ∑ i : Fin 4, ∑ j : Fin 4, (A z)⁻¹ i j * X j * h (b i) := every_physical_scalar_covector_has_the_same_metric_divergence_in_one_regular_chart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalScalarCovectorHasTheSameMetricDivergenceInOneRegularChart
