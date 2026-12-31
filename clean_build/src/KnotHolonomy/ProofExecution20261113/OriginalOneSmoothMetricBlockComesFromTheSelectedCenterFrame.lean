import KnotHolonomy.ProofExecution20261113.OriginalTheFrozenCenterReadsTheMetricDivergenceAndEveryThreeFormTogether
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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothMetricBlockComesFromTheSelectedCenterFrame

universe u

private theorem absolute_normalization
    (ε ρ d s : ℝ) (hε : |ε| = 1) (hρ : 0 < ρ)
    (hs : s = 1 ∨ s = -1) (hsign : ε * ρ * d = s) :
    |d| * ρ = 1 := by
  have hsabs : |s| = 1 := by
    rcases hs with hs | hs <;> simp [hs]
  calc
    |d| * ρ = |ε * ρ * d| := by
      rw [abs_mul, abs_mul, hε, abs_of_pos hρ, one_mul, mul_comm]
    _ = 1 := by rw [hsign, hsabs]

private theorem matrix_det_smooth
    (A : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (U : Set (Model 4))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U) :
    ContDiffOn ℝ ∞ (fun x => (A x).det) U := by
  simp_rw [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  apply ContDiffOn.mul contDiffOn_const
  apply contDiffOn_prod
  intro i _
  exact hA (σ i) i

private theorem adjugate_entry
    (A : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (U : Set (Model 4))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U)
    (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (A x).adjugate i j) U := by
  simp_rw [Matrix.adjugate_apply]
  apply matrix_det_smooth (fun x : Model 4 =>
    (A x).updateRow j (Pi.single i (1 : ℝ)))
  intro p q
  by_cases hp : p = j
  · subst p
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simpa only [Matrix.updateRow_apply, hp, ite_false] using hA p q

private theorem inverse_entry
    (A : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (U : Set (Model 4))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U)
    (hd : ContDiffOn ℝ ∞ (fun x => (A x).det) U)
    (hn : ∀ x ∈ U, (A x).det ≠ 0)
    (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (A x)⁻¹ i j) U := by
  have h : ContDiffOn ℝ ∞
      (fun x => ((A x).det)⁻¹ * (A x).adjugate i j) U :=
    (hd.inv hn).mul (adjugate_entry A U hA i j)
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using h

/- Both factors involving D are constant as z ranges over U. Only the
   determinant density and the middle inverse use the point z. -/
private theorem smooth_frozen_block
    (D : Matrix (Fin 4) (Fin 4) ℝ)
    (A : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (U : Set (Model 4))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) U)
    (hn : ∀ z ∈ U, (A z).det ≠ 0)
    (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z =>
      |D.det| * Real.sqrt (A z).det * (D⁻¹ * (A z)⁻¹ * (D⁻¹)ᵀ) j i) U := by
  have hd := matrix_det_smooth A U hA
  have hρ : ContDiffOn ℝ ∞ (fun z => Real.sqrt (A z).det) U :=
    hd.sqrt hn
  refine ContDiffOn.mul (contDiffOn_const.mul hρ) ?_
  simp_rw [Matrix.mul_apply]
  apply ContDiffOn.sum
  intro k _
  refine ContDiffOn.mul ?_ contDiffOn_const
  apply ContDiffOn.sum
  intro l _
  exact contDiffOn_const.mul (inverse_entry A U hA hd hn l k)

theorem one_smooth_metric_block_comes_from_the_selected_center_frame :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let a : Fin 4 → Fin 4 := ![1,0,0,0];
    let d : Fin 4 → Fin 4 := ![2,3,1,2];
    let u : Fin 4 → Fin 4 := ![3,2,3,1];
    let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
      B ![f (a i),f (d i),f (u i)];
    ∀ x ∈ c.target,
      let D := mat (F x);
      let Gm := ASDGeometry.chartMetricGram G g p;
      let H : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
        |D.det| * ρ z * (D⁻¹ * (Gm z)⁻¹ * (D⁻¹)ᵀ) j i;
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ c.target ∧ |D.det| * ρ x = 1 ∧
        (∀ i j, ContDiffOn ℝ ∞ (fun z => H z i j) (Metric.ball x r)) ∧
        H x = 1 ∧
        ∀ Y : Fin 4 → ℝ,
          let Z := fun i => ∑ k, D k i * Y k;
          (∀ k, (∑ i, D⁻¹ i k * Z i) = Y k) ∧
          (∀ (z : Model 4) (h : Model 4 →L[ℝ] ℝ),
            (∑ i, Z i * (∑ j, H z i j * h (F x j))) =
              |D.det| * (ρ z * (∑ i, ∑ j, (Gm z)⁻¹ i j * Y j * h (b i)))) ∧
          ∀ R : Model 4 [⋀^Fin 3]→L[ℝ] ℝ,
            (∑ i, Z i * W R (F x) i) = D.det * (∑ i, Y i * W R b i) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g ε e hS hFrames p c j F mat ρ b a d u W x hx D Gm H
  obtain ⟨r, hr, hsub, s, hs, hball⟩ :=
    OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow.one_metric_chart_reads_the_selected_covector_and_every_cyclic_row
      S hS hFrames p x hx
  have hcx : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr.le
  obtain ⟨hρ, hsign, hGram, _⟩ := hball x hcx
  have hε : |ε (c.symm x)| = 1 := by
    dsimp only [ε]
    split <;> simp
  have hvol : |D.det| * ρ x = 1 :=
    absolute_normalization (ε (c.symm x)) (ρ x) D.det s hε hρ hs hsign
  obtain ⟨hcenter, hread⟩ :=
    OriginalTheFrozenCenterReadsTheMetricDivergenceAndEveryThreeFormTogether.the_frozen_center_reads_the_metric_divergence_and_every_three_form_together
      (F x) (Gm x) hGram (ρ x) hvol
  refine ⟨r, hr, hsub, hvol, ?_, ?_, ?_⟩
  · have hA (i k : Fin 4) :
        ContDiffOn ℝ ∞ (fun z => Gm z i k) (Metric.ball x r) := by
      have hh : ContDiffOn ℝ ∞ (fun z => Gm z i k) c.target :=
        g.coefficients_smooth p i k
      exact hh.mono (Metric.ball_subset_closedBall.trans hsub)
    have hn (z : Model 4) (hz : z ∈ Metric.ball x r) : (Gm z).det ≠ 0 := by
      have hpos : 0 < Real.sqrt (Gm z).det :=
        (hball z (Metric.ball_subset_closedBall hz)).1
      exact (Real.sqrt_pos.mp hpos).ne'
    exact smooth_frozen_block D Gm (Metric.ball x r) hA hn
  · exact Matrix.ext fun i k => hcenter i k
  · intro Y Z
    obtain ⟨hinv, hdiv, hthree⟩ := hread Y
    exact ⟨hinv, fun z h => hdiv (Gm z) (ρ z) h, hthree⟩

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
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let a : Fin 4 → Fin 4 := ![1,0,0,0];
    let d : Fin 4 → Fin 4 := ![2,3,1,2];
    let u : Fin 4 → Fin 4 := ![3,2,3,1];
    let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
      B ![f (a i),f (d i),f (u i)];
    ∀ x ∈ c.target,
      let D := mat (F x);
      let Gm := ASDGeometry.chartMetricGram G g p;
      let H : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
        |D.det| * ρ z * (D⁻¹ * (Gm z)⁻¹ * (D⁻¹)ᵀ) j i;
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ c.target ∧ |D.det| * ρ x = 1 ∧
        (∀ i j, ContDiffOn ℝ ∞ (fun z => H z i j) (Metric.ball x r)) ∧
        H x = 1 ∧
        ∀ Y : Fin 4 → ℝ,
          let Z := fun i => ∑ k, D k i * Y k;
          (∀ k, (∑ i, D⁻¹ i k * Z i) = Y k) ∧
          (∀ (z : Model 4) (h : Model 4 →L[ℝ] ℝ),
            (∑ i, Z i * (∑ j, H z i j * h (F x j))) =
              |D.det| * (ρ z * (∑ i, ∑ j, (Gm z)⁻¹ i j * Y j * h (b i)))) ∧
          ∀ R : Model 4 [⋀^Fin 3]→L[ℝ] ℝ,
            (∑ i, Z i * W R (F x) i) = D.det * (∑ i, Y i * W R b i) := one_smooth_metric_block_comes_from_the_selected_center_frame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothMetricBlockComesFromTheSelectedCenterFrame
