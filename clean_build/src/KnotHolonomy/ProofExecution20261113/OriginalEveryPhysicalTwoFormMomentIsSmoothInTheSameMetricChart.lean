import KnotHolonomy.ProofExecution20261113.OriginalSixActualTwoFormCoordinatesContractThroughTwoInverseMetricEntries
import KnotHolonomy.ProofExecution20261113.OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothMetricBlockComesFromTheSelectedCenterFrame
import KnotHolonomy.ProofExecution20261113.OriginalOneRegularChartBoundsEveryMetricFrameAndEverySmoothTwoFormReading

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalTwoFormMomentIsSmoothInTheSameMetricChart

universe u

open private inverse_entry matrix_det_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalOneSmoothMetricBlockComesFromTheSelectedCenterFrame
open private recover_two_slots from
  KnotHolonomy.ProofExecution20261113.OriginalOneRegularChartBoundsEveryMetricFrameAndEverySmoothTwoFormReading

private theorem smooth_evaluation
    (U : Set (Model 4)) (T : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (hT : ContDiffOn ℝ ∞ T U) (x y : Model 4) :
    ContDiffOn ℝ ∞ (fun w => T w ![x,y]) U := by
  let ev := ContinuousAlternatingMap.apply ℝ (Model 4) ℝ ![x,y]
  exact ev.contDiff.comp_contDiffOn hT

/- These are evaluations on constant vectors. Neither the derivative of
   a frame field nor any measurability assumption on it occurs here. -/
private theorem smooth_contraction
    (U : Set (Model 4)) (A : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun w => A w i j) U)
    (hρ : ∀ w ∈ U, 0 < Real.sqrt (A w).det)
    (T V : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (hT : ContDiffOn ℝ ∞ T U) (hV : ContDiffOn ℝ ∞ V U) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    ContDiffOn ℝ ∞ (fun w => Real.sqrt (A w).det * ((1 / 2 : ℝ) *
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (A w)⁻¹ i k * (A w)⁻¹ j l * T w ![b i,b j] * V w ![b k,b l]))) U := by
  intro b
  have hd := matrix_det_smooth A U hA
  have hn (w : Model 4) (hw : w ∈ U) : (A w).det ≠ 0 :=
    (Real.sqrt_pos.mp (hρ w hw)).ne'
  have hi := inverse_entry A U hA hd hn
  refine ContDiffOn.mul (hd.sqrt hn) (ContDiffOn.mul contDiffOn_const ?_)
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.sum
  intro k _
  apply ContDiffOn.sum
  intro l _
  exact (((hi i k).mul (hi j l)).mul (smooth_evaluation U T hT (b i) (b j))).mul
    (smooth_evaluation U V hV (b k) (b l))

/-- The density times the physical pairing of two two-forms is smooth
    on the entire chart target whenever both chart pullbacks are smooth. -/
theorem every_physical_two_form_moment_is_smooth_in_the_same_metric_chart :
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
    let E : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    let ρ := fun w => Real.sqrt (ASDGeometry.chartMetricGram G g p w).det;
    let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
    let readZero := fun (α : Forms) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => α q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6));
    ∀ (γ β : Forms),
      let pull : Forms → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
        fun α w => (α (c.symm w)).compContinuousLinearMap (E w);
      ContDiffOn ℝ ∞ (pull γ) c.target →
      ContDiffOn ℝ ∞ (pull β) c.target →
      ContDiffOn ℝ ∞ (fun w =>
        ρ w * ⟪readZero γ (c.symm w), readZero β (c.symm w)⟫_ℝ) c.target := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g e hS hFrames p c E ρ Forms readZero γ β pull hγ hβ
  let A := ASDGeometry.chartMetricGram G g p
  let J : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
    fun q => mfderiv (𝓡 4) (𝓡 4) c q
  let F : Model 4 → Fin 4 → Model 4 :=
    fun w i => J (c.symm w) (e (c.symm w) i)
  let D : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun w i k => (F w k).ofLp i
  have hmetric (w : Model 4) (hw : w ∈ c.target) :
      0 < ρ w ∧ (D w)ᵀ * A w * D w = 1 := by
    obtain ⟨r, hr, _hsub, _s, _hs, hball⟩ :=
      OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow.one_metric_chart_reads_the_selected_covector_and_every_cyclic_row
        S hS hFrames p w hw
    have hc := hball w (Metric.mem_closedBall_self hr.le)
    exact ⟨hc.1, hc.2.2.1⟩
  have hA (i j : Fin 4) : ContDiffOn ℝ ∞ (fun w => A w i j) c.target :=
    g.coefficients_smooth p i j
  have hρ (w : Model 4) (hw : w ∈ c.target) : 0 < Real.sqrt (A w).det :=
    (hmetric w hw).1
  refine (smooth_contraction c.target A hA hρ (pull γ) (pull β) hγ hβ).congr ?_
  intro w hw
  let six := fun (T : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) =>
    (WithLp.toLp 2 (fun i : Fin 6 =>
      T ![F w (ASDGeometry.pairFirst i),F w (ASDGeometry.pairSecond i)]) :
        EuclideanSpace ℝ (Fin 6))
  have hread (α : Forms) : readZero α (c.symm w) = six (pull α w) := by
    apply PiLp.ext
    intro i
    exact recover_two_slots p w hw (α (c.symm w))
      (e (c.symm w) (ASDGeometry.pairFirst i))
      (e (c.symm w) (ASDGeometry.pairSecond i))
  rw [hread γ, hread β]
  exact congrArg (ρ w * ·)
    (OriginalSixActualTwoFormCoordinatesContractThroughTwoInverseMetricEntries.six_actual_two_form_coordinates_contract_through_two_inverse_metric_entries
      (F w) (A w) (hmetric w hw).2 (pull γ w) (pull β w))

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
    let E : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    let ρ := fun w => Real.sqrt (ASDGeometry.chartMetricGram G g p w).det;
    let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
    let readZero := fun (α : Forms) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => α q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6));
    ∀ (γ β : Forms),
      let pull : Forms → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
        fun α w => (α (c.symm w)).compContinuousLinearMap (E w);
      ContDiffOn ℝ ∞ (pull γ) c.target →
      ContDiffOn ℝ ∞ (pull β) c.target →
      ContDiffOn ℝ ∞ (fun w =>
        ρ w * ⟪readZero γ (c.symm w), readZero β (c.symm w)⟫_ℝ) c.target := every_physical_two_form_moment_is_smooth_in_the_same_metric_chart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalTwoFormMomentIsSmoothInTheSameMetricChart
