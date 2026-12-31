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

namespace KnotHolonomy.ProofExecution20261113.OriginalThreeRegularSourceMomentsAreSquareIntegrableOnEverySmallerBall

universe u

private theorem common_reading_bound
    (U : Set (Model 4)) (R : Fin 3 → Model 4 → EuclideanSpace ℝ (Fin 6))
    (hR : ∀ t, ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ U, ‖R t w‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ U, ∀ t, ‖R t w‖ ≤ C := by
  choose C hC hbound using hR
  refine ⟨∑ t, C t, Finset.sum_nonneg fun t _ => hC t, ?_⟩
  intro w hw t
  exact (hbound t w hw).trans
    (Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ t))

private theorem scalar_moment_bound
    (l ρ M C : ℝ) (v b : EuclideanSpace ℝ (Fin 6))
    (hρ : 0 < ρ) (hM : ρ ≤ M) (hC : ‖b‖ ≤ C) :
    ‖l * (ρ * ⟪v, b⟫_ℝ)‖ ≤ (‖l‖ * (M * C)) * ‖v‖ := by
  have hpair : ‖⟪v, b⟫_ℝ‖ ≤ ‖v‖ * C :=
    (norm_inner_le_norm (𝕜 := ℝ) v b).trans
      (mul_le_mul_of_nonneg_left hC (norm_nonneg _))
  calc
    ‖l * (ρ * ⟪v, b⟫_ℝ)‖ = ‖l‖ * (ρ * ‖⟪v, b⟫_ℝ‖) := by
      rw [norm_mul, norm_mul, Real.norm_eq_abs ρ, abs_of_pos hρ]
    _ ≤ ‖l‖ * (M * (‖v‖ * C)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hM hpair (norm_nonneg _) (hρ.le.trans hM)) (norm_nonneg _)
    _ = (‖l‖ * (M * C)) * ‖v‖ := by ring

/-- The factor l remains arbitrary, including the signed center determinant
    from the physical moment identity. All three estimates use one radius. -/
theorem three_regular_source_moments_are_square_integrable_on_every_smaller_ball :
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
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
    ∀ z ∈ c.target, ∃ r₀ : ℝ, 0 < r₀ ∧ Metric.closedBall z r₀ ⊆ c.target ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        let K := Metric.closedBall z r;
        let ξ := volume.restrict K;
        ∀ (β : Fin 3 → Forms) (f' : Model 4 → EuclideanSpace ℝ (Fin 6)) (l : ℝ),
            let E : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
              fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
            let B : Fin 3 → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
              fun t w => (β t (c.symm w)).compContinuousLinearMap (E w);
            let readZero := fun (γ : Forms) (q : P) =>
              (WithLp.toLp 2 (fun i : Fin 6 => γ q ![e q (ASDGeometry.pairFirst i),
                e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6));
            let h := fun w t => l * (ρ w * ⟪f' w, readZero (β t) (c.symm w)⟫_ℝ);
            MemLp f' 2 ξ → (∀ t, ContDiffOn ℝ ∞ (B t) c.target) →
            (∀ t, AEStronglyMeasurable (fun w => h w t) ξ) →
            (∀ t, MemLp (fun w => h w t) 2 ξ) ∧
            ∃ L : ℝ, 0 ≤ L ∧ ∀ w ∈ K, ∀ t, ‖h w t‖ ≤ L * ‖f' w‖ := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g e hS hFrames p c ρ Forms z hz
  obtain ⟨r₀, hr₀, hsub, M, hM, hframe, hread⟩ :=
    OriginalOneRegularChartBoundsEveryMetricFrameAndEverySmoothTwoFormReading.one_regular_chart_bounds_every_metric_frame_and_every_smooth_two_form_reading
      S hS hFrames p z hz
  refine ⟨r₀, hr₀, hsub, ?_⟩
  intro r _hr hle U ξ β f' l E B readZero h hf hB hm
  have hU : U ⊆ Metric.closedBall z r₀ := Metric.closedBall_subset_closedBall hle
  let R := fun (t : Fin 3) (w : Model 4) => readZero (β t) (c.symm w)
  obtain ⟨C, hC, hbound⟩ := common_reading_bound (Metric.closedBall z r₀) R
    (fun t => hread (β t) (hB t))
  let L := ‖l‖ * (M * C)
  have hL : 0 ≤ L := mul_nonneg (norm_nonneg _) (mul_nonneg hM hC)
  have hdom (w : Model 4) (hw : w ∈ U) (t : Fin 3) :
      ‖h w t‖ ≤ L * ‖f' w‖ := by
    have ha := hframe w (hU hw)
    exact scalar_moment_bound l (ρ w) M C (f' w) (R t w)
      ha.2.1 ha.1 (hbound w (hU hw) t)
  refine ⟨?_, L, hL, hdom⟩
  intro t
  apply (hf.norm.const_mul L).mono' (hm t)
  have hu : MeasurableSet U := Metric.isClosed_closedBall.measurableSet
  have hae : ∀ᵐ w ∂ξ, w ∈ U := ae_restrict_mem hu
  exact hae.mono fun w hw => hdom w hw t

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
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
    ∀ z ∈ c.target, ∃ r₀ : ℝ, 0 < r₀ ∧ Metric.closedBall z r₀ ⊆ c.target ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        let K := Metric.closedBall z r;
        let ξ := volume.restrict K;
        ∀ (β : Fin 3 → Forms) (f' : Model 4 → EuclideanSpace ℝ (Fin 6)) (l : ℝ),
            let E : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
              fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
            let B : Fin 3 → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
              fun t w => (β t (c.symm w)).compContinuousLinearMap (E w);
            let readZero := fun (γ : Forms) (q : P) =>
              (WithLp.toLp 2 (fun i : Fin 6 => γ q ![e q (ASDGeometry.pairFirst i),
                e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6));
            let h := fun w t => l * (ρ w * ⟪f' w, readZero (β t) (c.symm w)⟫_ℝ);
            MemLp f' 2 ξ → (∀ t, ContDiffOn ℝ ∞ (B t) c.target) →
            (∀ t, AEStronglyMeasurable (fun w => h w t) ξ) →
            (∀ t, MemLp (fun w => h w t) 2 ξ) ∧
            ∃ L : ℝ, 0 ≤ L ∧ ∀ w ∈ K, ∀ t, ‖h w t‖ ≤ L * ‖f' w‖ := three_regular_source_moments_are_square_integrable_on_every_smaller_ball.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThreeRegularSourceMomentsAreSquareIntegrableOnEverySmallerBall
