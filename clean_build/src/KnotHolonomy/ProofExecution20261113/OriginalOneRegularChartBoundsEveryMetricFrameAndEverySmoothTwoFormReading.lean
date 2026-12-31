import KnotHolonomy.ProofExecution20261113.OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothMetricBlockComesFromTheSelectedCenterFrame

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRegularChartBoundsEveryMetricFrameAndEverySmoothTwoFormReading

universe u

open private inverse_identities from
  KnotHolonomy.ProofExecution20261113.OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings
open private inverse_entry matrix_det_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalOneSmoothMetricBlockComesFromTheSelectedCenterFrame

/- The columns have no assumed regularity. The quadratic expression obtained
   by summing across a row, on the other hand, is an inverse metric entry. -/
private def columns (V : Fin 4 → Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (V j).ofLp i

private theorem row_square_sum
    (V : Fin 4 → Model 4) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (h : (columns V)ᵀ * A * columns V = 1) (i : Fin 4) :
    (∑ j : Fin 4, (V j i) ^ 2) = A⁻¹ i i := by
  have hdual := (inverse_identities (columns V) A h).2.2
  rw [hdual, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.transpose_apply, sq]
  rfl

private theorem column_square_le
    (V : Fin 4 → Model 4) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (h : (columns V)ᵀ * A * columns V = 1) (j : Fin 4) :
    ‖V j‖ ^ 2 ≤ ∑ i : Fin 4, A⁻¹ i i := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  rw [← row_square_sum V A h i]
  exact Finset.single_le_sum (f := fun k : Fin 4 => (V k i) ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j)

private def columnMajorant (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 4, A⁻¹ i i)

private theorem column_le_majorant
    (V : Fin 4 → Model 4) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (h : (columns V)ᵀ * A * columns V = 1) (j : Fin 4) :
    ‖V j‖ ≤ columnMajorant A := by
  calc
    ‖V j‖ = Real.sqrt (‖V j‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ columnMajorant A := Real.sqrt_le_sqrt (column_square_le V A h j)

/- We work directly on the closed ball. Nonvanishing of the determinant
   is supplied there by the very same density as in the moment integral. -/
private theorem continuous_majorants
    (K : Set (Model 4))
    (A : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun w => A w i j) K)
    (hρ : ∀ w ∈ K, 0 < Real.sqrt (A w).det) :
    ContinuousOn (fun w => Real.sqrt (A w).det) K ∧
    ContinuousOn (fun w => columnMajorant (A w)) K := by
  have hn : ∀ w ∈ K, (A w).det ≠ 0 :=
    fun w hw => (Real.sqrt_pos.mp (hρ w hw)).ne'
  have hd := matrix_det_smooth A K hA
  have hsum : ContDiffOn ℝ ∞
      (fun w => ∑ i : Fin 4, (A w)⁻¹ i i) K := by
    apply ContDiffOn.sum
    intro i _
    exact inverse_entry A K hA hd hn i i
  exact ⟨(hd.sqrt hn).continuousOn, Real.continuous_sqrt.comp_continuousOn
    hsum.continuousOn⟩

private theorem compact_frame_bound
    (K : Set (Model 4)) (hK : IsCompact K)
    (A : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (V : Model 4 → Fin 4 → Model 4)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun w => A w i j) K)
    (hρ : ∀ w ∈ K, 0 < Real.sqrt (A w).det)
    (hGram : ∀ w ∈ K, (columns (V w))ᵀ * A w * columns (V w) = 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ K,
      Real.sqrt (A w).det ≤ M ∧ 0 < Real.sqrt (A w).det ∧
      ∀ i, ‖V w i‖ ≤ M := by
  obtain ⟨hd, ht⟩ := continuous_majorants K A hA hρ
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hd
  obtain ⟨T, hT⟩ := hK.exists_bound_of_continuousOn ht
  let M := max 0 (max D T)
  have hdM : D ≤ M := (le_max_left D T).trans (le_max_right _ _)
  have htM : T ≤ M := (le_max_right D T).trans (le_max_right _ _)
  refine ⟨M, le_max_left _ _, ?_⟩
  intro w hw
  refine ⟨?_, hρ w hw, ?_⟩
  · exact (le_abs_self _).trans ((hD w hw).trans hdM)
  · intro i
    calc
      ‖V w i‖ ≤ columnMajorant (A w) :=
        column_le_majorant (V w) (A w) (hGram w hw) i
      _ ≤ ‖columnMajorant (A w)‖ := le_abs_self _
      _ ≤ M := (hT w hw).trans htM

/- The estimate uses the norm of the coordinate two-form. In particular,
   there is no need to choose any operator norm on a varying tangent space. -/
private theorem two_slot_bound
    (B : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) (v w : Model 4)
    (C M : ℝ) (hC : ‖B‖ ≤ C) (hv : ‖v‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖B ![v,w]‖ ≤ C * M ^ 2 := by
  have hM := (norm_nonneg v).trans hv
  have hc := (norm_nonneg B).trans hC
  refine (B.le_opNorm ![v,w]).trans ?_
  rw [Fin.prod_univ_two, sq]
  exact mul_le_mul hC (mul_le_mul hv hw (norm_nonneg _) hM)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc

private theorem six_coordinate_bound
    (v : EuclideanSpace ℝ (Fin 6)) (R : ℝ)
    (h : ∀ i : Fin 6, ‖v i‖ ≤ R) :
    ‖v‖ ≤ Real.sqrt (∑ _i : Fin 6, R ^ 2) := by
  have hsq : ‖v‖ ^ 2 ≤ ∑ _i : Fin 6, R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  exact (Real.sqrt_sq (norm_nonneg v)).symm.le.trans (Real.sqrt_le_sqrt hsq)

private theorem compact_reading_bound
    (K : Set (Model 4)) (hK : IsCompact K)
    (B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (V : Model 4 → Fin 4 → Model 4)
    (R : Model 4 → EuclideanSpace ℝ (Fin 6))
    (M : ℝ) (hV : ∀ w ∈ K, ∀ j, ‖V w j‖ ≤ M)
    (hB : ContinuousOn B K)
    (hr : ∀ w ∈ K, ∀ i : Fin 6,
      R w i = B w ![V w (ASDGeometry.pairFirst i), V w (ASDGeometry.pairSecond i)]) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w ∈ K, ‖R w‖ ≤ L := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hB
  refine ⟨Real.sqrt (∑ _i : Fin 6, (C * M ^ 2) ^ 2), Real.sqrt_nonneg _, ?_⟩
  intro w hw
  apply six_coordinate_bound
  intro i
  rw [hr w hw i]
  exact two_slot_bound (B w) _ _ C M (hC w hw)
    (hV w hw (ASDGeometry.pairFirst i)) (hV w hw (ASDGeometry.pairSecond i))

section Chart

variable {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
  [IsManifold (𝓡 4) ∞ P]

/- The inverse chart derivative in the pullback is taken within the target.
   The manifold cancellation lemma uses the range of the model with corners
   instead. Both derivatives coincide at every point of this open target. -/
private theorem recover_tangent_vector
    (p : P) (w : Model 4) :
    let c := extChartAt (𝓡 4) p;
    w ∈ c.target → ∀ v : TangentSpace (𝓡 4) (c.symm w),
      mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w
        (mfderiv (𝓡 4) (𝓡 4) c (c.symm w) v) = v := by
  intro c hw v
  have ho : IsOpen c.target := isOpen_extChartAt_target p
  rw [mfderivWithin_of_mem_nhds (ho.mem_nhds hw)]
  have h := congrArg (fun f => f v)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 4) (x := p) hw)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
  exact h

private theorem recover_two_slots
    (p : P) (w : Model 4) :
    let c := extChartAt (𝓡 4) p;
    let E := mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    let J := mfderiv (𝓡 4) (𝓡 4) c (c.symm w);
    w ∈ c.target →
    ∀ (α : TangentSpace (𝓡 4) (c.symm w) [⋀^Fin 2]→L[ℝ] ℝ)
      (v t : TangentSpace (𝓡 4) (c.symm w)),
      α ![v,t] = (α.compContinuousLinearMap E) ![J v,J t] := by
  intro c E J hw α v t
  change α ![v,t] = α (E ∘ ![J v,J t])
  have hv : E (J v) = v := recover_tangent_vector p w hw v
  have ht : E (J t) = t := recover_tangent_vector p w hw t
  apply congrArg (fun b : Fin 2 → TangentSpace (𝓡 4) (c.symm w) => α b)
  funext i
  fin_cases i
  · exact hv.symm
  · exact ht.symm

end Chart

/-- A single closed ball and a single bound work for the density and all
    four columns. Each smooth coordinate two-form then gives a bounded
    physical six-vector on that same ball. -/
theorem one_regular_chart_bounds_every_metric_frame_and_every_smooth_two_form_reading :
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
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
    ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
      let K := Metric.closedBall z r;
      K ⊆ c.target ∧ ∃ M : ℝ, 0 ≤ M ∧
        (∀ w ∈ K, ρ w ≤ M ∧ 0 < ρ w ∧ ∀ i, ‖F w i‖ ≤ M) ∧
        ∀ β : Forms,
            let E : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
              fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
            let B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
              fun w => (β (c.symm w)).compContinuousLinearMap (E w);
            let readZero := fun (γ : Forms) (q : P) =>
              (WithLp.toLp 2 (fun i : Fin 6 => γ q ![e q (ASDGeometry.pairFirst i),
                e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6));
            ContDiffOn ℝ ∞ B c.target →
            ∃ L : ℝ, 0 ≤ L ∧ ∀ w ∈ K, ‖readZero β (c.symm w)‖ ≤ L := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g e hS hFrames p c j F ρ Forms z hz
  obtain ⟨r, hr, hsub, _s, _hs, hball⟩ :=
    OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow.one_metric_chart_reads_the_selected_covector_and_every_cyclic_row
      S hS hFrames p z hz
  refine ⟨r, hr, ?_⟩
  intro U
  have hU : IsCompact U := isCompact_closedBall z r
  let A := ASDGeometry.chartMetricGram G g p
  have hA (i k : Fin 4) :
      ContDiffOn ℝ ∞ (fun w => A w i k) U := by
    have ha : ContDiffOn ℝ ∞ (fun w => A w i k) c.target :=
      g.coefficients_smooth p i k
    exact ha.mono hsub
  have hρ (w : Model 4) (hw : w ∈ U) : 0 < ρ w :=
    (hball w hw).1
  have hGram (w : Model 4) (hw : w ∈ U) :
      (columns (F w))ᵀ * A w * columns (F w) = 1 :=
    (hball w hw).2.2.1
  obtain ⟨M, hM, hbound⟩ :=
    compact_frame_bound U hU A F hA hρ hGram
  refine ⟨hsub, M, hM, hbound, ?_⟩
  intro β E B readZero hB
  apply compact_reading_bound U hU B F (fun w => readZero β (c.symm w)) M
    (fun w hw => (hbound w hw).2.2) (hB.continuousOn.mono hsub)
  intro w hw i
  exact recover_two_slots p w (hsub hw) (β (c.symm w))
    (e (c.symm w) (ASDGeometry.pairFirst i))
    (e (c.symm w) (ASDGeometry.pairSecond i))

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
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
    ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
      let K := Metric.closedBall z r;
      K ⊆ c.target ∧ ∃ M : ℝ, 0 ≤ M ∧
        (∀ w ∈ K, ρ w ≤ M ∧ 0 < ρ w ∧ ∀ i, ‖F w i‖ ≤ M) ∧
        ∀ β : Forms,
            let E : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
              fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
            let B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
              fun w => (β (c.symm w)).compContinuousLinearMap (E w);
            let readZero := fun (γ : Forms) (q : P) =>
              (WithLp.toLp 2 (fun i : Fin 6 => γ q ![e q (ASDGeometry.pairFirst i),
                e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6));
            ContDiffOn ℝ ∞ B c.target →
            ∃ L : ℝ, 0 ≤ L ∧ ∀ w ∈ K, ‖readZero β (c.symm w)‖ ≤ L := one_regular_chart_bounds_every_metric_frame_and_every_smooth_two_form_reading.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneRegularChartBoundsEveryMetricFrameAndEverySmoothTwoFormReading
