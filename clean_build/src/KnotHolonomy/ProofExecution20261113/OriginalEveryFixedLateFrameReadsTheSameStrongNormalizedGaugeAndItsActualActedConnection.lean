import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames
import KnotHolonomy.ProofExecution20261113.OriginalTheFiniteGaugeAverageAndItsTrueDeterminantNormalizationKeepEveryActualConnectionRow
import KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 950000000
set_option maxRecDepth 166000
open OriginalEverySmoothOverlapTransfersAllStrongLocalWordsOnExactlyTheSameSequence OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows
set_option maxHeartbeats 1060000000
set_option maxRecDepth 176000
open OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames OriginalTheFiniteGaugeAverageAndItsTrueDeterminantNormalizationKeepEveryActualConnectionRow

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryFixedLateFrameReadsTheSameStrongNormalizedGaugeAndItsActualActedConnection

private theorem weighted_near_one {ι : Type} [Fintype ι]
    (w : ι → ℝ) (H : ι → Matrix2) (ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hh : ∀ i, w i ≠ 0 → ‖H i - 1‖ ≤ ε) :
    ‖(∑ i, w i • H i) - 1‖ ≤ ε := by
  have he : (∑ i, w i • H i) - 1 = ∑ i, w i • (H i - 1) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * ε := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : w i = 0
      · simp [hi]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hh i hi) (hw i)
    _ = ε := by rw [← Finset.sum_mul, hs, one_mul]

theorem a_single_near_identity_radius_handles_all_finite_comparisons_their_true_normalization_and_each_acted_row :
  ∃ ε : ℝ, 0 < ε ∧
    ∀ (k : ℕ) (x : V), x ∈ Metric.ball (0 : V) 1 →
    ∀ {ι : Type} [Fintype ι] (U : Set V) (w : ι → V → ℝ)
      (L : ι → ℕ → V → Matrix2) (m : ℕ) (t : ℕ → ℕ)
      (A : ℕ → V → Matrix2) (b : Fin 4 → ℕ → V → Matrix2),
      IsOpen U → x ∈ U → Tendsto t atTop atTop →
      (∀ i, ContDiffOn ℝ ∞ (w i) U) →
      (∀ z ∈ U, (∀ i, 0 ≤ w i z) ∧ ∑ i, w i z = 1) →
      (∀ i, (∀ᶠ z in 𝓝 x, w i z = 0) ∨ StrongWithRowsAt k x (L i)) →
      let H := fun i n z => L i m z * star (L i (t n) z)
      let Q := fun n z => ∑ i, w i z • H i n z
      (∀ᶠ z in 𝓝 x, ∀ n i, w i z ≠ 0 → ‖H i n z - 1‖ ≤ ε) →
      (∀ n, ContinuousOn (A n) U) →
      (∀ n, ∀ᵐ z ∂(volume : Measure V).restrict U,
        A n z = (Real.sqrt (Q n z).det.re)⁻¹ • Q n z) →
      (∀ j, StrongReadAt k x (b j)) →
      StrongWithRowsAt k x A ∧
      ∀ j, StrongReadAt k x (fun n z =>
        (A n z * b j n z - fderiv ℝ (A n) z (EuclideanSpace.single j (1 : ℝ))) * star (A n z)) := by
  have hd : Continuous (fun M : Matrix2 => M.det.re) :=
    Complex.continuous_re.comp (continuous_id.matrix_det)
  have hn : ∀ᶠ M in 𝓝 (1 : Matrix2), (1 : ℝ) / 2 < M.det.re :=
    (hd.continuousAt (x := (1 : Matrix2))).eventually
      (lt_mem_nhds (show (1 : ℝ) / 2 < (1 : Matrix2).det.re by norm_num))
  obtain ⟨ε, hε, hdet⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hn
  refine ⟨ε, hε, ?_⟩
  intro k x hx ι _ U w L m t A b ho hu ht hw hw1 hL H Q hnear hc hae hb
  obtain ⟨reindex, _⟩ :=
    the_physical_change_of_chart_and_both_coulomb_rows_give_the_full_strong_matrix_transition k x hx
  obtain ⟨mulStar, normalize⟩ :=
    the_same_local_weighted_unitary_comparisons_normalize_and_act_strongly_through_every_available_order k x hx
  have hH : ∀ i, (∀ᶠ z in 𝓝 x, w i z = 0) ∨ StrongWithRowsAt k x (H i) := by
    intro i
    rcases hL i with h | h
    · exact Or.inl h
    exact Or.inr (mulStar _ _ (reindex _ h (fun _ => m) (Or.inl ⟨m, fun _ => rfl⟩))
      (reindex _ h t (Or.inr ht)))
  have hlow : ∀ᶠ z in 𝓝 x, ∀ n, (1 : ℝ) / 2 ≤ (Q n z).det.re := by
    filter_upwards [ho.mem_nhds hu, hnear] with z hz h
    intro n
    refine (@hdet (Q n z) ?_).le
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact weighted_near_one (fun i => w i z) (fun i => H i n z) ε
      (hw1 z hz).1 (hw1 z hz).2 (h n)
  let B := fun n z => (Real.sqrt (Q n z).det.re)⁻¹ • Q n z
  obtain ⟨hB, hact⟩ := normalize w H U ho hu hw hH ⟨1/2, by norm_num, hlow⟩
  obtain ⟨W, hW, hxW, hdiff⟩ := hB.1
  have hopen := ho.inter hW
  have he (n : ℕ) : EqOn (B n) (A n) (U ∩ W) := by
    have h : A n =ᵐ[(volume : Measure V).restrict U] B n := hae n
    exact Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left h.symm)
      hopen ((hdiff n).continuousOn.mono inter_subset_right) ((hc n).mono inter_subset_left)
  have hmem : U ∩ W ∈ 𝓝 x := hopen.mem_nhds ⟨hu, hxW⟩
  constructor
  · refine (the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root
      k x hx).1 B A hB ?_
    filter_upwards [hmem] with z hz
    exact fun n => he n hz
  intro j
  refine (local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
    k x hx).1 _ _ (hact b hb j) ?_
  filter_upwards [hmem] with z hz
  intro n
  have hg : B n =ᶠ[𝓝 z] A n := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    exact he n hy
  change (B n z * b j n z - fderiv ℝ (B n) z (EuclideanSpace.single j (1 : ℝ))) *
    star (B n z) = _
  rw [he n hz, hg.fderiv_eq]

end KnotHolonomy.ProofExecution20261113.OriginalEveryFixedLateFrameReadsTheSameStrongNormalizedGaugeAndItsActualActedConnection
