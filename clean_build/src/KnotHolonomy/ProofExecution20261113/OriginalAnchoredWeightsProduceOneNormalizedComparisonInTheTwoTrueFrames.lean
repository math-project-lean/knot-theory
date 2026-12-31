import KnotHolonomy.ProofExecution20261113.OriginalWeightedPairComparisonsApproachIdentityWithTheirFirstRows
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedComparisonWeightsReadTheSamePhysicalGaugeInBothFrames

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
set_option maxHeartbeats 34000000
set_option maxRecDepth 18000
open OriginalWeightedPairComparisonsApproachIdentityWithTheirFirstRows OriginalNormalizedComparisonWeightsReadTheSamePhysicalGaugeInBothFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalAnchoredWeightsProduceOneNormalizedComparisonInTheTwoTrueFrames

universe u

private theorem frameForWeightedTerm
    (a : ℝ) (A : Matrix2) (U L R : SU2)
    (hactive : a ≠ 0 → A = (L : Matrix2) * (U : Matrix2) * (R : Matrix2)) :
    a • A = (L : Matrix2) * (a • (U : Matrix2)) * (R : Matrix2) := by
  by_cases ha : a = 0
  · rw [ha, zero_smul, zero_smul, mul_zero, zero_mul]
  · rw [hactive ha, Matrix.mul_smul, Matrix.smul_mul]

private theorem frameForWeightedSum
    {ι : Type u} [Fintype ι]
    (a : ι → ℝ) (A : ι → Matrix2) (U : ι → SU2) (L R : SU2)
    (hactive : ∀ i, a i ≠ 0 →
      A i = (L : Matrix2) * (U i : Matrix2) * (R : Matrix2)) :
    (∑ i, a i • A i) =
      (L : Matrix2) * (∑ i, a i • (U i : Matrix2)) * (R : Matrix2) := by
  calc
    (∑ i, a i • A i) =
        ∑ i, (L : Matrix2) * (a i • (U i : Matrix2)) * (R : Matrix2) := by
      apply Finset.sum_congr rfl
      intro i _
      exact frameForWeightedTerm (a i) (A i) (U i) L R (hactive i)
    _ = (L : Matrix2) * (∑ i, a i • (U i : Matrix2)) * (R : Matrix2) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]

private theorem simultaneousFrameReading
    {ι : Type u} [Fintype ι]
    (ν : Measure E4) (w : ι → E4 → ℝ) (h : ι → E4 → Matrix2)
    (U : ι → E4 → SU2) (L R : E4 → SU2)
    (hactive : ∀ i, ∀ᵐ x ∂ν, w i x ≠ 0 →
      h i x = (L x : Matrix2) * (U i x : Matrix2) * (R x : Matrix2)) :
    ∀ᵐ x ∂ν, (∑ i, w i x • h i x) =
      (L x : Matrix2) * (∑ i, w i x • (U i x : Matrix2)) * (R x : Matrix2) := by
  have hall : ∀ᵐ x ∂ν, ∀ i, w i x ≠ 0 →
      h i x = (L x : Matrix2) * (U i x : Matrix2) * (R x : Matrix2) :=
    ae_all_iff.mpr hactive
  filter_upwards [hall] with x hx
  exact frameForWeightedSum
    (fun i => w i x) (fun i => h i x) (fun i => U i x) (L x) (R x) hx

theorem the_two_actual_source_frames_and_every_active_comparison_give_one_small_normalized_weighted_gauge :
  ∀ {ι : Type u} [Fintype ι] (C : ℝ), 0 ≤ C →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (W : Set E4) (w : ι → E4 → ℝ) (h : ι → E4 → Matrix2)
      (U : ι → E4 → SU2) (L R : E4 → SU2),
      let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
      let Q := fun x => ∑ i, w i x • (U i x : Matrix2)
      let μ₀ := (volume : Measure E4).restrict W
      let e := S4StereographicMetric.basis
      let H := fun x => ∑ i, w i x • h i x
      IsOpen W →
      (∀ i, ContDiffOn ℝ ∞ (w i) W ∧ ∀ x ∈ W, 0 ≤ w i x ∧ w i x ≤ 1 ∧
        ‖fderiv ℝ (w i) x‖ ≤ C) →
      (∀ x ∈ W, (∑ i, w i x) = 1 ∧ (∑ i, fderiv ℝ (w i) x) = 0) →
      (∀ i, ContDiffOn ℝ 1 (h i) W ∧ ∀ x ∈ W, ‖h i x - 1‖ < δ ∧
        ∀ k, ‖fderiv ℝ (h i) x (e k)‖ < δ) →
      (∀ i, ∀ᵐ x ∂μ₀, w i x ≠ 0 →
        h i x = (L x : Matrix2) * (U i x : Matrix2) * (R x : Matrix2)) →
      (∀ᵐ x ∂μ₀, H x = (L x : Matrix2) * Q x * (R x : Matrix2)) ∧
      ContDiffOn ℝ 1 (N ∘ H) W ∧
      (∀ x ∈ W, 0 < (H x).det.re ∧ N (H x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ‖N (H x) - 1‖ < ε ∧
        ∀ k, fderiv ℝ (N ∘ H) x (e k) = fderiv ℝ N (H x) (fderiv ℝ H x (e k)) ∧
          ‖fderiv ℝ (N ∘ H) x (e k)‖ < ε) ∧
      ∀ᵐ x ∂μ₀, 0 < (Q x).det.re ∧ N (Q x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        N (H x) = (L x : Matrix2) * N (Q x) * (R x : Matrix2) ∧
        N (Q x) = star (L x : Matrix2) * N (H x) * star (R x : Matrix2) := by
  intro ι inst C hC ε hε
  obtain ⟨κ, hκ, hnormalize⟩ :=
    on_every_open_window_one_radius_gives_the_actual_normalized_gauge_and_all_its_first_rows.{u}
      ε hε
  obtain ⟨δ, hδ, hweighted⟩ :=
    one_radius_for_all_windows_turns_the_partition_identity_and_zero_derivative_into_a_small_first_jet
      (ι := ι) C hC κ hκ
  refine ⟨δ, hδ, ?_⟩
  intro W w h U L R N Q μ₀ e H hW hw hpartition hh hactive
  obtain ⟨hreg, hpoint⟩ := hweighted W w h hW hw hpartition hh
  have hsmall : ∀ x ∈ W, ‖H x - 1‖ < κ ∧
      ∀ k, ‖fderiv ℝ H x (e k)‖ < κ := by
    intro x hx
    obtain ⟨_, hval, hrows⟩ := hpoint x hx
    refine ⟨hval, ?_⟩
    intro k
    exact (hrows k).2
  have hframes : ∀ᵐ x ∂μ₀,
      H x = (L x : Matrix2) * Q x * (R x : Matrix2) :=
    simultaneousFrameReading μ₀ w h U L R hactive
  have hread : ∀ᵐ x ∂μ₀,
      (∃ V' : ι → SU2, Q x = ∑ i, w i x • (V' i : Matrix2)) ∧
      H x = (L x : Matrix2) * Q x * (R x : Matrix2) := by
    filter_upwards [hframes] with x hx
    refine ⟨?_, hx⟩
    exact ⟨fun i => U i x, rfl⟩
  refine ⟨hframes, ?_⟩
  exact hnormalize W w H Q L R hW hreg hsmall hread

end KnotHolonomy.ProofExecution20261113.OriginalAnchoredWeightsProduceOneNormalizedComparisonInTheTwoTrueFrames
