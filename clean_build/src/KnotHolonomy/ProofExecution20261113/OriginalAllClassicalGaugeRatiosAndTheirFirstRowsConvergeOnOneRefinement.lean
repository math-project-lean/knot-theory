import KnotHolonomy.ProofExecution20261113.OriginalPhysicalRatiosHaveBoundedFirstRowsOnEveryInteriorCompactSet
import KnotHolonomy.ProofExecution20261113.OriginalUniformlyBoundedFirstRowsGiveOneLocallyUniformComparisonOnEveryChosenWindow
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugeRatioHasItsClassicalLimitAndAllTheActualFirstRows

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
set_option maxHeartbeats 56000000
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
set_option maxHeartbeats 47000000
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_su2_matrix_algebra_has_its_real_continuous_maps)
set_option maxHeartbeats 68000000
set_option maxHeartbeats 92000000
set_option maxRecDepth 28000
open OriginalTwoClassicalGaugesOfTheSameSamplesCancelThePhysicalRowsBeforeEstimation
set_option maxHeartbeats 114000000
open OriginalUniformlyBoundedFirstRowsGiveOneLocallyUniformComparisonOnEveryChosenWindow OriginalPhysicalGaugeRatioHasItsClassicalLimitAndAllTheActualFirstRows
set_option maxHeartbeats 166000000
set_option maxRecDepth 46000

namespace KnotHolonomy.ProofExecution20261113.OriginalAllClassicalGaugeRatiosAndTheirFirstRowsConvergeOnOneRefinement

universe u

private theorem ratio_estimates_on_each_window
    {ι : Type u} (X : ι → Set E4)
    (A W B : ι → ℕ → Fin 4 → E4 → V)
    (U Q : ι → ℕ → E4 → Matrix2)
    (p b : ι → Fin 4 → E4 → V)
    (ho : ∀ i, IsOpen (X i))
    (hd : ∀ i n, ContDiffOn ℝ 1 (U i n) (X i) ∧ ContDiffOn ℝ 1 (Q i n) (X i))
    (hg : ∀ i n z, z ∈ X i →
      U i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Q i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hu : ∀ i n j z, z ∈ X i →
      fderiv ℝ (U i n) z (S4StereographicMetric.basis j) =
        U i n z * matrixRead (A i n j z) - matrixRead (W i n j z) * U i n z)
    (hq : ∀ i n j z, z ∈ X i →
      fderiv ℝ (Q i n) z (S4StereographicMetric.basis j) +
        matrixRead (B i n j z) * Q i n z = Q i n z * matrixRead (A i n j z))
    (hc : ∀ i n j, ContinuousOn (W i n j) (X i) ∧ ContinuousOn (B i n j) (X i))
    (hl : ∀ i j, ContinuousOn (p i j) (X i) ∧ ContinuousOn (b i j) (X i) ∧
      TendstoUniformlyOn (fun n => W i n j) (p i j) atTop (X i) ∧
      TendstoUniformlyOn (fun n => B i n j) (b i j) atTop (X i)) :
    let H := fun i n z => U i n z * star (Q i n z)
    let e := S4StereographicMetric.basis
    ∀ i,
      (∀ n, ContDiffOn ℝ 1 (H i n) (X i)) ∧
      (∀ n z, z ∈ X i →
        H i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        H i n z * Q i n z = U i n z ∧
        ∀ j, fderiv ℝ (H i n) z (e j) =
          H i n z * matrixRead (B i n j z) - matrixRead (W i n j z) * H i n z) ∧
      (∀ n z, z ∈ X i → ‖H i n z‖ ≤ 1) ∧
      ∀ K : Set E4, IsCompact K → K ⊆ X i →
        ∃ D : ℝ, 0 ≤ D ∧ ∀ n j z, z ∈ K → ‖fderiv ℝ (H i n) z (e j)‖ ≤ D := by
  intro H e i
  obtain ⟨hreg, hpoint, hrow, hbound⟩ :=
    OriginalPhysicalRatiosHaveBoundedFirstRowsOnEveryInteriorCompactSet.the_same_aligned_and_coulomb_limits_bound_the_actual_gauge_ratio_and_its_local_first_rows
      (X i) (A i) (W i) (B i) (U i) (Q i) (p i) (b i)
      (ho i) (hd i) (hg i) (hu i) (hq i) (hc i) (hl i)
  refine ⟨hreg, ?_, ?_, hbound⟩
  · intro n z hz
    obtain ⟨hunit, _, hprod⟩ := hpoint n z hz
    exact ⟨hunit, hprod, fun j => hrow n j z hz⟩
  · intro n z hz
    exact (hpoint n z hz).2.1

private theorem common_refinement_of_the_bounded_ratios
    {ι : Type u} [Countable ι]
    (X : ι → Set E4) (H : ι → ℕ → E4 → Matrix2)
    (ho : ∀ i, IsOpen (X i))
    (hd : ∀ i n, ContDiffOn ℝ 1 (H i n) (X i))
    (hn : ∀ i n z, z ∈ X i → ‖H i n z‖ ≤ 1)
    (hb : ∀ i, ∀ K : Set E4, IsCompact K → K ⊆ X i →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ n j z, z ∈ K →
        ‖fderiv ℝ (H i n) z (S4StereographicMetric.basis j)‖ ≤ D) :
    ∃ (r : ℕ → ℕ) (h : ι → E4 → Matrix2),
      StrictMono r ∧ Tendsto r atTop atTop ∧
      ∀ i,
        (∀ n, ContDiffOn ℝ 1 (H i (r n)) (X i)) ∧
        ContinuousOn (h i) (X i) ∧
        ∀ K : Set E4, IsCompact K → K ⊆ X i →
          TendstoUniformlyOn (fun n => H i (r n)) (h i) atTop K := by
  obtain ⟨r, h, hr, hloc⟩ :=
    a_single_subsequence_converges_on_all_the_compact_subsets_of_each_actual_window
      X H ho hd hn hb
  refine ⟨r, h, hr, hr.tendsto_atTop, ?_⟩
  intro i
  exact ⟨fun n => hd i (r n), hloc i⟩

private theorem both_rows_along_the_common_refinement
    (X : Set E4)
    (W B : ℕ → Fin 4 → E4 → V)
    (p b : Fin 4 → E4 → V)
    (r : ℕ → ℕ)
    (hr : Tendsto r atTop atTop)
    (hl : ∀ j,
      ContinuousOn (p j) X ∧
      ContinuousOn (b j) X ∧
      TendstoUniformlyOn (fun n => W n j) (p j) atTop X ∧
      TendstoUniformlyOn (fun n => B n j) (b j) atTop X) :
    ∀ j,
      ContinuousOn (p j) X ∧
      ContinuousOn (b j) X ∧
      TendstoUniformlyOn (fun n => W (r n) j) (p j) atTop X ∧
      TendstoUniformlyOn (fun n => B (r n) j) (b j) atTop X := by
  intro j
  obtain ⟨hp, hb, hwlim, hblim⟩ := hl j
  exact ⟨hp, hb, hwlim.seq_tendstoUniformlyOn r hr,
    hblim.seq_tendstoUniformlyOn r hr⟩

private theorem limit_equations_on_the_refined_window
    (X : Set E4)
    (H : ℕ → E4 → Matrix2) (h : E4 → Matrix2)
    (W B : ℕ → Fin 4 → E4 → V)
    (p b : Fin 4 → E4 → V)
    (r : ℕ → ℕ)
    (hr : Tendsto r atTop atTop)
    (ho : IsOpen X)
    (hd : ∀ n, ContDiffOn ℝ 1 (H (r n)) X)
    (hg : ∀ n z, z ∈ X → H n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (heq : ∀ n z, z ∈ X → ∀ j,
      fderiv ℝ (H n) z (S4StereographicMetric.basis j) =
        H n z * matrixRead (B n j z) - matrixRead (W n j z) * H n z)
    (hc : ContinuousOn h X)
    (hlocal : ∀ K : Set E4, IsCompact K → K ⊆ X →
      TendstoUniformlyOn (fun n => H (r n)) h atTop K)
    (hl : ∀ j,
      ContinuousOn (p j) X ∧ ContinuousOn (b j) X ∧
      TendstoUniformlyOn (fun n => W n j) (p j) atTop X ∧
      TendstoUniformlyOn (fun n => B n j) (b j) atTop X) :
    ContDiffOn ℝ 1 h X ∧
    (∀ z ∈ X, h z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∀ j, fderiv ℝ h z (S4StereographicMetric.basis j) =
        h z * matrixRead (b j z) - matrixRead (p j z) * h z) ∧
    ∀ K : Set E4, IsCompact K → K ⊆ X →
      TendstoUniformlyOn (fun n => H (r n)) h atTop K ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (H (r n))) (fderiv ℝ h) atTop K := by
  have hrows := both_rows_along_the_common_refinement X W B p b r hr hl
  have hunit : ∀ n z, z ∈ X →
      H (r n) z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    intro n z hz
    exact hg (r n) z hz
  have hfirst : ∀ n j z, z ∈ X →
      fderiv ℝ (H (r n)) z (S4StereographicMetric.basis j) =
        H (r n) z * matrixRead (B (r n) j z) -
          matrixRead (W (r n) j z) * H (r n) z := by
    intro n j z hz
    exact heq (r n) z hz j
  have hlim :=
    the_same_limiting_ratio_obeys_the_actual_two_sided_row_identity_in_the_operator_norm_limit
      X (fun n => H (r n)) h
      (fun n => W (r n)) (fun n => B (r n)) p b
      ho hd hunit hfirst hc hlocal hrows
  refine ⟨hlim.2.1, ?_, ?_⟩
  · intro z hz
    exact ⟨hlim.1 z hz, hlim.2.2.1 z hz⟩
  · intro K hK hsub
    exact ⟨hlocal K hK hsub, hlim.2.2.2 K hK hsub⟩


theorem the_same_local_gauge_ratios_have_one_subsequence_preserving_all_actual_connection_rows_and_limit_equations :
  ∀ {ι : Type u} [Countable ι] (X : ι → Set E4)
    (A W B : ι → ℕ → Fin 4 → E4 → V)
    (U Q : ι → ℕ → E4 → Matrix2) (p b : ι → Fin 4 → E4 → V),
    let e := S4StereographicMetric.basis
    let H := fun i n z => U i n z * star (Q i n z)
    (∀ i, IsOpen (X i)) →
    (∀ i n, ContDiffOn ℝ 1 (U i n) (X i) ∧ ContDiffOn ℝ 1 (Q i n) (X i)) →
    (∀ i n z, z ∈ X i → U i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Q i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ i n j z, z ∈ X i →
      fderiv ℝ (U i n) z (e j) = U i n z * matrixRead (A i n j z) - matrixRead (W i n j z) * U i n z) →
    (∀ i n j z, z ∈ X i →
      fderiv ℝ (Q i n) z (e j) + matrixRead (B i n j z) * Q i n z = Q i n z * matrixRead (A i n j z)) →
    (∀ i n j, ContinuousOn (W i n j) (X i) ∧ ContinuousOn (B i n j) (X i)) →
    (∀ i j, ContinuousOn (p i j) (X i) ∧ ContinuousOn (b i j) (X i) ∧
      TendstoUniformlyOn (fun n => W i n j) (p i j) atTop (X i) ∧
      TendstoUniformlyOn (fun n => B i n j) (b i j) atTop (X i)) →
    ∃ (r : ℕ → ℕ) (h : ι → E4 → Matrix2), StrictMono r ∧
      ∀ i,
        (∀ n, ContDiffOn ℝ 1 (H i n) (X i)) ∧
        (∀ n z, z ∈ X i → H i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          H i n z * Q i n z = U i n z ∧
          ∀ j, fderiv ℝ (H i n) z (e j) =
            H i n z * matrixRead (B i n j z) - matrixRead (W i n j z) * H i n z) ∧
        ContDiffOn ℝ 1 (h i) (X i) ∧
        (∀ z ∈ X i, h i z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          ∀ j, fderiv ℝ (h i) z (e j) =
            h i z * matrixRead (b i j z) - matrixRead (p i j z) * h i z) ∧
        ∀ K : Set E4, IsCompact K → K ⊆ X i →
          TendstoUniformlyOn (fun n => H i (r n)) (h i) atTop K ∧
          TendstoUniformlyOn (fun n => fderiv ℝ (H i (r n))) (fderiv ℝ (h i)) atTop K := by
  intro ι hcount X A W B U Q p b e H
  intro ho hd hg hu hq hc hl
  have estimates :=
    ratio_estimates_on_each_window X A W B U Q p b
      ho hd hg hu hq hc hl
  have regular : ∀ i n, ContDiffOn ℝ 1 (H i n) (X i) := by
    intro i
    exact (estimates i).1
  have unitBound : ∀ i n z, z ∈ X i → ‖H i n z‖ ≤ 1 := by
    intro i
    exact (estimates i).2.2.1
  have interiorBound :
      ∀ i, ∀ K : Set E4, IsCompact K → K ⊆ X i →
        ∃ D : ℝ, 0 ≤ D ∧
          ∀ n j z, z ∈ K → ‖fderiv ℝ (H i n) z (e j)‖ ≤ D := by
    intro i
    exact (estimates i).2.2.2
  obtain ⟨r, h, hmono, hr, href⟩ :=
    common_refinement_of_the_bounded_ratios X H
      ho regular unitBound interiorBound
  refine ⟨r, h, hmono, ?_⟩
  intro i
  have original : ∀ n z, z ∈ X i →
      H i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      H i n z * Q i n z = U i n z ∧
      ∀ j, fderiv ℝ (H i n) z (e j) =
        H i n z * matrixRead (B i n j z) - matrixRead (W i n j z) * H i n z :=
    (estimates i).2.1
  refine ⟨regular i, original, ?_⟩
  have group : ∀ n z, z ∈ X i →
      H i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    intro n z hz
    exact (original n z hz).1
  have rows : ∀ n z, z ∈ X i → ∀ j,
      fderiv ℝ (H i n) z (e j) =
        H i n z * matrixRead (B i n j z) - matrixRead (W i n j z) * H i n z := by
    intro n z hz
    exact (original n z hz).2.2
  obtain ⟨hreg, hcont, hlocal⟩ := href i
  exact limit_equations_on_the_refined_window
    (X i) (H i) (h i) (W i) (B i) (p i) (b i)
    r hr (ho i) hreg group rows hcont hlocal (hl i)

end KnotHolonomy.ProofExecution20261113.OriginalAllClassicalGaugeRatiosAndTheirFirstRowsConvergeOnOneRefinement
