import KnotHolonomy.ProofExecution20261113.OriginalTwoClassicalGaugesOfTheSameSamplesCancelThePhysicalRowsBeforeEstimation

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

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalRatiosHaveBoundedFirstRowsOnEveryInteriorCompactSet

/-- Even if the compact set is empty or the cutoff is zero, a finite
prefix admits one nonnegative upper bound. -/
private theorem continuous_prefix_bound
    {X K : Set E4}
    (hK : IsCompact K)
    (hsub : K ⊆ X)
    (F : ℕ → E4 → V)
    (hF : ∀ n, ContinuousOn (F n) X)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n < N, ∀ z ∈ K, ‖F n z‖ ≤ C := by
  have hfinite (i : Fin N) : ∃ c : ℝ, ∀ z ∈ K, ‖F i.val z‖ ≤ c :=
    hK.exists_bound_of_continuousOn ((hF i.val).mono hsub)
  choose c hc using hfinite
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro n hn z hz
  let i : Fin N := ⟨n, hn⟩
  have hi : c i ≤ C := hC (Set.mem_range_self i)
  exact (hc i z hz).trans (hi.trans (le_max_right _ _))

/-- The cutoff concerns just one row. The tail uses the limit on K
and uniform convergence on the original open set. -/
private theorem converging_row_bound
    {X K : Set E4}
    (hK : IsCompact K)
    (hsub : K ⊆ X)
    (F : ℕ → E4 → V)
    (f : E4 → V)
    (hF : ∀ n, ContinuousOn (F n) X)
    (hf : ContinuousOn f X)
    (hlim : TendstoUniformlyOn F f atTop X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n z, z ∈ K → ‖F n z‖ ≤ C := by
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn (hf.mono hsub)
  obtain ⟨N, hN⟩ :=
    (Metric.tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one).exists_forall_of_atTop
  obtain ⟨P, hP, hprefix⟩ := continuous_prefix_bound hK hsub F hF N
  refine ⟨max P (L + 1), hP.trans (le_max_left _ _), ?_⟩
  intro n z hz
  rcases lt_or_ge n N with hn | hn
  · exact (hprefix n hn z hz).trans (le_max_left _ _)
  have hgap : ‖f z - F n z‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (hN n hn z (hsub hz)).le
  calc
    ‖F n z‖ = ‖f z - (f z - F n z)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖f z‖ + ‖f z - F n z‖ := norm_sub_le _ _
    _ ≤ L + 1 := add_le_add (hL z hz) hgap
    _ ≤ max P (L + 1) := le_max_right _ _

/-- Pass to the matrix norm after taking an upper bound over the four
directions. In particular, the cutoff need not be shared by the rows. -/
private theorem simultaneous_matrix_row_bound
    {X K : Set E4}
    (hK : IsCompact K)
    (hsub : K ⊆ X)
    (F : ℕ → Fin 4 → E4 → V)
    (f : Fin 4 → E4 → V)
    (hF : ∀ n j, ContinuousOn (F n j) X)
    (hf : ∀ j, ContinuousOn (f j) X)
    (hlim : ∀ j, TendstoUniformlyOn (fun n => F n j) (f j) atTop X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n j z, z ∈ K → ‖matrixRead (F n j z)‖ ≤ C := by
  obtain ⟨read, _, hread, _, _, _⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hdirection (j : Fin 4) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ n z, z ∈ K → ‖F n j z‖ ≤ c :=
    converging_row_bound hK hsub (fun n => F n j) (f j)
      (fun n => hF n j) (hf j) (hlim j)
  choose c hc hbound using hdirection
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  have hnonneg : 0 ≤ C := (hc 0).trans (hC (Set.mem_range_self 0))
  refine ⟨‖read‖ * C, mul_nonneg read.opNorm_nonneg hnonneg, ?_⟩
  intro n j z hz
  have hj : c j ≤ C := hC (Set.mem_range_self j)
  calc
    ‖matrixRead (F n j z)‖ = ‖read (F n j z)‖ := by rw [hread]
    _ ≤ ‖read‖ * ‖F n j z‖ := read.le_opNorm _
    _ ≤ ‖read‖ * C :=
      mul_le_mul_of_nonneg_left ((hbound j n z hz).trans hj) read.opNorm_nonneg

theorem the_same_aligned_and_coulomb_limits_bound_the_actual_gauge_ratio_and_its_local_first_rows :
  ∀ (X : Set E4) (A W B : ℕ → Fin 4 → E4 → V) (u Q : ℕ → E4 → Matrix2) (w b : Fin 4 → E4 → V),
    let e := S4StereographicMetric.basis
    let H := fun n z => u n z * star (Q n z)
    IsOpen X →
    (∀ n, ContDiffOn ℝ 1 (u n) X ∧ ContDiffOn ℝ 1 (Q n) X) →
    (∀ n z, z ∈ X → u n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Q n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ n j z, z ∈ X →
      fderiv ℝ (u n) z (e j) = u n z * matrixRead (A n j z) - matrixRead (W n j z) * u n z) →
    (∀ n j z, z ∈ X →
      fderiv ℝ (Q n) z (e j) + matrixRead (B n j z) * Q n z = Q n z * matrixRead (A n j z)) →
    (∀ n j, ContinuousOn (W n j) X ∧ ContinuousOn (B n j) X) →
    (∀ j, ContinuousOn (w j) X ∧ ContinuousOn (b j) X ∧
      TendstoUniformlyOn (fun n => W n j) (w j) atTop X ∧
      TendstoUniformlyOn (fun n => B n j) (b j) atTop X) →
    (∀ n, ContDiffOn ℝ 1 (H n) X) ∧
    (∀ n z, z ∈ X → H n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ‖H n z‖ ≤ 1 ∧ H n z * Q n z = u n z) ∧
    (∀ n j z, z ∈ X → fderiv ℝ (H n) z (e j) =
      H n z * matrixRead (B n j z) - matrixRead (W n j z) * H n z) ∧
    ∀ K : Set E4, IsCompact K → K ⊆ X → ∃ D : ℝ, 0 ≤ D ∧
      ∀ n j z, z ∈ K → ‖fderiv ℝ (H n) z (e j)‖ ≤ D := by
  intro X A W B u Q w b e H hX hregular hgroup hu hQ hcoeff hlimits
  obtain ⟨hH, hvalues, hidentity, hestimate⟩ :=
    the_actual_coulomb_to_aligned_comparison_cancels_the_original_connection_and_controls_each_derivative
      X A W B u Q hX hregular hgroup hu hQ
  refine ⟨hH, hvalues, hidentity, ?_⟩
  intro K hK hsub
  obtain ⟨CW, hCW, hW⟩ :=
    simultaneous_matrix_row_bound hK hsub W w
      (fun n j => (hcoeff n j).1)
      (fun j => (hlimits j).1)
      (fun j => (hlimits j).2.2.1)
  obtain ⟨CB, hCB, hB⟩ :=
    simultaneous_matrix_row_bound hK hsub B b
      (fun n j => (hcoeff n j).2)
      (fun j => (hlimits j).2.1)
      (fun j => (hlimits j).2.2.2)
  refine ⟨2 * (CB + CW), mul_nonneg zero_le_two (add_nonneg hCB hCW), ?_⟩
  intro n j z hz
  calc
    ‖fderiv ℝ (H n) z (e j)‖ ≤
        2 * (‖matrixRead (B n j z)‖ + ‖matrixRead (W n j z)‖) :=
      hestimate n j z (hsub hz)
    _ ≤ 2 * (CB + CW) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (hB n j z hz) (hW n j z hz)) zero_le_two

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalRatiosHaveBoundedFirstRowsOnEveryInteriorCompactSet
