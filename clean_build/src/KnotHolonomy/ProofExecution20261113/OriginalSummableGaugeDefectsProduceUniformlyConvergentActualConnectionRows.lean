import KnotHolonomy.ProofExecution20261113.OriginalOrderedGaugeProductsHaveTheActualTransformedDifferenceWithoutLossInTheNumberOfSteps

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
open OriginalOrderedGaugeProductsHaveTheActualTransformedDifferenceWithoutLossInTheNumberOfSteps
set_option maxHeartbeats 84000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSummableGaugeDefectsProduceUniformlyConvergentActualConnectionRows

private theorem continuous_aligned_row
    {X : Set E4}
    {U : E4 → Matrix2}
    {F : E4 → V}
    (v : E4)
    (hX : IsOpen X)
    (hU : ContDiffOn ℝ 1 U X)
    (hF : ContinuousOn F X) :
    ContinuousOn (fun z =>
      (U z * matrixRead (F z) - fderiv ℝ U z v) * star (U z)) X := by
  obtain ⟨read, _, hread, _, _, _⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  obtain ⟨mulR, starR, _, hmul, hstar, _, _⟩ :=
    the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  have hprod {L R : E4 → Matrix2}
      (hL : ContinuousOn L X)
      (hR : ContinuousOn R X) :
      ContinuousOn (fun z => L z * R z) X := by
    have hmap : ContinuousOn (fun z => mulR (L z)) X :=
      mulR.continuous.comp_continuousOn hL
    have heval : ContinuousOn (fun z => mulR (L z) (R z)) X :=
      hmap.clm_apply hR
    simpa only [hmul] using heval
  have hc : ContinuousOn U X :=
    hU.continuousOn
  have hreadF : ContinuousOn (fun z => read (F z)) X :=
    read.continuous.comp_continuousOn hF
  have hmat : ContinuousOn (fun z => matrixRead (F z)) X := by
    simpa only [hread] using hreadF
  have hstarU : ContinuousOn (fun z => starR (U z)) X :=
    starR.continuous.comp_continuousOn hc
  have hadj : ContinuousOn (fun z => star (U z)) X := by
    simpa only [hstar] using hstarU
  have hd : ContinuousOn (fderiv ℝ U) X :=
    hU.continuousOn_fderiv_of_isOpen hX le_rfl
  have hdv : ContinuousOn (fun z => fderiv ℝ U z v) X :=
    hd.clm_apply continuousOn_const
  have hleft : ContinuousOn
      (fun z => U z * matrixRead (F z) - fderiv ℝ U z v) X :=
    (hprod hc hmat).sub hdv
  exact hprod hleft hadj

/-- The same tail controls every point of X.  The choice off X is immaterial
to convergence and continuity on X. -/
private theorem uniform_limit_from_summable_increments
    {X : Set E4}
    (R : ℕ → E4 → Matrix2)
    (d : ℕ → ℝ)
    (hd : Summable d)
    (hc : ∀ n, ContinuousOn (R n) X)
    (hb : ∀ n z, z ∈ X → ‖R n z - R (n+1) z‖ ≤ d n) :
    ∃ G : E4 → Matrix2,
      ContinuousOn G X ∧ TendstoUniformlyOn R G atTop X := by
  classical
  have hdist (z : E4) (hz : z ∈ X) (n : ℕ) :
      dist (R n z) (R n.succ z) ≤ d n := by
    rw [dist_eq_norm]
    exact hb n z hz
  have hex (z : E4) :
      ∃ g : Matrix2, z ∈ X → Tendsto (fun n => R n z) atTop (𝓝 g) := by
    by_cases hz : z ∈ X
    · have hC : CauchySeq (fun n => R n z) :=
        cauchySeq_of_dist_le_of_summable (f := fun n => R n z) d (hdist z hz) hd
      obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hC
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun hx => False.elim (hz hx)⟩
  choose G hG using hex
  have htail (n : ℕ) (z : E4) (hz : z ∈ X) :
      dist (G z) (R n z) ≤ ∑' k, d (n + k) := by
    rw [dist_comm]
    exact dist_le_tsum_of_dist_le_of_tendsto (f := fun m => R m z) d
      (hdist z hz) hd (hG z hz) n
  have hzero : Tendsto (fun n => ∑' k, d (n + k)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add d
  have hunif : TendstoUniformlyOn R G atTop X := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hzero.eventually_lt_const hε] with n hn
    intro z hz
    exact (htail n z hz).trans_lt hn
  have hcont : ContinuousOn G X :=
    hunif.continuousOn (Frequently.of_forall hc)
  exact ⟨G, hcont, hunif⟩

/-- The step returns both the regularity needed at the next index and
the bound for the current increment. -/
private theorem propagate_and_bound
    {X : Set E4}
    (P Y : E4 → Matrix2)
    (A B : Fin 4 → E4 → V)
    (r : ℝ)
    (hX : IsOpen X)
    (hP : ContDiffOn ℝ 1 P X ∧
      ∀ z ∈ X, P z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hY : ContDiffOn ℝ 1 Y X ∧
      ∀ z ∈ X, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ∀ j, ‖fderiv ℝ Y z (S4StereographicMetric.basis j) +
          matrixRead (A j z) * Y z - Y z * matrixRead (B j z)‖ ≤ r) :
    let e := S4StereographicMetric.basis
    let Q := fun z => P z * Y z
    (ContDiffOn ℝ 1 Q X ∧
      ∀ z ∈ X, Q z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    ∀ j z, z ∈ X →
      ‖(P z * matrixRead (A j z) - fderiv ℝ P z (e j)) * star (P z) -
        (Q z * matrixRead (B j z) - fderiv ℝ Q z (e j)) * star (Q z)‖ ≤
          4 * r := by
  intro e Q
  have hunitY : ∀ z ∈ X, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun z hz => (hY.2 z hz).1
  obtain ⟨hQ, huQ, hdiff⟩ :=
    one_classical_unitary_step_changes_the_aligned_connection_by_the_actual_transported_error_with_a_fixed_entrywise_bound
      X P Y A B hX hP.1 hY.1 hP.2 hunitY
  refine ⟨⟨hQ, huQ⟩, ?_⟩
  intro j z hz
  have herr :
      ‖fderiv ℝ Y z (e j) + matrixRead (A j z) * Y z -
        Y z * matrixRead (B j z)‖ ≤ r :=
    (hY.2 z hz).2 j
  exact (hdiff z hz j).2.trans
    (mul_le_mul_of_nonneg_left herr (by norm_num))

/-- The recursive functions are equal on the entire ambient space,
which allows rewriting the function inside the Fréchet derivative. -/
private theorem regular_products_with_increments
    {X : Set E4}
    (A : ℕ → Fin 4 → E4 → V)
    (Y : ℕ → E4 → Matrix2)
    (δ : ℕ → ℝ)
    (hX : IsOpen X)
    (hY : ∀ n, ContDiffOn ℝ 1 (Y n) X ∧
      ∀ z ∈ X, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ∀ j, ‖fderiv ℝ (Y n) z (S4StereographicMetric.basis j) +
          matrixRead (A n j z) * Y n z -
          Y n z * matrixRead (A (n+1) j z)‖ ≤ δ n) :
    let e := S4StereographicMetric.basis
    let row := fun (U : E4 → Matrix2) (F : Fin 4 → E4 → V) (j : Fin 4) (z : E4) =>
      (U z * matrixRead (F j z) - fderiv ℝ U z (e j)) * star (U z)
    ∃ P : ℕ → E4 → Matrix2,
      (∀ z, P 0 z = 1) ∧
      (∀ n z, P (n+1) z = P n z * Y n z) ∧
      (∀ n, ContDiffOn ℝ 1 (P n) X ∧
        ∀ z ∈ X, P n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ n j z, z ∈ X →
        ‖row (P n) (A n) j z - row (P (n+1)) (A (n+1)) j z‖ ≤
          4 * δ n := by
  intro e row
  let P : ℕ → E4 → Matrix2 :=
    Nat.rec (motive := fun _ => E4 → Matrix2)
      (fun _ => 1) (fun n prev z => prev z * Y n z)
  have hzero : P 0 = (fun _ => 1) := rfl
  have hsucc (n : ℕ) :
      P (n+1) = (fun z => P n z * Y n z) := rfl
  let regular := fun U : E4 → Matrix2 =>
    ContDiffOn ℝ 1 U X ∧
      ∀ z ∈ X, U z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
  have hbase : regular (P 0) := by
    rw [hzero]
    refine ⟨contDiffOn_const, ?_⟩
    intro z hz
    exact (Matrix.specialUnitaryGroup (Fin 2) ℂ).one_mem
  have hstep (n : ℕ) (hn : regular (P n)) :
      regular (P (n+1)) ∧
      ∀ j z, z ∈ X →
        ‖row (P n) (A n) j z - row (P (n+1)) (A (n+1)) j z‖ ≤
          4 * δ n := by
    rw [hsucc n]
    exact propagate_and_bound
      (P n) (Y n) (A n) (A (n+1)) (δ n) hX hn (hY n)
  have hreg (n : ℕ) : regular (P n) := by
    induction n with
    | zero => exact hbase
    | succ n ih => exact (hstep n ih).1
  refine ⟨P, ?_, ?_, hreg, ?_⟩
  · intro z
    exact congrFun hzero z
  · intro n z
    exact congrFun (hsucc n) z
  · intro n
    exact (hstep n (hreg n)).2

theorem the_ordered_products_of_the_same_successive_gauge_comparisons_align_every_connection_row_uniformly :
  ∀ (X : Set E4) (A : ℕ → Fin 4 → E4 → V) (Y : ℕ → E4 → Matrix2) (δ : ℕ → ℝ),
    let e := S4StereographicMetric.basis
    let row := fun (U : E4 → Matrix2) (F : Fin 4 → E4 → V) (j : Fin 4) (z : E4) =>
      (U z * matrixRead (F j z) - fderiv ℝ U z (e j)) * star (U z)
    IsOpen X → Summable δ → (∀ n, 0 ≤ δ n) →
    (∀ n j, ContinuousOn (A n j) X) →
    (∀ n, ContDiffOn ℝ 1 (Y n) X ∧
      ∀ z ∈ X, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ∀ j, ‖fderiv ℝ (Y n) z (e j) + matrixRead (A n j z) * Y n z -
          Y n z * matrixRead (A (n+1) j z)‖ ≤ δ n) →
    ∃ (P : ℕ → E4 → Matrix2) (G : Fin 4 → E4 → Matrix2),
      (∀ z, P 0 z = 1) ∧ (∀ n z, P (n+1) z = P n z * Y n z) ∧
      (∀ n, ContDiffOn ℝ 1 (P n) X ∧ ∀ z ∈ X, P n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ n j z, z ∈ X →
        ‖row (P n) (A n) j z - row (P (n+1)) (A (n+1)) j z‖ ≤ 4 * δ n) ∧
      ∀ j, ContinuousOn (G j) X ∧
        TendstoUniformlyOn (fun n => row (P n) (A n) j) (G j) atTop X := by
  intro X A Y δ e row hX hδ _hnonneg hA hY
  obtain ⟨P, hzero, hsucc, hregular, hinc⟩ :=
    regular_products_with_increments A Y δ hX hY
  let d : ℕ → ℝ := fun n => 4 * δ n
  have hd : Summable d :=
    hδ.mul_left 4
  let R : Fin 4 → ℕ → E4 → Matrix2 :=
    fun j n => row (P n) (A n) j
  have hcontinuous (j : Fin 4) (n : ℕ) :
      ContinuousOn (R j n) X := by
    have hP : ContDiffOn ℝ 1 (P n) X :=
      (hregular n).1
    have hF : ContinuousOn (A n j) X :=
      hA n j
    exact continuous_aligned_row (e j) hX hP hF
  have hbound (j : Fin 4) (n : ℕ) (z : E4) (hz : z ∈ X) :
      ‖R j n z - R j (n+1) z‖ ≤ d n :=
    hinc n j z hz
  have hlimit (j : Fin 4) :
      ∃ g : E4 → Matrix2,
        ContinuousOn g X ∧ TendstoUniformlyOn (R j) g atTop X :=
    uniform_limit_from_summable_increments
      (R j) d hd (hcontinuous j) (hbound j)
  choose G hG using hlimit
  exact ⟨P, G, hzero, hsucc, hregular, hinc, hG⟩

end KnotHolonomy.ProofExecution20261113.OriginalSummableGaugeDefectsProduceUniformlyConvergentActualConnectionRows
