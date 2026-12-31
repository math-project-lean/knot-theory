import KnotHolonomy.ProofExecution20261113.OriginalAllClassicalGaugeRatiosAndTheirFirstRowsConvergeOnOneRefinement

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
open OriginalAllClassicalGaugeRatiosAndTheirFirstRowsConvergeOnOneRefinement

namespace KnotHolonomy.ProofExecution20261113.OriginalACommonSubsequenceForAllLocalGaugeRatiosWithTheirActualDifferentStartingTimes

universe u

/-- The zero extension of the index repeats the first sample.  It still
eventually reaches every tail, even though it need not be strictly increasing. -/
private theorem delayed_row_limits
    (X : Set E4) (d : ℕ)
    (W B : ℕ → Fin 4 → E4 → V)
    (p b : Fin 4 → E4 → V)
    (hl : ∀ j, ContinuousOn (p j) X ∧ ContinuousOn (b j) X ∧
      TendstoUniformlyOn (fun n => W n j) (p j) atTop X ∧
      TendstoUniformlyOn (fun n => B n j) (b j) atTop X) :
    ∀ j, ContinuousOn (p j) X ∧ ContinuousOn (b j) X ∧
      TendstoUniformlyOn (fun n => W (n - d) j) (p j) atTop X ∧
      TendstoUniformlyOn (fun n => B (n - d) j) (b j) atTop X := by
  have htail : Tendsto (fun n : ℕ => n - d) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro k
    filter_upwards [eventually_ge_atTop (d + k)] with n hn
    change k ≤ n - d
    omega
  intro j
  obtain ⟨hp, hb, hwlim, hblim⟩ := hl j
  exact ⟨hp, hb,
    hwlim.seq_tendstoUniformlyOn (fun n => n - d) htail,
    hblim.seq_tendstoUniformlyOn (fun n => n - d) htail⟩

/-- Shifting the input of the refinement puts every output beyond the
starting time.  Subtraction there recovers the exact local index. -/
private theorem local_sample_times
    (d : ℕ) (r ρ : ℕ → ℕ)
    (hr : StrictMono r) (hρ : StrictMono ρ) :
    let t := fun n => ρ (d + n)
    let s := fun n => r (t n) - d
    StrictMono t ∧ StrictMono s ∧
      ∀ n, d + s n = r (t n) := by
  intro t s
  have ht : StrictMono t := by
    intro m n hmn
    exact hρ (Nat.add_lt_add_left hmn d)
  have hglobal : StrictMono (fun n => r (t n)) :=
    hr.comp ht
  have lower : ∀ n, d ≤ r (t n) := by
    intro n
    have h₁ : d + n ≤ ρ (d + n) := hρ.id_le (d + n)
    have h₂ : ρ (d + n) ≤ r (ρ (d + n)) := hr.id_le (ρ (d + n))
    change d ≤ r (ρ (d + n))
    omega
  have recover : ∀ n, d + s n = r (t n) := by
    intro n
    exact Nat.add_sub_of_le (lower n)
  have hs : StrictMono s := by
    intro m n hmn
    have hlt : r (t m) < r (t n) := hglobal hmn
    rw [← recover m, ← recover n] at hlt
    omega
  exact ⟨ht, hs, recover⟩

/-- Both limits are taken along exactly the same further subsequence.
The functions fed to the derivative have only been reindexed in time. -/
private theorem refined_compact_limits
    (X : Set E4)
    (F : ℕ → E4 → Matrix2) (h : E4 → Matrix2)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (hl : ∀ K : Set E4, IsCompact K → K ⊆ X →
      TendstoUniformlyOn F h atTop K ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (F n)) (fderiv ℝ h) atTop K) :
    ∀ K : Set E4, IsCompact K → K ⊆ X →
      TendstoUniformlyOn (fun n => F (t n)) h atTop K ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (F (t n))) (fderiv ℝ h) atTop K := by
  have htail : Tendsto t atTop atTop := ht.tendsto_atTop
  intro K hK hsub
  obtain ⟨hval, hderiv⟩ := hl K hK hsub
  exact ⟨hval.seq_tendstoUniformlyOn t htail,
    hderiv.seq_tendstoUniformlyOn t htail⟩

private theorem cauchy_on_singletons
    (X : Set E4)
    (G : ℕ → E4 → Matrix2) (h : E4 → Matrix2)
    (hl : ∀ K : Set E4, IsCompact K → K ⊆ X →
      TendstoUniformlyOn G h atTop K) :
    ∀ z ∈ X, CauchySeq (fun n => G n z) := by
  intro z hz
  have hsub : ({z} : Set E4) ⊆ X :=
    Set.singleton_subset_iff.mpr hz
  have hsingle := hl {z} isCompact_singleton hsub
  have hpoint : Tendsto (fun n => G n z) atTop (𝓝 (h z)) :=
    hsingle.tendsto_at (Set.mem_singleton z)
  exact hpoint.cauchySeq

/-- Work with a single window after the common subsequence and the
further refinement have both been fixed.  No comparison between the
starting times of distinct windows is required. -/
private theorem refine_one_delayed_ratio
    (X : Set E4) (d : ℕ)
    (B : ℕ → Fin 4 → E4 → V)
    (U Q : ℕ → E4 → Matrix2)
    (b : Fin 4 → E4 → V)
    (r ρ : ℕ → ℕ) (hr : StrictMono r) (hρ : StrictMono ρ)
    (h : E4 → Matrix2)
    (hB : ∀ j, TendstoUniformlyOn (fun n => B n j) (b j) atTop X)
    (hcancel : ∀ m z, z ∈ X →
      (U (m - d) z * star (Q (m - d) z)) * Q (m - d) z = U (m - d) z)
    (hl : let F : ℕ → E4 → Matrix2 := fun n z => U (r n - d) z * star (Q (r n - d) z);
          ∀ K : Set E4, IsCompact K → K ⊆ X →
            TendstoUniformlyOn F h atTop K ∧
            TendstoUniformlyOn (fun n => fderiv ℝ (F n)) (fderiv ℝ h) atTop K) :
    let s := fun n => r (ρ (d + n)) - d
    let G := fun n z => U (s n) z * star (Q (s n) z)
    StrictMono s ∧ (∀ n, d + s n = r (ρ (d + n))) ∧
    (∀ j, TendstoUniformlyOn (fun n => B (s n) j) (b j) atTop X) ∧
    (∀ n z, z ∈ X → G n z * Q (s n) z = U (s n) z) ∧
    (∀ z ∈ X, CauchySeq (fun n => G n z)) ∧
    ∀ K : Set E4, IsCompact K → K ⊆ X →
      TendstoUniformlyOn G h atTop K ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (G n)) (fderiv ℝ h) atTop K := by
  intro s G
  let t := fun n => ρ (d + n)
  let F := fun n z => U (r n - d) z * star (Q (r n - d) z)
  obtain ⟨ht, hs, htime⟩ := local_sample_times d r ρ hr hρ
  have hrow : ∀ j, TendstoUniformlyOn (fun n => B (s n) j) (b j) atTop X := by
    intro j
    exact (hB j).seq_tendstoUniformlyOn s hs.tendsto_atTop
  have hratio : ∀ n z, z ∈ X → G n z * Q (s n) z = U (s n) z := by
    intro n z hz
    exact hcancel (r (t n)) z hz
  have hcompact :
      ∀ K : Set E4, IsCompact K → K ⊆ X →
        TendstoUniformlyOn G h atTop K ∧
        TendstoUniformlyOn (fun n => fderiv ℝ (G n)) (fderiv ℝ h) atTop K :=
    refined_compact_limits X F h t ht hl
  have hcauchy : ∀ z ∈ X, CauchySeq (fun n => G n z) :=
    cauchy_on_singletons X G h (fun K hK hsub => (hcompact K hK hsub).1)
  exact ⟨hs, htime, hrow, hratio, hcauchy, hcompact⟩

theorem all_countably_many_shifted_physical_gauge_ratios_converge_on_the_same_subsequence_with_their_own_offsets :
  ∀ {ι : Type u} [Countable ι] (X : ι → Set E4) (d : ι → ℕ)
    (A W B : ι → ℕ → Fin 4 → E4 → V)
    (U Q : ι → ℕ → E4 → Matrix2) (p b : ι → Fin 4 → E4 → V),
    let e := S4StereographicMetric.basis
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
    ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ ρ : ℕ → ℕ, StrictMono ρ →
        StrictMono (r ∘ ρ) ∧ ∀ i,
          let s := fun n => r (ρ (d i + n)) - d i
          let G := fun n z => U i (s n) z * star (Q i (s n) z)
          StrictMono s ∧ (∀ n, d i + s n = r (ρ (d i + n))) ∧
          (∀ j, TendstoUniformlyOn (fun n => B i (s n) j) (b i j) atTop (X i)) ∧
          (∀ n z, z ∈ X i → G n z * Q i (s n) z = U i (s n) z) ∧
          (∀ z ∈ X i, CauchySeq (fun n => G n z)) ∧
          ∃ h : E4 → Matrix2, ContDiffOn ℝ 1 h (X i) ∧
            (∀ z ∈ X i, h z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
              ∀ j, fderiv ℝ h z (e j) =
                h z * matrixRead (b i j z) - matrixRead (p i j z) * h z) ∧
            ∀ K : Set E4, IsCompact K → K ⊆ X i →
              TendstoUniformlyOn G h atTop K ∧
              TendstoUniformlyOn (fun n => fderiv ℝ (G n)) (fderiv ℝ h) atTop K := by
  intro ι hcount X d A W B U Q p b e ho hd hg hu hq hc hl
  -- Use a single index for the physical connection and both gauges.
  let k := fun (i : ι) (n : ℕ) => n - d i
  let A' := fun i n => A i (k i n)
  let W' := fun i n => W i (k i n)
  let B' := fun i n => B i (k i n)
  let U' := fun i n => U i (k i n)
  let Q' := fun i n => Q i (k i n)
  have regular : ∀ i n,
      ContDiffOn ℝ 1 (U' i n) (X i) ∧
      ContDiffOn ℝ 1 (Q' i n) (X i) := by
    intro i n
    exact hd i (k i n)
  have special : ∀ i n z, z ∈ X i →
      U' i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Q' i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    intro i n z hz
    exact hg i (k i n) z hz
  have firstGauge : ∀ i n j z, z ∈ X i →
      fderiv ℝ (U' i n) z (e j) =
        U' i n z * matrixRead (A' i n j z) -
          matrixRead (W' i n j z) * U' i n z := by
    intro i n j z hz
    exact hu i (k i n) j z hz
  have secondGauge : ∀ i n j z, z ∈ X i →
      fderiv ℝ (Q' i n) z (e j) + matrixRead (B' i n j z) * Q' i n z =
        Q' i n z * matrixRead (A' i n j z) := by
    intro i n j z hz
    exact hq i (k i n) j z hz
  have continuousRows : ∀ i n j,
      ContinuousOn (W' i n j) (X i) ∧
      ContinuousOn (B' i n j) (X i) := by
    intro i n j
    exact hc i (k i n) j
  have rowLimits : ∀ i j,
      ContinuousOn (p i j) (X i) ∧ ContinuousOn (b i j) (X i) ∧
      TendstoUniformlyOn (fun n => W' i n j) (p i j) atTop (X i) ∧
      TendstoUniformlyOn (fun n => B' i n j) (b i j) atTop (X i) := by
    intro i
    exact delayed_row_limits (X i) (d i) (W i) (B i) (p i) (b i) (hl i)
  -- The extraction precedes both the choice of ρ and the choice of window.
  obtain ⟨r, h, hr, windows⟩ :=
    the_same_local_gauge_ratios_have_one_subsequence_preserving_all_actual_connection_rows_and_limit_equations
      X A' W' B' U' Q' p b ho regular special firstGauge secondGauge
      continuousRows rowLimits
  refine ⟨r, hr, ?_⟩
  intro ρ hρ
  refine ⟨hr.comp hρ, ?_⟩
  intro i s G
  obtain ⟨_, hsample, hreg, heq, hlim⟩ := windows i
  have cancel : ∀ m z, z ∈ X i →
      (U' i m z * star (Q' i m z)) * Q' i m z = U' i m z := by
    intro m z hz
    exact (hsample m z hz).2.1
  have originalRows :
      ∀ j, TendstoUniformlyOn (fun n => B i n j) (b i j) atTop (X i) := by
    intro j
    exact (hl i j).2.2.2
  obtain ⟨hs, htime, hrows, hratio, hcauchy, hcompact⟩ :=
    refine_one_delayed_ratio (X i) (d i) (B i) (U i) (Q i) (b i)
      r ρ hr hρ (h i) originalRows cancel hlim
  exact ⟨hs, htime, hrows, hratio, hcauchy, h i, hreg, heq, hcompact⟩

end KnotHolonomy.ProofExecution20261113.OriginalACommonSubsequenceForAllLocalGaugeRatiosWithTheirActualDifferentStartingTimes
