import KnotHolonomy.ProofExecution20261113.OriginalLocallyBoundedMatrixRowsGiveACompactFamilyOnEachPhysicalWindow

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
set_option maxHeartbeats 84000000
open OriginalLocallyBoundedMatrixRowsGiveACompactFamilyOnEachPhysicalWindow
set_option maxHeartbeats 128000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformlyBoundedFirstRowsGiveOneLocallyUniformComparisonOnEveryChosenWindow

universe u

/-- Push the compact exhaustion out of the open subtype. Cofinality for
ambient compact sets is obtained by pulling those sets back first. -/
private theorem ambient_exhaustion
    (U : Set E4) (hU : IsOpen U) :
    ∃ K : ℕ → Set E4,
      (∀ m, IsCompact (K m) ∧ K m ⊆ U) ∧
      ∀ S : Set E4, IsCompact S → S ⊆ U → ∃ m, S ⊆ K m := by
  letI : LocallyCompactSpace ↥U :=
    hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let C := CompactExhaustion.choice U
  let K (m : ℕ) : Set E4 := Subtype.val '' C m
  refine ⟨K, ?_, ?_⟩
  · intro m
    have hc : IsCompact (K m) :=
      (C.isCompact m).image continuous_subtype_val
    refine ⟨hc, ?_⟩
    rintro z ⟨x, _, rfl⟩
    exact x.property
  · intro S hS hSU
    let T : Set ↥U := (Subtype.val : ↥U → E4) ⁻¹' S
    have himage : (Subtype.val : ↥U → E4) '' T = S := by
      apply Set.Subset.antisymm
      · rintro z ⟨x, hx, rfl⟩
        exact hx
      · intro z hz
        exact ⟨⟨z, hSU hz⟩, hz, rfl⟩
    have hT : IsCompact T := by
      apply Subtype.isCompact_iff.mpr
      rw [himage]
      exact hS
    obtain ⟨m, hm⟩ := C.exists_superset_of_isCompact hT
    refine ⟨m, ?_⟩
    exact himage ▸ (show (Subtype.val : ↥U → E4) '' T ⊆ K m from image_mono hm)

/-- Extract once, with the sequence number on the outside of the
dependent product. The compact sets in the coordinates need not agree. -/
private theorem simultaneous_extraction
    {ι : Type u} [Countable ι]
    (K : ι × ℕ → Set E4)
    (F : ∀ p : ι × ℕ, ℕ → (↥(K p) →ᵇ Matrix2))
    (hc : ∀ p, IsCompact (closure (Set.range (F p)))) :
    ∃ (r : ℕ → ℕ) (g : ∀ p, ↥(K p) →ᵇ Matrix2),
      StrictMono r ∧
      ∀ p, Tendsto (fun n => F p (r n)) atTop (𝓝 (g p)) := by
  let A (p : ι × ℕ) := closure (Set.range (F p))
  let Y := ∀ p : ι × ℕ, ↥(K p) →ᵇ Matrix2
  let P : Set Y := {y | ∀ p, y p ∈ A p}
  have hP : IsCompact P :=
    isCompact_pi_infinite (s := A) hc
  let seq (n : ℕ) : Y := fun p => F p n
  have hseq (n : ℕ) : seq n ∈ P := by
    intro p
    exact subset_closure (Set.mem_range_self n)
  obtain ⟨g, _, r, hr, ht⟩ := hP.tendsto_subseq hseq
  refine ⟨r, g, hr, ?_⟩
  intro p
  exact (tendsto_pi_nhds.mp ht) p

/-- Evaluate a coordinate of the product limit, remembering the ambient
sequence which was used to define its restrictions. -/
private theorem evaluation_on_stage
    {K : Set E4}
    (H : ℕ → E4 → Matrix2)
    (F : ℕ → (↥K →ᵇ Matrix2))
    (he : ∀ n z, F n z = H n z)
    (g : ↥K →ᵇ Matrix2)
    (ht : Tendsto F atTop (𝓝 g))
    (x : E4) (hx : x ∈ K) :
    Tendsto (fun n => H n x) atTop (𝓝 (g ⟨x, hx⟩)) := by
  let z : ↥K := ⟨x, hx⟩
  have heval : Tendsto (fun n => F n z) atTop (𝓝 (g z)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const z).continuous.continuousAt.tendsto).comp ht
  have hfun : (fun n => F n z) = (fun n => H n x) := by
    funext n
    exact he n z
  rw [hfun] at heval
  exact heval

/-- A point belongs to at least one stage by cofinality for singletons.
The selected limit agrees with every stage containing that point. -/
private theorem assemble_one_window
    (U : Set E4)
    (K : ℕ → Set E4)
    (hsub : ∀ m, K m ⊆ U)
    (hcofinal : ∀ S : Set E4, IsCompact S → S ⊆ U → ∃ m, S ⊆ K m)
    (H : ℕ → E4 → Matrix2)
    (F : ∀ m, ℕ → (↥(K m) →ᵇ Matrix2))
    (he : ∀ m n z, F m n z = H n z)
    (g : ∀ m, ↥(K m) →ᵇ Matrix2)
    (ht : ∀ m, Tendsto (F m) atTop (𝓝 (g m))) :
    ∃ h : E4 → Matrix2, ∀ S : Set E4, IsCompact S → S ⊆ U →
      TendstoUniformlyOn H h atTop S := by
  classical
  have hpt (m : ℕ) (x : E4) (hx : x ∈ K m) :
      Tendsto (fun n => H n x) atTop (𝓝 (g m ⟨x, hx⟩)) :=
    evaluation_on_stage H (F m) (he m) (g m) (ht m) x hx
  have hex (x : E4) : ∃ v : Matrix2,
      x ∈ U → Tendsto (fun n => H n x) atTop (𝓝 v) := by
    by_cases hx : x ∈ U
    · have hsingleton : ({x} : Set E4) ⊆ U :=
        Set.singleton_subset_iff.mpr hx
      obtain ⟨m, hm⟩ := hcofinal {x} isCompact_singleton hsingleton
      have hxK : x ∈ K m := hm (Set.mem_singleton x)
      exact ⟨g m ⟨x, hxK⟩, fun _ => hpt m x hxK⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose h hh using hex
  have hagree (m : ℕ) (x : E4) (hx : x ∈ K m) :
      h x = g m ⟨x, hx⟩ :=
    tendsto_nhds_unique (hh x (hsub m hx)) (hpt m x hx)
  refine ⟨h, ?_⟩
  intro S hS hSU
  obtain ⟨m, hm⟩ := hcofinal S hS hSU
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hclose : ∀ᶠ n in atTop, dist (F m n) (g m) < ε :=
    Metric.tendsto_nhds.mp (ht m) ε hε
  apply hclose.mono
  intro n hn x hx
  let z : ↥(K m) := ⟨x, hm hx⟩
  calc
    dist (h x) (H n x) = dist (g m z) (F m n z) := by
      rw [he m n z, hagree m x (hm hx)]
    _ ≤ dist (g m) (F m n) :=
      BoundedContinuousFunction.dist_coe_le_dist z
    _ = dist (F m n) (g m) := dist_comm _ _
    _ < ε := hn

/-- Continuity is local, and compact closed balls inside the open window
suffice, including for windows with no global compactness assumption. -/
private theorem continuity_on_window
    (U : Set E4) (hU : IsOpen U)
    (H : ℕ → E4 → Matrix2)
    (hc : ∀ n, ContinuousOn (H n) U)
    (h : E4 → Matrix2)
    (ht : ∀ S : Set E4, IsCompact S → S ⊆ U →
      TendstoUniformlyOn H h atTop S) :
    ContinuousOn h U := by
  intro x hx
  obtain ⟨r, hr, hsub⟩ :
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ U :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hball : TendstoUniformlyOn H h atTop (Metric.closedBall x r) :=
    ht _ (isCompact_closedBall x r) hsub
  have hcont : ContinuousOn h (Metric.closedBall x r) :=
    hball.continuousOn (Eventually.of_forall (fun n => (hc n).mono hsub)).frequently
  have hwithin : ContinuousWithinAt h (Metric.closedBall x r) x :=
    hcont x (Metric.mem_closedBall_self hr.le)
  have hat : ContinuousAt h x :=
    hwithin.continuousAt (Metric.closedBall_mem_nhds x hr)
  exact hat.continuousWithinAt

theorem a_single_subsequence_converges_on_all_the_compact_subsets_of_each_actual_window :
  ∀ {ι : Type u} [Countable ι] (X : ι → Set E4) (H : ι → ℕ → E4 → Matrix2),
    let e := S4StereographicMetric.basis
    (∀ i, IsOpen (X i)) → (∀ i n, ContDiffOn ℝ 1 (H i n) (X i)) →
    (∀ i n z, z ∈ X i → ‖H i n z‖ ≤ 1) →
    (∀ i, ∀ K : Set E4, IsCompact K → K ⊆ X i → ∃ D : ℝ, 0 ≤ D ∧
      ∀ n j z, z ∈ K → ‖fderiv ℝ (H i n) z (e j)‖ ≤ D) →
    ∃ (r : ℕ → ℕ) (h : ι → E4 → Matrix2), StrictMono r ∧
      ∀ i, ContinuousOn (h i) (X i) ∧
        ∀ K : Set E4, IsCompact K → K ⊆ X i →
          TendstoUniformlyOn (fun n => H i (r n)) (h i) atTop K := by
  classical
  intro ι _ X H e hX hd hb hrows
  choose B hB hcofinal using fun i => ambient_exhaustion (X i) (hX i)
  let K (p : ι × ℕ) := B p.1 p.2
  have hstage (p : ι × ℕ) :
      ∃ F : ℕ → (↥(K p) →ᵇ Matrix2),
        (∀ n z, F n z = H p.1 n z) ∧
        IsCompact (closure (Set.range F)) := by
    have hc : IsCompact (K p) := (hB p.1 p.2).1
    have hs : K p ⊆ X p.1 := (hB p.1 p.2).2
    exact the_actual_first_rows_and_uniform_value_bound_give_compactness_on_every_smaller_set
      (X p.1) (H p.1) (hX p.1) (hd p.1) (hb p.1) (hrows p.1) (K p) hc hs
  choose F he hc using hstage
  obtain ⟨r, g, hr, ht⟩ := simultaneous_extraction K F hc
  have hwindow (i : ι) :
      ∃ h : E4 → Matrix2, ∀ S : Set E4, IsCompact S → S ⊆ X i →
        TendstoUniformlyOn (fun n => H i (r n)) h atTop S := by
    exact assemble_one_window (X i) (B i) (fun m => (hB i m).2)
      (hcofinal i) (fun n => H i (r n))
      (fun m n => F (i, m) (r n))
      (fun m n z => he (i, m) (r n) z)
      (fun m => g (i, m)) (fun m => ht (i, m))
  choose h hh using hwindow
  refine ⟨r, h, hr, ?_⟩
  intro i
  refine ⟨?_, hh i⟩
  exact continuity_on_window (X i) (hX i) (fun n => H i (r n))
    (fun n => (hd i (r n)).continuousOn) (h i) (hh i)

end KnotHolonomy.ProofExecution20261113.OriginalUniformlyBoundedFirstRowsGiveOneLocallyUniformComparisonOnEveryChosenWindow
