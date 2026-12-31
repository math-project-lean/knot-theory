import KnotHolonomy.ProofExecution20261113.OriginalEndGraphCoreNativeCutoffsHaveCompactSupportAndExactPhysicalJets
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCutoffWeightedLimit

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000
open Set Filter Function MeasureTheory Manifold
open scoped _root_.Topology Manifold ContDiff ENNReal BigOperators InnerProductSpace Classical
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open DiagonalCutoff ReferenceConnection
open KnotHolonomy.ProofExecution20261113
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
open OriginalEndGraphCoreHasBoundedPhysicalValues (end_graph_core_has_bounded_physical_values)
open OriginalEndGraphCoreNativeCutoffsHaveCompactSupportAndExactPhysicalJets
  (end_graph_core_native_cutoffs_have_compact_support_and_exact_physical_jets)

namespace KnotHolonomy.ProofExecution20261113.OriginalEndGraphCoreIsApproximatedByCompactCoresInBothPhysicalRows

private theorem sq_integrable {P V : Type*} [MeasurableSpace P] [NormedAddCommGroup V]
    {μ : Measure P} {v : P → V} (hv : MemLp v 2 μ) :
    Integrable (fun q => ‖v q‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv

private theorem loss_integrable (K : Representative) (ν : ℝ)
    {V : Type*} [NormedAddCommGroup V] {v : Complement K → V}
    (hv : MemLp v 2 (patchedConeMeasure K ν)) (k : ℕ) :
    Integrable (fun q => nativeCutoffError K (nativeCutoffWidth K k) q ^ 2 * ‖v q‖ ^ 2)
      (patchedConeMeasure K ν) := by
  have hs := nativeCutoffError_contMDiff K (nativeCutoffWidth_pos K k)
    ((nativeCutoffWidth_small K k).trans (innerRadius_lt_outerRadius K)).le
  have hi := sq_integrable hv
  apply hi.mono' ((hs.continuous.pow 2).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards with q
  have hr := nativeCutoffError_range K (nativeCutoffWidth K k) q
  have hsq : nativeCutoffError K (nativeCutoffWidth K k) q ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hr.1 zero_le_one).2 hr.2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (one_mul _)

private theorem loss_limit (K : Representative) (ν : ℝ)
    {V : Type*} [NormedAddCommGroup V] {v : Complement K → V}
    (hv : MemLp v 2 (patchedConeMeasure K ν)) :
    Tendsto (fun k => ∫ q, nativeCutoffError K (nativeCutoffWidth K k) q ^ 2 * ‖v q‖ ^ 2
      ∂patchedConeMeasure K ν) atTop (𝓝 0) :=
  nativeCutoff_weighted_error_tendsto K ν (fun q => ‖v q‖ ^ 2) (sq_integrable hv)

private theorem weighted_energy_limit (K : Representative) (n : ℕ) (hnpos : 0 < n)
    (v : Complement K → ValueRow) (A : ℝ) (hA : ∀ q, ‖v q‖ ≤ A)
    (R : ℕ → Complement K → JetRow)
    (hR : ∀ k, MemLp (R k) 2 (patchedConeMeasure K (n : ℝ)))
    (he : ∀ k q, ‖R k q‖ ^ 2 =
      nativeEnergy K (n : ℝ) 1 (nativeCutoffWidth K k) q * ‖v q‖ ^ 2) :
    Tendsto (fun k => ∫ q, ‖R k q‖ ^ 2 ∂patchedConeMeasure K (n : ℝ)) atTop (𝓝 0) := by
  let μ := patchedConeMeasure K (n : ℝ)
  let energy (k : ℕ) := nativeEnergy K (n : ℝ) 1 (nativeCutoffWidth K k)
  have hν : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hi (k : ℕ) : Integrable (energy k) μ :=
    nativeEnergy_integrable K (nativeCutoffWidth_pos K k) hν 1 (nativeCutoffWidth_small K k)
  have hlim : Tendsto (fun k => (∫ q, energy k q ∂μ) * A ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, zero_mul, energy] using
      ((nativeEnergy_tendsto_zero K hν 1).comp (nativeCutoffWidth_tendsto K)).mul_const (A ^ 2)
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) hlim
  rw [← integral_mul_const]
  apply integral_mono (sq_integrable (hR k)) ((hi k).mul_const _)
  intro q
  change ‖R k q‖ ^ 2 ≤ energy k q * A ^ 2
  rw [he]
  apply mul_le_mul_of_nonneg_left
  · exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hA q))).2 (hA q)
  · exact nativeEnergy_nonneg K (nativeCutoffWidth_pos K k) hν.ne' 1
      (nativeCutoffWidth_small K k) q

private theorem jet_limit (K : Representative) (ν : ℝ)
    (J : Complement K → JetRow) (hJ : MemLp J 2 (patchedConeMeasure K ν))
    (B R : ℕ → Complement K → JetRow)
    (hB : ∀ k, MemLp (B k) 2 (patchedConeMeasure K ν))
    (hR : ∀ k, MemLp (R k) 2 (patchedConeMeasure K ν))
    (hlim : Tendsto (fun k => ∫ q, ‖R k q‖ ^ 2 ∂patchedConeMeasure K ν) atTop (𝓝 0))
    (hbound : ∀ k q, ‖B k q - J q‖ ^ 2 ≤
      2 * (nativeCutoffError K (nativeCutoffWidth K k) q ^ 2 * ‖J q‖ ^ 2 + ‖R k q‖ ^ 2)) :
    Tendsto (fun k => ∫ q, ‖B k q - J q‖ ^ 2 ∂patchedConeMeasure K ν) atTop (𝓝 0) := by
  have hsum := ((loss_limit K ν hJ).add hlim).const_mul (2 : ℝ)
  rw [add_zero, mul_zero] at hsum
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) hsum
  have h₁ := loss_integrable K ν hJ k
  have h₂ := sq_integrable (hR k)
  rw [← integral_add h₁ h₂, ← integral_const_mul]
  exact integral_mono (sq_integrable ((hB k).sub hJ)) ((h₁.add h₂).const_mul _) (hbound k)

private theorem lp_convergence {P V : Type*} [MeasurableSpace P] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure P}
    {v : P → V} {w : ℕ → P → V} (hv : MemLp v 2 μ) (hw : ∀ k, MemLp (w k) 2 μ)
    (hlim : Tendsto (fun k => ∫ q, ‖w k q - v q‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => (hw k).toLp (w k)) atTop (𝓝 (hv.toLp v)) := by
  have he (k : ℕ) :
      ‖(hw k).toLp (w k) - hv.toLp v‖ ^ 2 = ∫ q, ‖w k q - v q‖ ^ 2 ∂μ := by
    rw [← (hw k).toLp_sub hv, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [((hw k).sub hv).coeFn_toLp] with q hq
    rw [hq, real_inner_self_eq_norm_sq]
    rfl
  have hsq : Tendsto (fun k => ‖(hw k).toLp (w k) - hv.toLp v‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) :=
    hlim.congr (fun k => (he k).symm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq

private theorem graph_limit (K : Representative) (n : ℕ)
    (hn : (n : ℝ) ≠ 0) (a : Core K n hn) (b : ℕ → Core K n hn)
    (hv : Tendsto (fun k => ∫ q, ‖valueRead K n (b k).val q - valueRead K n a.val q‖ ^ 2
      ∂patchedConeMeasure K (n : ℝ)) atTop (𝓝 0))
    (hJ : Tendsto (fun k => ∫ q, ‖jetRead K n hn (b k).val q - jetRead K n hn a.val q‖ ^ 2
      ∂patchedConeMeasure K (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k => graphRead K n hn (b k)) atTop (𝓝 (graphRead K n hn a)) := by
  let μ := patchedConeMeasure K (n : ℝ)
  let H := Lp ValueRow 2 μ
  let H₁ := Lp JetRow 2 μ
  have hv' := lp_convergence (w := fun k => valueRead K n (b k).val)
    a.property.2.2.1 (fun k => (b k).property.2.2.1) hv
  have hJ' := lp_convergence (w := fun k => jetRead K n hn (b k).val)
    a.property.2.2.2 (fun k => (b k).property.2.2.2) hJ
  exact ((WithLp.prod_continuous_toLp 2 H H₁).tendsto
    (a.property.2.2.1.toLp (valueRead K n a.val),
      a.property.2.2.2.toLp (jetRead K n hn a.val))).comp (hv'.prodMk_nhds hJ')

private theorem compact_sequence (K : Representative) (n : ℕ) (hnpos : 0 < n)
    (hn : (n : ℝ) ≠ 0) (a : Core K n hn) :
    let μ := patchedConeMeasure K (n : ℝ)
    ∃ b : ℕ → Core K n hn,
      (∀ k q, (b k).val q = nativeCutoff K (nativeCutoffWidth K k) q • a.val q) ∧
      (∀ k, IsCompact (closure {q : Complement K | (b k).val q ≠ 0})) ∧
      (∀ k, HasCompactSupport (valueRead K n (b k).val) ∧
        HasCompactSupport (jetRead K n hn (b k).val)) ∧
      (∀ k q, ‖valueRead K n (b k).val q‖ ≤ ‖valueRead K n a.val q‖) ∧
      Tendsto (fun k => ∫ q, ‖valueRead K n (b k).val q - valueRead K n a.val q‖ ^ 2 ∂μ)
        atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ q, ‖jetRead K n hn (b k).val q - jetRead K n hn a.val q‖ ^ 2 ∂μ)
        atTop (𝓝 0) ∧
      Tendsto (fun k => graphRead K n hn (b k)) atTop (𝓝 (graphRead K n hn a)) := by
  intro μ
  let v := valueRead K n a.val
  let J := jetRead K n hn a.val
  let L := nativeCutoffWidth K
  let χ (k : ℕ) := nativeCutoff K (L k)
  let d (k : ℕ) (q : Complement K) : ValueRow := WithLp.toLp 2 (fun i =>
    mfderiv (𝓡 3) 𝓘(ℝ,ℝ) (χ k) q (patchedConeFrame K (n : ℝ) 1 q i))
  let R (k : ℕ) (q : Complement K) : JetRow := WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
    d k q ij.1 * v q ij.2)
  have hm := end_graph_core_native_cutoffs_have_compact_support_and_exact_physical_jets
    K n hnpos hn a
  let b (k : ℕ) : Core K n hn :=
    ⟨fun q => χ k q • a.val q, (hm k).1, (hm k).2.1, (hm k).2.2.1, (hm k).2.2.2.1⟩
  have hdata (k : ℕ) :
      IsCompact (closure {q : Complement K | (b k).val q ≠ 0}) ∧
      HasCompactSupport (valueRead K n (b k).val) ∧
      HasCompactSupport (jetRead K n hn (b k).val) ∧
      MemLp (R k) 2 μ ∧
      (∀ q, ‖R k q‖ ^ 2 = nativeEnergy K (n : ℝ) 1 (L k) q * ‖v q‖ ^ 2) ∧
      (∀ q, ‖valueRead K n (b k).val q‖ ≤ ‖v q‖) ∧
      (∀ q, ‖valueRead K n (b k).val q - v q‖ ^ 2 =
          nativeCutoffError K (L k) q ^ 2 * ‖v q‖ ^ 2 ∧
        ‖jetRead K n hn (b k).val q - J q‖ ^ 2 ≤
          2 * (nativeCutoffError K (L k) q ^ 2 * ‖J q‖ ^ 2 + ‖R k q‖ ^ 2)) := by
    obtain ⟨_, _, _, _, hc, hv, hj, _, _, hr, he, hbound, _, herr, _⟩ := hm k
    refine ⟨hc, hv, hj, hr, he, hbound, fun q => ⟨(herr q).1, ?_⟩⟩
    have heq : ‖R k q‖ ^ 2 = nativeEnergy K (n : ℝ) 1 (L k) q * ‖v q‖ ^ 2 := he q
    rw [heq]
    exact (herr q).2
  have hR (k : ℕ) : MemLp (R k) 2 μ := (hdata k).2.2.2.1
  obtain ⟨A, _, hA⟩ := end_graph_core_has_bounded_physical_values K n hnpos hn a
  have hlim := weighted_energy_limit K n hnpos v A hA R hR
    (fun k => (hdata k).2.2.2.2.1)
  have hv : Tendsto (fun k => ∫ q, ‖valueRead K n (b k).val q - v q‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    apply (loss_limit K (n : ℝ) a.property.2.2.1).congr
    intro k
    exact integral_congr_ae (Eventually.of_forall fun q =>
      ((hdata k).2.2.2.2.2.2 q).1.symm)
  have hJ := jet_limit K (n : ℝ) J a.property.2.2.2
    (fun k => jetRead K n hn (b k).val) R (fun k => (b k).property.2.2.2) hR hlim
    (fun k q => ((hdata k).2.2.2.2.2.2 q).2)
  exact ⟨b, fun _ _ => rfl, fun k => (hdata k).1,
    fun k => ⟨(hdata k).2.1, (hdata k).2.2.1⟩,
    fun k => (hdata k).2.2.2.2.2.1, hv, hJ, graph_limit K n hn a b hv hJ⟩

private theorem compact_span (K : Representative) (n : ℕ) (hnpos : 0 < n)
    (hn : (n : ℝ) ≠ 0) :
    let C := {a : Core K n hn | IsCompact (closure {q : Complement K | a.val q ≠ 0})}
    let G := graphRead K n hn
    (Submodule.span ℝ (G '' C)).topologicalClosure = closedGraph K n hn := by
  intro C G
  let X := Submodule.span ℝ (G '' C)
  let Y := Submodule.span ℝ (range G)
  change X.topologicalClosure = Y.topologicalClosure
  have hXY : X ≤ Y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, _, rfl⟩
    exact Submodule.subset_span (mem_range_self a)
  have hYX : Y ≤ X.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, _, hc, _, _, _, _, hlim⟩ := compact_sequence K n hnpos hn a
    have hb (k : ℕ) : G (b k) ∈ X :=
      Submodule.subset_span (show G (b k) ∈ G '' C from ⟨b k, hc k, rfl⟩)
    exact (Submodule.isClosed_topologicalClosure X).mem_of_tendsto hlim
      (Eventually.of_forall fun k => Submodule.le_topologicalClosure X (hb k))
  exact le_antisymm
    (Submodule.topologicalClosure_minimal X (hXY.trans (Submodule.le_topologicalClosure Y))
      (Submodule.isClosed_topologicalClosure Y))
    (Submodule.topologicalClosure_minimal Y hYX (Submodule.isClosed_topologicalClosure X))

private theorem compact_family (K : Representative) (n : ℕ) (hnpos : 0 < n)
    (hn : (n : ℝ) ≠ 0) :
    ∀ (m : ℕ) (a : Fin m → Core K n hn),
      ∃ b : ℕ → Fin m → Core K n hn,
        (∀ k i q, (b k i).val q = nativeCutoff K (nativeCutoffWidth K k) q • (a i).val q) ∧
        (∀ k i, IsCompact (closure {q : Complement K | (b k i).val q ≠ 0})) ∧
        (∀ k, ∃ S : Set (Complement K), IsCompact S ∧
          ∀ i q, q ∉ S → (b k i).val q = 0 ∧
            valueRead K n (b k i).val q = 0 ∧ jetRead K n hn (b k i).val q = 0) ∧
        (∀ (l : ℕ) (p : Fin l → Complement K),
          ∀ᶠ k in atTop, ∀ i j, (b k i).val (p j) = (a i).val (p j)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i,
          dist (graphRead K n hn (b k i)) (graphRead K n hn (a i)) < ε) ∧
        ∀ c : Fin m → ℝ,
          Tendsto (fun k => ∑ i, c i • graphRead K n hn (b k i)) atTop
            (𝓝 (∑ i, c i • graphRead K n hn (a i))) := by
  intro m a
  choose B hB using (fun i => compact_sequence K n hnpos hn (a i))
  have he (i : Fin m) := (hB i).1
  have hc (i : Fin m) := (hB i).2.1
  have hs (i : Fin m) := (hB i).2.2.1
  have hlim (i : Fin m) := (hB i).2.2.2.2.2.2
  refine ⟨fun k i => B i k, fun k i => he i k, fun k i => hc i k, ?_, ?_, ?_, ?_⟩
  · intro k
    let S (i : Fin m) : Set (Complement K) :=
      closure {q : Complement K | (B i k).val q ≠ 0} ∪
        tsupport (valueRead K n (B i k).val) ∪ tsupport (jetRead K n hn (B i k).val)
    have hS (i : Fin m) : IsCompact (S i) :=
      ((hc i k).union (hs i k).1).union (hs i k).2
    refine ⟨⋃ i, S i, isCompact_iUnion hS, ?_⟩
    intro i q hq
    have hi : q ∉ S i := fun h => hq (mem_iUnion.mpr ⟨i, h⟩)
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      exact hi (Or.inl (Or.inl (subset_closure h)))
    · by_contra h
      exact hi (Or.inl (Or.inr (subset_closure h)))
    · by_contra h
      exact hi (Or.inr (subset_closure h))
  · intro l p
    have hp : ∀ᶠ k in atTop, ∀ j, nativeCutoff K (nativeCutoffWidth K k) (p j) = 1 :=
      Filter.eventually_all.mpr fun j =>
        (nativeCutoffWidth_tendsto K).eventually (nativeCutoff_eventually_one K (p j))
    filter_upwards [hp] with k hk
    intro i j
    rw [he i k, hk j, one_smul]
  · intro ε hε
    exact Filter.eventually_all.mpr fun i => (Metric.tendsto_nhds.mp (hlim i)) ε hε
  · intro c
    exact tendsto_finsetSum Finset.univ (fun i _ => (hlim i).const_smul (c i))

/-- The native widths simultaneously approximate each member of a finite family.
Consequently the compact forms generate the same closed physical graph. -/
theorem end_graph_core_is_approximated_by_compact_cores_in_both_physical_rows :
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let μ := patchedConeMeasure K (n : ℝ)
    (∀ a : Core K n hn,
      ∃ b : ℕ → Core K n hn,
        (∀ k q, (b k).val q = nativeCutoff K (nativeCutoffWidth K k) q • a.val q) ∧
        (∀ k, IsCompact (closure {q : Complement K | (b k).val q ≠ 0})) ∧
        (∀ k, HasCompactSupport (valueRead K n (b k).val) ∧
          HasCompactSupport (jetRead K n hn (b k).val)) ∧
        (∀ k q, ‖valueRead K n (b k).val q‖ ≤ ‖valueRead K n a.val q‖) ∧
        Tendsto (fun k => ∫ q, ‖valueRead K n (b k).val q - valueRead K n a.val q‖ ^ 2 ∂μ)
          atTop (𝓝 0) ∧
        Tendsto (fun k => ∫ q, ‖jetRead K n hn (b k).val q - jetRead K n hn a.val q‖ ^ 2 ∂μ)
          atTop (𝓝 0) ∧
        Tendsto (fun k => graphRead K n hn (b k)) atTop (𝓝 (graphRead K n hn a))) ∧
    (let C := {a : Core K n hn | IsCompact (closure {q : Complement K | a.val q ≠ 0})}
     let G := graphRead K n hn
     (Submodule.span ℝ (G '' C)).topologicalClosure = closedGraph K n hn) ∧
    ∀ (m : ℕ) (a : Fin m → Core K n hn),
      ∃ b : ℕ → Fin m → Core K n hn,
        (∀ k i q, (b k i).val q = nativeCutoff K (nativeCutoffWidth K k) q • (a i).val q) ∧
        (∀ k i, IsCompact (closure {q : Complement K | (b k i).val q ≠ 0})) ∧
        (∀ k, ∃ S : Set (Complement K), IsCompact S ∧
          ∀ i q, q ∉ S → (b k i).val q = 0 ∧
            valueRead K n (b k i).val q = 0 ∧ jetRead K n hn (b k i).val q = 0) ∧
        (∀ (l : ℕ) (p : Fin l → Complement K),
          ∀ᶠ k in atTop, ∀ i j, (b k i).val (p j) = (a i).val (p j)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i,
          dist (graphRead K n hn (b k i)) (graphRead K n hn (a i)) < ε) ∧
        ∀ c : Fin m → ℝ,
          Tendsto (fun k => ∑ i, c i • graphRead K n hn (b k i)) atTop
            (𝓝 (∑ i, c i • graphRead K n hn (a i))) := by
  intro K n hnpos hn μ
  exact ⟨compact_sequence K n hnpos hn, compact_span K n hnpos hn,
    compact_family K n hnpos hn⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndGraphCoreIsApproximatedByCompactCoresInBothPhysicalRows
