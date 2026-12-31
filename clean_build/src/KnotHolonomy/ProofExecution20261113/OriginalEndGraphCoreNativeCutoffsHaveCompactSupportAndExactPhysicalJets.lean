import KnotHolonomy.ProofExecution20261113.OriginalEndBoundedScalarCurlHasItsActualAxisGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalEndGraphCoreHasBoundedPhysicalValues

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
open OriginalEndScalarCutoffHasItsActualSpatialGraphRows
  (the_same_original_end_scalar_cutoff_has_its_actual_spatial_graph_rows)
open private differential_read_continuous outer outer_norm_le continuous_outer from
  KnotHolonomy.ProofExecution20261113.OriginalEndScalarCutoffHasItsActualSpatialGraphRows
open private physicalDifferential cutoff_energy_eq nativeCutoff_compact cutoff_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalEndBoundedScalarCurlHasItsActualAxisGreenPairing

namespace KnotHolonomy.ProofExecution20261113.OriginalEndGraphCoreNativeCutoffsHaveCompactSupportAndExactPhysicalJets

private abbrev cutoffAt (K : Representative) (j : ℕ) :=
  nativeCutoff K (nativeCutoffWidth K j)

private theorem inner_cutoff_radius_le (K : Representative) (j : ℕ) :
    Real.exp (-2 * nativeCutoffWidth K j) ≤ tubeRadius K := by
  have hw := nativeCutoffWidth_pos K j
  exact (Real.exp_le_exp.mpr (by linarith)).trans
    (((nativeCutoffWidth_small K j).trans (innerRadius_lt_outerRadius K)).trans
      (outerRadius_lt_tubeRadius K)).le

private theorem covered_point_in_inner (K : Representative) (n j : ℕ)
    (s : Circle) (x : ℝ × E2)
    (hx : x.2 ∈ Metric.ball (0 : E2) (Real.exp (-2 * nativeCutoffWidth K j)))
    (hne : x.2 ≠ 0) :
    ∃ hq : tubeMap K (tubeSourceCover n (tubeLongitudeCover s x)) ∉ range K,
      cutoffAt K j ⟨tubeMap K (tubeSourceCover n (tubeLongitudeCover s x)), hq⟩ = 0 := by
  let u := tubeSourceCover n (tubeLongitudeCover s x)
  have hCov : ‖u.2‖ < Real.exp (-2 * nativeCutoffWidth K j) := by
    change ‖NormalCone.coverMap n x.2‖ < _
    rw [NormalCone.coverMap_norm]
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hDom : u ∈ (tubeDomainOpen K : Set _) :=
    hCov.trans_le (inner_cutoff_radius_le K j)
  have hq : tubeMap K u ∉ range K := by
    rintro ⟨s', hs'⟩
    have hZero : (s', (0 : E2)) ∈ (tubeDomainOpen K : Set _) := by
      change ‖(0 : E2)‖ < tubeRadius K
      rw [norm_zero]
      exact tubeRadius_pos K
    have he : tubeMap K u = tubeMap K (s', 0) := by rw [tubeMap_zero, hs']
    have hv := congrArg Prod.snd (tubeMap_injOn K hDom hZero he)
    exact NormalCone.coverMap_ne_zero n hne hv
  refine ⟨hq, nativeCutoff_eq_zero_inner K (nativeCutoffWidth_pos K j)
    (inner_cutoff_radius_le K j) ?_⟩
  exact ⟨u, hCov, rfl⟩

private theorem cutoff_smul_memLp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Representative) (ν : ℝ) {v : Complement K → V}
    (hv : MemLp v 2 (patchedConeMeasure K ν)) (j : ℕ) :
    MemLp (fun q => cutoffAt K j q • v q) 2 (patchedConeMeasure K ν) := by
  refine hv.of_le ((cutoff_smooth K j).continuous.aestronglyMeasurable.smul
    hv.aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
  have hr := nativeCutoff_range K (nativeCutoffWidth K j) q
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hr.2 (norm_nonneg (v q))


private def truncateForm (K : Representative) (a : Covector K) (j : ℕ) : Covector K :=
  fun q => cutoffAt K j q • a q

private theorem zero_lift (K : Representative) (n j : ℕ) (a : Covector K) :
    axisLift K n (truncateForm K a j) := by
  let E := ℝ × E2
  let Φ := fun (s : Circle) (x : E) =>
    tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
  intro s
  let r := Real.exp (-2 * nativeCutoffWidth K j)
  refine ⟨r, Real.exp_pos _, inner_cutoff_radius_le K j, ?_⟩
  refine ⟨fun _ => (0 : E →L[ℝ] ℝ), contDiffOn_const, fun _ _ _ _ => rfl, ?_⟩
  intro x hx hne
  obtain ⟨hq, hzero⟩ := covered_point_in_inner K n j s x hx.2 hne
  refine ⟨hq, ?_⟩
  intro v
  have hb : truncateForm K a j ⟨Φ s x, hq⟩ = 0 := by
    change cutoffAt K j ⟨Φ s x, hq⟩ • a ⟨Φ s x, hq⟩ = 0
    rw [hzero, zero_smul]
  change (0 : ℝ) = truncateForm K a j ⟨Φ s x, hq⟩ _
  simp only [hb, _root_.zero_apply]

private theorem inner_zero_germ (K : Representative) (j : ℕ) (q : Complement K)
    (hq : q ∈ complementTubeBall K (Real.exp (-2 * nativeCutoffWidth K j))) :
    ∀ᶠ y in 𝓝 q, cutoffAt K j y = 0 := by
  have hr := inner_cutoff_radius_le K j
  filter_upwards [(complementTubeBall_isOpen K hr).mem_nhds hq] with y hy
  exact nativeCutoff_eq_zero_inner K (nativeCutoffWidth_pos K j) hr hy

private def derivativeRow (K : Representative) (n j : ℕ) :=
  physicalDifferential K n (cutoffAt K j)

private theorem derivative_memLp (K : Representative) (n : ℕ) (hnpos : 0 < n)
    (hn : (n : ℝ) ≠ 0) (j : ℕ) :
    MemLp (derivativeRow K n j) 2 (patchedConeMeasure K (n : ℝ)) := by
  have hν : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hc : Continuous (derivativeRow K n j) :=
    differential_read_continuous n hn (cutoffAt K j) (cutoff_smooth K j)
  have he (q : Complement K) :
      ‖derivativeRow K n j q‖ ^ 2 = nativeEnergy K (n : ℝ) 1 (nativeCutoffWidth K j) q :=
    cutoff_energy_eq K n hn _ q
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  simp only [he]
  exact nativeEnergy_integrable K (nativeCutoffWidth_pos K j) hν 1 (nativeCutoffWidth_small K j)

private def correction (K : Representative) (n j : ℕ) (v : Complement K → ValueRow)
    (q : Complement K) : JetRow :=
  outer (derivativeRow K n j q) (v q)

private theorem correction_memLp (K : Representative) (n : ℕ) (hnpos : 0 < n)
    (hn : (n : ℝ) ≠ 0) (j : ℕ) (v : Complement K → ValueRow)
    (hv : MemLp v 2 (patchedConeMeasure K (n : ℝ))) (A : ℝ)
    (hA : ∀ q, ‖v q‖ ≤ A) :
    MemLp (correction K n j v) 2 (patchedConeMeasure K (n : ℝ)) := by
  have hd := derivative_memLp K n hnpos hn j
  have hMeas : AEStronglyMeasurable (correction K n j v) (patchedConeMeasure K (n : ℝ)) :=
    Continuous.comp_aestronglyMeasurable₂ (g := outer) (f := derivativeRow K n j) (f' := v)
      continuous_outer hd.aestronglyMeasurable hv.aestronglyMeasurable
  apply hd.of_le_mul (c := A) hMeas
  exact Eventually.of_forall fun q =>
    (outer_norm_le (derivativeRow K n j q) (v q)).trans
      ((mul_le_mul_of_nonneg_left (hA q) (norm_nonneg _)).trans_eq (mul_comm _ _))

private theorem outer_square (u v : ValueRow) :
    ‖outer u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (u i * v j) ^ 2 = u i ^ 2 * v j ^ 2
  exact mul_pow _ _ 2

private theorem correction_square (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (j : ℕ) (v : Complement K → ValueRow) (q : Complement K) :
    ‖correction K n j v q‖ ^ 2 =
      nativeEnergy K (n : ℝ) 1 (nativeCutoffWidth K j) q * ‖v q‖ ^ 2 := by
  rw [correction, outer_square]
  exact congrArg (fun t : ℝ => t * ‖v q‖ ^ 2)
    (cutoff_energy_eq K n hn (nativeCutoffWidth K j) q)

private theorem common_exterior (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (b : Covector K) (j : ℕ)
    (hzero : ∀ q ∈ complementTubeBall K (Real.exp (-2 * nativeCutoffWidth K j)),
      b q = 0 ∧ valueRead K n b q = 0 ∧ jetRead K n hn b q = 0) :
    closure {q : Complement K | b q ≠ 0} ∪
      tsupport (valueRead K n b) ∪ tsupport (jetRead K n hn b) ⊆
      (complementTubeBall K (Real.exp (-2 * nativeCutoffWidth K j)))ᶜ := by
  have hc := (complementTubeBall_isOpen K (inner_cutoff_radius_le K j)).isClosed_compl
  refine union_subset (union_subset ?_ ?_) ?_
  · apply closure_minimal _ hc
    exact fun q hq h => hq (hzero q h).1
  · apply closure_minimal _ hc
    exact fun q hq h => hq (hzero q h).2.1
  · apply closure_minimal _ hc
    exact fun q hq h => hq (hzero q h).2.2

private theorem row_contraction (K : Representative) (k : ℕ)
    (v : Complement K → ValueRow) (q : Complement K) :
    ‖cutoffAt K k q • v q‖ ≤ ‖v q‖ := by
  have h := nativeCutoff_range K (nativeCutoffWidth K k) q
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact (mul_le_mul_of_nonneg_right h.2 (norm_nonneg (v q))).trans_eq (one_mul _)

private theorem truncated_memLp (K : Representative) (n : ℕ)
    (hn : (n : ℝ) ≠ 0) (a : Core K n hn) (k : ℕ)
    (b : Covector K)
    (hv : ∀ q, valueRead K n b q = cutoffAt K k q • valueRead K n a.val q)
    (hJ : ∀ q, jetRead K n hn b q = cutoffAt K k q • jetRead K n hn a.val q +
      correction K n k (valueRead K n a.val) q)
    (hR : MemLp (correction K n k (valueRead K n a.val)) 2
      (patchedConeMeasure K (n : ℝ))) :
    MemLp (valueRead K n b) 2 (patchedConeMeasure K (n : ℝ)) ∧
    MemLp (jetRead K n hn b) 2 (patchedConeMeasure K (n : ℝ)) := by
  have hv' := cutoff_smul_memLp K (n : ℝ) a.property.2.2.1 k
  have hJ' := cutoff_smul_memLp K (n : ℝ) a.property.2.2.2 k
  exact ⟨(memLp_congr_ae (Eventually.of_forall hv)).2 hv',
    (memLp_congr_ae (Eventually.of_forall hJ)).2 (hJ'.add hR)⟩

private theorem cutoff_difference_sq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (t : ℝ) (v : V) :
    ‖t • v - v‖ ^ 2 = (1 - t) ^ 2 * ‖v‖ ^ 2 := by
  have he : v - t • v = (1 - t) • v := by rw [sub_smul, one_smul]
  rw [norm_sub_rev, he, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem norm_square_split (u w : JetRow) :
    ‖u + w‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  calc
    _ ≤ (‖u‖ + ‖w‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_add_le _ _)
    _ ≤ _ := by nlinarith [sq_nonneg (‖u‖ - ‖w‖)]

private theorem cutoff_errors (K : Representative) (n : ℕ)
    (hn : (n : ℝ) ≠ 0) (a : Core K n hn) (k : ℕ)
    (b : Covector K)
    (hv : ∀ q, valueRead K n b q = cutoffAt K k q • valueRead K n a.val q)
    (hJ : ∀ q, jetRead K n hn b q = cutoffAt K k q • jetRead K n hn a.val q +
      correction K n k (valueRead K n a.val) q) :
    let L := nativeCutoffWidth K k
    let v := valueRead K n a.val
    let J := jetRead K n hn a.val
    ∀ q, ‖valueRead K n b q - v q‖ ^ 2 =
        nativeCutoffError K L q ^ 2 * ‖v q‖ ^ 2 ∧
      ‖jetRead K n hn b q - J q‖ ^ 2 ≤
        2 * (nativeCutoffError K L q ^ 2 * ‖J q‖ ^ 2 +
          nativeEnergy K (n : ℝ) 1 L q * ‖v q‖ ^ 2) := by
  intro L v J q
  constructor
  · rw [hv]
    exact cutoff_difference_sq (cutoffAt K k q) (v q)
  · have hsub :
        jetRead K n hn b q - J q =
          (cutoffAt K k q • J q - J q) + correction K n k v q := by
      rw [hJ]
      change cutoffAt K k q • J q + correction K n k v q - J q = _
      abel
    rw [hsub]
    apply (norm_square_split _ _).trans
    rw [cutoff_difference_sq, correction_square K n hn]
    exact le_rfl

private theorem plateau_values (K : Representative) (n k : ℕ)
    (a : Covector K) (q : Complement K) (h : cutoffAt K k q = 1) :
    truncateForm K a k q = a q ∧
      valueRead K n (truncateForm K a k) q = valueRead K n a q := by
  have he : truncateForm K a k q = a q := by
    change cutoffAt K k q • a q = a q
    rw [h, one_smul]
  refine ⟨he, ?_⟩
  apply WithLp.ofLp_injective 2
  funext i
  change truncateForm K a k q (patchedConeFrame K (n : ℝ) 1 q i) =
    a q (patchedConeFrame K (n : ℝ) 1 q i)
  rw [he]

/-- One width works for the form and both physical rows. The full derivative
correction has an exact squared norm before applying any uniform bound. -/
theorem end_graph_core_native_cutoffs_have_compact_support_and_exact_physical_jets :
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ (hn : (n : ℝ) ≠ 0) (a : Core K n hn),
    let μ := patchedConeMeasure K (n : ℝ)
    let v := valueRead K n a.val
    let J := jetRead K n hn a.val
    ∀ k : ℕ,
      let L := nativeCutoffWidth K k
      let χ := nativeCutoff K L
      let b : Covector K := fun q => χ q • a.val q
      let d : Complement K → ValueRow := fun q => WithLp.toLp 2 (fun i =>
        mfderiv (𝓡 3) 𝓘(ℝ,ℝ) χ q (patchedConeFrame K (n : ℝ) 1 q i))
      let R : Complement K → JetRow := fun q => WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        d q ij.1 * v q ij.2)
      SmoothTensor ℝ (tensor b) ∧ axisLift K n b ∧
      MemLp (valueRead K n b) 2 μ ∧ MemLp (jetRead K n hn b) 2 μ ∧
      IsCompact (closure {q : Complement K | b q ≠ 0}) ∧
      HasCompactSupport (valueRead K n b) ∧ HasCompactSupport (jetRead K n hn b) ∧
      (∀ q, valueRead K n b q = χ q • v q) ∧
      (∀ q, jetRead K n hn b q = χ q • J q + R q) ∧
      MemLp R 2 μ ∧
      (∀ q, ‖R q‖ ^ 2 = nativeEnergy K (n : ℝ) 1 L q * ‖v q‖ ^ 2) ∧
      (∀ q, ‖valueRead K n b q‖ ≤ ‖v q‖) ∧
      (∀ q ∈ complementTubeBall K (Real.exp (-2 * L)),
        b q = 0 ∧ valueRead K n b q = 0 ∧ jetRead K n hn b q = 0) ∧
      (∀ q, ‖valueRead K n b q - v q‖ ^ 2 =
          nativeCutoffError K L q ^ 2 * ‖v q‖ ^ 2 ∧
        ‖jetRead K n hn b q - J q‖ ^ 2 ≤
          2 * (nativeCutoffError K L q ^ 2 * ‖J q‖ ^ 2 +
            nativeEnergy K (n : ℝ) 1 L q * ‖v q‖ ^ 2)) ∧
      (∀ q, χ q = 1 → b q = a.val q ∧ valueRead K n b q = v q) ∧
      closure {q : Complement K | b q ≠ 0} ∪
        tsupport (valueRead K n b) ∪ tsupport (jetRead K n hn b) ⊆
          (complementTubeBall K (Real.exp (-2 * L)))ᶜ := by
  intro K n hnpos hn a μ v J k L χ b d R
  obtain ⟨A, _, hA⟩ := end_graph_core_has_bounded_physical_values K n hnpos hn a
  have hR : MemLp R 2 μ :=
    correction_memLp K n hnpos hn k v a.property.2.2.1 A hA
  obtain ⟨hb, hv₀, hJ₀, _, hlocal, hcompact, _⟩ :=
    the_same_original_end_scalar_cutoff_has_its_actual_spatial_graph_rows
      K n hnpos hn a.val χ a.property.1 (cutoff_smooth K k)
  have hv (q : Complement K) : valueRead K n b q = χ q • v q :=
    hv₀ q
  have hJ (q : Complement K) : jetRead K n hn b q = χ q • J q + R q := by
    apply WithLp.ofLp_injective 2
    funext ij
    change jetRead K n hn b q ij = χ q * J q ij + d q ij.1 * v q ij.2
    exact hJ₀ q ij.1 ij.2
  have hzero (q : Complement K) (hq : q ∈ complementTubeBall K (Real.exp (-2 * L))) :
      b q = 0 ∧ valueRead K n b q = 0 ∧ jetRead K n hn b q = 0 := by
    obtain ⟨h₁, h₂, h₃, _⟩ := hlocal q (inner_zero_germ K k q hq)
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨hval, hjet⟩ := truncated_memLp K n hn a k b hv hJ hR
  obtain ⟨hc, hcv, hcJ, _⟩ := hcompact (nativeCutoff_compact K k)
  refine ⟨hb, zero_lift K n k a.val, hval, hjet, hc, hcv, hcJ, hv, hJ,
    hR, correction_square K n hn k v, ?_, hzero, cutoff_errors K n hn a k b hv hJ,
    plateau_values K n k a.val, common_exterior K n hn b k hzero⟩
  intro q
  rw [hv]
  exact row_contraction K k v q

end KnotHolonomy.ProofExecution20261113.OriginalEndGraphCoreNativeCutoffsHaveCompactSupportAndExactPhysicalJets
