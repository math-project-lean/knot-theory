import P053N12RawDensityTranslatedJets

/-! All original scalar covariant jets of the actual compact cutoff
family are uniformly bounded. The bound is transported from the same
fixed full-orbifold compact band by the actual end translations. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeEndReferenceCalculus
open KnotHolonomy.ContractRevision20261020.NativeEndPhysicalInverse
open KnotHolonomy.ContractRevision20261020.NativeEndTranslationSlabs
open KnotHolonomy.ContractRevision20261021.ScalarNativeJets
open KnotHolonomy.ContractRevision20261021.ScalarJetNormNaturality
open KnotHolonomy.ContractRevision20261021.ScalarJetAlgebra
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem originalScalarJetNorm_congr_open
    (f g : ASDGeometry.Complement S.completion → ℝ)
    (hf : ContMDiff (𝓡 4) (𝓘(ℝ, ℝ)) ∞ f)
    (hg : ContMDiff (𝓡 4) (𝓘(ℝ, ℝ)) ∞ g)
    (U : Set (ASDGeometry.Complement S.completion)) (hU : IsOpen U)
    (hfg : ∀ q ∈ U, f q = g q) (j : ℕ)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ U) :
    scalarJetNorm S.metricData.metric f hf j q =
      scalarJetNorm S.metricData.metric g hg j q := by
  apply scalarJetNorm_pullback S.metricData.metric S.metricData.metric
    id U hU contMDiff_id.contMDiffOn _ _ f g hf hg hfg j q hq
  · intro p hp
    rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  · intro p hp v w
    simp only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq]

/-- On the actual transition band, every jet is the translated jet of
the fixed baseline χ_2, whose original full-native bound is already proved. -/
theorem originalTimeCutoffScalar_transition_bound (hS : S.GeometryConditions)
    (j : ℕ) (B : ℝ)
    (hB : ∀ q : ASDGeometry.Complement S.completion,
      actualAttachedTime d q.val ≤ 3 →
      scalarJetNorm S.metricData.metric (originalTimeCutoffScalar S 2)
        (originalTimeCutoffScalar_smooth S 2) j q ≤ B)
    (R : ℝ) (hR : 2 ≤ R) (q : ASDGeometry.Complement S.completion)
    (hlo : R ≤ actualAttachedTime d q.val)
    (hhi : actualAttachedTime d q.val ≤ R+1) :
    scalarJetNorm S.metricData.metric (originalTimeCutoffScalar S R)
      (originalTimeCutoffScalar_smooth S R) j q ≤ B := by
  obtain ⟨side,p,hp,hpq⟩ : ∃ side p, 1 < p.2.val ∧ ASDGeometry.openEndMap side p = q.val := by
    rcases nativeCompletion_middle_or_exact_tail d q.val with h | h
    · exact False.elim (by linarith)
    · exact h
  let anchor : ↥(endSource (G := S.completion) side) := ⟨p, by
    change ASDGeometry.openEndMap side p ∉ Set.range (Completion.surfaceMap d)
    rw [hpq]
    exact q.property⟩
  let c : ℝ := R-2
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hq : q.val ∈ actualEndOpen S.completion side := ⟨p,hpq⟩
  obtain ⟨r,hr,htime,hmap⟩ := nativePhysicalEndTranslation_has_preimage
    S.completion side anchor c hc q hq (by dsimp [c]; linarith)
  have hrlo : 1 < actualAttachedTime d r.val := by dsimp [c] at htime; linarith
  have hrhi : actualAttachedTime d r.val ≤ 3 := by dsimp [c] at htime; linarith
  have hRc : 2+c = R := by dsimp [c]; ring
  have he := originalTimeCutoffScalar_translation_allJets S hS side anchor c hc
    2 j r hr hrlo
  rw [hRc, hmap] at he
  exact he.symm.trans_le (hB r hrhi)

/-- Uniform bounds for every finite covariant derivative order, on the
entire original complement and all thresholds R ≥ 2. -/
theorem originalTimeCutoffScalar_uniform_allJets (hS : S.GeometryConditions) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 2 ≤ R →
      ∀ q : ASDGeometry.Complement S.completion,
      scalarJetNorm S.metricData.metric (originalTimeCutoffScalar S R)
        (originalTimeCutoffScalar_smooth S R) j q ≤ B := by
  obtain ⟨B,hB,hbase⟩ := originalTimeCutoffScalar_baseline_jet_bound S hS j
  refine ⟨max 1 B, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro R hR q
  cases j with
  | zero =>
      rw [scalarJetNorm_zero]
      have hb := originalTimeCutoff_bounds S R q.val
      change |originalTimeCutoff S R q.val| ≤ max 1 B
      rw [abs_of_nonneg hb.1]
      exact hb.2.trans (le_max_left _ _)
  | succ j =>
      have htime : Continuous (fun p : ASDGeometry.Complement S.completion =>
          actualAttachedTime d p.val) := (actualAttachedTime_continuous d).comp continuous_subtype_val
      by_cases hlo : actualAttachedTime d q.val < R
      · have he := originalScalarJetNorm_congr_open S (originalTimeCutoffScalar S R)
          (fun _ => (1:ℝ)) (originalTimeCutoffScalar_smooth S R) contMDiff_const
          {p | actualAttachedTime d p.val < R} (isOpen_lt htime continuous_const)
          (fun p hp => originalTimeCutoff_one_of_time_le S R p.val (le_of_lt hp))
          (j+1) q hlo
        rw [he, scalarJetNorm_const_succ_zero]
        exact le_trans (by norm_num) (le_max_left _ _)
      · by_cases hhi : R+1 < actualAttachedTime d q.val
        · have he := originalScalarJetNorm_congr_open S (originalTimeCutoffScalar S R)
            (fun _ => (0:ℝ)) (originalTimeCutoffScalar_smooth S R) contMDiff_const
            {p | R+1 < actualAttachedTime d p.val} (isOpen_lt continuous_const htime)
            (fun p hp => originalTimeCutoff_zero_of_time_ge S R hR p.val (le_of_lt hp))
            (j+1) q hhi
          rw [he, scalarJetNorm_const_succ_zero]
          exact le_trans (by norm_num) (le_max_left _ _)
        · exact (originalTimeCutoffScalar_transition_bound S hS (j+1) B hbase R hR q
            (le_of_not_gt hlo) (le_of_not_gt hhi)).trans (le_max_right _ _)

#print axioms originalScalarJetNorm_congr_open
#print axioms originalTimeCutoffScalar_transition_bound
#print axioms originalTimeCutoffScalar_uniform_allJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
