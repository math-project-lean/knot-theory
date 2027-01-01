import Mathlib.Analysis.LocallyConvex.WithSeminorms
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02

/-! Fixed E01: compact full-chart test stages. Every bound below is for a
specified finite derivative order N and fixed compact K; no all-orders uniform
constant, elliptic estimate, distribution embedding, or L2 density is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactTestStages

/-- Literal real coefficient test functions on a full d-dimensional chart. -/
def testStage (d r : ℕ) (K : Set (NativeE d)) : Submodule ℝ (NativeE d → NativeE r) where
  carrier := {f | ContDiff ℝ ∞ f ∧ ∀ x ∉ K, f x = 0}
  zero_mem' := ⟨contDiff_const, by intros; rfl⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, ?_⟩
    intro x hx
    change f x + g x = 0
    rw [hf.2 x hx,hg.2 x hx,add_zero]
  smul_mem' := by
    intro c f hf
    refine ⟨contDiff_const.smul hf.1, ?_⟩
    intro x hx
    change c • f x = 0
    rw [hf.2 x hx,smul_zero]

variable {d r : ℕ} {K : Set (NativeE d)}

/-- Include zero so the empty compact has its correct zero seminorm. -/
def jetValues (N : ℕ) (f : testStage d r K) : Set ℝ :=
  {a | a = 0 ∨ ∃ n ≤ N, ∃ x ∈ K, a = ‖iteratedFDeriv ℝ n f.val x‖}

theorem jetValues_nonempty (N : ℕ) (f : testStage d r K) :
    (jetValues N f).Nonempty := ⟨0,Or.inl rfl⟩

theorem finiteJet_bound (hK : IsCompact K) (N : ℕ) (f : testStage d r K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≤ N, ∀ x ∈ K, ‖iteratedFDeriv ℝ n f.val x‖ ≤ C := by
  induction N with
  | zero =>
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
      ((ContDiff.continuous_iteratedFDeriv (m := 0) (by simp) f.property.1).continuousOn)
    refine ⟨max 0 C, le_max_left _ _, ?_⟩
    intro n hn x hx
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact (hC x hx).trans (le_max_right _ _)
  | succ N ih =>
    obtain ⟨C,hC,hbound⟩ := ih
    obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn
      ((ContDiff.continuous_iteratedFDeriv (m := N+1) (by simp) f.property.1).continuousOn)
    refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
    intro n hn x hx
    by_cases hnN : n ≤ N
    · exact (hbound n hnN x hx).trans (le_max_left _ _)
    · have heq : n = N+1 := by omega
      subst n
      exact (hD x hx).trans (le_max_right _ _)

theorem jetValues_bddAbove (hK : IsCompact K) (N : ℕ) (f : testStage d r K) :
    BddAbove (jetValues N f) := by
  obtain ⟨C,hC,hbound⟩ := finiteJet_bound hK N f
  refine ⟨C,?_⟩
  intro a ha
  rcases ha with hzero | ⟨n,hn,x,hx,rfl⟩
  · simpa [hzero] using hC
  · exact hbound n hn x hx

/-- Explicit supremum of the finitely many derivative maxima on the fixed K. -/
def jetMax (N : ℕ) (f : testStage d r K) : ℝ := sSup (jetValues N f)

theorem jetMax_nonneg (hK : IsCompact K) (N : ℕ) (f : testStage d r K) :
    0 ≤ jetMax N f := le_csSup (jetValues_bddAbove hK N f) (Or.inl rfl)

theorem norm_iteratedFDeriv_le_jetMax (hK : IsCompact K)
    (N : ℕ) (f : testStage d r K) (n : ℕ) (hn : n ≤ N) (x : NativeE d) (hx : x ∈ K) :
    ‖iteratedFDeriv ℝ n f.val x‖ ≤ jetMax N f :=
  le_csSup (jetValues_bddAbove hK N f) (Or.inr ⟨n,hn,x,hx,rfl⟩)

theorem jetMax_le (N : ℕ) (f : testStage d r K) (C : ℝ)
    (hC : 0 ≤ C) (hb : ∀ n ≤ N, ∀ x ∈ K, ‖iteratedFDeriv ℝ n f.val x‖ ≤ C) :
    jetMax N f ≤ C := by
  apply csSup_le (jetValues_nonempty N f)
  intro a ha
  rcases ha with hzero | ⟨n,hn,x,hx,rfl⟩
  · simpa [hzero] using hC
  · exact hb n hn x hx

/-- Original per-request finite differentiation budget, never an all-order bound. -/
def requestedM (d : ℕ) (s : ℤ) : ℕ := 1 + (d + max s.natAbs (s+1).natAbs) / 2

def requestedJetBudget (d : ℕ) (s : ℤ) : ℕ :=
  max (2 * requestedM d s + 2) (s.natAbs + 2)

def admissibleRequest (d k : ℕ) (s : ℤ) : Prop :=
  (d = 3 ∨ d = 4) ∧ 1 ≤ k ∧ 1 - (k : ℤ) ≤ s ∧ s ≤ (k : ℤ) + 2

theorem jetMax_zero (hK : IsCompact K) (N : ℕ) :
    jetMax N (0 : testStage d r K) = 0 := by
  apply le_antisymm
  · apply jetMax_le N 0 0 (le_refl _)
    intro n hn x hx
    change ‖iteratedFDeriv ℝ n (fun _ : NativeE d => (0 : NativeE r)) x‖ ≤ 0
    rw [iteratedFDeriv_zero_fun]
    simp
  · exact jetMax_nonneg hK N 0

theorem jetMax_add_le (hK : IsCompact K) (N : ℕ) (f g : testStage d r K) :
    jetMax N (f+g) ≤ jetMax N f + jetMax N g := by
  apply jetMax_le N (f+g) _ (add_nonneg (jetMax_nonneg hK N f) (jetMax_nonneg hK N g))
  intro n hn x hx
  have hf : ContDiff ℝ (n : WithTop ℕ∞) f.val := f.property.1.of_le (by simp)
  have hg : ContDiff ℝ (n : WithTop ℕ∞) g.val := g.property.1.of_le (by simp)
  change ‖iteratedFDeriv ℝ n (f.val+g.val) x‖ ≤ _
  rw [iteratedFDeriv_add hf hg]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_iteratedFDeriv_le_jetMax hK N f n hn x hx)
    (norm_iteratedFDeriv_le_jetMax hK N g n hn x hx))

theorem jetMax_smul_le (hK : IsCompact K) (N : ℕ) (c : ℝ) (f : testStage d r K) :
    jetMax N (c • f) ≤ ‖c‖ * jetMax N f := by
  apply jetMax_le N (c • f) _ (mul_nonneg (norm_nonneg _) (jetMax_nonneg hK N f))
  intro n hn x hx
  have hf : ContDiff ℝ (n : WithTop ℕ∞) f.val := f.property.1.of_le (by simp)
  change ‖iteratedFDeriv ℝ n (c • f.val) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hf.contDiffAt, norm_smul]
  exact mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_le_jetMax hK N f n hn x hx) (norm_nonneg _)

theorem jetMax_smul (hK : IsCompact K) (N : ℕ) (c : ℝ) (f : testStage d r K) :
    jetMax N (c • f) = ‖c‖ * jetMax N f := by
  apply le_antisymm (jetMax_smul_le hK N c f)
  by_cases hc : c = 0
  · subst c
    simp [jetMax_zero hK]
  · have h := jetMax_smul_le hK N c⁻¹ (c • f)
    have heq : c⁻¹ • (c • f) = f := by simp [smul_smul,hc]
    rw [heq, norm_inv] at h
    have hmul := mul_le_mul_of_nonneg_left h (norm_nonneg c)
    have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul] at hmul
    exact hmul

/-- The requested compact C^N maximum seminorm, proved rather than supplied. -/
def compactJetSeminorm (hK : IsCompact K) (N : ℕ) : Seminorm ℝ (testStage d r K) where
  toFun := jetMax N
  map_zero' := jetMax_zero hK N
  add_le' := jetMax_add_le hK N
  neg' := by
    intro f
    have h := jetMax_smul hK N (-1) f
    have heq : (-1 : ℝ) • f = -f := by
      apply Subtype.ext
      funext x
      change (-1 : ℝ) • f.val x = -f.val x
      simp
    rw [heq] at h
    simpa only [norm_neg, norm_one, one_mul] using h
  smul' := jetMax_smul hK N

/-- The full compact test-stage topology is generated by these finite-order
seminorms, not an unproved distribution/L2 embedding. -/
def compactStageTopology (hK : IsCompact K) : TopologicalSpace (testStage d r K) :=
  (SeminormFamily.moduleFilterBasis (fun N : ℕ => compactJetSeminorm (r := r) hK N)).topology

theorem compactStage_withSeminorms (hK : IsCompact K) :
    letI := compactStageTopology (r := r) hK
    WithSeminorms (fun N : ℕ => compactJetSeminorm (r := r) hK N) := by
  letI : TopologicalSpace (testStage d r K) := compactStageTopology (r := r) hK
  exact ⟨rfl⟩

/-- Finite order and constant may depend on K and the functional. -/
def StageFiniteOrder (T : testStage d r K →ₗ[ℝ] ℝ) : Prop :=
  ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f, ‖T f‖ ≤ C * jetMax N f

theorem stageFiniteOrder_continuous (hK : IsCompact K)
    (T : testStage d r K →ₗ[ℝ] ℝ) (hT : StageFiniteOrder T) :
    letI := compactStageTopology (r := r) hK
    Continuous T := by
  letI : TopologicalSpace (testStage d r K) := compactStageTopology (r := r) hK
  obtain ⟨N,C,hC,hbound⟩ := hT
  apply (compactStage_withSeminorms (r := r) hK).continuous_normedSpace_rng ℝ T
  refine ⟨{N}, ⟨C,hC⟩, ?_⟩
  intro f
  simp only [Finset.sup_singleton]
  change ‖T f‖ ≤ C * jetMax N f
  exact hbound f

/-- All compactly supported smooth coefficient tests on this SAME full chart. -/
def compactTests (d r : ℕ) : Submodule ℝ (NativeE d → NativeE r) where
  carrier := {f | ContDiff ℝ ∞ f ∧ ∃ K : Set (NativeE d), IsCompact K ∧ ∀ x ∉ K, f x = 0}
  zero_mem' := ⟨contDiff_const, ∅, isCompact_empty, by intros; rfl⟩
  add_mem' := by
    intro f g hf hg
    obtain ⟨K,hK,hfK⟩ := hf.2
    obtain ⟨L,hL,hgL⟩ := hg.2
    refine ⟨hf.1.add hg.1,K ∪ L,hK.union hL,?_⟩
    intro x hx
    change f x + g x = 0
    rw [hfK x (fun h => hx (Or.inl h)), hgL x (fun h => hx (Or.inr h)), add_zero]
  smul_mem' := by
    intro c f hf
    obtain ⟨K,hK,hfK⟩ := hf.2
    refine ⟨contDiff_const.smul hf.1,K,hK,?_⟩
    intro x hx
    change c • f x = 0
    rw [hfK x hx,smul_zero]

def stageInclusion (hK : IsCompact K) : testStage d r K →ₗ[ℝ] compactTests d r where
  toFun f := ⟨f.val,f.property.1,K,hK,f.property.2⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- Distribution continuity is explicitly stagewise, with a finite order for
each compact K. Neither an L2 embedding nor a differential estimate is a field. -/
structure ChartDistribution (d r : ℕ) where
  toLinearMap : compactTests d r →ₗ[ℝ] ℝ
  stagewise : ∀ (K : Set (NativeE d)) (hK : IsCompact K),
    StageFiniteOrder (toLinearMap.comp (stageInclusion (r := r) hK))

theorem ChartDistribution.continuous_on_stage (T : ChartDistribution d r)
    (hK : IsCompact K) :
    letI := compactStageTopology (r := r) hK
    Continuous (T.toLinearMap.comp (stageInclusion (r := r) hK)) :=
  stageFiniteOrder_continuous hK _ (T.stagewise K hK)

/-- The global native test carrier is literally I01, with all deck and overlap
laws and one compact support on the SAME M. No independent chart family is
silently treated as a global section. Physical integral embedding is not here. -/
abbrev NativeCompatibleTests {M : Type*} [TopologicalSpace M]
    (A : NativeAtlasData M) (F : A.Chart → Type*)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport A F) := NativeCompactCore.Core A F R

theorem nativeTests_all_overlaps {M : Type*} [TopologicalSpace M]
    (A : NativeAtlasData M) (F : A.Chart → Type*)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport A F) (s : NativeCompatibleTests A F R) :
    NativeCompactCore.Compatible A F R s.val := NativeCompactCore.core_compatible s

theorem jetValues_compact (hK : IsCompact K) (N : ℕ) (f : testStage d r K) :
    IsCompact (jetValues N f) := by
  induction N with
  | zero =>
    have heq : jetValues 0 f = {0} ∪
        (fun x => ‖iteratedFDeriv ℝ 0 f.val x‖) '' K := by
      ext a
      constructor
      · rintro (h0 | ⟨n,hn,x,hx,rfl⟩)
        · exact Or.inl h0
        · have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
          subst n
          exact Or.inr ⟨x,hx,rfl⟩
      · rintro (h0 | ⟨x,hx,rfl⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨0,le_refl _,x,hx,rfl⟩
    rw [heq]
    exact isCompact_singleton.union (hK.image
      ((ContDiff.continuous_iteratedFDeriv (m := 0) (by simp) f.property.1).norm))
  | succ N ih =>
    have heq : jetValues (N+1) f = jetValues N f ∪
        (fun x => ‖iteratedFDeriv ℝ (N+1) f.val x‖) '' K := by
      ext a
      constructor
      · rintro (h0 | ⟨n,hn,x,hx,rfl⟩)
        · exact Or.inl (Or.inl h0)
        · by_cases hnN : n ≤ N
          · exact Or.inl (Or.inr ⟨n,hnN,x,hx,rfl⟩)
          · have he : n = N+1 := by omega
            subst n
            exact Or.inr ⟨x,hx,rfl⟩
      · rintro ((h0 | ⟨n,hn,x,hx,rfl⟩) | ⟨x,hx,rfl⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨n,by omega,x,hx,rfl⟩
        · exact Or.inr ⟨N+1,le_refl _,x,hx,rfl⟩
    rw [heq]
    exact ih.union (hK.image
      ((ContDiff.continuous_iteratedFDeriv (m := N+1) (by simp) f.property.1).norm))

theorem jetMax_attained (hK : IsCompact K) (N : ℕ) (f : testStage d r K) :
    jetMax N f = 0 ∨ ∃ n ≤ N, ∃ x ∈ K,
      jetMax N f = ‖iteratedFDeriv ℝ n f.val x‖ :=
  (jetValues_compact hK N f).sSup_mem (jetValues_nonempty N f)

theorem jetMax_mono (hK : IsCompact K) {N P : ℕ} (hNP : N ≤ P)
    (f : testStage d r K) : jetMax N f ≤ jetMax P f := by
  apply jetMax_le N f _ (jetMax_nonneg hK P f)
  intro n hn x hx
  exact norm_iteratedFDeriv_le_jetMax hK P f n (hn.trans hNP) x hx

end NativeCompactTestStages
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.finiteJet_bound
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.norm_iteratedFDeriv_le_jetMax

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.compactJetSeminorm

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.compactStage_withSeminorms

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.stageFiniteOrder_continuous

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.ChartDistribution.continuous_on_stage

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.nativeTests_all_overlaps

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactTestStages.jetMax_attained
