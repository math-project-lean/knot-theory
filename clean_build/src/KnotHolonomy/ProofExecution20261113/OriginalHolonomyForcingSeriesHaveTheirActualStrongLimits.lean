import KnotHolonomy.ProofExecution20261113.OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets
import KnotHolonomy.ProofExecution20261113.OriginalCoulombForcingHasItsActualTwoWeakDerivatives

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators Pointwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits

open OriginalCoulombForcingHasItsActualTwoWeakDerivatives (E4 C4 Op firstWeakJet weakFirstOrder actualFirstOrder)
open OriginalCoulombForcingAtomsCarryTheirActualL2Jets (Generator Propagator basis atom atom1 atom2 cut1 cut2 loopRows
    the_same_cut_holonomy_atom_has_its_actual_ordered_derivatives)
open OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets
  (L D1 D2 compactCutRows sameCutApproximation sameAtomJets jointNorm sameAtomBound
    the_same_cut_atom_has_its_actual_limit_weak_jets the_actual_compact_weak_atom_has_its_mixed_lp_bound
    the_same_limit_atom_sum_supplies_the_original_coulomb_graph)

abbrev Jet := L × ((Fin 4 → L) × (Fin 4 → Fin 4 → L))

def actualJetRows (K : Set E4) (p : Jet) : Prop :=
  (∀ᵐ x ∂(volume : Measure E4), x ∉ K → p.1 x = 0) ∧
  (∀ i, firstWeakJet p.1 (p.2.1 i) i ∧ ∀ᵐ x ∂(volume : Measure E4), x ∉ K → p.2.1 i x = 0) ∧
  ∀ i j, firstWeakJet (p.2.1 i) (p.2.2 i j) j ∧ ∀ᵐ x ∂(volume : Measure E4), x ∉ K → p.2.2 i j x = 0

def readsSmoothAtom (p : Jet) (χ : E4 → ℝ) (U : Propagator) (a : C4) : Prop :=
  ((fun x : E4 => p.1 x) =ᵐ[volume] atom χ U a) ∧
  (∀ i, (fun x : E4 => p.2.1 i x) =ᵐ[volume] atom1 χ U a i) ∧
  ∀ i j, (fun x : E4 => p.2.2 i j x) =ᵐ[volume] atom2 χ U a i j

def uniformReadEnvelope (χ : ℕ → E4 → ℝ) (a : ℕ → C4) (U : ℕ → ℕ → Propagator)
    (b : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ b n) ∧
  ∀ m n, eLpNorm (atom (χ n) (U n m) (a n)) 2 volume ≤ ENNReal.ofReal (b n) ∧
    (∀ i, eLpNorm (atom1 (χ n) (U n m) (a n) i) 2 volume ≤ ENNReal.ofReal (b n)) ∧
    ∀ i j, eLpNorm (atom2 (χ n) (U n m) (a n) i j) 2 volume ≤ ENNReal.ofReal (b n)

def series (c : ℕ → ℝ) (p : ℕ → Jet) : Jet := ∑' n, c n • p n

def higherRows (K : Set E4) (field : E4 → C4) : Prop :=
  ∃ (J : Fin 4 → L) (Q : Fin 4 → Fin 4 → L) (R : Fin 4 → Fin 4 → Fin 4 → L),
    (∀ i, firstWeakJet field (J i) i ∧ ∀ᵐ x ∂(volume : Measure E4), x ∉ K → J i x = 0) ∧
    (∀ i j, firstWeakJet (J i) (Q i j) j ∧ ∀ᵐ x ∂(volume : Measure E4), x ∉ K → Q i j x = 0) ∧
    ∀ i j k, firstWeakJet (Q i j) (R i j k) k ∧
      ∀ᵐ x ∂(volume : Measure E4), x ∉ K → R i j k x = 0


private theorem norm_weighted_term_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r b : ℝ) (v : F) (h : ‖v‖ ≤ b) : ‖r • v‖ ≤ |r| * b := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg r)

private theorem summable_weighted_norms {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c b : ℕ → ℝ) (p : ℕ → F) (hb : ∀ n, ‖p n‖ ≤ b n)
    (hs : Summable (fun n => |c n| * b n)) :
    Summable (fun n => ‖c n • p n‖) :=
  hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_weighted_term_le (c n) (b n) (p n) (hb n))

theorem the_same_weighted_three_jet_series_has_its_coefficient_estimate :
    ∀ (c c' b : ℕ → ℝ) (p : ℕ → Jet), (∀ n, ‖p n‖ ≤ b n) →
      Summable (fun n => |c n| * b n) → Summable (fun n => |c' n| * b n) →
      HasSum (fun n => c n • p n) (series c p) ∧ HasSum (fun n => c' n • p n) (series c' p) ∧
      ‖series c p - series c' p‖ ≤ ∑' n, |c n - c' n| * b n := by
  intro c c' b p hb hc hc'
  have hnc := summable_weighted_norms c b p hb hc
  have hnc' := summable_weighted_norms c' b p hb hc'
  have hsum : HasSum (fun n => c n • p n) (series c p) := hnc.of_norm.hasSum
  have hsum' : HasSum (fun n => c' n • p n) (series c' p) := hnc'.of_norm.hasSum
  have hpos (n : ℕ) : 0 ≤ b n := (norm_nonneg _).trans (hb n)
  have hd : Summable (fun n => |c n - c' n| * b n) := by
    apply (hc.add hc').of_nonneg_of_le
    · exact fun n => mul_nonneg (abs_nonneg _) (hpos n)
    · intro n
      simpa only [Pi.add_apply, add_mul, sub_zero, zero_sub, abs_neg] using
        mul_le_mul_of_nonneg_right (abs_sub_le (c n) 0 (c' n)) (hpos n)
  have hnd := summable_weighted_norms (fun n => c n - c' n) b p hb hd
  have hdiff : HasSum (fun n => (c n - c' n) • p n) (series c p - series c' p) := by
    simpa only [sub_smul] using hsum.sub hsum'
  refine ⟨hsum, hsum', ?_⟩
  rw [← hdiff.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnd).trans
    (hnd.tsum_le_tsum (fun n => norm_weighted_term_le _ _ _ (hb n)) hd)

theorem the_same_jet_series_has_its_actual_summable_tail :
    ∀ (c b : ℕ → ℝ) (p : ℕ → Jet), (∀ n, ‖p n‖ ≤ b n) →
      Summable (fun n => |c n| * b n) →
      ∀ N : ℕ, ‖series c p - ∑ n ∈ Finset.range N, c n • p n‖ ≤ ∑' n, |c (n + N)| * b (n + N) := by
  intro c b p hb hs N
  have hNorm := summable_weighted_norms c b p hb hs
  have hTailNorm : Summable (fun n => ‖c (n + N) • p (n + N)‖) :=
    (summable_nat_add_iff N).2 hNorm
  have hTailBound : Summable (fun n => |c (n + N)| * b (n + N)) :=
    (summable_nat_add_iff N).2 hs
  have hEq : series c p - ∑ n ∈ Finset.range N, c n • p n =
      ∑' n, c (n + N) • p (n + N) := by
    have h := hNorm.of_norm.sum_add_tsum_nat_add N
    change (∑ n ∈ Finset.range N, c n • p n) + (∑' n, c (n + N) • p (n + N)) = series c p at h
    rw [← h]
    abel
  rw [hEq]
  exact (norm_tsum_le_tsum_norm hTailNorm).trans
    (hTailNorm.tsum_le_tsum (fun n => norm_weighted_term_le _ _ _ (hb (n + N))) hTailBound)

theorem the_actual_dominated_atom_series_has_its_strong_limit :
    ∀ (c b : ℕ → ℝ) (p : ℕ → ℕ → Jet) (q : ℕ → Jet),
      (∀ m n, ‖p m n‖ ≤ b n) → (∀ n, Tendsto (fun m => p m n) atTop (𝓝 (q n))) →
      Summable (fun n => |c n| * b n) →
      (∀ n, ‖q n‖ ≤ b n) ∧ Tendsto (fun m => series c (p m)) atTop (𝓝 (series c q)) := by
  intro c b p q hb hq hs
  have hqBound (n : ℕ) : ‖q n‖ ≤ b n :=
    le_of_tendsto ((continuous_norm.tendsto _).comp (hq n)) (Eventually.of_forall fun m => hb m n)
  refine ⟨hqBound, ?_⟩
  let B : ℕ → ℝ := fun n => |c n| * b n
  have hTailEq (N : ℕ) : (∑' n, B (n + N)) = (∑' n, B n) - ∑ n ∈ Finset.range N, B n := by
    have hSplit := hs.sum_add_tsum_nat_add N
    change (∑ n ∈ Finset.range N, B n) + (∑' n, B (n + N)) = (∑' n, B n) at hSplit
    rw [← hSplit]
    abel
  have hTails : Tendsto (fun N => ∑' n, B (n + N)) atTop (𝓝 0) := by
    have hSB : Summable B := hs
    have hPrefix : Tendsto (fun N => ∑ n ∈ Finset.range N, B n) atTop (𝓝 (∑' n, B n)) :=
      hSB.hasSum.tendsto_sum_nat
    have hSub := (tendsto_const_nhds (x := ∑' n, B n)).sub hPrefix
    simpa only [hTailEq, sub_self] using hSub
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hTails (ε / 3) (by positivity)
  have hTailSmall : (∑' n, B (n + N)) < ε / 3 :=
    (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hN N le_rfl)
  let f : ℕ → Jet := fun m => ∑ n ∈ Finset.range N, c n • p m n
  let g : Jet := ∑ n ∈ Finset.range N, c n • q n
  have hFinite : Tendsto f atTop (𝓝 g) := by
    exact tendsto_finsetSum _ (fun n _ => (hq n).const_smul (c n))
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hFinite (ε / 3) (by positivity)
  refine ⟨M, fun m hm => ?_⟩
  have hApprox : ‖series c (p m) - f m‖ ≤ ∑' n, B (n + N) :=
    the_same_jet_series_has_its_actual_summable_tail c b (p m) (hb m) hs N
  have hLimit : ‖series c q - g‖ ≤ ∑' n, B (n + N) :=
    the_same_jet_series_has_its_actual_summable_tail c b q hqBound hs N
  have hSmall : ‖f m - g‖ < ε / 3 := by simpa only [dist_eq_norm] using hM m hm
  rw [dist_eq_norm]
  calc
    ‖series c (p m) - series c q‖ =
      ‖(series c (p m) - f m) + (f m - g) - (series c q - g)‖ := congrArg norm (by abel)
    _ ≤ ‖(series c (p m) - f m) + (f m - g)‖ + ‖series c q - g‖ := norm_sub_le _ _
    _ ≤ ‖series c (p m) - f m‖ + ‖f m - g‖ + ‖series c q - g‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ < ε := by linarith

private theorem support_of_strong_limit (K : Set E4) (p : ℕ → L) (q : L)
    (hp : ∀ n, ∀ᵐ x ∂(volume : Measure E4), x ∉ K → p n x = 0)
    (hlim : Tendsto p atTop (𝓝 q)) :
    ∀ᵐ x ∂(volume : Measure E4), x ∉ K → q x = 0 := by
  obtain ⟨s, _, hAe⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hAe, ae_all_iff.2 hp] with x hx hzero hxK
  have hz : Tendsto (fun n => p (s n) x) atTop (𝓝 (0 : C4)) :=
    tendsto_const_nhds.congr (fun n => (hzero (s n) hxK).symm)
  exact tendsto_nhds_unique hx hz

private theorem tendsto_first_slot {p : ℕ → Jet} {q : Jet}
    (h : Tendsto p atTop (𝓝 q)) (i : Fin 4) :
    Tendsto (fun m => (p m).2.1 i) atTop (𝓝 (q.2.1 i)) :=
  ((continuous_apply i).tendsto _).comp ((continuous_fst.tendsto q.2).comp ((continuous_snd.tendsto q).comp h))

private theorem tendsto_second_slot {p : ℕ → Jet} {q : Jet}
    (h : Tendsto p atTop (𝓝 q)) (i j : Fin 4) :
    Tendsto (fun m => (p m).2.2 i j) atTop (𝓝 (q.2.2 i j)) :=
  ((continuous_apply j).tendsto _).comp (((continuous_apply i).tendsto _).comp
    ((continuous_snd.tendsto q.2).comp ((continuous_snd.tendsto q).comp h)))

theorem the_same_compact_weak_jet_rows_are_sequentially_closed :
    ∀ (K : Set E4) (p : ℕ → Jet) (q : Jet),
      (∀ m, actualJetRows K (p m)) → Tendsto p atTop (𝓝 q) → actualJetRows K q := by
  intro K p q hp hq
  have hClosed := OriginalCoulombForcingHasItsActualTwoWeakDerivatives.the_same_physical_weak_test_is_closed_in_strong_l2
  have hqValue := (continuous_fst.tendsto q).comp hq
  refine ⟨support_of_strong_limit K (fun m => (p m).1) q.1 (fun m => (hp m).1) hqValue, ?_, ?_⟩
  · intro i
    exact ⟨hClosed i (fun m => (p m).1) (fun m => (p m).2.1 i) q.1 (q.2.1 i)
      hqValue (tendsto_first_slot hq i) (fun m => ((hp m).2.1 i).1),
      support_of_strong_limit K _ _ (fun m => ((hp m).2.1 i).2) (tendsto_first_slot hq i)⟩
  · intro i j
    exact ⟨hClosed j (fun m => (p m).2.1 i) (fun m => (p m).2.2 i j) (q.2.1 i) (q.2.2 i j)
      (tendsto_first_slot hq i) (tendsto_second_slot hq i j) (fun m => ((hp m).2.2 i j).1),
      support_of_strong_limit K _ _ (fun m => ((hp m).2.2 i j).2) (tendsto_second_slot hq i j)⟩


private abbrev directional (f : E4 → C4) (i : Fin 4) : E4 → C4 :=
  fun x => fderiv ℝ f x (basis i)

private theorem directional_smooth {f : E4 → C4} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (directional f i) :=
  (ContinuousLinearMap.apply ℝ C4 (basis i)).contDiff.comp (hf.fderiv_right (by simp))

private theorem pair_integrable {f g : E4 → C4} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x : E4 => inner ℂ (f x) (g x)) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

private theorem weakRow_congr {u u' v v' : E4 → C4} {i : Fin 4}
    (h : firstWeakJet u v i) (hu : u =ᵐ[volume] u') (hv : v =ᵐ[volume] v') :
    firstWeakJet u' v' i := by
  intro φ hφ hφc
  change (∫ x : E4, inner ℂ (φ x) (v' x)) = -(∫ x : E4, inner ℂ (directional φ i x) (u' x))
  rw [← integral_congr_ae (hv.mono fun x hx => congrArg (inner ℂ (φ x)) hx),
    ← integral_congr_ae (hu.mono fun x hx => congrArg (inner ℂ (directional φ i x)) hx)]
  exact h φ hφ hφc

private theorem weakRow_zero (i : Fin 4) : firstWeakJet (0 : L) (0 : L) i := by
  have h0 := Lp.coeFn_zero C4 2 (volume : Measure E4)
  refine weakRow_congr ?_ h0.symm h0.symm
  intro φ _ _
  change (∫ x : E4, inner ℂ (φ x) 0) = -(∫ x : E4, inner ℂ (directional φ i x) 0)
  simp

private theorem weakRow_smul (r : ℝ) {u v : L} {i : Fin 4} (h : firstWeakJet u v i) :
    firstWeakJet (r • u : L) (r • v : L) i := by
  refine weakRow_congr ?_ (Lp.coeFn_smul r u).symm (Lp.coeFn_smul r v).symm
  intro φ hφ hφc
  change (∫ x : E4, inner ℂ (φ x) (r • v x)) =
    -(∫ x : E4, inner ℂ (directional φ i x) (r • u x))
  have hValue : (fun x : E4 => inner ℂ (φ x) (r • v x)) =
      fun x : E4 => r • inner ℂ (φ x) (v x) :=
    funext fun x => inner_smul_real_right (φ x) (v x) r
  have hDerivative : (fun x : E4 => inner ℂ (directional φ i x) (r • u x)) =
      fun x : E4 => r • inner ℂ (directional φ i x) (u x) :=
    funext fun x => inner_smul_real_right (directional φ i x) (u x) r
  rw [hValue, hDerivative, integral_smul, integral_smul, ← smul_neg]
  exact congrArg (r • ·) (h φ hφ hφc)

private theorem weakRow_add {u u' v v' : L} {i : Fin 4}
    (h : firstWeakJet u v i) (h' : firstWeakJet u' v' i) :
    firstWeakJet (u + u' : L) (v + v' : L) i := by
  refine weakRow_congr ?_ (Lp.coeFn_add u u').symm (Lp.coeFn_add v v').symm
  intro φ hφ hφc
  have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hd : MemLp (directional φ i) 2 volume :=
    (directional_smooth hφ i).continuous.memLp_of_hasCompactSupport (hφc.fderiv_apply ℝ (basis i))
  have hEq : (∫ x : E4, inner ℂ (φ x) (v x + v' x)) =
      -(∫ x : E4, inner ℂ (directional φ i x) (u x + u' x)) := by
    simp_rw [inner_add_right]
    rw [integral_add (pair_integrable hp (Lp.memLp v)) (pair_integrable hp (Lp.memLp v')),
      integral_add (pair_integrable hd (Lp.memLp u)) (pair_integrable hd (Lp.memLp u'))]
    have hFirst : (∫ x : E4, inner ℂ (φ x) (v x)) =
        -(∫ x : E4, inner ℂ (directional φ i x) (u x)) := h φ hφ hφc
    have hSecond : (∫ x : E4, inner ℂ (φ x) (v' x)) =
        -(∫ x : E4, inner ℂ (directional φ i x) (u' x)) := h' φ hφ hφc
    rw [hFirst, hSecond, neg_add_rev, add_comm]
  exact hEq

private abbrev zeroOutside (K : Set E4) (u : L) : Prop :=
  ∀ᵐ x ∂(volume : Measure E4), x ∉ K → u x = 0

private theorem zeroOutside_zero (K : Set E4) : zeroOutside K 0 := by
  filter_upwards [Lp.coeFn_zero C4 2 (volume : Measure E4)] with x hx _
  exact hx

private theorem zeroOutside_smul {K : Set E4} {u : L} (r : ℝ) (hu : zeroOutside K u) :
    zeroOutside K (r • u) := by
  filter_upwards [Lp.coeFn_smul r u, hu] with x hx hz hxK
  rw [hx]
  change r • u x = 0
  rw [hz hxK, smul_zero]

private theorem zeroOutside_add {K : Set E4} {u v : L} (hu : zeroOutside K u)
    (hv : zeroOutside K v) : zeroOutside K (u + v) := by
  filter_upwards [Lp.coeFn_add u v, hu, hv] with x hx hux hvx hxK
  rw [hx]
  change u x + v x = 0
  rw [hux hxK, hvx hxK, add_zero]

private theorem jetRows_zero (K : Set E4) : actualJetRows K 0 :=
  ⟨zeroOutside_zero K, fun i => ⟨weakRow_zero i, zeroOutside_zero K⟩,
    fun _ j => ⟨weakRow_zero j, zeroOutside_zero K⟩⟩

private theorem jetRows_smul {K : Set E4} {p : Jet} (r : ℝ) (hp : actualJetRows K p) :
    actualJetRows K (r • p) :=
  ⟨zeroOutside_smul r hp.1,
    fun i => ⟨weakRow_smul r (hp.2.1 i).1, zeroOutside_smul r (hp.2.1 i).2⟩,
    fun i j => ⟨weakRow_smul r (hp.2.2 i j).1, zeroOutside_smul r (hp.2.2 i j).2⟩⟩

private theorem jetRows_add {K : Set E4} {p q : Jet} (hp : actualJetRows K p)
    (hq : actualJetRows K q) : actualJetRows K (p + q) :=
  ⟨zeroOutside_add hp.1 hq.1,
    fun i => ⟨weakRow_add (hp.2.1 i).1 (hq.2.1 i).1, zeroOutside_add (hp.2.1 i).2 (hq.2.1 i).2⟩,
    fun i j => ⟨weakRow_add (hp.2.2 i j).1 (hq.2.2 i j).1,
      zeroOutside_add (hp.2.2 i j).2 (hq.2.2 i j).2⟩⟩

private theorem weighted_partial_rows (K : Set E4) (c : ℕ → ℝ) (p : ℕ → Jet)
    (hRows : ∀ n, actualJetRows K (p n)) (s : Finset ℕ) :
    actualJetRows K (∑ n ∈ s, c n • p n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact jetRows_zero K
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn]
    exact jetRows_add (jetRows_smul (c n) (hRows n)) ih

private theorem series_slots (c : ℕ → ℝ) (p : ℕ → Jet)
    (hs : Summable (fun n => c n • p n)) :
    (series c p).1 = (∑' n, c n • (p n).1) ∧
      (∀ i, (series c p).2.1 i = (∑' n, c n • (p n).2.1 i)) ∧
      ∀ i j, (series c p).2.2 i j = (∑' n, c n • (p n).2.2 i j) := by
  have h : HasSum (fun n => c n • p n) (series c p) := hs.hasSum
  have hV := h.mapL (ContinuousLinearMap.fst ℝ L ((Fin 4 → L) × (Fin 4 → Fin 4 → L)))
  have hRows := h.mapL (ContinuousLinearMap.snd ℝ L ((Fin 4 → L) × (Fin 4 → Fin 4 → L)))
  have hFirst := hRows.mapL (ContinuousLinearMap.fst ℝ (Fin 4 → L) (Fin 4 → Fin 4 → L))
  have hSecond := hRows.mapL (ContinuousLinearMap.snd ℝ (Fin 4 → L) (Fin 4 → Fin 4 → L))
  refine ⟨hV.tsum_eq.symm, fun i => ?_, fun i j => ?_⟩
  · exact ((Pi.hasSum.mp hFirst) i).tsum_eq.symm
  · exact ((Pi.hasSum.mp ((Pi.hasSum.mp hSecond) i)) j).tsum_eq.symm

theorem the_same_summed_weak_jets_retain_their_actual_support :
    ∀ (K : Set E4) (c b : ℕ → ℝ) (p : ℕ → Jet),
      (∀ n, actualJetRows K (p n) ∧ ‖p n‖ ≤ b n) → Summable (fun n => |c n| * b n) →
      actualJetRows K (series c p) ∧
        (series c p).1 = (∑' n, c n • (p n).1) ∧
        (∀ i, (series c p).2.1 i = (∑' n, c n • (p n).2.1 i)) ∧
        ∀ i j, (series c p).2.2 i j = (∑' n, c n • (p n).2.2 i j) := by
  intro K c b p hp hs
  have hSum := (summable_weighted_norms c b p (fun n => (hp n).2) hs).of_norm
  have hTendsto : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, c n • p n) atTop (𝓝 (series c p)) :=
    hSum.hasSum.tendsto_sum_nat
  refine ⟨the_same_compact_weak_jet_rows_are_sequentially_closed K _ _
    (fun N => weighted_partial_rows K c p (fun n => (hp n).1) (Finset.range N)) hTendsto,
    series_slots c p hSum⟩



private def realInnerPairing : C4 →L[ℝ] C4 →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (inner ℂ)
      (fun _ _ _ => inner_add_left _ _ _)
      (fun _ _ _ => inner_smul_real_left _ _ _)
      (fun _ _ _ => inner_add_right _ _ _)
      (fun _ _ _ => inner_smul_real_right _ _ _))
    1 (fun u v => by
      change ‖inner ℂ u v‖ ≤ 1 * ‖u‖ * ‖v‖
      simpa only [one_mul] using norm_inner_le_norm u v)

private theorem smooth_weakRow {u : E4 → C4} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) (i : Fin 4) : firstWeakJet u (directional u i) i := by
  intro φ hφ hφc
  have hφp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdp : MemLp (directional φ i) 2 volume :=
    (directional_smooth hφ i).continuous.memLp_of_hasCompactSupport (hφc.fderiv_apply ℝ (basis i))
  have hup : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport huc
  have hdup : MemLp (directional u i) 2 volume :=
    (directional_smooth hu i).continuous.memLp_of_hasCompactSupport (huc.fderiv_apply ℝ (basis i))
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := realInnerPairing) (v := basis i)
    (pair_integrable hdp hup) (pair_integrable hφp hdup) (pair_integrable hφp hup)
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hu.differentiable (by simp) x)

private theorem raw_atom_rows_vanish_outside (K : Set E4) (χ : E4 → ℝ) (m : NNReal)
    (U : Propagator) (a : C4) (hCut : compactCutRows K χ m) :
    (∀ x, x ∉ K → atom χ U a x = 0) ∧
    (∀ i x, x ∉ K → atom1 χ U a i x = 0) ∧
    (∀ i j x, x ∉ K → atom2 χ U a i j x = 0) := by
  have hZero {x : E4} (hx : x ∉ K) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hmem => hx (hCut.2.1 hmem))
  have hFirst (i : Fin 4) {x : E4} (hx : x ∉ K) : cut1 χ i x = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun hmem => hx (hCut.2.1 (tsupport_fderiv_apply_subset ℝ (basis i) hmem)))
  have hSecond (i j : Fin 4) {x : E4} (hx : x ∉ K) : cut2 χ i j x = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun hmem => hx (hCut.2.1 ((tsupport_fderiv_apply_subset ℝ (basis i))
        (tsupport_fderiv_apply_subset ℝ (basis j) hmem))))
  exact ⟨fun x hx => by simp [atom, hZero hx],
    fun i x hx => by simp [atom1, hZero hx, hFirst i hx],
    fun i j x hx => by simp [atom2, hZero hx, hFirst i hx, hFirst j hx, hSecond i j hx]⟩

private theorem compactSupport_of_zeroOutside {K : Set E4} {f : E4 → C4}
    (hK : IsCompact K) (hF : ∀ x, x ∉ K → f x = 0) : HasCompactSupport f := by
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  exact fun x hx => not_not.mp (fun hne => hx (hF x hne))

private theorem smoothRead_has_actualJetRows (K : Set E4) (χ : E4 → ℝ) (a : C4)
    (m : NNReal) (A : Generator) (U : Propagator) (p : Jet) (hK : IsCompact K)
    (hCut : compactCutRows K χ m) (hLoop : loopRows A U)
    (hRead : readsSmoothAtom p χ U a) : actualJetRows K p := by
  obtain ⟨hZero, hFirstZero, hSecondZero⟩ := raw_atom_rows_vanish_outside K χ m U a hCut
  obtain ⟨hValue, hFirst, hSecond⟩ :=
    the_same_cut_holonomy_atom_has_its_actual_ordered_derivatives A U χ a hLoop hCut.1
  refine ⟨hRead.1.mono (fun x hx hxK => hx.trans (hZero x hxK)), ?_, ?_⟩
  · intro i
    have hRaw : firstWeakJet (atom χ U a) (atom1 χ U a i) i := by
      have hEq : directional (atom χ U a) i = atom1 χ U a i := funext (hFirst i).2
      rw [← hEq]
      exact smooth_weakRow hValue (compactSupport_of_zeroOutside hK hZero) i
    exact ⟨weakRow_congr hRaw hRead.1.symm (hRead.2.1 i).symm,
      (hRead.2.1 i).mono (fun x hx hxK => hx.trans (hFirstZero i x hxK))⟩
  · intro i j
    have hRaw : firstWeakJet (atom1 χ U a i) (atom2 χ U a i j) j := by
      have hEq : directional (atom1 χ U a i) j = atom2 χ U a i j := funext (hSecond i j).2
      rw [← hEq]
      exact smooth_weakRow (hFirst i).1 (compactSupport_of_zeroOutside hK (hFirstZero i)) j
    exact ⟨weakRow_congr hRaw (hRead.2.1 i).symm (hRead.2.2 i j).symm,
      (hRead.2.2 i j).mono (fun x hx hxK => hx.trans (hSecondZero i j x hxK))⟩

theorem the_same_approximate_holonomies_supply_the_actual_three_jet_family :
    ∀ (K : Set E4) (χ : ℕ → E4 → ℝ) (a : ℕ → C4) (m : ℕ → NNReal)
      (A : ℕ → ℕ → Generator) (U : ℕ → ℕ → Propagator) (V : ℕ → Propagator)
      (D : ℕ → D1) (H : ℕ → D2) (δ : ℕ → ℕ → NNReal),
      IsCompact K →
      (∀ n, compactCutRows K (χ n) (m n) ∧ sameCutApproximation K (A n) (U n) (V n) (D n) (H n) (δ n)) →
      ∃ (p : ℕ → ℕ → Jet) (q : ℕ → Jet),
        (∀ t n, readsSmoothAtom (p t n) (χ n) (U n t) (a n) ∧ actualJetRows K (p t n)) ∧
        (∀ n, sameAtomJets K (χ n) (V n) (D n) (H n) (a n) (q n).1 (q n).2.1 (q n).2.2 ∧
          actualJetRows K (q n) ∧ Tendsto (fun t => p t n) atTop (𝓝 (q n))) := by
  classical
  intro K χ a m A U V D H δ hK hFamily
  have hEach (n : ℕ) : ∃ (p : ℕ → Jet) (q : Jet),
      (∀ t, readsSmoothAtom (p t) (χ n) (U n t) (a n) ∧ actualJetRows K (p t)) ∧
      (sameAtomJets K (χ n) (V n) (D n) (H n) (a n) q.1 q.2.1 q.2.2 ∧
        actualJetRows K q ∧ Tendsto p atTop (𝓝 q)) := by
    have hCut := (hFamily n).1
    have hApp := (hFamily n).2
    obtain ⟨v, G, Q, vn, Gn, Qn, hActual, hRead, hV, hG, hQ⟩ :=
      the_same_cut_atom_has_its_actual_limit_weak_jets K (χ n) (a n) (m n)
        (A n) (U n) (V n) (D n) (H n) (δ n) hK hCut hApp
    let p : ℕ → Jet := fun t => (vn t, Gn t, Qn t)
    let q : Jet := (v, G, Q)
    have hPG : Tendsto Gn atTop (𝓝 G) := tendsto_pi_nhds.mpr hG
    have hPQ : Tendsto Qn atTop (𝓝 Q) := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hQ i)
    have hConv : Tendsto p atTop (𝓝 q) := hV.prodMk_nhds (hPG.prodMk_nhds hPQ)
    have hSmooth (t : ℕ) : readsSmoothAtom (p t) (χ n) (U n t) (a n) ∧ actualJetRows K (p t) := by
      have htRead : readsSmoothAtom (p t) (χ n) (U n t) (a n) := hRead t
      exact ⟨htRead, smoothRead_has_actualJetRows K (χ n) (a n) (m n)
        (A n t) (U n t) (p t) hK hCut ((hApp.2.2.1 t).2.1) htRead⟩
    exact ⟨p, q, hSmooth, hActual,
      the_same_compact_weak_jet_rows_are_sequentially_closed K p q (fun t => (hSmooth t).2) hConv,
      hConv⟩
  choose p q hp hq using hEach
  exact ⟨fun t n => p n t, q, fun t n => hp n t, hq⟩

private theorem norm_jet_le_iff (p : Jet) (b : ℝ) (hb : 0 ≤ b) :
    ‖p‖ ≤ b ↔ ‖p.1‖ ≤ b ∧ (∀ i, ‖p.2.1 i‖ ≤ b) ∧ ∀ i j, ‖p.2.2 i j‖ ≤ b := by
  simp only [norm_prod_le_iff, pi_norm_le_iff_of_nonneg hb]

private theorem norm_lp_le_of_read {u : L} {f : E4 → C4} {b : ℝ}
    (hb : 0 ≤ b) (hRead : (fun x => u x) =ᵐ[volume] f) (hf : eLpNorm f 2 volume ≤ ENNReal.ofReal b) :
    ‖u‖ ≤ b := by
  rw [Lp.norm_def, eLpNorm_congr_ae hRead]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans_eq (ENNReal.toReal_ofReal hb)

private theorem uniformReadEnvelope_bounds {χ : ℕ → E4 → ℝ} {a : ℕ → C4}
    {U : ℕ → ℕ → Propagator} {b : ℕ → ℝ} {p : ℕ → ℕ → Jet}
    (hEnv : uniformReadEnvelope χ a U b)
    (hp : ∀ t n, readsSmoothAtom (p t n) (χ n) (U n t) (a n)) :
    ∀ t n, ‖p t n‖ ≤ b n := by
  intro t n
  have hn := hEnv.1 n
  obtain ⟨h0, h1, h2⟩ := hEnv.2 t n
  have hRead := hp t n
  exact (norm_jet_le_iff (p t n) (b n) hn).mpr
    ⟨norm_lp_le_of_read hn hRead.1 h0,
      fun i => norm_lp_le_of_read hn (hRead.2.1 i) (h1 i),
      fun i j => norm_lp_le_of_read hn (hRead.2.2 i j) (h2 i j)⟩

theorem the_original_holonomy_series_has_its_same_strong_three_jet_limit :
    ∀ (K : Set E4) (χ : ℕ → E4 → ℝ) (a : ℕ → C4) (m : ℕ → NNReal)
      (A : ℕ → ℕ → Generator) (U : ℕ → ℕ → Propagator) (V : ℕ → Propagator)
      (D : ℕ → D1) (H : ℕ → D2) (δ : ℕ → ℕ → NNReal) (c b : ℕ → ℝ),
      IsCompact K →
      (∀ n, compactCutRows K (χ n) (m n) ∧ sameCutApproximation K (A n) (U n) (V n) (D n) (H n) (δ n)) →
      uniformReadEnvelope χ a U b → Summable (fun n => |c n| * b n) →
      ∃ (p : ℕ → ℕ → Jet) (q : ℕ → Jet),
        (∀ t n, readsSmoothAtom (p t n) (χ n) (U n t) (a n)) ∧
        (∀ n, sameAtomJets K (χ n) (V n) (D n) (H n) (a n) (q n).1 (q n).2.1 (q n).2.2) ∧
        (∀ t, actualJetRows K (series c (p t))) ∧ actualJetRows K (series c q) ∧
        Tendsto (fun t => series c (p t)) atTop (𝓝 (series c q)) := by
  intro K χ a m A U V D H δ c b hK hFamily hEnvelope hSum
  obtain ⟨p, q, hp, hq⟩ :=
    the_same_approximate_holonomies_supply_the_actual_three_jet_family K χ a m A U V D H δ hK hFamily
  have hRead : ∀ t n, readsSmoothAtom (p t n) (χ n) (U n t) (a n) := fun t n => (hp t n).1
  have hBound := uniformReadEnvelope_bounds hEnvelope hRead
  obtain ⟨hqBound, hConv⟩ := the_actual_dominated_atom_series_has_its_strong_limit c b p q hBound
    (fun n => (hq n).2.2) hSum
  have hRowsP (t : ℕ) : actualJetRows K (series c (p t)) :=
    (the_same_summed_weak_jets_retain_their_actual_support K c b (p t)
      (fun n => ⟨(hp t n).2, hBound t n⟩) hSum).1
  have hRowsQ : actualJetRows K (series c q) :=
    (the_same_summed_weak_jets_retain_their_actual_support K c b q
      (fun n => ⟨(hq n).2.1, hqBound n⟩) hSum).1
  exact ⟨p, q, hRead, fun n => (hq n).1, hRowsP, hRowsQ, hConv⟩


theorem the_same_strong_holonomy_limit_supplies_the_actual_higher_coulomb_graph :
    ∀ (K : Set E4) (χ : ℕ → E4 → ℝ) (a : ℕ → C4) (m d h : ℕ → NNReal)
      (A : ℕ → ℕ → Generator) (U : ℕ → ℕ → Propagator) (V : ℕ → Propagator)
      (D : ℕ → D1) (H : ℕ → D2) (δ : ℕ → ℕ → NNReal) (c b : ℕ → ℝ)
      (P : Fin 4 → E4 → Op) (Q : E4 → Op) (field g : E4 → C4) (C ε₀ : ℝ),
      IsCompact K →
      (∀ n, compactCutRows K (χ n) (m n) ∧ sameCutApproximation K (A n) (U n) (V n) (D n) (H n) (δ n)) →
      uniformReadEnvelope χ a U b → Summable (fun n => |c n| * b n) →
      (∀ n i, jointNorm K 4 (D n i) ≤ d n) → (∀ n i j, jointNorm K 2 (H n i j) ≤ h n) →
      Summable (fun n => |c n| * sameAtomBound K (a n) (m n) (d n) (h n)) →
      (∀ᵐ x ∂(volume : Measure E4), HasSum (fun n => c n • atom (χ n) (V n) (a n) x) (g x)) →
      (∀ i, ContDiff ℝ ∞ (P i) ∧ HasCompactSupport (P i)) → ContDiff ℝ ∞ Q → HasCompactSupport Q →
      Function.support field ⊆ K → Function.support g ⊆ K → MemLp field 2 volume →
      weakFirstOrder P Q field g → 0 ≤ C → 0 < ε₀ →
      (∀ f : E4 → C4, ContDiff ℝ ∞ f →
        tsupport f ⊆ K + Metric.closedBall (0 : E4) ε₀ →
        ∀ (i : Fin 4) (hD : MemLp (fun x => fderiv ℝ f x (basis i)) 2 volume)
          (hG : MemLp (actualFirstOrder P Q f) 2 volume), ‖hD.toLp _‖ ≤ C * ‖hG.toLp _‖) →
      ∃ (p : ℕ → ℕ → Jet) (q : ℕ → Jet),
        (∀ t n, readsSmoothAtom (p t n) (χ n) (U n t) (a n)) ∧
        (∀ n, sameAtomJets K (χ n) (V n) (D n) (H n) (a n) (q n).1 (q n).2.1 (q n).2.2) ∧
        Tendsto (fun t => series c (p t)) atTop (𝓝 (series c q)) ∧
        ((fun x : E4 => (series c q).1 x) =ᵐ[volume] g) ∧
        actualJetRows K (series c q) ∧ higherRows K field := by
  intro K χ a m d h A U V D H δ c b P Q field g C ε₀
    hK hFamily hEnv hSum hDBound hHBound hActualSum hPoint hP hQ hQc hFieldK hgK hField
    hWeak hC hε hEst
  obtain ⟨p, q, hRead, hActual, _, hRows, hLimit⟩ :=
    the_original_holonomy_series_has_its_same_strong_three_jet_limit K χ a m A U V D H δ c b
      hK hFamily hEnv hSum
  let bActual : ℕ → ℝ := fun n => sameAtomBound K (a n) (m n) (d n) (h n)
  have hAtomBounds (n : ℕ) :
      0 ≤ bActual n ∧ ‖(q n).1‖ ≤ bActual n ∧
        (∀ i, ‖(q n).2.1 i‖ ≤ bActual n) ∧ ∀ i j, ‖(q n).2.2 i j‖ ≤ bActual n := by
    exact the_actual_compact_weak_atom_has_its_mixed_lp_bound K (χ n) (a n) (m n) (d n) (h n)
      (V n) (D n) (H n) (q n).1 (q n).2.1 (q n).2.2 hK
      (hFamily n).1 (hFamily n).2.1 (hFamily n).2.2.1
      (fun i => ⟨((hFamily n).2.2.2.2.2.1 i).1, hDBound n i⟩)
      (fun i j => ⟨((hFamily n).2.2.2.2.2.2 i j).1, hHBound n i j⟩) (hActual n)
  have hNorm (n : ℕ) : ‖q n‖ ≤ bActual n :=
    (norm_jet_le_iff (q n) (bActual n) (hAtomBounds n).1).mpr (hAtomBounds n).2
  have hPointQ : ∀ᵐ x ∂(volume : Measure E4), HasSum (fun n => c n • (q n).1 x) (g x) := by
    have hEq : ∀ᵐ x ∂(volume : Measure E4), ∀ n, (q n).1 x = atom (χ n) (V n) (a n) x :=
      ae_all_iff.2 fun n => (hActual n).1
    filter_upwards [hPoint, hEq] with x hx he
    simpa only [he] using hx
  have hSumQ := OriginalCoulombForcingHasItsActualTwoWeakDerivatives.the_same_fixed_forcing_sum_has_its_actual_two_weak_derivatives
    c bActual (fun n => (q n).1) (fun n => (q n).2.1) (fun n => (q n).2.2) g
    (fun n => (hAtomBounds n).1) hActualSum
    (fun n => ⟨(hAtomBounds n).2.1,
      fun i => ⟨(hAtomBounds n).2.2.1 i, ((hActual n).2.1 i).2.1⟩,
      fun i j => ⟨(hAtomBounds n).2.2.2 i j, ((hActual n).2.2 i j).2.1⟩⟩) hPointQ
  have hValue : (fun x : E4 => (series c q).1 x) =ᵐ[volume] g := by
    have hProj := (series_slots c q (summable_weighted_norms c bActual q hNorm hActualSum).of_norm).1
    rw [hProj]
    exact hSumQ.2.1
  have hHigher : higherRows K field := by
    obtain ⟨J, J₂, J₃, hFirst, hSecond, hThird, hSupp1, hSupp2, hSupp3⟩ :=
      the_same_limit_atom_sum_supplies_the_original_coulomb_graph K χ a m d h A U V D H δ c P Q
        field g C ε₀ hK hFamily hDBound hHBound hActualSum hPoint hP hQ hQc hFieldK hgK
        hField hWeak hC hε hEst
    exact ⟨J, J₂, J₃, fun i => ⟨hFirst i, hSupp1 i⟩,
      fun i j => ⟨hSecond i j, hSupp2 i j⟩, fun i j k => ⟨hThird i j k, hSupp3 i j k⟩⟩
  exact ⟨p, q, hRead, hActual, hLimit, hValue, hRows, hHigher⟩



end KnotHolonomy.ProofExecution20261113.OriginalHolonomyForcingSeriesHaveTheirActualStrongLimits
