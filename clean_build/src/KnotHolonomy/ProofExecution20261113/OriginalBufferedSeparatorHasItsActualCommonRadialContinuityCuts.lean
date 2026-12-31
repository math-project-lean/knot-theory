import KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorHasItsActualCommonRegularExhaustion

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorHasItsActualCommonRadialContinuityCuts
open scoped Classical

private abbrev E237 := EuclideanSpace ℝ (Fin 4)

private theorem e237_countable_levels (f : E237 → ℝ) (hf : Continuous f)
    (μ : Measure E237) [IsFiniteMeasure μ] :
    {r : ℝ | 0 < μ {x | f x = r}}.Countable := by
  let A : ℝ → Set E237 := fun r => {x | f x = r}
  have hm (r : ℝ) : MeasurableSet (A r) := (isClosed_eq hf continuous_const).measurableSet
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro r s hrs
    refine Set.disjoint_left.2 ?_
    intro x hr hs
    change f x = r at hr
    change f x = s at hs
    exact hrs (hr.symm.trans hs)
  exact μ.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top hm hd
    (measure_ne_top μ _)

private theorem e237_good_between (bad : Set ℝ) (hc : bad.Countable) {a b : ℝ} (hab : a < b) :
    ∃ r : ℝ, r ∈ Set.Ioo a b ∧ r ∉ bad := by
  by_contra! h
  have hm : (volume : Measure ℝ) (Set.Ioo a b) = 0 :=
    (hc.mono fun r hr => h r hr).measure_zero _
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hm
  exact (not_le_of_gt (sub_pos.2 hab)) hm

private theorem e237_closed_eventual_upper {m : ℕ → FiniteMeasure E237}
    {L : FiniteMeasure E237} {F : Set E237} {a : ℝ≥0∞}
    (hm : Tendsto m atTop (𝓝 L)) (hF : IsClosed F)
    (ha : (L : Measure E237) F < a) :
    ∀ᶠ n in atTop, (m n : Measure E237) F < a :=
  eventually_lt_of_limsup_lt
    ((FiniteMeasure.limsup_measure_closed_le_of_tendsto hm hF).trans_lt ha)


private theorem e237_finite_open_eventual_lower {m : ℕ → FiniteMeasure E237}
    {L : FiniteMeasure E237} {G : Set E237} {a : ℝ≥0∞}
    (hm : Tendsto m atTop (𝓝 L)) (hG : IsOpen G)
    (ha : a < (L : Measure E237) G) :
    ∀ᶠ n in atTop, a < (m n : Measure E237) G := by
  have haFin : a ≠ (⊤ : ℝ≥0∞) :=
    (ha.trans (measure_lt_top (L : Measure E237) G)).ne
  have hGap : a.toReal < ((L : Measure E237) G).toReal :=
    (ENNReal.toReal_lt_toReal haFin (measure_lt_top (L : Measure E237) G).ne).2 ha
  let d := (((L : Measure E237) G).toReal - a.toReal) / 3
  have hd : 0 < d := by dsimp [d]; linarith
  have hTotal : Tendsto (fun n => ((m n : Measure E237) Set.univ).toReal)
      atTop (𝓝 (((L : Measure E237) Set.univ).toReal)) := by
    have h := (NNReal.continuous_coe.tendsto L.mass).comp hm.mass
    simpa only [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, Function.comp_def] using h
  have hComp : (L : Measure E237) Gᶜ <
      ENNReal.ofReal (((L : Measure E237) Gᶜ).toReal + d) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_lt_top (L : Measure E237) _).ne).2
      (lt_add_of_pos_right _ hd)
  have hAdd (M : FiniteMeasure E237) :
      ((M : Measure E237) G).toReal + ((M : Measure E237) Gᶜ).toReal =
        ((M : Measure E237) Set.univ).toReal := by
    rw [← ENNReal.toReal_add (measure_lt_top (M : Measure E237) G).ne
      (measure_lt_top (M : Measure E237) Gᶜ).ne,
      measure_add_measure_compl hG.measurableSet]
  filter_upwards [hTotal.eventually_const_lt (sub_lt_self _ hd),
    e237_closed_eventual_upper hm hG.isClosed_compl hComp] with n hTotalN hCompN
  have hCompN' : ((m n : Measure E237) Gᶜ).toReal <
      ((L : Measure E237) Gᶜ).toReal + d :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_lt_top (m n : Measure E237) _).ne).1 hCompN
  apply (ENNReal.toReal_lt_toReal haFin (measure_lt_top (m n : Measure E237) G).ne).1
  dsimp [d] at hTotalN hCompN'
  linarith [hAdd L, hAdd (m n)]




private theorem e237_set_limit {m : ℕ → FiniteMeasure E237} {L : FiniteMeasure E237}
    (h : Tendsto m atTop (𝓝 L)) (S : Set E237)
    (hBdy : (L : Measure E237) (frontier S) = 0) :
    Tendsto (fun n => (m n : Measure E237) S) atTop (𝓝 ((L : Measure E237) S)) := by
  have he : closure S \ frontier S = interior S := by
    rw [frontier]
    ext x
    simp only [Set.mem_sdiff]
    constructor
    · intro hx
      by_contra hn
      exact hx.2 ⟨hx.1, hn⟩
    · intro hx
      exact ⟨subset_closure (interior_subset hx), fun hn => hn.2 hx⟩
  have hClInt : (L : Measure E237) (interior S) = (L : Measure E237) (closure S) := by
    rw [← he]
    exact measure_sdiff_null' (measure_inter_null_of_null_right (closure S) hBdy)
  have hSmall : (L : Measure E237) (interior S) = (L : Measure E237) S :=
    le_antisymm (measure_mono interior_subset) ((measure_mono subset_closure).trans_eq hClInt.symm)
  have hBig : (L : Measure E237) (closure S) = (L : Measure E237) S :=
    hClInt.symm.trans hSmall
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have hLower : a < (L : Measure E237) (interior S) := by rw [hSmall]; exact ha
    filter_upwards [e237_finite_open_eventual_lower h isOpen_interior hLower] with n hn
    exact hn.trans_le (measure_mono interior_subset)
  · intro a ha
    have hUpper : (L : Measure E237) (closure S) < a := by rw [hBig]; exact ha
    filter_upwards [e237_closed_eventual_upper h isClosed_closure hUpper] with n hn
    exact (measure_mono subset_closure).trans_lt hn

private def e237_weight (μ : FiniteMeasure E237) (f : E237 →ᵇ NNReal) :
    FiniteMeasure E237 :=
  ⟨(μ : Measure E237).withDensity (fun x => (f x : ℝ≥0∞)), by
    apply isFiniteMeasure_withDensity
    let K : NNReal := Real.toNNReal (dist f (BoundedContinuousFunction.const E237 0))
    have hK (x : E237) : f x ≤ K := by
      have hx := BoundedContinuousFunction.dist_coe_le_dist (f := f)
        (g := BoundedContinuousFunction.const E237 (0 : NNReal)) x
      change dist (f x : ℝ) 0 ≤ dist f (BoundedContinuousFunction.const E237 (0 : NNReal)) at hx
      apply NNReal.coe_le_coe.1
      change (f x : ℝ) ≤ (Real.toNNReal (dist f (BoundedContinuousFunction.const E237 0)) : ℝ)
      rw [Real.coe_toNNReal _ dist_nonneg]
      exact (le_abs_self (f x : ℝ)).trans (by simpa only [Real.dist_eq, sub_zero] using hx)
    have hle : (∫⁻ x, (f x : ℝ≥0∞) ∂(μ : Measure E237)) ≤
        ∫⁻ _ : E237, (K : ℝ≥0∞) ∂(μ : Measure E237) := by
      apply lintegral_mono
      intro x
      exact ENNReal.coe_le_coe.2 (hK x)
    refine (hle.trans_lt ?_).ne
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩

private theorem e237_weight_tendsto {m : ℕ → FiniteMeasure E237} {L : FiniteMeasure E237}
    (h : Tendsto m atTop (𝓝 L)) (f : E237 →ᵇ NNReal) :
    Tendsto (fun n => e237_weight (m n) f) atTop (𝓝 (e237_weight L f)) := by
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.2
  intro g
  have hf : Measurable (fun x => (f x : ℝ≥0∞)) := ENNReal.continuous_coe.measurable.comp f.continuous.measurable
  have hg : Measurable (fun x => (g x : ℝ≥0∞)) := ENNReal.continuous_coe.measurable.comp g.continuous.measurable
  have he (p : FiniteMeasure E237) :
      (∫⁻ x, (g x : ℝ≥0∞) ∂(e237_weight p f : Measure E237)) =
        ∫⁻ x, ((f * g) x : ℝ≥0∞) ∂(p : Measure E237) := by
    change (∫⁻ x, (g x : ℝ≥0∞) ∂((p : Measure E237).withDensity _)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hf hg]
    simp only [Pi.mul_apply, BoundedContinuousFunction.mul_apply, ENNReal.coe_mul]
  simpa only [he] using (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 h (f * g))

private theorem e237_restrict_weak {m : ℕ → FiniteMeasure E237} {L : FiniteMeasure E237}
    (h : Tendsto m atTop (𝓝 L)) (S : Set E237) (hS : MeasurableSet S)
    (hBdy : (L : Measure E237) (frontier S) = 0) :
    Tendsto (fun n => (m n).restrict S) atTop (𝓝 (L.restrict S)) := by
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.2
  intro f
  have hBd' : (e237_weight L f : Measure E237) (frontier S) = 0 :=
    withDensity_absolutelyContinuous (L : Measure E237) (fun x => (f x : ℝ≥0∞)) hBdy
  have he (p : FiniteMeasure E237) :
      (e237_weight p f : Measure E237) S =
        ∫⁻ x, (f x : ℝ≥0∞) ∂(p.restrict S : Measure E237) := by
    change ((p : Measure E237).withDensity fun x => (f x : ℝ≥0∞)) S = _
    exact withDensity_apply _ hS
  simpa only [he] using e237_set_limit (e237_weight_tendsto h f) S hBd'


private theorem e237_radii
    (F : Finset E237) {R : ℝ} (hR : 0 < R)
    (L : Measure E237) (M : ℕ → Measure E237)
    [IsFiniteMeasure L] [∀ n, IsFiniteMeasure (M n)] :
    ∃ ρ : ℕ → ℝ, StrictAnti ρ ∧ (∀ i, 0 < ρ i ∧ ρ i < R) ∧
      Tendsto ρ atTop (𝓝 0) ∧
      (∀ p ∈ F, ∀ i, L {x | dist x p = ρ i} = 0 ∧
        ∀ n, M n {x | dist x p = ρ i} = 0) := by
  classical
  let badFor (p : E237) (μ : Measure E237) := {r : ℝ | 0 < μ {x | dist x p = r}}
  let bad := ⋃ p : ↥(F : Set E237), badFor p L ∪ ⋃ n, badFor p (M n)
  have hCount : bad.Countable := Set.countable_iUnion fun (p : ↥(F : Set E237)) =>
    (e237_countable_levels (fun x => dist x (p : E237)) (continuous_id.dist continuous_const) L).union
      (Set.countable_iUnion fun n =>
        e237_countable_levels (fun x => dist x (p : E237)) (continuous_id.dist continuous_const) (M n))
  let a : ℕ → ℝ := fun n => R * (1 / 2 : ℝ)^n
  have haPos (n : ℕ) : 0 < a n := mul_pos hR (pow_pos (by norm_num) n)
  have haStep (n : ℕ) : a (n + 1) < a n := by
    change R * (1 / 2 : ℝ)^(n+1) < R * (1 / 2 : ℝ)^n
    rw [pow_succ, ← mul_assoc]
    exact mul_lt_of_lt_one_right (haPos n) (by norm_num)
  have haMono : StrictAnti a := strictAnti_nat_of_succ_lt haStep
  have haLim : Tendsto a atTop (𝓝 0) := by
    have ht0 : Tendsto (fun _ : ℕ => R) atTop (𝓝 R) := tendsto_const_nhds
    have ht := ht0.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num))
    simpa only [a, mul_zero] using ht
  have hChoose (n : ℕ) : ∃ r : ℝ, r ∈ Ioo (a (n+1)) (a n) ∧ r ∉ bad :=
    e237_good_between bad hCount (haStep n)
  choose ρ hρ hAvoid using hChoose
  have hPos (i : ℕ) : 0 < ρ i := (haPos (i+1)).trans (hρ i).1
  refine ⟨ρ, strictAnti_nat_of_succ_lt (fun i => (hρ (i+1)).2.trans (hρ i).1),
    ?_, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds haLim
      (fun i => (hPos i).le) (fun i => (hρ i).2.le), ?_⟩
  · intro i
    have h0 : a 0 = R := by simp [a]
    exact ⟨hPos i, (hρ i).2.trans_le (h0 ▸ haMono.antitone (Nat.zero_le i))⟩
  · intro p hp i
    let pF : ↥(F : Set E237) := ⟨p, hp⟩
    refine ⟨le_antisymm (le_of_not_gt fun h => hAvoid i (mem_iUnion.2 ⟨pF, Or.inl h⟩)) bot_le, ?_⟩
    intro n
    exact le_antisymm (le_of_not_gt fun h =>
      hAvoid i (mem_iUnion.2 ⟨pF, Or.inr (mem_iUnion.2 ⟨n, h⟩)⟩)) bot_le

private theorem e237_union_insert (F : Finset E237) (p : E237) (s : E237 → Set E237) :
    (⋃ x ∈ insert p F, s x) = s p ∪ ⋃ x ∈ F, s x := by
  classical
  ext y
  simp only [mem_iUnion, Finset.mem_insert, mem_union]
  constructor
  · rintro ⟨x, (rfl | hx), hy⟩
    · exact Or.inl hy
    · exact Or.inr ⟨x, hx, hy⟩
  · rintro (hy | ⟨x, hx, hy⟩)
    · exact ⟨p, Or.inl rfl, hy⟩
    · exact ⟨x, Or.inr hx, hy⟩

private theorem e237_union_closed (F : Finset E237) (s : E237 → Set E237)
    (hs : ∀ p ∈ F, IsClosed (s p)) : IsClosed (⋃ p ∈ F, s p) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (isClosed_empty : IsClosed (∅ : Set E237))
  | @insert p F _ ih =>
      rw [e237_union_insert]
      exact (hs p (Finset.mem_insert_self p F)).union
        (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))

private theorem e237_null_union (F : Finset E237) (s : E237 → Set E237)
    (μ : Measure E237) (hs : ∀ p ∈ F, μ (s p) = 0) :
    μ (⋃ p ∈ F, s p) = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p F _ ih =>
      rw [e237_union_insert]
      exact measure_union_null (hs p (Finset.mem_insert_self p F))
        (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))

private theorem e237_frontier_union_null (F : Finset E237) (s : E237 → Set E237)
    (μ : Measure E237) (hs : ∀ p ∈ F, μ (frontier (s p)) = 0) :
    μ (frontier (⋃ p ∈ F, s p)) = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p F _ ih =>
      rw [e237_union_insert]
      have hSub : frontier (s p ∪ ⋃ x ∈ F, s x) ⊆
          frontier (s p) ∪ frontier (⋃ x ∈ F, s x) := by
        intro x hx
        rcases frontier_union_subset (s p) (⋃ y ∈ F, s y) hx with h | h
        · first | exact Or.inl h.1 | exact Or.inl h.2
        · first | exact Or.inr h.1 | exact Or.inr h.2
      exact measure_mono_null hSub
        (measure_union_null (hs p (Finset.mem_insert_self p F))
          (ih fun x hx => hs x (Finset.mem_insert_of_mem hx)))

private theorem e237_frontier_inter_null (μ : Measure E237) {A B : Set E237}
    (hA : μ (frontier A) = 0) (hB : μ (frontier B) = 0) :
    μ (frontier (A ∩ B)) = 0 := by
  have hSub : frontier (A ∩ B) ⊆ frontier A ∪ frontier B := by
    intro x hx
    rcases frontier_inter_subset A B hx with h | h
    · first | exact Or.inl h.1 | exact Or.inl h.2
    · first | exact Or.inr h.1 | exact Or.inr h.2
  exact measure_mono_null hSub (measure_union_null hA hB)

private abbrev e237_ballUnion (F : Finset E237) (r : ℝ) : Set E237 :=
  ⋃ p ∈ F, Metric.closedBall p r

private abbrev e237_ringUnion (F : Finset E237) (r d : ℝ) : Set E237 :=
  ⋃ p ∈ F, {x | |dist x p - r| ≤ d}

private theorem e237_cut_null (C : Set E237) (F : Finset E237) (r : ℝ)
    (μ : Measure E237) (hC : μ (frontier C) = 0)
    (hR : ∀ p ∈ F, μ {x | dist x p = r} = 0) :
    μ (frontier (C ∩ e237_ballUnion F r)) = 0 ∧
      μ (frontier (C \ (C ∩ e237_ballUnion F r))) = 0 := by
  have hU : μ (frontier (e237_ballUnion F r)) = 0 := by
    apply e237_frontier_union_null
    intro p hp
    exact measure_mono_null
      (frontier_le_subset_eq (continuous_id.dist continuous_const) continuous_const) (hR p hp)
  have hW := e237_frontier_inter_null μ hC hU
  refine ⟨hW, ?_⟩
  change μ (frontier (C ∩ (C ∩ e237_ballUnion F r)ᶜ)) = 0
  apply e237_frontier_inter_null μ hC
  simpa only [frontier_compl] using hW

private theorem e237_restrict_split {C W : Set E237}
    (μ : Measure E237) (hW : MeasurableSet W) (hSub : W ⊆ C) :
    μ.restrict C = μ.restrict W + μ.restrict (C \ W) := by
  have he := Measure.restrict_add_restrict_compl (μ := μ.restrict C) hW
  rw [Measure.restrict_restrict_of_subset hSub, Measure.restrict_restrict hW.compl,
    Set.inter_comm Wᶜ C] at he
  exact he.symm

private theorem e237_fixed {m : ℕ → FiniteMeasure E237} {L : FiniteMeasure E237}
    (hm : Tendsto m atTop (𝓝 L)) {C W : Set E237} (hW : MeasurableSet W)
    (hD : MeasurableSet (C \ W)) (hSub : W ⊆ C)
    (hWL : (L : Measure E237) (frontier W) = 0)
    (hDL : (L : Measure E237) (frontier (C \ W)) = 0) :
    ∃ (a b : ℕ → FiniteMeasure E237) (aLim bLim : FiniteMeasure E237),
      (aLim : Measure E237) = (L : Measure E237).restrict W ∧
      (bLim : Measure E237) = (L : Measure E237).restrict (C \ W) ∧
      (∀ n, (a n : Measure E237) = (m n : Measure E237).restrict W ∧
        (b n : Measure E237) = (m n : Measure E237).restrict (C \ W) ∧
        (m n : Measure E237).restrict C = (a n : Measure E237) + (b n : Measure E237)) ∧
      (L : Measure E237).restrict C = (aLim : Measure E237) + (bLim : Measure E237) ∧
      Tendsto a atTop (𝓝 aLim) ∧ Tendsto b atTop (𝓝 bLim) := by
  exact ⟨fun n => (m n).restrict W, fun n => (m n).restrict (C \ W),
    L.restrict W, L.restrict (C \ W), rfl, rfl,
    fun n => ⟨rfl, rfl, e237_restrict_split (m n : Measure E237) hW hSub⟩,
    e237_restrict_split (L : Measure E237) hW hSub,
    e237_restrict_weak hm W hW hWL, e237_restrict_weak hm (C \ W) hD hDL⟩

private theorem e237_collar {m : ℕ → FiniteMeasure E237} {L : FiniteMeasure E237}
    (hm : Tendsto m atTop (𝓝 L)) {C : Set E237} (hC : IsCompact C)
    (F : Finset E237) {r : ℝ} (hr : 0 < r)
    (hR : ∀ p ∈ F, (L : Measure E237) {x | dist x p = r} = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < r ∧
      let S := C ∩ e237_ringUnion F r d
      IsCompact S ∧ (L : Measure E237) S ≤ ENNReal.ofReal ε ∧
      ∀ᶠ n in atTop, (m n : Measure E237) S ≤ ENNReal.ofReal ε := by
  classical
  let d : ℕ → ℝ := fun i => r / 2 * (1 / 2 : ℝ)^i
  have hd (i : ℕ) : 0 < d i := mul_pos (by linarith) (pow_pos (by norm_num) i)
  have hdStep (i : ℕ) : d (i+1) < d i := by
    change r / 2 * (1 / 2 : ℝ)^(i+1) < d i
    rw [pow_succ, ← mul_assoc]
    exact mul_lt_of_lt_one_right (hd i) (by norm_num)
  have hdAnti := (strictAnti_nat_of_succ_lt hdStep).antitone
  have hdLim : Tendsto d atTop (𝓝 0) := by
    have ht0 : Tendsto (fun _ : ℕ => r / 2) atTop (𝓝 (r / 2)) := tendsto_const_nhds
    have ht := ht0.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num))
    simpa only [d, mul_zero] using ht
  let S (i : ℕ) := C ∩ e237_ringUnion F r (d i)
  have hRing (δ : ℝ) : IsClosed (e237_ringUnion F r δ) := by
    apply e237_union_closed
    intro p _
    exact isClosed_le (((continuous_id.dist continuous_const).sub continuous_const).abs)
      continuous_const
  have hCmp (i : ℕ) : IsCompact (S i) := hC.inter_right (hRing _)
  have hAnti : Antitone S := by
    intro i j hij x hx
    have hxj' : ∃ p ∈ F, |dist x p - r| ≤ d j := by
      simpa only [e237_ringUnion, mem_iUnion, exists_prop, mem_setOf_eq] using hx.2
    obtain ⟨p, hp, hxj⟩ := hxj'
    exact ⟨hx.1, mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hp,
      (show |dist x p - r| ≤ d j from hxj).trans (hdAnti hij)⟩⟩⟩
  have hNull : (L : Measure E237) (⋂ i, S i) = 0 := by
    apply measure_mono_null _ (e237_null_union F (fun p => {x | dist x p = r}) (L : Measure E237) hR)
    intro x hx
    by_contra hNo
    have ha (p : E237) (hp : p ∈ F) : 0 < |dist x p - r| := by
      have hne : dist x p ≠ r := fun he => hNo (mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hp, he⟩⟩)
      exact abs_pos.2 (sub_ne_zero.2 hne)
    have hEvAux (G : Finset E237) (hGF : G ⊆ F) :
        ∀ᶠ i in atTop, ∀ p ∈ G, d i < |dist x p - r| := by
      induction G using Finset.induction_on with
      | empty => simp
      | @insert p G _ ih =>
          have hp : p ∈ F := hGF (Finset.mem_insert_self p G)
          filter_upwards [hdLim.eventually_lt_const (ha p hp),
            ih (fun _ hz => hGF (Finset.mem_insert_of_mem hz))] with i hi hi'
          intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz'
          · exact hi
          · exact hi' z hz'
    have hEv := hEvAux F (fun _ hp => hp)
    obtain ⟨i, hi⟩ := hEv.exists
    have hSi := mem_iInter.1 hx i
    have hi'' : ∃ p ∈ F, |dist x p - r| ≤ d i := by
      simpa only [e237_ringUnion, mem_iUnion, exists_prop, mem_setOf_eq] using hSi.2
    obtain ⟨p, hp, hi'⟩ := hi''
    exact (not_lt_of_ge (show |dist x p - r| ≤ d i from hi')) (hi p hp)
  have hSLim : Tendsto (fun i => (L : Measure E237) (S i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hNull] using
      tendsto_measure_iInter_atTop (μ := (L : Measure E237))
        (fun i => (hCmp i).isClosed.measurableSet.nullMeasurableSet)
        hAnti ⟨0, measure_ne_top (L : Measure E237) _⟩
  obtain ⟨i, hi⟩ := (hSLim.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  have hi' : d i < r := (hdAnti (Nat.zero_le i)).trans_lt (show d 0 < r by simp [d]; linarith)
  exact ⟨d i, hd i, hi', hCmp i, hi.le,
    (e237_closed_eventual_upper hm (hCmp i).isClosed hi).mono fun _ hn => hn.le⟩

private theorem e237_cut_difference (C : Set E237) (F : Finset E237) {r q d : ℝ}
    (hq : |q-r| < d) :
    ((C ∩ e237_ballUnion F q) \ (C ∩ e237_ballUnion F r)) ⊆ C ∩ e237_ringUnion F r d ∧
    ((C ∩ e237_ballUnion F r) \ (C ∩ e237_ballUnion F q)) ⊆ C ∩ e237_ringUnion F r d := by
  refine ⟨?_, ?_⟩
  · intro x hx
    have hpq' : ∃ p ∈ F, dist x p ≤ q := by
      simpa only [e237_ballUnion, mem_iUnion, exists_prop, Metric.mem_closedBall] using hx.1.2
    obtain ⟨p, hp, hpq⟩ := hpq'
    have hpr : r < dist x p := by
      apply lt_of_not_ge
      intro hl
      exact hx.2 ⟨hx.1.1, mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hp, Metric.mem_closedBall.2 hl⟩⟩⟩
    refine ⟨hx.1.1, mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hp, ?_⟩⟩⟩
    change |dist x p - r| ≤ d
    rw [abs_of_nonneg (sub_nonneg.2 hpr.le)]
    have hb := (abs_lt.1 hq).2
    linarith
  · intro x hx
    have hpr' : ∃ p ∈ F, dist x p ≤ r := by
      simpa only [e237_ballUnion, mem_iUnion, exists_prop, Metric.mem_closedBall] using hx.1.2
    obtain ⟨p, hp, hpr⟩ := hpr'
    have hpq : q < dist x p := by
      apply lt_of_not_ge
      intro hl
      exact hx.2 ⟨hx.1.1, mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hp, Metric.mem_closedBall.2 hl⟩⟩⟩
    refine ⟨hx.1.1, mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hp, ?_⟩⟩⟩
    change |dist x p - r| ≤ d
    rw [abs_of_nonpos (sub_nonpos.2 hpr)]
    have hb := (abs_lt.1 hq).1
    linarith

private theorem e237_measure_toReal_near (μ : Measure E237) [IsFiniteMeasure μ]
    {A B S : Set E237} (hAB : A \ B ⊆ S) (hBA : B \ A ⊆ S) :
    |(μ A).toReal - (μ B).toReal| ≤ (μ S).toReal := by
  classical
  have aux {X Y : Set E237} (hXY : X \ Y ⊆ S) :
      (μ X).toReal ≤ (μ Y).toReal + (μ S).toReal := by
    have hs : X ⊆ Y ∪ S := by
      intro x hx
      by_cases hy : x ∈ Y
      · exact Or.inl hy
      · exact Or.inr (hXY ⟨hx, hy⟩)
    have hle : μ X ≤ μ Y + μ S := (measure_mono hs).trans (measure_union_le _ _)
    rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hle
  exact abs_le.2 ⟨by linarith [aux hBA], by linarith [aux hAB]⟩

private theorem e237_compl_diff_bound {C A B S : Set E237} (hAB : A \ B ⊆ S) :
    (C \ B) \ (C \ A) ⊆ S := by
  intro x hx
  have ha : x ∈ A := by
    by_contra hn
    exact hx.2 ⟨hx.1.1, hn⟩
  exact hAB ⟨ha, hx.1.2⟩

private theorem e237_moving {m : ℕ → FiniteMeasure E237} {L : FiniteMeasure E237}
    (hm : Tendsto m atTop (𝓝 L)) {C : Set E237} (hC : IsCompact C)
    (F : Finset E237) {r : ℝ} (hr : 0 < r)
    (hCL : (L : Measure E237) (frontier C) = 0)
    (hR : ∀ p ∈ F, (L : Measure E237) {x | dist x p = r} = 0)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 r)) :
    let W := C ∩ e237_ballUnion F r
    let Q := fun n => C ∩ e237_ballUnion F (q n)
    Tendsto (fun n => (m n : Measure E237) (Q n)) atTop (𝓝 ((L : Measure E237) W)) ∧
    Tendsto (fun n => (m n : Measure E237) (C \ Q n)) atTop
      (𝓝 ((L : Measure E237) (C \ W))) := by
  let W := C ∩ e237_ballUnion F r
  let Q (n : ℕ) := C ∩ e237_ballUnion F (q n)
  have hW := e237_cut_null C F r (L : Measure E237) hCL hR
  have hBound (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop,
        |((m n : Measure E237) (Q n)).toReal - ((m n : Measure E237) W).toReal| ≤ ε ∧
        |((m n : Measure E237) (C \ Q n)).toReal -
          ((m n : Measure E237) (C \ W)).toReal| ≤ ε := by
    obtain ⟨d, hd, _, _, _, hB⟩ := e237_collar hm hC F hr hR hε
    have hqEv := (Metric.tendsto_nhds.1 hq) d hd
    filter_upwards [hB, hqEv] with n hn hqn
    have hΔ := e237_cut_difference C F (r := r) (q := q n) (d := d) (by simpa only [Real.dist_eq] using hqn)
    let μ : Measure E237 := m n
    have hx : (μ (C ∩ e237_ringUnion F r d)).toReal ≤ ε := by
      simpa only [ENNReal.toReal_ofReal hε.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    exact ⟨(e237_measure_toReal_near μ hΔ.1 hΔ.2).trans hx,
      (e237_measure_toReal_near μ (e237_compl_diff_bound hΔ.2) (e237_compl_diff_bound hΔ.1)).trans hx⟩
  have liftLimit (Q' : ℕ → Set E237) (W' : Set E237)
      (hFront : (L : Measure E237) (frontier W') = 0)
      (hNear : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        |((m n : Measure E237) (Q' n)).toReal - ((m n : Measure E237) W').toReal| ≤ ε) :
      Tendsto (fun n => (m n : Measure E237) (Q' n)) atTop (𝓝 ((L : Measure E237) W')) := by
    have hFix := (ENNReal.continuousAt_toReal (measure_ne_top (L : Measure E237) W')).tendsto.comp
      (e237_set_limit hm W' hFront)
    have hMov : Tendsto (fun n => ((m n : Measure E237) (Q' n)).toReal) atTop
        (𝓝 (((L : Measure E237) W').toReal)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      have hε2 : 0 < ε / 2 := by linarith
      filter_upwards [hNear (ε / 2) hε2, (Metric.tendsto_nhds.1 hFix) (ε / 2) hε2] with n hn hfn
      have h := dist_triangle (((m n : Measure E237) (Q' n)).toReal)
        (((m n : Measure E237) W').toReal) (((L : Measure E237) W').toReal)
      simp only [Function.comp_apply, Real.dist_eq] at hfn ⊢
      simp only [Real.dist_eq] at h
      linarith
    simpa only [Function.comp_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      (ENNReal.continuous_ofReal.tendsto (((L : Measure E237) W').toReal)).comp hMov
  exact ⟨liftLimit Q W hW.1 (fun ε hε => (hBound ε hε).mono fun _ hn => hn.1),
    liftLimit (fun n => C \ Q n) (C \ W) hW.2
      (fun ε hε => (hBound ε hε).mono fun _ hn => hn.2)⟩


private theorem e237_radial :
    ∀ (marks : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (rCap : ℝ)
      (C : ℕ → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (limitMeasure : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (stageMeasure : ℕ → Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (hLim : IsFiniteMeasure limitMeasure) (hStage : ∀ n, IsFiniteMeasure (stageMeasure n)),
        let weakTopology : TopologicalSpace (FiniteMeasure (EuclideanSpace ℝ (Fin 4))) :=
          MeasureTheory.FiniteMeasure.instTopologicalSpace (Ω := EuclideanSpace ℝ (Fin 4))
        let weakTo := fun (f : ℕ → FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (g : FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
          @Filter.Tendsto ℕ (FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) f atTop
            (@nhds (FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) weakTopology g)
        weakTo (fun n => ⟨stageMeasure n, hStage n⟩) ⟨limitMeasure, hLim⟩ →
        0 < rCap →
        (∀ j, IsCompact (C j) ∧ limitMeasure (frontier (C j)) = 0 ∧
          ∀ n, stageMeasure n (frontier (C j)) = 0) →
        ∃ ρ : ℕ → ℝ,
          let W := fun (j i : ℕ) (F : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
            C j ∩ ⋃ p ∈ F, Metric.closedBall p (ρ i)
          StrictAnti ρ ∧ (∀ i, 0 < ρ i ∧ ρ i < rCap) ∧ Tendsto ρ atTop (𝓝 0) ∧
          (∀ p ∈ marks, ∀ i,
            limitMeasure {x | dist x p = ρ i} = 0 ∧
              ∀ n, stageMeasure n {x | dist x p = ρ i} = 0) ∧
          (∀ j i (F : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), F ⊆ marks →
            IsCompact (W j i F) ∧
            limitMeasure (frontier (W j i F)) = 0 ∧
            limitMeasure (frontier (C j \ W j i F)) = 0 ∧
            (∀ n, stageMeasure n (frontier (W j i F)) = 0 ∧
              stageMeasure n (frontier (C j \ W j i F)) = 0) ∧
            ∃ (a b : ℕ → FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (aLim bLim : FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
              (aLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = limitMeasure.restrict (W j i F) ∧
              (bLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = limitMeasure.restrict (C j \ W j i F) ∧
              (∀ n, (a n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = (stageMeasure n).restrict (W j i F) ∧
                (b n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = (stageMeasure n).restrict (C j \ W j i F) ∧
                (stageMeasure n).restrict (C j) = (a n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) + (b n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)) ∧
              limitMeasure.restrict (C j) = (aLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) + (bLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) ∧
              weakTo a aLim ∧ weakTo b bLim) ∧
          (∀ j i (F : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), F ⊆ marks → ∀ ε : ℝ, 0 < ε →
            ∃ δ : ℝ, 0 < δ ∧ δ < ρ i ∧
              let band := C j ∩ ⋃ p ∈ F, {x | |dist x p - ρ i| ≤ δ}
              IsCompact band ∧ limitMeasure band ≤ ENNReal.ofReal ε ∧
              ∀ᶠ n in atTop, stageMeasure n band ≤ ENNReal.ofReal ε) ∧
          (∀ j i (F : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), F ⊆ marks →
            ∀ q : ℕ → ℝ, Tendsto q atTop (𝓝 (ρ i)) →
              let Q := fun n => C j ∩ ⋃ p ∈ F, Metric.closedBall p (q n)
              Tendsto (fun n => stageMeasure n (Q n)) atTop (𝓝 (limitMeasure (W j i F))) ∧
              Tendsto (fun n => stageMeasure n (C j \ Q n)) atTop
                (𝓝 (limitMeasure (C j \ W j i F)))) := by

  classical
  intro marks rCap C limitMeasure stageMeasure hLim hStage weakTopology weakTo hConverges hCap hC
  let M : ℕ → FiniteMeasure E237 := fun n => ⟨stageMeasure n, hStage n⟩
  let L : FiniteMeasure E237 := ⟨limitMeasure, hLim⟩
  have hM : Tendsto M atTop (𝓝 L) := hConverges
  obtain ⟨ρ, hAnti, hρ, hZero, hSphere⟩ :=
    @e237_radii marks rCap hCap limitMeasure stageMeasure hLim hStage
  refine ⟨ρ, hAnti, hρ, hZero, hSphere, ?_, ?_, ?_⟩
  · intro j i F hSub
    let W := C j ∩ e237_ballUnion F (ρ i)
    have hW : IsCompact W := (hC j).1.inter_right
      (e237_union_closed F (fun p => Metric.closedBall p (ρ i)) (fun _ _ => Metric.isClosed_closedBall))
    have hL := e237_cut_null (C j) F (ρ i) limitMeasure (hC j).2.1
      (fun p hp => (hSphere p (hSub hp) i).1)
    have hStage' (n : ℕ) := e237_cut_null (C j) F (ρ i) (stageMeasure n) ((hC j).2.2 n)
      (fun p hp => (hSphere p (hSub hp) i).2 n)
    have hWmeas := hW.isClosed.measurableSet
    exact ⟨hW, hL.1, hL.2, hStage',
      e237_fixed hM (C := C j) hWmeas ((hC j).1.isClosed.measurableSet.diff hWmeas)
        inter_subset_left hL.1 hL.2⟩
  · intro j i F hSub ε hε
    exact e237_collar hM (hC j).1 F (hρ i).1
      (fun p hp => (hSphere p (hSub hp) i).1) hε
  · intro j i F hSub q hq
    exact e237_moving hM (hC j).1 F (hρ i).1 (hC j).2.1
      (fun p hp => (hSphere p (hSub hp) i).1) q hq

theorem the_same_buffered_separator_has_its_actual_common_radial_continuity_cuts :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V),
    ∃ (X : Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) (tr : KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec : ℝ),
      KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.actualTraceGraph X tr ∧ IsClosed (X : Set (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
    ∀ (ν ell : ℕ) [NeZero ν] (K₀ O U Vreg : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (marks : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (rCap : ℝ) (x₀ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (g₀ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField)
      (A : ℕ → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) (J : ℕ → Fin 4 → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
      (e : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (M α : ℝ) (ι : ℕ → ℕ)
      (Y : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ℕ → ℝ) (Kwin : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (old : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (oldRadius : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (limitMeasure : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (stageMeasure : ℕ → Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
      (εGeom : ℝ),
      let D := fun k (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => x₀ + KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerDeck ν k (x - x₀)
      let d₀ := fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => Real.sqrt ((g₀ x).det)
      let F₀ := fun n x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => A n i x) (fun i j => J n i j x)
      let ξ₀ := fun n x => KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.positiveProjectedPair (g₀ x) (KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.nativePairRead (F₀ n x))
      let observed := fun n => (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).withDensity (fun x => ENNReal.ofReal (e n x))
      let base := fun n (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => Y n + s n • x
      let baseEnergy := fun n x => (s n)^4 * e (ι n) (base n x)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
      x₀ ∈ U → g₀ x₀ = 1 → Measurable g₀ →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
      (∀ x ∈ U, (g₀ x).PosDef) →
      (∀ k x, x ∈ U → D k x ∈ U → ∀ i j : Fin 4,
        g₀ (D k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerRotationEntry ν k i p * g₀ x p q * KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerRotationEntry ν k j q) →
      (∀ n, KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph.OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict U)] fun x =>
        ∑ j : Fin 4, KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerRotationEntry ν k j i •
          KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerLift ν ell k)⁻¹ (A n j (D k x))) →
      (∀ n, Integrable (e n) (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) ∧
        e n =ᵐ[((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict U)] fun x =>
          KnotHolonomy.ProofExecution20261113.OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy.protectedCurvatureDensity (d₀ x) g₀ x (F₀ n x)) →
      (∀ n x, 0 ≤ e n x) →
      0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16.physicalVolume U d₀) ∧
        eLpNorm (fun x => ξ₀ n x p) ⊤ (KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16.physicalVolume U d₀) ≤ ENNReal.ofReal M) →
      0 < α → α < ε^2 →
      Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) →
      (∀ n, 0 < s n) →
      0 < rCap →
      IsOpen Vreg → Vreg ⊆ interior Kwin →
      (∃ R : ℝ, 0 < R ∧ Vreg ⊆ Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) R) →
      (∀ Cpt : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, IsCompact Cpt → Cpt ⊆ Vreg →
        KnotHolonomy.ProofExecution20261113.OriginalSeparatorResidualHasItsBufferedPhysicalGoodCharts.BufferedOriginalResidualCover
          Cpt Kwin old oldRadius limitMeasure stageMeasure (fun n => observed (ι n))
            Y s α εGeom) →
      ∀ (hLim : IsFiniteMeasure limitMeasure) (hStage : ∀ n, IsFiniteMeasure (stageMeasure n)),
        let weakTopology : TopologicalSpace (FiniteMeasure (EuclideanSpace ℝ (Fin 4))) :=
          MeasureTheory.FiniteMeasure.instTopologicalSpace (Ω := EuclideanSpace ℝ (Fin 4))
        let weakTo := fun (f : ℕ → FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (g : FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
          @Filter.Tendsto ℕ (FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) f atTop
            (@nhds (FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) weakTopology g)
        weakTo (fun n => ⟨stageMeasure n, hStage n⟩) ⟨limitMeasure, hLim⟩ →
        ∃ (t : ℕ → ℝ) (C : ℕ → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (ρ : ℕ → ℝ),
          let W := fun (j i : ℕ) (F : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
            C j ∩ ⋃ p ∈ F, Metric.closedBall p (ρ i)
          StrictAnti ρ ∧ (∀ i, 0 < ρ i ∧ ρ i < rCap) ∧ Tendsto ρ atTop (𝓝 0) ∧
          (∀ p ∈ marks, ∀ i,
            limitMeasure {x | dist x p = ρ i} = 0 ∧
              ∀ n, stageMeasure n {x | dist x p = ρ i} = 0) ∧
          StrictAnti t ∧ (∀ j, 0 < t j) ∧ Tendsto t atTop (𝓝 0) ∧
          (∀ j, C j = {x | t j ≤ Metric.infDist x Vregᶜ} ∧
            IsCompact (C j) ∧ C j ⊆ Vreg ∧ C j ⊆ interior (C (j + 1)) ∧
            frontier (C j) ⊆ {x | Metric.infDist x Vregᶜ = t j} ∧
            limitMeasure (frontier (C j)) = 0 ∧
            ∀ n, stageMeasure n (frontier (C j)) = 0) ∧
          (⋃ j, interior (C j)) = Vreg ∧
          (⋃ j, C j) = Vreg ∧
          Tendsto (fun j => limitMeasure (C j)) atTop (𝓝 (limitMeasure Vreg)) ∧
          Tendsto (fun j => limitMeasure ((C j)ᶜ)) atTop (𝓝 (limitMeasure Vregᶜ)) ∧
          (∀ j, ∃ (a b : ℕ → FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (aLim bLim : FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
            (aLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = limitMeasure.restrict (C j) ∧
            (bLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = limitMeasure.restrict (C j)ᶜ ∧
            (∀ n, (a n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = (stageMeasure n).restrict (C j) ∧
              (b n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = (stageMeasure n).restrict (C j)ᶜ ∧
              stageMeasure n = (a n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) + (b n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)) ∧
            weakTo a aLim ∧ weakTo b bLim) ∧
          (∀ j i (F : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), F ⊆ marks →
            IsCompact (W j i F) ∧
            limitMeasure (frontier (W j i F)) = 0 ∧
            limitMeasure (frontier (C j \ W j i F)) = 0 ∧
            (∀ n, stageMeasure n (frontier (W j i F)) = 0 ∧
              stageMeasure n (frontier (C j \ W j i F)) = 0) ∧
            ∃ (a b : ℕ → FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (aLim bLim : FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
              (aLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = limitMeasure.restrict (W j i F) ∧
              (bLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = limitMeasure.restrict (C j \ W j i F) ∧
              (∀ n, (a n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = (stageMeasure n).restrict (W j i F) ∧
                (b n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = (stageMeasure n).restrict (C j \ W j i F) ∧
                (stageMeasure n).restrict (C j) = (a n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) + (b n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)) ∧
              limitMeasure.restrict (C j) = (aLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) + (bLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) ∧
              weakTo a aLim ∧ weakTo b bLim) ∧
          (∀ j i (F : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), F ⊆ marks → ∀ ε : ℝ, 0 < ε →
            ∃ δ : ℝ, 0 < δ ∧ δ < ρ i ∧
              let band := C j ∩ ⋃ p ∈ F, {x | |dist x p - ρ i| ≤ δ}
              IsCompact band ∧ limitMeasure band ≤ ENNReal.ofReal ε ∧
              ∀ᶠ n in atTop, stageMeasure n band ≤ ENNReal.ofReal ε) ∧
          (∀ j i (F : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), F ⊆ marks →
            ∀ q : ℕ → ℝ, Tendsto q atTop (𝓝 (ρ i)) →
              let Q := fun n => C j ∩ ⋃ p ∈ F, Metric.closedBall p (q n)
              Tendsto (fun n => stageMeasure n (Q n)) atTop (𝓝 (limitMeasure (W j i F))) ∧
              Tendsto (fun n => stageMeasure n (C j \ Q n)) atTop
                (𝓝 (limitMeasure (C j \ W j i F)))) ∧
          ∀ j : ℕ,
          let Cpt := C j
          ∃ (centers : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (radius : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (parent : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
        (Nbuffer N : ℕ) (τ : ℕ → ℕ) (cells : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (cellMass : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ≥0∞),
      let l := fun n c => s n * radius c
      let ψ := fun n c (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => base n c + l n c • x
      let eChart := fun n c x => (l n c)^4 * e (ι n) (ψ n c x)
      let tail := fun n : ℕ => n + N + Nbuffer
      let chart := fun c (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => c + radius c • x
      Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
      (∀ c ∈ centers, c ∈ Cpt ∧ parent c ∈ old ∧ 0 < radius c ∧
        radius c < εGeom ∧ radius c ≤ 1 / 8 ∧
        Metric.closedBall c (radius c) ⊆ Metric.ball (parent c) (oldRadius (parent c)) ∧
        Metric.closedBall c (radius c) ⊆ interior Kwin ∧
        limitMeasure (Metric.closedBall c (radius c)) < ENNReal.ofReal α) ∧
      (∀ n, stageMeasure (tail n) Cpt ≤ (centers.card : ℝ≥0∞) * ENNReal.ofReal α) ∧
      (∀ n c, c ∈ centers → ∀ B : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, MeasurableSet B → B ⊆ Metric.closedBall 0 1 →
        stageMeasure (tail n) (chart c '' B) = observed (ι (tail n)) (ψ (tail n) c '' B)) ∧
      StrictMono tail ∧ StrictMono τ ∧ (StrictMono ι → StrictMono (ι ∘ tail ∘ τ)) ∧
      (∀ n, (∫ x in Cpt, baseEnergy (tail n) x) ≤ (centers.card : ℝ) * α) ∧
      (∀ n c, c ∈ centers →
        observed (ι (tail n)) (Metric.closedBall (base (tail n) c) (l (tail n) c)) < ENNReal.ofReal α) ∧
      (∀ c ∈ centers, MeasurableSet (cells c) ∧ cells c ⊆ Cpt ∩ Metric.ball c (radius c / 8)) ∧
      (∀ c ∈ centers, ∀ d ∈ centers, c ≠ d → Disjoint (cells c) (cells d)) ∧
      (⋃ c ∈ centers, cells c) = Cpt ∧
      Tendsto (fun n => stageMeasure (tail (τ n)) Cpt) atTop (𝓝 (∑ c ∈ centers, cellMass c)) ∧
      (∑ c ∈ centers, cellMass c) ≤ (centers.card : ℝ≥0∞) * ENNReal.ofReal α ∧
      ∃ (νres : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (err : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℕ → ℝ),
      (∀ (hLim : IsFiniteMeasure limitMeasure) (hStage : ∀ n, IsFiniteMeasure (stageMeasure n)),
        let weakTopology : TopologicalSpace (FiniteMeasure (EuclideanSpace ℝ (Fin 4))) :=
          MeasureTheory.FiniteMeasure.instTopologicalSpace (Ω := EuclideanSpace ℝ (Fin 4))
        @Filter.Tendsto ℕ (FiniteMeasure (EuclideanSpace ℝ (Fin 4)))
          (fun n => ⟨stageMeasure n, hStage n⟩) atTop
          (@nhds (FiniteMeasure (EuclideanSpace ℝ (Fin 4))) weakTopology ⟨limitMeasure, hLim⟩) →
        let δν := limitMeasure - νres
        νres ≤ limitMeasure.restrict Cpt ∧
        νres.restrict (interior Cpt) = limitMeasure.restrict (interior Cpt) ∧
        (limitMeasure (frontier Cpt) = 0 → νres = limitMeasure.restrict Cpt) ∧
        IsFiniteMeasure δν ∧ δν (interior Cpt) = 0 ∧
        limitMeasure = νres + δν ∧
        δν Set.univ = limitMeasure Set.univ - νres Set.univ ∧
        (∀ B : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, MeasurableSet B →
          δν (B ∩ Cptᶜ) = limitMeasure (B ∩ Cptᶜ)) ∧
        ∀ (w : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (M₀ : ℝ), Measurable w → 0 ≤ M₀ → (∀ x, ‖w x‖ ≤ M₀) →
          Integrable w limitMeasure ∧ Integrable w νres ∧ Integrable w δν ∧
          (∫ x, w x ∂limitMeasure) = (∫ x, w x ∂νres) + (∫ x, w x ∂δν)) ∧
      νres = limitMeasure.restrict Cpt ∧
      IsFiniteMeasure νres ∧ νres Cptᶜ = 0 ∧
      νres Cpt = ∑ c ∈ centers, cellMass c ∧
      (∀ c ∈ centers, νres (cells c) = cellMass c) ∧
      (∀ c ∈ centers, ∀ n, 0 ≤ err c n) ∧
      (∀ c ∈ centers, Tendsto (err c) atTop (𝓝 0)) ∧
      (∀ n B, MeasurableSet B →
        ‖(stageMeasure (tail (τ n)) (B ∩ Cpt)).toReal - (νres B).toReal‖ ≤ ∑ c ∈ centers, err c n) ∧
      (∀ B, MeasurableSet B →
        Tendsto (fun n => stageMeasure (tail (τ n)) (B ∩ Cpt)) atTop (𝓝 (νres B))) ∧
      (∀ (w : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (M₀ : ℝ), Measurable w → 0 ≤ M₀ → (∀ x, ‖w x‖ ≤ M₀) →
        ∀ n, ‖(∫ x in Cpt, w x ∂(stageMeasure (tail (τ n)))) - (∫ x, w x ∂νres)‖ ≤
          M₀ * ∑ c ∈ centers, err c n) ∧
      ∀ c ∈ centers,
        ∃ (localOrder : ℕ) (_ : NeZero localOrder) (q G gm : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField)
          (d : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (normal : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Sphere → Fin 4 → ℝ)
          (Γ : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
          (F : ℕ → KnotHolonomy.ProofExecution20261113.OriginalDilationCurvatureHasItsActualCriticalSlots.Curvature 2) (aGauge : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) (v : ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
          (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V 4 KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ),
          let Fg := fun n x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
          let f := fun n x => KnotHolonomy.ProofExecution20261113.OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy.protectedCurvatureDensity (d n x) (q n) x (Fg n x)
          let fixed := ∀ n (k : ℤ), KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerDeck ν k (base (n + Nbuffer) c - x₀) = base (n + Nbuffer) c - x₀
          (fixed → localOrder = ν) ∧ (¬ fixed → localOrder = 1) ∧
          (∀ n k x, ψ (tail n) c (KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerDeck localOrder k x) =
            x₀ + KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerDeck localOrder k (ψ (tail n) c x - x₀)) ∧
          (∀ n, 0 < l (tail n) c ∧ l (tail n) c ≤ 1 ∧ ψ (tail n) c '' KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.ClosedBall ⊆ U) ∧
          (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) ∧
          (∀ n x, x ∈ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.ClosedBall → (q n x).PosDef ∧ q n x = g₀ (ψ (tail n) c x) ∧
            q n x = gm n x ∧ (1 / 2 : ℝ) ≤ d n x ∧ d n x ≤ 2) ∧
          (∀ n, KnotHolonomy.ProofExecution20261113.OriginalBallMetricChoicesShareTheirActualFirstRows.physicalCoefficientRows (q n) (d n) (G n) (normal n)) ∧
          (∀ n, Measurable (gm n)) ∧
          (∀ n j i, Measurable (fun x => (gm n x)⁻¹ j i)) ∧
          (∀ n j i k, Measurable (fun x => Γ n x j i k)) ∧
          (∀ n x j i k, x ∈ Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (3 / 16) →
            Γ n x j i k = OriginalMovedRescalingCombinesItsActualMetricAndForcing.nativeChristoffel (q n) x j i k) ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (3 / 16),
            ‖gm n x - 1‖ ≤ ε') ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (3 / 16),
            ∀ i j, ‖(gm n x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ ε') ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (3 / 16),
            ∀ i j k, ‖Γ n x j i k‖ ≤ ε') ∧
          (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x =>
            l (tail n) c • A (ι (tail n)) i (ψ (tail n) c x)) ∧
          (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x =>
            (l (tail n) c)^2 • J (ι (tail n)) j i (ψ (tail n) c x)) ∧
          (∀ n i j, (fun x => F n i j x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x =>
            (l (tail n) c)^2 • F₀ (ι (tail n)) (ψ (tail n) c x) i j) ∧
          (∀ n, KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.weakMatrixSecond (v n) ∧ Measurable (aGauge n) ∧
            ((fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (v n).1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (aGauge n x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2))) ∧
          (∀ n (k : ℤ), (fun x => aGauge n (KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerDeck localOrder k x)) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ]
            fun x => KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerLift localOrder ell k * aGauge n x * (KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.integerLift localOrder ell k)⁻¹) ∧
          (∀ n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i, (v n).2.1 i x =
            (aGauge n x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead ((Ain n i).val.1 x) -
              KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead ((a n i).val.1 x) * (aGauge n x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) ∧
          (∀ n, ‖a₄ n‖ ≤ δ ∧ KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.traceNormal tr (normal n) (a n) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.σ] (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Sphere → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) ∧
            KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) ∧
            KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombGaugeGivesItsActualPhysicalW16.SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec M) ∧
          (∀ n i, (fun x => a₄ n i x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (a n i).val.1 x) ∧
          (∀ n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i j, Fg n x i j = KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (aGauge n x) (F n i j x)) ∧
          (∀ n p, MemLp (fun x => (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p)
            ⊤ (KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16.physicalVolume KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Ball (d n)) ∧
            eLpNorm (fun x => (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p)
              ⊤ (KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16.physicalVolume KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Ball (d n)) ≤ ENNReal.ofReal ((l (tail n) c)^2 * M)) ∧
          (∀ n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16.physicalVolume KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Ball (d n), ∀ p,
            let ξ := (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p
            ‖ξ‖ ≤ (l (tail n) c)^2 * M ∧
              KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.positiveProjectedPair (q n x) (KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.nativePairRead (fun i j => F n i j x)) p = ξ) ∧
          (∀ n, f n =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] eChart (tail n) c) ∧
          (∀ n, Integrable (eChart (tail n) c) (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) ∧
            (∫ x in KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Ball, eChart (tail n) c x) < ε^2) ∧
          (∀ n, (∫ x in Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8), f n x) =
            (∫ x in Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8), eChart (tail n) c x)) ∧
          (∀ n (B : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), MeasurableSet B →
            (∫ x in B, eChart (tail n) c x) =
              (∫ x in ψ (tail n) c '' B, e (ι (tail n)) x)) ∧
          let Kchart := Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (5 / 32)
          let Ochart := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (9 / 64)
          let Pstar := Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8)
          let μK : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict Kchart
          let μP : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict Pstar
          ∃ (χ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ochart ∧
            (∀ x ∈ Pstar, χ x = 1 ∧ ∀ j, fderiv ℝ χ x (S4StereographicMetric.basis j) = 0) ∧
          ∃ (v : ℕ → Fin m → Fin 4 → (Kchart →ᵇ ℝ))
            (L : Fin m → Fin 4 → (Kchart →ᵇ ℝ)) (Djet : Fin m → Fin 4 → Fin 4 → Lp ℝ 2 μK),
          let uLim := fun (c : Fin m) (i : Fin 4) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
            @dite ℝ (x ∈ Kchart) (Classical.propDecidable (x ∈ Kchart))
              (fun hx => L c i ⟨x, hx⟩) (fun _ => 0)
          let aLim := fun i x => KnotHolonomy.ProofExecution20261113.OriginalStrongColorLimitRecoversItsActualNativeConnection.recoverNativeColorValue basisColor (fun c => uLim c i) x
          let jLim := fun j i x => KnotHolonomy.ProofExecution20261113.OriginalStrongColorLimitRecoversItsActualNativeConnection.recoverNativeColorValue basisColor (fun c x => Djet c j i x) x
          let FLim := fun x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
          (∀ n c i, ∀ᵐ x ∂μK, ∀ hx : x ∈ Kchart,
            v n c i ⟨x, hx⟩ = KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets.colorRead basisColor c ((a (τ n) i).val.1 x)) ∧
          (∀ c i, Tendsto (fun n => v n c i) atTop (𝓝 (L c i))) ∧
          (∀ c j i, MemLp (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => Djet c j i x) 6 μK) ∧
          KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph.OriginalNativeAffineWeakRows Kchart Ochart aLim jLim ∧
          (∀ᵐ x ∂((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict Ochart), (∑ i : Fin 4, jLim i i x) = 0) ∧
          (∀ᵐ x ∂μK, ∀ p, KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.nativePairRead (FLim x) p +
            KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.nativePairRead (FLim x) (ASDGeometry.complementaryPair p) = 0) ∧
          (∀ n i j, MemLp (fun x => Fg (τ n) x i j) 2 μP) ∧
          (∀ i j, MemLp (fun x => FLim x i j) 2 μP) ∧
          (∀ i j, Tendsto (fun n => eLpNorm (fun x => Fg (τ n) x i j - FLim x i j) 2 μP) atTop (𝓝 0)) ∧
          Tendsto (fun n => ∫ x, ‖f (τ n) x - KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0) ∧
          Tendsto (fun n => ∫ x, ‖eChart (tail (τ n)) c x - KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0) ∧
          (∀ B : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, MeasurableSet B → B ⊆ Pstar →
            Tendsto (fun n => stageMeasure (tail (τ n)) (chart c '' B)) atTop
              (𝓝 (ENNReal.ofReal (∫ x in B, KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (FLim x))))) ∧
          cellMass c = ENNReal.ofReal
            (∫ x in chart c ⁻¹' cells c, KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (FLim x)) ∧
          (err c = fun n => ∫ x, ‖eChart (tail (τ n)) c x - KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (FLim x)‖ ∂μP) ∧
          (∀ B : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, MeasurableSet B → B ⊆ cells c →
            νres B = ENNReal.ofReal (∫ x in chart c ⁻¹' B, KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (FLim x))) := by
  classical
  intro m basisColor
  obtain ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, hPublic⟩ := @KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorHasItsActualCommonRegularExhaustion.the_same_buffered_separator_has_its_actual_common_regular_exhaustion m basisColor
  refine ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro ν ell hν K₀ O U Vreg marks rCap x₀ g₀ A J e M α ι Y s Kwin old oldRadius
    limitMeasure stageMeasure εGeom D d₀ F₀ ξ₀ observed base baseEnergy
    hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hMetricDeck hWeak
    hConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos hCap
    hRegOpen hRegSub hRegBound hBuffers hLim hStage weakTopology weakTo hConverges
  obtain ⟨t, C, hAnti, htPos, ht0, hC, hInteriorUnion, hUnion, hInside, hOutside,
    hWeakCuts, hCovers⟩ := @hPublic ν ell hν K₀ O U Vreg x₀ g₀ A J e M α
      ι Y s Kwin old oldRadius limitMeasure stageMeasure εGeom
      hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hMetricDeck hWeak
      hConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos
      hRegOpen hRegSub hRegBound hBuffers hLim hStage hConverges
  have hStageC : ∀ j, IsCompact (C j) ∧ limitMeasure (frontier (C j)) = 0 ∧
      ∀ n, stageMeasure n (frontier (C j)) = 0 := by
    intro j
    obtain ⟨_, hc, _, _, _, hz, hzs⟩ := hC j
    exact ⟨hc, hz, hzs⟩
  obtain ⟨ρ, hrAnti, hrPos, hr0, hSphere, hFixed, hBand, hMoving⟩ :=
    e237_radial marks rCap C limitMeasure stageMeasure hLim hStage hConverges hCap hStageC
  exact ⟨t, C, ρ, hrAnti, hrPos, hr0, hSphere, hAnti, htPos, ht0, hC, hInteriorUnion, hUnion,
    hInside, hOutside, hWeakCuts, hFixed, hBand, hMoving, hCovers⟩

#print axioms the_same_buffered_separator_has_its_actual_common_radial_continuity_cuts

end KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorHasItsActualCommonRadialContinuityCuts
