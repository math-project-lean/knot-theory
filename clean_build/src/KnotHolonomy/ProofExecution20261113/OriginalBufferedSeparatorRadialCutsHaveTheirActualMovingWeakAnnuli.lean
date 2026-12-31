import KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorHasItsActualCommonRadialContinuityCuts

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorRadialCutsHaveTheirActualMovingWeakAnnuli
open scoped Classical

private abbrev E239 := EuclideanSpace ℝ (Fin 4)

private theorem e239_closed_eventual_upper {m : ℕ → FiniteMeasure E239}
    {L : FiniteMeasure E239} {F : Set E239} {a : ℝ≥0∞}
    (hm : Tendsto m atTop (𝓝 L)) (hF : IsClosed F)
    (ha : (L : Measure E239) F < a) :
    ∀ᶠ n in atTop, (m n : Measure E239) F < a :=
  eventually_lt_of_limsup_lt
    ((FiniteMeasure.limsup_measure_closed_le_of_tendsto hm hF).trans_lt ha)


private theorem e239_finite_open_eventual_lower {m : ℕ → FiniteMeasure E239}
    {L : FiniteMeasure E239} {G : Set E239} {a : ℝ≥0∞}
    (hm : Tendsto m atTop (𝓝 L)) (hG : IsOpen G)
    (ha : a < (L : Measure E239) G) :
    ∀ᶠ n in atTop, a < (m n : Measure E239) G := by
  have haFin : a ≠ (⊤ : ℝ≥0∞) :=
    (ha.trans (measure_lt_top (L : Measure E239) G)).ne
  have hGap : a.toReal < ((L : Measure E239) G).toReal :=
    (ENNReal.toReal_lt_toReal haFin (measure_lt_top (L : Measure E239) G).ne).2 ha
  let d := (((L : Measure E239) G).toReal - a.toReal) / 3
  have hd : 0 < d := by dsimp [d]; linarith
  have hTotal : Tendsto (fun n => ((m n : Measure E239) Set.univ).toReal)
      atTop (𝓝 (((L : Measure E239) Set.univ).toReal)) := by
    have h := (NNReal.continuous_coe.tendsto L.mass).comp hm.mass
    simpa only [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, Function.comp_def] using h
  have hComp : (L : Measure E239) Gᶜ <
      ENNReal.ofReal (((L : Measure E239) Gᶜ).toReal + d) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_lt_top (L : Measure E239) _).ne).2
      (lt_add_of_pos_right _ hd)
  have hAdd (M : FiniteMeasure E239) :
      ((M : Measure E239) G).toReal + ((M : Measure E239) Gᶜ).toReal =
        ((M : Measure E239) Set.univ).toReal := by
    rw [← ENNReal.toReal_add (measure_lt_top (M : Measure E239) G).ne
      (measure_lt_top (M : Measure E239) Gᶜ).ne,
      measure_add_measure_compl hG.measurableSet]
  filter_upwards [hTotal.eventually_const_lt (sub_lt_self _ hd),
    e239_closed_eventual_upper hm hG.isClosed_compl hComp] with n hTotalN hCompN
  have hCompN' : ((m n : Measure E239) Gᶜ).toReal <
      ((L : Measure E239) Gᶜ).toReal + d :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_lt_top (m n : Measure E239) _).ne).1 hCompN
  apply (ENNReal.toReal_lt_toReal haFin (measure_lt_top (m n : Measure E239) G).ne).1
  dsimp [d] at hTotalN hCompN'
  linarith [hAdd L, hAdd (m n)]




private theorem e239_set_limit {m : ℕ → FiniteMeasure E239} {L : FiniteMeasure E239}
    (h : Tendsto m atTop (𝓝 L)) (S : Set E239)
    (hBdy : (L : Measure E239) (frontier S) = 0) :
    Tendsto (fun n => (m n : Measure E239) S) atTop (𝓝 ((L : Measure E239) S)) := by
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
  have hClInt : (L : Measure E239) (interior S) = (L : Measure E239) (closure S) := by
    rw [← he]
    exact measure_sdiff_null' (measure_inter_null_of_null_right (closure S) hBdy)
  have hSmall : (L : Measure E239) (interior S) = (L : Measure E239) S :=
    le_antisymm (measure_mono interior_subset) ((measure_mono subset_closure).trans_eq hClInt.symm)
  have hBig : (L : Measure E239) (closure S) = (L : Measure E239) S :=
    hClInt.symm.trans hSmall
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have hLower : a < (L : Measure E239) (interior S) := by rw [hSmall]; exact ha
    filter_upwards [e239_finite_open_eventual_lower h isOpen_interior hLower] with n hn
    exact hn.trans_le (measure_mono interior_subset)
  · intro a ha
    have hUpper : (L : Measure E239) (closure S) < a := by rw [hBig]; exact ha
    filter_upwards [e239_closed_eventual_upper h isClosed_closure hUpper] with n hn
    exact (measure_mono subset_closure).trans_lt hn

private def e239_weight (μ : FiniteMeasure E239) (f : E239 →ᵇ NNReal) :
    FiniteMeasure E239 :=
  ⟨(μ : Measure E239).withDensity (fun x => (f x : ℝ≥0∞)), by
    apply isFiniteMeasure_withDensity
    let K : NNReal := Real.toNNReal (dist f (BoundedContinuousFunction.const E239 0))
    have hK (x : E239) : f x ≤ K := by
      have hx := BoundedContinuousFunction.dist_coe_le_dist (f := f)
        (g := BoundedContinuousFunction.const E239 (0 : NNReal)) x
      change dist (f x : ℝ) 0 ≤ dist f (BoundedContinuousFunction.const E239 (0 : NNReal)) at hx
      apply NNReal.coe_le_coe.1
      change (f x : ℝ) ≤ (Real.toNNReal (dist f (BoundedContinuousFunction.const E239 0)) : ℝ)
      rw [Real.coe_toNNReal _ dist_nonneg]
      exact (le_abs_self (f x : ℝ)).trans (by simpa only [Real.dist_eq, sub_zero] using hx)
    have hle : (∫⁻ x, (f x : ℝ≥0∞) ∂(μ : Measure E239)) ≤
        ∫⁻ _ : E239, (K : ℝ≥0∞) ∂(μ : Measure E239) := by
      apply lintegral_mono
      intro x
      exact ENNReal.coe_le_coe.2 (hK x)
    refine (hle.trans_lt ?_).ne
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩

private theorem e239_weight_tendsto {m : ℕ → FiniteMeasure E239} {L : FiniteMeasure E239}
    (h : Tendsto m atTop (𝓝 L)) (f : E239 →ᵇ NNReal) :
    Tendsto (fun n => e239_weight (m n) f) atTop (𝓝 (e239_weight L f)) := by
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.2
  intro g
  have hf : Measurable (fun x => (f x : ℝ≥0∞)) := ENNReal.continuous_coe.measurable.comp f.continuous.measurable
  have hg : Measurable (fun x => (g x : ℝ≥0∞)) := ENNReal.continuous_coe.measurable.comp g.continuous.measurable
  have he (p : FiniteMeasure E239) :
      (∫⁻ x, (g x : ℝ≥0∞) ∂(e239_weight p f : Measure E239)) =
        ∫⁻ x, ((f * g) x : ℝ≥0∞) ∂(p : Measure E239) := by
    change (∫⁻ x, (g x : ℝ≥0∞) ∂((p : Measure E239).withDensity _)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hf hg]
    simp only [Pi.mul_apply, BoundedContinuousFunction.mul_apply, ENNReal.coe_mul]
  simpa only [he] using (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 h (f * g))

private theorem e239_restrict_weak {m : ℕ → FiniteMeasure E239} {L : FiniteMeasure E239}
    (h : Tendsto m atTop (𝓝 L)) (S : Set E239) (hS : MeasurableSet S)
    (hBdy : (L : Measure E239) (frontier S) = 0) :
    Tendsto (fun n => (m n).restrict S) atTop (𝓝 (L.restrict S)) := by
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.2
  intro f
  have hBd' : (e239_weight L f : Measure E239) (frontier S) = 0 :=
    withDensity_absolutelyContinuous (L : Measure E239) (fun x => (f x : ℝ≥0∞)) hBdy
  have he (p : FiniteMeasure E239) :
      (e239_weight p f : Measure E239) S =
        ∫⁻ x, (f x : ℝ≥0∞) ∂(p.restrict S : Measure E239) := by
    change ((p : Measure E239).withDensity fun x => (f x : ℝ≥0∞)) S = _
    exact withDensity_apply _ hS
  simpa only [he] using e239_set_limit (e239_weight_tendsto h f) S hBd'


private theorem e239_union_insert (F : Finset E239) (p : E239) (s : E239 → Set E239) :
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

private theorem e239_union_closed (F : Finset E239) (s : E239 → Set E239)
    (hs : ∀ p ∈ F, IsClosed (s p)) : IsClosed (⋃ p ∈ F, s p) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (isClosed_empty : IsClosed (∅ : Set E239))
  | @insert p F _ ih =>
      rw [e239_union_insert]
      exact (hs p (Finset.mem_insert_self p F)).union
        (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))

private theorem e239_frontier_inter_null (μ : Measure E239) {A B : Set E239}
    (hA : μ (frontier A) = 0) (hB : μ (frontier B) = 0) :
    μ (frontier (A ∩ B)) = 0 := by
  have hSub : frontier (A ∩ B) ⊆ frontier A ∪ frontier B := by
    intro x hx
    rcases frontier_inter_subset A B hx with h | h
    · first | exact Or.inl h.1 | exact Or.inl h.2
    · first | exact Or.inr h.1 | exact Or.inr h.2
  exact measure_mono_null hSub (measure_union_null hA hB)

private abbrev e239_ballUnion (F : Finset E239) (r : ℝ) : Set E239 :=
  ⋃ p ∈ F, Metric.closedBall p r

private abbrev e239_ringUnion (F : Finset E239) (r d : ℝ) : Set E239 :=
  ⋃ p ∈ F, {x | |dist x p - r| ≤ d}

private theorem e239_restrict_split {C W : Set E239}
    (μ : Measure E239) (hW : MeasurableSet W) (hSub : W ⊆ C) :
    μ.restrict C = μ.restrict W + μ.restrict (C \ W) := by
  have he := Measure.restrict_add_restrict_compl (μ := μ.restrict C) hW
  rw [Measure.restrict_restrict_of_subset hSub, Measure.restrict_restrict hW.compl,
    Set.inter_comm Wᶜ C] at he
  exact he.symm

private theorem e239_cut_difference (C : Set E239) (F : Finset E239) {r q d : ℝ}
    (hq : |q-r| < d) :
    ((C ∩ e239_ballUnion F q) \ (C ∩ e239_ballUnion F r)) ⊆ C ∩ e239_ringUnion F r d ∧
    ((C ∩ e239_ballUnion F r) \ (C ∩ e239_ballUnion F q)) ⊆ C ∩ e239_ringUnion F r d := by
  refine ⟨?_, ?_⟩
  · intro x hx
    have hpq' : ∃ p ∈ F, dist x p ≤ q := by
      simpa only [e239_ballUnion, mem_iUnion, exists_prop, Metric.mem_closedBall] using hx.1.2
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
      simpa only [e239_ballUnion, mem_iUnion, exists_prop, Metric.mem_closedBall] using hx.1.2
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

private theorem e239_compl_diff_bound {C A B S : Set E239} (hAB : A \ B ⊆ S) :
    (C \ B) \ (C \ A) ⊆ S := by
  intro x hx
  have ha : x ∈ A := by
    by_contra hn
    exact hx.2 ⟨hx.1.1, hn⟩
  exact hAB ⟨ha, hx.1.2⟩



private abbrev e239_cut (C : Set E239) (F : Finset E239) (r : ℝ) : Set E239 :=
  C ∩ e239_ballUnion F r

private def e239_near (m : ℕ → FiniteMeasure E239)
    (A : ℕ → Set E239) (B : Set E239) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ S : Set E239,
    A n \ B ⊆ S ∧ B \ A n ⊆ S ∧ (m n : Measure E239) S ≤ ENNReal.ofReal ε

private theorem e239_cut_meas {C : Set E239} (hC : IsCompact C) (F : Finset E239) (r : ℝ) :
    MeasurableSet (e239_cut C F r) :=
  hC.isClosed.measurableSet.inter
    ((e239_union_closed F (fun p => Metric.closedBall p r)
      (fun _ _ => Metric.isClosed_closedBall)).measurableSet)

private theorem e239_cut_subset {C : Set E239} {F : Finset E239} {r : ℝ} :
    e239_cut C F r ⊆ C := inter_subset_left

private theorem e239_cut_mono {C : Set E239} {F : Finset E239} {a b : ℝ} (h : a ≤ b) :
    e239_cut C F a ⊆ e239_cut C F b := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  obtain ⟨p, hp⟩ := mem_iUnion.1 hx.2
  obtain ⟨hp', hxp⟩ := mem_iUnion.1 hp
  exact mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hp', Metric.closedBall_subset_closedBall h hxp⟩⟩

private theorem e239_cut_near (m : ℕ → FiniteMeasure E239) (L : FiniteMeasure E239)
    (C : Set E239) (F : Finset E239) {r : ℝ}
    (band : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < r ∧
      let B := C ∩ e239_ringUnion F r δ
      IsCompact B ∧ (L : Measure E239) B ≤ ENNReal.ofReal ε ∧
        ∀ᶠ n in atTop, (m n : Measure E239) B ≤ ENNReal.ofReal ε)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 r)) :
    e239_near m (fun n => e239_cut C F (q n)) (e239_cut C F r) := by
  intro ε hε
  obtain ⟨δ, hδ, _, _, _, hmass⟩ := band ε hε
  have hq' : ∀ᶠ n in atTop, |q n - r| < δ := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 hq δ hδ)
  filter_upwards [hq', hmass] with n hn hb
  obtain ⟨hforward, hback⟩ := e239_cut_difference C F hn
  exact ⟨C ∩ e239_ringUnion F r δ, hforward, hback, hb⟩

private theorem e239_near_compl {m : ℕ → FiniteMeasure E239}
    {C : Set E239} {A : ℕ → Set E239} {B : Set E239} (h : e239_near m A B) :
    e239_near m (fun n => C \ A n) (C \ B) := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  obtain ⟨S, hAB, hBA, hS⟩ := hn
  exact ⟨S, e239_compl_diff_bound hBA, e239_compl_diff_bound hAB, hS⟩

private theorem e239_near_diff {m : ℕ → FiniteMeasure E239}
    {A D : ℕ → Set E239} {B E : Set E239} (h1 : e239_near m A B)
    (h2 : e239_near m D E) : e239_near m (fun n => A n \ D n) (B \ E) := by
  classical
  intro ε hε
  have hh : 0 < ε / 2 := by positivity
  filter_upwards [h1 _ hh, h2 _ hh] with n hn₁ hn₂
  obtain ⟨S, hs, hs', hSm⟩ := hn₁
  obtain ⟨T, ht, ht', hTm⟩ := hn₂
  refine ⟨S ∪ T, ?_, ?_, ?_⟩
  · intro x hx
    by_cases he : x ∈ E
    · exact Or.inr (ht' ⟨he, hx.1.2⟩)
    · exact Or.inl (hs ⟨hx.1.1, fun hb => hx.2 ⟨hb, he⟩⟩)
  · intro x hx
    by_cases hd : x ∈ D n
    · exact Or.inr (ht ⟨hd, hx.1.2⟩)
    · exact Or.inl (hs' ⟨hx.1.1, fun ha => hx.2 ⟨ha, hd⟩⟩)
  · calc
      (m n : Measure E239) (S ∪ T) ≤ (m n : Measure E239) S + (m n : Measure E239) T :=
        measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hSm hTm
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hh.le hh.le]; congr 1; ring

private theorem e239_integral_near (μ : Measure E239) [IsFiniteMeasure μ]
    {A B S : Set E239} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A \ B ⊆ S) (hBA : B \ A ⊆ S) {w : E239 → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hw : Measurable w) (hwK : ∀ x, ‖w x‖ ≤ K) :
    |(∫ x in A, w x ∂μ) - (∫ x in B, w x ∂μ)| ≤ K * (μ S).toReal := by
  classical
  have int (D : Set E239) (hD : MeasurableSet D) : Integrable (D.indicator w) μ := by
    apply (integrable_const (μ := μ) K).mono' (hw.indicator hD).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      by_cases hx : x ∈ D
      · simpa only [Set.indicator_of_mem hx] using hwK x
      · simpa only [Set.indicator_of_notMem hx, norm_zero] using hK)
  let g : E239 → ℝ := fun x => A.indicator w x - B.indicator w x
  have gNorm (x : E239) : ‖g x‖ ≤ K := by
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B
    · simpa only [g, Set.indicator_of_mem ha, Set.indicator_of_mem hb, sub_self, norm_zero] using hK
    · simpa only [g, Set.indicator_of_mem ha, Set.indicator_of_notMem hb, sub_zero] using hwK x
    · simpa only [g, Set.indicator_of_notMem ha, Set.indicator_of_mem hb, zero_sub, norm_neg] using hwK x
    · simpa only [g, Set.indicator_of_notMem ha, Set.indicator_of_notMem hb, sub_self, norm_zero] using hK
  have gSupp (x : E239) (hx : x ∉ S) : g x = 0 := by
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B
    · simp only [g, Set.indicator_of_mem ha, Set.indicator_of_mem hb, sub_self]
    · exact (hx (hAB ⟨ha, hb⟩)).elim
    · exact (hx (hBA ⟨hb, ha⟩)).elim
    · simp only [g, Set.indicator_of_notMem ha, Set.indicator_of_notMem hb, sub_self]
  rw [← integral_indicator hA, ← integral_indicator hB, ← integral_sub (int A hA) (int B hB)]
  change |(∫ x, g x ∂μ)| ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero gSupp, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top μ S) (fun x _ => gNorm x)

private theorem e239_near_test {m : ℕ → FiniteMeasure E239} {A : ℕ → Set E239} {B : Set E239}
    (hA : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B) (h : e239_near m A B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w : E239 → ℝ,
      Measurable w → (∀ x, ‖w x‖ ≤ 1) →
      |(∫ x in A n, w x ∂(m n : Measure E239)) - (∫ x in B, w x ∂(m n : Measure E239))| ≤ ε := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  obtain ⟨S, h1, h2, hS⟩ := hn
  intro w hw hw1
  have hReal : ((m n : Measure E239) S).toReal ≤ ε := by
    simpa only [ENNReal.toReal_ofReal hε.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
  simpa only [one_mul] using
    (e239_integral_near (m n : Measure E239) (hA n) hB h1 h2 zero_le_one hw hw1).trans
      (mul_le_mul_of_nonneg_left hReal zero_le_one)

private theorem e239_near_weak {m : ℕ → FiniteMeasure E239} {L : FiniteMeasure E239}
    {A : ℕ → Set E239} {B : Set E239}
    (hA : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B) (h : e239_near m A B)
    (hf : Tendsto (fun n => (m n).restrict B) atTop (𝓝 (L.restrict B))) :
    Tendsto (fun n => (m n).restrict (A n)) atTop (𝓝 (L.restrict B)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.2
  intro w
  have hw := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hf w
  change Tendsto (fun n => ∫ x in B, w x ∂(m n : Measure E239)) atTop
    (𝓝 (∫ x in B, w x ∂(L : Measure E239))) at hw
  have herr : Tendsto (fun n => (∫ x in A n, w x ∂(m n : Measure E239)) -
      (∫ x in B, w x ∂(m n : Measure E239))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let d := ε / (‖w‖ + 1)
    have hd : 0 < d := by dsimp [d]; positivity
    filter_upwards [h d hd] with n hn
    obtain ⟨S, h1, h2, hS⟩ := hn
    have ht := e239_integral_near (m n : Measure E239) (hA n) hB h1 h2
      (norm_nonneg w) w.continuous.measurable (BoundedContinuousFunction.norm_coe_le_norm w)
    have hReal : ((m n : Measure E239) S).toReal ≤ d := by
      simpa only [ENNReal.toReal_ofReal hd.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
    rw [Real.dist_eq, sub_zero]
    calc
      _ ≤ ‖w‖ * ((m n : Measure E239) S).toReal := ht
      _ ≤ ‖w‖ * d := mul_le_mul_of_nonneg_left hReal (norm_nonneg w)
      _ < (‖w‖ + 1) * d := mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hd
      _ = ε := by dsimp [d]; field_simp [show (‖w‖ + 1) ≠ 0 by positivity]
  change Tendsto (fun n => ∫ x in A n, w x ∂(m n : Measure E239)) atTop
    (𝓝 (∫ x in B, w x ∂(L : Measure E239)))
  simpa only [sub_add_cancel, zero_add] using herr.add hw

private theorem e239_null_diff (μ : Measure E239) {A B : Set E239}
    (hA : μ (frontier A) = 0) (hB : μ (frontier B) = 0) :
    μ (frontier (A \ B)) = 0 := by
  change μ (frontier (A ∩ Bᶜ)) = 0
  apply e239_frontier_inter_null μ hA
  rwa [frontier_compl]

private theorem e239_split3 (μ : Measure E239) {C A B : Set E239} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hBA : B ⊆ A) (hAC : A ⊆ C) :
    μ.restrict C = μ.restrict B + μ.restrict (A \ B) + μ.restrict (C \ A) := by
  rw [e239_restrict_split μ hA hAC, e239_restrict_split μ hB hBA]

private theorem e239_eventual_nested {C : Set E239} {F : Finset E239}
    {q₁ q₂ : ℕ → ℝ} {r₁ r₂ : ℝ} (h₁ : Tendsto q₁ atTop (𝓝 r₁))
    (h₂ : Tendsto q₂ atTop (𝓝 r₂)) (hr : r₁ < r₂) :
    ∀ᶠ n in atTop, e239_cut C F (q₁ n) ⊆ e239_cut C F (q₂ n) := by
  let a := (r₁ + r₂) / 2
  have h₁' : r₁ < a := by dsimp [a]; linarith
  have h₂' : a < r₂ := by dsimp [a]; linarith
  filter_upwards [h₁.eventually_lt_const h₁', h₂.eventually_const_lt h₂'] with n n₁ n₂
  exact e239_cut_mono (n₁.trans n₂).le


theorem the_same_buffered_separator_radial_cuts_have_their_actual_moving_weak_annuli :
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
          (∀ j i (F : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), F ⊆ marks →
            ∀ q : ℕ → ℝ, Tendsto q atTop (𝓝 (ρ i)) →
              let Q := fun n => C j ∩ ⋃ p ∈ F, Metric.closedBall p (q n)
              (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ,
                Measurable w → (∀ x, ‖w x‖ ≤ 1) →
                  |(∫ x in Q n, w x ∂stageMeasure n) - (∫ x in W j i F, w x ∂stageMeasure n)| ≤ ε ∧
                  |(∫ x in C j \ Q n, w x ∂stageMeasure n) -
                    (∫ x in C j \ W j i F, w x ∂stageMeasure n)| ≤ ε) ∧
              ∃ (a b : ℕ → FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (aLim bLim : FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
                (∀ n, (a n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = (stageMeasure n).restrict (Q n) ∧
                  (b n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = (stageMeasure n).restrict (C j \ Q n) ∧
                  (stageMeasure n).restrict (C j) = (a n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) + (b n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)) ∧
                (aLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = limitMeasure.restrict (W j i F) ∧
                (bLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = limitMeasure.restrict (C j \ W j i F) ∧
                weakTo a aLim ∧ weakTo b bLim) ∧
          (∀ j i k (F : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), i < k → F ⊆ marks →
            ∀ qOut qIn : ℕ → ℝ, Tendsto qOut atTop (𝓝 (ρ i)) → Tendsto qIn atTop (𝓝 (ρ k)) →
              let Qout := fun n => C j ∩ ⋃ p ∈ F, Metric.closedBall p (qOut n)
              let Qin := fun n => C j ∩ ⋃ p ∈ F, Metric.closedBall p (qIn n)
              let Ann := fun n => Qout n \ Qin n
              let A₀ := W j i F \ W j k F
              (∀ᶠ n in atTop, Qin n ⊆ Qout n) ∧
              limitMeasure (frontier A₀) = 0 ∧
              (∀ n, stageMeasure n (frontier A₀) = 0) ∧
              (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ,
                Measurable w → (∀ x, ‖w x‖ ≤ 1) →
                  |(∫ x in Ann n, w x ∂stageMeasure n) - (∫ x in A₀, w x ∂stageMeasure n)| ≤ ε) ∧
              ∃ (a b c : ℕ → FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (aLim bLim cLim : FiniteMeasure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
                (∀ n, (a n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = (stageMeasure n).restrict (Qin n) ∧
                  (b n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = (stageMeasure n).restrict (Ann n) ∧
                  (c n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = (stageMeasure n).restrict (C j \ Qout n)) ∧
                (∀ᶠ n in atTop,
                  (stageMeasure n).restrict (C j) = (a n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) + (b n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) + (c n : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)) ∧
                (aLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = limitMeasure.restrict (W j k F) ∧
                (bLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = limitMeasure.restrict A₀ ∧
                (cLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) = limitMeasure.restrict (C j \ W j i F) ∧
                limitMeasure.restrict (C j) = (aLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) + (bLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) + (cLim : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) ∧
                weakTo a aLim ∧ weakTo b bLim ∧ weakTo c cLim) ∧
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
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, hPublic⟩ :=
    @KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorHasItsActualCommonRadialContinuityCuts.the_same_buffered_separator_has_its_actual_common_radial_continuity_cuts m basisColor
  refine ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro ν ell hν K₀ O U Vreg marks rCap x₀ g₀ A J e M α ι Y s Kwin old oldRadius
    limitMeasure stageMeasure εGeom D d₀ F₀ ξ₀ observed base baseEnergy
    hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hMetricDeck hWeak
    hConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos hCap
    hRegOpen hRegSub hRegBound hBuffers hLim hStage weakTopology weakTo hConverges
  obtain ⟨t, C, ρ, hrAnti, hrPos, hr0, hSphere, hAnti, htPos, ht0, hC,
    hInteriorUnion, hUnion, hInside, hOutside, hWeakCuts, hFixed, hBand, hMoving, hCovers⟩ :=
    @hPublic ν ell hν K₀ O U Vreg marks rCap x₀ g₀ A J e M α
      ι Y s Kwin old oldRadius limitMeasure stageMeasure εGeom
      hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hMetricDeck hWeak
      hConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos hCap
      hRegOpen hRegSub hRegBound hBuffers hLim hStage hConverges
  let Mst : ℕ → FiniteMeasure E239 := fun n => ⟨stageMeasure n, hStage n⟩
  let Lst : FiniteMeasure E239 := ⟨limitMeasure, hLim⟩
  have hm : Tendsto Mst atTop (𝓝 Lst) := hConverges
  refine ⟨t, C, ρ, hrAnti, hrPos, hr0, hSphere, hAnti, htPos, ht0, hC,
    hInteriorUnion, hUnion, hInside, hOutside, hWeakCuts, hFixed, hBand, hMoving,
    ?_, ?_, hCovers⟩
  · intro j i F hF q hq
    let W := e239_cut (C j) F (ρ i)
    let P := fun n => e239_cut (C j) F (q n)
    have hc : IsCompact (C j) := (hC j).2.1
    have hcm : MeasurableSet (C j) := hc.isClosed.measurableSet
    have hw : MeasurableSet W := e239_cut_meas hc F _
    have hp (n : ℕ) : MeasurableSet (P n) := e239_cut_meas hc F _
    have hnear : e239_near Mst P W := e239_cut_near Mst Lst (C j) F (hBand j i F hF) q hq
    have hnear' : e239_near Mst (fun n => C j \ P n) (C j \ W) := e239_near_compl hnear
    have hWz : limitMeasure (frontier W) = 0 := (hFixed j i F hF).2.1
    have hDz : limitMeasure (frontier (C j \ W)) = 0 := (hFixed j i F hF).2.2.1
    have ht₁ := e239_near_test hp hw hnear
    have ht₂ := e239_near_test (fun n => hcm.diff (hp n)) (hcm.diff hw) hnear'
    refine ⟨?_, fun n => (Mst n).restrict (P n), fun n => (Mst n).restrict (C j \ P n),
      Lst.restrict W, Lst.restrict (C j \ W), ?_, rfl, rfl,
      ?_, ?_⟩
    · intro a ha
      filter_upwards [ht₁ a ha, ht₂ a ha] with n h₁ h₂
      exact fun w hmw hbw => ⟨h₁ w hmw hbw, h₂ w hmw hbw⟩
    · intro n
      exact ⟨rfl, rfl, e239_restrict_split (stageMeasure n) (hp n) e239_cut_subset⟩
    · exact e239_near_weak hp hw hnear (e239_restrict_weak hm W hw hWz)
    · exact e239_near_weak (fun n => hcm.diff (hp n)) (hcm.diff hw) hnear'
        (e239_restrict_weak hm (C j \ W) (hcm.diff hw) hDz)
  · intro j i k F hik hF qOut qIn hqOut hqIn
    let WOut := e239_cut (C j) F (ρ i)
    let WIn := e239_cut (C j) F (ρ k)
    let POut := fun n => e239_cut (C j) F (qOut n)
    let PIn := fun n => e239_cut (C j) F (qIn n)
    have hc : IsCompact (C j) := (hC j).2.1
    have hcm : MeasurableSet (C j) := hc.isClosed.measurableSet
    have hw₁ : MeasurableSet WOut := e239_cut_meas hc F _
    have hw₂ : MeasurableSet WIn := e239_cut_meas hc F _
    have hp₁ (n : ℕ) : MeasurableSet (POut n) := e239_cut_meas hc F _
    have hp₂ (n : ℕ) : MeasurableSet (PIn n) := e239_cut_meas hc F _
    have horder : ρ k < ρ i := hrAnti hik
    have hNested : ∀ᶠ n in atTop, PIn n ⊆ POut n :=
      e239_eventual_nested hqIn hqOut horder
    have hWOutz : limitMeasure (frontier WOut) = 0 := (hFixed j i F hF).2.1
    have hWInz : limitMeasure (frontier WIn) = 0 := (hFixed j k F hF).2.1
    have hExz : limitMeasure (frontier (C j \ WOut)) = 0 := (hFixed j i F hF).2.2.1
    have hAnnz : limitMeasure (frontier (WOut \ WIn)) = 0 :=
      e239_null_diff limitMeasure hWOutz hWInz
    have hAnnStagez (n : ℕ) : stageMeasure n (frontier (WOut \ WIn)) = 0 :=
      e239_null_diff (stageMeasure n) ((hFixed j i F hF).2.2.2.1 n).1
        ((hFixed j k F hF).2.2.2.1 n).1
    have ho : e239_near Mst POut WOut :=
      e239_cut_near Mst Lst (C j) F (hBand j i F hF) qOut hqOut
    have hi : e239_near Mst PIn WIn :=
      e239_cut_near Mst Lst (C j) F (hBand j k F hF) qIn hqIn
    have ha : e239_near Mst (fun n => POut n \ PIn n) (WOut \ WIn) :=
      e239_near_diff ho hi
    have hx : e239_near Mst (fun n => C j \ POut n) (C j \ WOut) :=
      e239_near_compl ho
    refine ⟨hNested, hAnnz, hAnnStagez, e239_near_test (fun n => (hp₁ n).diff (hp₂ n)) (hw₁.diff hw₂) ha,
      fun n => (Mst n).restrict (PIn n),
      fun n => (Mst n).restrict (POut n \ PIn n),
      fun n => (Mst n).restrict (C j \ POut n),
      Lst.restrict WIn, Lst.restrict (WOut \ WIn), Lst.restrict (C j \ WOut),
      fun n => ⟨rfl, rfl, rfl⟩, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · filter_upwards [hNested] with n hn
      exact e239_split3 (stageMeasure n) (hp₁ n) (hp₂ n) hn e239_cut_subset
    · exact e239_split3 limitMeasure hw₁ hw₂ (e239_cut_mono horder.le) e239_cut_subset
    · exact e239_near_weak hp₂ hw₂ hi (e239_restrict_weak hm WIn hw₂ hWInz)
    · exact e239_near_weak (fun n => (hp₁ n).diff (hp₂ n)) (hw₁.diff hw₂) ha
        (e239_restrict_weak hm (WOut \ WIn) (hw₁.diff hw₂) hAnnz)
    · exact e239_near_weak (fun n => hcm.diff (hp₁ n)) (hcm.diff hw₁) hx
        (e239_restrict_weak hm (C j \ WOut) (hcm.diff hw₁) hExz)


#print axioms the_same_buffered_separator_radial_cuts_have_their_actual_moving_weak_annuli

end KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorRadialCutsHaveTheirActualMovingWeakAnnuli
