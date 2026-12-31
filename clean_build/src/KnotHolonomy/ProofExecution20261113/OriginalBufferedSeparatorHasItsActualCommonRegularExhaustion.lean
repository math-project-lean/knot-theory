import KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorHasItsActualCommonRegularExhaustion

private abbrev E235 := EuclideanSpace ℝ (Fin 4)

private theorem e235_countable_levels (f : E235 → ℝ) (hf : Continuous f)
    (μ : Measure E235) [IsFiniteMeasure μ] :
    {r : ℝ | 0 < μ {x | f x = r}}.Countable := by
  let A : ℝ → Set E235 := fun r => {x | f x = r}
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

private theorem e235_good_between (bad : Set ℝ) (hc : bad.Countable) {a b : ℝ} (hab : a < b) :
    ∃ r : ℝ, r ∈ Set.Ioo a b ∧ r ∉ bad := by
  by_contra! h
  have hm : (volume : Measure ℝ) (Set.Ioo a b) = 0 :=
    (hc.mono fun r hr => h r hr).measure_zero _
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hm
  exact (not_le_of_gt (sub_pos.2 hab)) hm

private theorem e235_regular_exhaustion
    (Vreg : Set E235) (hOpen : IsOpen Vreg)
    (hBound : ∃ R : ℝ, 0 < R ∧ Vreg ⊆ Metric.ball (0 : E235) R)
    (L : Measure E235) (M : ℕ → Measure E235)
    [IsFiniteMeasure L] [∀ n, IsFiniteMeasure (M n)] :
    ∃ (t : ℕ → ℝ) (C : ℕ → Set E235),
      StrictAnti t ∧ (∀ j, 0 < t j) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ j, C j = {x | t j ≤ Metric.infDist x Vregᶜ} ∧
        IsCompact (C j) ∧ C j ⊆ Vreg ∧ C j ⊆ interior (C (j + 1)) ∧
        frontier (C j) ⊆ {x | Metric.infDist x Vregᶜ = t j} ∧
        L (frontier (C j)) = 0 ∧ ∀ n, M n (frontier (C j)) = 0) ∧
      (⋃ j, interior (C j)) = Vreg ∧ (⋃ j, C j) = Vreg ∧
      Tendsto (fun j => L (C j)) atTop (𝓝 (L Vreg)) ∧
      Tendsto (fun j => L ((C j)ᶜ)) atTop (𝓝 (L Vregᶜ)) := by
  classical
  obtain ⟨R, _, hBall⟩ := hBound
  have hOut : (Vregᶜ).Nonempty := by
    have hNot : ¬ (Set.univ : Set E235) ⊆ Metric.ball 0 R := fun h =>
      NormedSpace.unbounded_univ ℝ E235 (Metric.isBounded_ball.subset h)
    obtain ⟨x, _, hx⟩ := Set.not_subset.1 hNot
    exact ⟨x, fun hv => hx (hBall hv)⟩
  let d : E235 → ℝ := fun x => Metric.infDist x Vregᶜ
  have hd : Continuous d := Metric.continuous_infDist_pt Vregᶜ
  let badFor := fun (μ : Measure E235) => {r : ℝ | 0 < μ {x | d x = r}}
  let bad := badFor L ∪ ⋃ n, badFor (M n)
  have hBad : bad.Countable := (e235_countable_levels d hd L).union
    (Set.countable_iUnion fun n => e235_countable_levels d hd (M n))
  let q : ℝ := 1 / 2
  have hq0 : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hQstep (n : ℕ) : q ^ (n + 1) < q ^ n := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hq0 _) hq1
  have hChoose (n : ℕ) : ∃ r : ℝ, r ∈ Set.Ioo (q ^ (n + 1)) (q ^ n) ∧ r ∉ bad :=
    e235_good_between bad hBad (hQstep n)
  choose t htInterval htGood using hChoose
  have htPos (j : ℕ) : 0 < t j := (pow_pos hq0 _).trans (htInterval j).1
  have htAnti : StrictAnti t := strictAnti_nat_of_succ_lt fun j =>
    (htInterval (j + 1)).2.trans (htInterval j).1
  have htLim : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
      (fun j => (htPos j).le) (fun j => (htInterval j).2.le)
  let C : ℕ → Set E235 := fun j => {x | t j ≤ d x}
  have hClosed (j : ℕ) : IsClosed (C j) := isClosed_le continuous_const hd
  have hSub (j : ℕ) : C j ⊆ Vreg := by
    intro x hx
    have hx' : t j ≤ d x := hx
    by_contra hxV
    have : d x = 0 := Metric.infDist_zero_of_mem (show x ∈ Vregᶜ from hxV)
    exact (not_le_of_gt (htPos j)) (this ▸ hx')
  have hInt (j : ℕ) : {x | t j < d x} ⊆ interior (C j) :=
    interior_maximal (fun x hx => (show t j ≤ d x from (show t j < d x from hx).le)) (isOpen_lt continuous_const hd)
  have hFront (j : ℕ) : frontier (C j) ⊆ {x | d x = t j} := by
    intro x hx
    exact (frontier_le_subset_eq continuous_const hd hx).symm
  have hLNull (j : ℕ) : L {x | d x = t j} = 0 := by
    apply le_antisymm _ bot_le
    exact le_of_not_gt (fun he => htGood j (Or.inl he))
  have hMNull (j n : ℕ) : M n {x | d x = t j} = 0 := by
    apply le_antisymm _ bot_le
    exact le_of_not_gt (fun he => htGood j (Or.inr (mem_iUnion.2 ⟨n, he⟩)))
  have hUnionInt : (⋃ j, interior (C j)) = Vreg := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact hSub j (interior_subset hj)
    · intro hx
      have hdPos : 0 < d x :=
        (hOpen.isClosed_compl.notMem_iff_infDist_pos hOut).1
          (show x ∉ Vregᶜ from fun hc => hc hx)
      obtain ⟨j, hj⟩ := (htLim.eventually_lt_const hdPos).exists
      exact mem_iUnion.2 ⟨j, hInt j hj⟩
  have hUnion : (⋃ j, C j) = Vreg := by
    apply Subset.antisymm (iUnion_subset hSub) _
    rw [← hUnionInt]
    exact iUnion_mono fun _ => interior_subset
  have hMono : Monotone C := fun _ _ h _ hx => (htAnti.antitone h).trans hx
  have hInter : (⋂ j, (C j)ᶜ) = Vregᶜ := by rw [← Set.compl_iUnion, hUnion]
  refine ⟨t, C, htAnti, htPos, htLim, ?_, hUnionInt, hUnion, ?_, ?_⟩
  · intro j
    refine ⟨rfl, (isCompact_closedBall (0 : E235) R).of_isClosed_subset (hClosed j)
        ((hSub j).trans (hBall.trans Metric.ball_subset_closedBall)),
      hSub j, ?_, hFront j,
      measure_mono_null (hFront j) (hLNull j),
      fun n => measure_mono_null (hFront j) (hMNull j n)⟩
    exact fun _ hx => hInt (j + 1) ((htAnti (Nat.lt_succ_self j)).trans_le hx)
  · simpa only [Function.comp_def, hUnion] using tendsto_measure_iUnion_atTop (μ := L) hMono
  · have hAntiComp : Antitone (fun j => (C j)ᶜ) := fun _ _ h => compl_subset_compl.mpr (hMono h)
    simpa only [Function.comp_def, hInter] using
      tendsto_measure_iInter_atTop (μ := L)
        (fun j => (hClosed j).measurableSet.compl.nullMeasurableSet)
        hAntiComp ⟨0, measure_ne_top L _⟩

private theorem e235_closed_eventual_upper {m : ℕ → FiniteMeasure E235}
    {L : FiniteMeasure E235} {F : Set E235} {a : ℝ≥0∞}
    (hm : Tendsto m atTop (𝓝 L)) (hF : IsClosed F)
    (ha : (L : Measure E235) F < a) :
    ∀ᶠ n in atTop, (m n : Measure E235) F < a :=
  eventually_lt_of_limsup_lt
    ((FiniteMeasure.limsup_measure_closed_le_of_tendsto hm hF).trans_lt ha)


private theorem e235_finite_open_eventual_lower {m : ℕ → FiniteMeasure E235}
    {L : FiniteMeasure E235} {G : Set E235} {a : ℝ≥0∞}
    (hm : Tendsto m atTop (𝓝 L)) (hG : IsOpen G)
    (ha : a < (L : Measure E235) G) :
    ∀ᶠ n in atTop, a < (m n : Measure E235) G := by
  have haFin : a ≠ (⊤ : ℝ≥0∞) :=
    (ha.trans (measure_lt_top (L : Measure E235) G)).ne
  have hGap : a.toReal < ((L : Measure E235) G).toReal :=
    (ENNReal.toReal_lt_toReal haFin (measure_lt_top (L : Measure E235) G).ne).2 ha
  let d := (((L : Measure E235) G).toReal - a.toReal) / 3
  have hd : 0 < d := by dsimp [d]; linarith
  have hTotal : Tendsto (fun n => ((m n : Measure E235) Set.univ).toReal)
      atTop (𝓝 (((L : Measure E235) Set.univ).toReal)) := by
    have h := (NNReal.continuous_coe.tendsto L.mass).comp hm.mass
    simpa only [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, Function.comp_def] using h
  have hComp : (L : Measure E235) Gᶜ <
      ENNReal.ofReal (((L : Measure E235) Gᶜ).toReal + d) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_lt_top (L : Measure E235) _).ne).2
      (lt_add_of_pos_right _ hd)
  have hAdd (M : FiniteMeasure E235) :
      ((M : Measure E235) G).toReal + ((M : Measure E235) Gᶜ).toReal =
        ((M : Measure E235) Set.univ).toReal := by
    rw [← ENNReal.toReal_add (measure_lt_top (M : Measure E235) G).ne
      (measure_lt_top (M : Measure E235) Gᶜ).ne,
      measure_add_measure_compl hG.measurableSet]
  filter_upwards [hTotal.eventually_const_lt (sub_lt_self _ hd),
    e235_closed_eventual_upper hm hG.isClosed_compl hComp] with n hTotalN hCompN
  have hCompN' : ((m n : Measure E235) Gᶜ).toReal <
      ((L : Measure E235) Gᶜ).toReal + d :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_lt_top (m n : Measure E235) _).ne).1 hCompN
  apply (ENNReal.toReal_lt_toReal haFin (measure_lt_top (m n : Measure E235) G).ne).1
  dsimp [d] at hTotalN hCompN'
  linarith [hAdd L, hAdd (m n)]




private theorem e235_set_limit {m : ℕ → FiniteMeasure E235} {L : FiniteMeasure E235}
    (h : Tendsto m atTop (𝓝 L)) (S : Set E235)
    (hBdy : (L : Measure E235) (frontier S) = 0) :
    Tendsto (fun n => (m n : Measure E235) S) atTop (𝓝 ((L : Measure E235) S)) := by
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
  have hClInt : (L : Measure E235) (interior S) = (L : Measure E235) (closure S) := by
    rw [← he]
    exact measure_sdiff_null' (measure_inter_null_of_null_right (closure S) hBdy)
  have hSmall : (L : Measure E235) (interior S) = (L : Measure E235) S :=
    le_antisymm (measure_mono interior_subset) ((measure_mono subset_closure).trans_eq hClInt.symm)
  have hBig : (L : Measure E235) (closure S) = (L : Measure E235) S :=
    hClInt.symm.trans hSmall
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have hLower : a < (L : Measure E235) (interior S) := by rw [hSmall]; exact ha
    filter_upwards [e235_finite_open_eventual_lower h isOpen_interior hLower] with n hn
    exact hn.trans_le (measure_mono interior_subset)
  · intro a ha
    have hUpper : (L : Measure E235) (closure S) < a := by rw [hBig]; exact ha
    filter_upwards [e235_closed_eventual_upper h isClosed_closure hUpper] with n hn
    exact (measure_mono subset_closure).trans_lt hn

private def e235_weight (μ : FiniteMeasure E235) (f : E235 →ᵇ NNReal) :
    FiniteMeasure E235 :=
  ⟨(μ : Measure E235).withDensity (fun x => (f x : ℝ≥0∞)), by
    apply isFiniteMeasure_withDensity
    let K : NNReal := Real.toNNReal (dist f (BoundedContinuousFunction.const E235 0))
    have hK (x : E235) : f x ≤ K := by
      have hx := BoundedContinuousFunction.dist_coe_le_dist (f := f)
        (g := BoundedContinuousFunction.const E235 (0 : NNReal)) x
      change dist (f x : ℝ) 0 ≤ dist f (BoundedContinuousFunction.const E235 (0 : NNReal)) at hx
      apply NNReal.coe_le_coe.1
      change (f x : ℝ) ≤ (Real.toNNReal (dist f (BoundedContinuousFunction.const E235 0)) : ℝ)
      rw [Real.coe_toNNReal _ dist_nonneg]
      exact (le_abs_self (f x : ℝ)).trans (by simpa only [Real.dist_eq, sub_zero] using hx)
    have hle : (∫⁻ x, (f x : ℝ≥0∞) ∂(μ : Measure E235)) ≤
        ∫⁻ _ : E235, (K : ℝ≥0∞) ∂(μ : Measure E235) := by
      apply lintegral_mono
      intro x
      exact ENNReal.coe_le_coe.2 (hK x)
    refine (hle.trans_lt ?_).ne
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩

private theorem e235_weight_tendsto {m : ℕ → FiniteMeasure E235} {L : FiniteMeasure E235}
    (h : Tendsto m atTop (𝓝 L)) (f : E235 →ᵇ NNReal) :
    Tendsto (fun n => e235_weight (m n) f) atTop (𝓝 (e235_weight L f)) := by
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.2
  intro g
  have hf : Measurable (fun x => (f x : ℝ≥0∞)) := ENNReal.continuous_coe.measurable.comp f.continuous.measurable
  have hg : Measurable (fun x => (g x : ℝ≥0∞)) := ENNReal.continuous_coe.measurable.comp g.continuous.measurable
  have he (p : FiniteMeasure E235) :
      (∫⁻ x, (g x : ℝ≥0∞) ∂(e235_weight p f : Measure E235)) =
        ∫⁻ x, ((f * g) x : ℝ≥0∞) ∂(p : Measure E235) := by
    change (∫⁻ x, (g x : ℝ≥0∞) ∂((p : Measure E235).withDensity _)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hf hg]
    simp only [Pi.mul_apply, BoundedContinuousFunction.mul_apply, ENNReal.coe_mul]
  simpa only [he] using (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 h (f * g))

private theorem e235_restrict_weak {m : ℕ → FiniteMeasure E235} {L : FiniteMeasure E235}
    (h : Tendsto m atTop (𝓝 L)) (S : Set E235) (hS : MeasurableSet S)
    (hBdy : (L : Measure E235) (frontier S) = 0) :
    Tendsto (fun n => (m n).restrict S) atTop (𝓝 (L.restrict S)) := by
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.2
  intro f
  have hBd' : (e235_weight L f : Measure E235) (frontier S) = 0 :=
    withDensity_absolutelyContinuous (L : Measure E235) (fun x => (f x : ℝ≥0∞)) hBdy
  have he (p : FiniteMeasure E235) :
      (e235_weight p f : Measure E235) S =
        ∫⁻ x, (f x : ℝ≥0∞) ∂(p.restrict S : Measure E235) := by
    change ((p : Measure E235).withDensity fun x => (f x : ℝ≥0∞)) S = _
    exact withDensity_apply _ hS
  simpa only [he] using e235_set_limit (e235_weight_tendsto h f) S hBd'

theorem the_same_buffered_separator_has_its_actual_common_regular_exhaustion :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V),
    ∃ (X : Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) (tr : KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec : ℝ),
      KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.actualTraceGraph X tr ∧ IsClosed (X : Set (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
    ∀ (ν ell : ℕ) [NeZero ν] (K₀ O U Vreg : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (x₀ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (g₀ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField)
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
        ∃ (t : ℕ → ℝ) (C : ℕ → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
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
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, hNative⟩ :=
    OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect.the_same_buffered_separator_residual_has_its_actual_weak_measure_defect m basisColor
  refine ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro ν ell hν K₀ O U Vreg x₀ g₀ A J e M α ι Y s Kwin old oldRadius
    limitMeasure stageMeasure εGeom D d₀ F₀ ξ₀ observed base baseEnergy
    hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hMetricDeck hWeak
    hConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos hReg _hRegWin hBound hBuffer
    hLim hStage weakTopology weakTo hWeakActual
  let fm : ℕ → FiniteMeasure E235 := fun n => ⟨stageMeasure n, hStage n⟩
  let L : FiniteMeasure E235 := ⟨limitMeasure, hLim⟩
  have hfm : Tendsto fm atTop (𝓝 L) := hWeakActual
  obtain ⟨t, C, hAnti, hPos, ht, hC, hIntUnion, hUnion, hInside, hOutside⟩ :=
    @e235_regular_exhaustion Vreg hReg hBound limitMeasure stageMeasure hLim hStage
  refine ⟨t, C, hAnti, hPos, ht, hC, hIntUnion, hUnion, hInside, hOutside, ?_, ?_⟩
  · intro j
    have hMeas : MeasurableSet (C j) := (hC j).2.1.isClosed.measurableSet
    have hBdy : limitMeasure (frontier (C j)) = 0 := (hC j).2.2.2.2.2.1
    have hBdyC : limitMeasure (frontier ((C j)ᶜ)) = 0 := by simpa only [frontier_compl] using hBdy
    have ha := e235_restrict_weak hfm (C j) hMeas hBdy
    have hb := e235_restrict_weak hfm ((C j)ᶜ) hMeas.compl hBdyC
    refine ⟨fun n => (fm n).restrict (C j), fun n => (fm n).restrict ((C j)ᶜ),
      L.restrict (C j), L.restrict ((C j)ᶜ), rfl, rfl, ?_, ha, hb⟩
    intro n
    exact ⟨rfl, rfl, (Measure.restrict_add_restrict_compl (μ := stageMeasure n) hMeas).symm⟩
  · intro j
    let Cpt := C j
    have hCpt : IsCompact Cpt := (hC j).2.1
    have hCsub : Cpt ⊆ Vreg := (hC j).2.2.1
    have hBdy : limitMeasure (frontier Cpt) = 0 := (hC j).2.2.2.2.2.1
    obtain ⟨centers, radius, parent, Nbuffer, N, τ, cells, cellMass,
      hCover, hCenters, hStageMass, hSame, hTail, hτ, hk, hIntegral, hPhysicalMass, hCells,
      hDisjoint, hUnionCells, hSumLim, hSumBound, νres, err, hDefect, hf, hNull, hTotal,
      hCellMass, hErrNonneg, hErrTendsto, hSetBound, hSetLim, hTest, hLocal⟩ :=
      @hNative ν ell hν K₀ O U Cpt x₀ g₀ A J e M α ι Y s Kwin old oldRadius limitMeasure
        stageMeasure εGeom hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hMetricDeck hWeak
        hConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos hCpt (hBuffer Cpt hCpt hCsub)
    have hActual : νres = limitMeasure.restrict Cpt :=
      (hDefect hLim hStage hWeakActual).2.2.1 hBdy
    exact ⟨centers, radius, parent, Nbuffer, N, τ, cells, cellMass,
      hCover, hCenters, hStageMass, hSame, hTail, hτ, hk, hIntegral, hPhysicalMass, hCells,
      hDisjoint, hUnionCells, hSumLim, hSumBound, νres, err, hDefect, hActual, hf, hNull,
      hTotal, hCellMass, hErrNonneg, hErrTendsto, hSetBound, hSetLim, hTest, hLocal⟩

#print axioms the_same_buffered_separator_has_its_actual_common_regular_exhaustion

end KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorHasItsActualCommonRegularExhaustion

