import KnotHolonomy.ProofExecution20261113.OriginalUniformlyBoundedPointwiseCauchyMultipliersKeepTheActualStrongColorRead
import KnotHolonomy.ProofExecution20261113.OriginalWeakFirstColorJetsControlTheirInteriorCriticalNormAndStrongFourthPowerRead

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
  (OrderedWeakJets same_fixed_linear_read_preserves_every_actual_ordered_weak_jet)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
  (the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core)
set_option maxHeartbeats 132000000
set_option maxRecDepth 50000
set_option synthInstance.maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 156000000
open OriginalUniformlyBoundedPointwiseCauchyMultipliersKeepTheActualStrongColorRead OriginalWeakFirstColorJetsControlTheirInteriorCriticalNormAndStrongFourthPowerRead
set_option maxHeartbeats 226000000
set_option maxRecDepth 65500

namespace KnotHolonomy.ProofExecution20261113.OriginalStrongWeakColorWordsKeepEveryAdmissibleVariableBilinearProductInTheInterior

-- The zeroth factor stays on the original patch. Only the second factor
-- needs a restricted L² class. Its representative is transported back to
-- the original one after applying the multiplier theorem.
set_option maxHeartbeats 2800000 in
private theorem bounded_left_factor
    {O K : Set V} (hK : IsCompact K) (hKO : K ⊆ O)
    (a b : ℕ → Lp C 2 ((volume : Measure V).restrict O))
    (D : ℝ) (hD : 0 ≤ D)
    (ha : ∀ᵐ x ∂((volume : Measure V).restrict O),
      (∀ n, ‖a n x‖ ≤ D) ∧ CauchySeq (fun n => a n x))
    (hb : CauchySeq b)
    (T : V → C →L[ℝ] C →L[ℝ] C) (hT : ContinuousOn T K) :
    ∃ v : ℕ → Lp C 2 ((volume : Measure V).restrict K),
      CauchySeq v ∧
      ∀ n, (fun x => v n x) =ᵐ[(volume : Measure V).restrict K]
        fun x => T x (a n x) (b n x) := by
  let μ := (volume : Measure V).restrict K
  have hle : μ ≤ (volume : Measure V).restrict O :=
    Measure.restrict_mono hKO le_rfl
  let S : ℕ → V → C →L[ℝ] C := fun n x => T x (a n x)
  have hm : AEStronglyMeasurable T μ :=
    hT.aestronglyMeasurable_of_subset_isCompact hK hK.measurableSet
      (by exact fun _ hx => hx)
  have happ : Continuous
      (fun p : (C →L[ℝ] C →L[ℝ] C) × C => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hS (n : ℕ) : AEStronglyMeasurable (S n) μ := by
    have ham : AEStronglyMeasurable (fun x => a n x) μ :=
      (Lp.aestronglyMeasurable (a n)).mono_measure hle
    exact happ.comp_aestronglyMeasurable (hm.prodMk ham)
  have bound_on_compact {H : Type} [NormedAddCommGroup H]
      (f : V → H) (hf : ContinuousOn f K) :
      ∃ d : ℝ, ∀ x ∈ K, ‖f x‖ ≤ d :=
    hK.exists_bound_of_continuousOn hf
  obtain ⟨B, hB⟩ := bound_on_compact (H := C →L[ℝ] C →L[ℝ] C) T hT
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hbound : ∃ d : ℝ, 0 ≤ d ∧ ∀ᵐ x ∂μ,
      (∀ n, ‖S n x‖ ≤ d) ∧ CauchySeq (fun n => S n x) := by
    refine ⟨max B 0 * D, mul_nonneg hB0 hD, ?_⟩
    filter_upwards [ae_restrict_mem hK.measurableSet, ae_mono hle ha]
      with x hx hax
    have htx : ‖T x‖ ≤ max B 0 := (hB x hx).trans (le_max_left _ _)
    constructor
    · intro n
      exact ((T x).le_opNorm (a n x)).trans
        (mul_le_mul htx (hax.1 n) (norm_nonneg _) hB0)
    · obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hax.2
      have hl : Tendsto (fun n => S n x) atTop (𝓝 (T x c)) :=
        ((T x).continuous.tendsto c).comp hc
      exact hl.cauchySeq
  let u : ℕ → Lp C 2 μ := fun n => physicalRestriction O K hKO (b n)
  have hu : CauchySeq u := by
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hb
    have hl : Tendsto u atTop (𝓝 (physicalRestriction O K hKO w)) :=
      ((physicalRestriction O K hKO).continuous.tendsto w).comp hw
    exact hl.cauchySeq
  obtain ⟨v, hv, hread, _⟩ :=
    pointwise_cauchy_bounded_endomorphisms_preserve_the_original_l2_cauchy_sequence
      μ S u hS hbound hu
  refine ⟨v, hv, ?_⟩
  intro n
  have hrep : (fun x => u n x) =ᵐ[μ] fun x => b n x :=
    same_physical_restriction_has_the_literal_read O K hKO (b n)
  filter_upwards [hread n, hrep] with x hx he
  change u n x = b n x at he
  change v n x = S n x (u n x) at hx
  rw [he] at hx
  exact hx

-- A remaining derivative acts at the head of the word. Appending the
-- prescribed word on the right preserves the order in every test identity.
set_option maxHeartbeats 1600000 in
private theorem first_jet_above_word
    {O : Set V} {k : ℕ} (a : ℕ → Slots O)
    (ha : ∀ n, OrderedWeakJets O k (a n))
    (hc : ∀ w : List (Fin 4), w.length ≤ k →
      CauchySeq (fun n => a n w))
    (l : List (Fin 4)) (hl : l.length < k) :
    ∃ u : ℕ → Slots O,
      (∀ n, OrderedWeakJets O 1 (u n)) ∧
      (∀ w : List (Fin 4), w.length ≤ 1 →
        CauchySeq (fun n => u n w)) ∧
      ∀ n, u n [] = a n l := by
  let u : ℕ → Slots O := fun n w => a n (w ++ l)
  have hj (n : ℕ) : OrderedWeakJets O 1 (u n) := by
    intro w i hw
    have hlen : (w ++ l).length < k := by
      rw [List.length_append]
      omega
    exact ha n (w ++ l) i hlen
  have hs (w : List (Fin 4)) (hw : w.length ≤ 1) :
      CauchySeq (fun n => u n w) := by
    have hlen : (w ++ l).length ≤ k := by
      rw [List.length_append]
      omega
    exact hc (w ++ l) hlen
  exact ⟨u, hj, hs, fun _ => rfl⟩

-- Work with abstract coefficient and argument spaces here.  Both evaluation
-- steps use this lemma, first with exponents (∞, 4, 4), then (4, 4, 2).
set_option maxHeartbeats 2400000 in
private theorem holder_on_two_cauchy_inputs
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure V) (p q r : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p q r]
    (B : E →L[ℝ] F →L[ℝ] G)
    (u : ℕ → Lp E p μ) (v : ℕ → Lp F q μ)
    (hu : CauchySeq u) (hv : CauchySeq v) :
    ∃ w : ℕ → Lp G r μ, CauchySeq w ∧
      ∀ n, (fun x => w n x) =ᵐ[μ] fun x => B (u n x) (v n x) := by
  let L : Lp E p μ →L[ℝ] Lp F q μ →L[ℝ] Lp G r μ :=
    B.holderL μ p q r
  let w : ℕ → Lp G r μ := fun n => L (u n) (v n)
  have pair_read {X Y Z : Type}
      [NormedAddCommGroup X] [CompleteSpace X]
      [NormedAddCommGroup Y] [CompleteSpace Y] [NormedAddCommGroup Z]
      (f : X × Y → Z) (hf : Continuous f)
      (x : ℕ → X) (y : ℕ → Y) (hx : CauchySeq x) (hy : CauchySeq y) :
      CauchySeq (fun n => f (x n, y n)) := by
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (hx.prodMk hy)
    have ht := (hf.tendsto c).comp hc
    exact ht.cauchySeq
  have hw : CauchySeq w :=
    pair_read (X := Lp E p μ) (Y := Lp F q μ) (Z := Lp G r μ)
      (fun z => L z.1 z.2) L.isBoundedBilinearMap.continuous u v hu hv
  refine ⟨w, hw, ?_⟩
  intro n
  have heval : w n = B.holder r (u n) (v n) := by
    change B.holderL μ p q r (u n) (v n) = B.holder r (u n) (v n)
    rw [ContinuousLinearMap.holderL_apply_apply]
  rw [heval]
  exact B.coeFn_holder (μ := μ) (p := p) (q := q) (r := r) (u n) (v n)

-- The coefficient is a constant sequence in the space of essentially
-- bounded fields. Retain its actual representative in both evaluations.
set_option maxHeartbeats 3400000 in
private theorem critical_product
    [Fact (1 ≤ (4 : ℝ≥0∞))]
    {K : Set V} (hK : IsCompact K)
    (T : V → C →L[ℝ] C →L[ℝ] C) (hT : ContinuousOn T K)
    (a b : ℕ → Lp C 4 ((volume : Measure V).restrict K))
    (ha : CauchySeq a) (hb : CauchySeq b) :
    ∃ v : ℕ → Lp C 2 ((volume : Measure V).restrict K),
      CauchySeq v ∧
      ∀ n, (fun x => v n x) =ᵐ[(volume : Measure V).restrict K]
        fun x => T x (a n x) (b n x) := by
  let h442 : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    change ((4 : NNReal) : ℝ≥0∞)⁻¹ + ((4 : NNReal) : ℝ≥0∞)⁻¹ =
      ((2 : NNReal) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_add]
    norm_num⟩
  let μ := (volume : Measure V).restrict K
  have lift_on_compact {H : Type} [NormedAddCommGroup H]
      (f : V → H) (hf : ContinuousOn f K) :
      ∃ t : Lp H (⊤ : ℝ≥0∞) μ, (fun x => t x) =ᵐ[μ] f := by
    have hm : AEStronglyMeasurable f μ :=
      hf.aestronglyMeasurable_of_subset_isCompact hK hK.measurableSet
        (by exact fun _ hx => hx)
    obtain ⟨d, hd⟩ := hK.exists_bound_of_continuousOn hf
    have hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ d := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hd x hx
    have hmem : MemLp f (⊤ : ℝ≥0∞) μ := memLp_top_of_bound hm d hb
    exact ⟨hmem.toLp f, hmem.coeFn_toLp⟩
  obtain ⟨t, ht⟩ := lift_on_compact (H := C →L[ℝ] C →L[ℝ] C) T hT
  let htop44 : ENNReal.HolderTriple (⊤ : ℝ≥0∞) 4 4 := ⟨by simp⟩
  have htc : CauchySeq (fun _ : ℕ => t) := by
    have hl : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
    exact hl.cauchySeq
  let A : (C →L[ℝ] C →L[ℝ] C) →L[ℝ] C →L[ℝ] C →L[ℝ] C :=
    ContinuousLinearMap.id ℝ (C →L[ℝ] C →L[ℝ] C)
  obtain ⟨S, hS, hrep⟩ :=
    holder_on_two_cauchy_inputs
      (E := C →L[ℝ] C →L[ℝ] C) (F := C) (G := C →L[ℝ] C)
      μ (⊤ : ℝ≥0∞) 4 4 A (fun _ => t) a htc ha
  let B' : (C →L[ℝ] C) →L[ℝ] C →L[ℝ] C :=
    ContinuousLinearMap.id ℝ (C →L[ℝ] C)
  obtain ⟨v, hv, hvr⟩ :=
    holder_on_two_cauchy_inputs
      (E := C →L[ℝ] C) (F := C) (G := C)
      μ 4 4 2 B' S b hS hb
  refine ⟨v, hv, ?_⟩
  intro n
  filter_upwards [hvr n, hrep n, ht] with x hvx hsx htx
  change t x = T x at htx
  change S n x = t x (a n x) at hsx
  change v n x = S n x (b n x) at hvx
  rw [hsx, htx] at hvx
  exact hvx

-- Extract both fourth-power sequences on exactly the compact subset
-- in the conclusion, then return to the initial word representatives.
set_option maxHeartbeats 1600000 in
private theorem product_with_one_derivative_left
    (x₀ : V) (R : ℝ) (hR : 0 < R)
    (hbox : Metric.closedBall x₀ R ⊆
      {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi})
    (hball : Metric.closedBall x₀ R ⊆ Metric.ball (0 : V) 1)
    (K : Set V) (hK : IsCompact K) (hKO : K ⊆ Metric.ball x₀ R)
    (k : ℕ) (a b : ℕ → Slots (Metric.ball x₀ R))
    (hj : ∀ n, OrderedWeakJets (Metric.ball x₀ R) k (a n) ∧
      OrderedWeakJets (Metric.ball x₀ R) k (b n))
    (hc : ∀ w : List (Fin 4), w.length ≤ k →
      CauchySeq (fun n => a n w) ∧ CauchySeq (fun n => b n w))
    (T : V → C →L[ℝ] C →L[ℝ] C) (hT : ContinuousOn T K)
    (l s : List (Fin 4)) (hl : l.length < k) (hs : s.length < k) :
    ∃ v : ℕ → Lp C 2 ((volume : Measure V).restrict K),
      CauchySeq v ∧
      ∀ n, (fun x => v n x) =ᵐ[(volume : Measure V).restrict K]
        fun x => T x (a n l x) (b n s x) := by
  let hfour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let μ := (volume : Measure V).restrict K
  obtain ⟨u, hu, huc, hue⟩ :=
    first_jet_above_word (O := Metric.ball x₀ R) (k := k) a (fun n => (hj n).1)
      (fun w hw => (hc w hw).1) l hl
  obtain ⟨w, hw, hwc, hwe⟩ :=
    first_jet_above_word (O := Metric.ball x₀ R) (k := k) b (fun n => (hj n).2)
      (fun q hq => (hc q hq).2) s hs
  have hcritical :=
    (the_actual_twelve_color_first_jets_control_the_same_critical_read_and_its_strong_convergence
      x₀ R hR hbox hball K hK hKO).2
  obtain ⟨p, hp, hpr⟩ := hcritical u hu huc
  obtain ⟨q, hq, hqr⟩ := hcritical w hw hwc
  have hpa (n : ℕ) : (fun x => p n x) =ᵐ[μ] fun x => a n l x := by
    rw [← hue n]
    exact hpr n
  have hqb (n : ℕ) : (fun x => q n x) =ᵐ[μ] fun x => b n s x := by
    rw [← hwe n]
    exact hqr n
  obtain ⟨v, hv, hvr⟩ := critical_product hK T hT p q hp hq
  refine ⟨v, hv, ?_⟩
  intro n
  filter_upwards [hvr n, hpa n, hqb n] with x hx hpx hqx
  change p n x = a n l x at hpx
  change q n x = b n s x at hqx
  change v n x = T x (p n x) (q n x) at hx
  rw [hpx, hqx] at hx
  exact hx

theorem all_bilinear_color_products_of_available_total_order_keep_their_actual_strong_interior_limits :
  ∀ (x₀ : V) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    Metric.closedBall x₀ R ⊆ Metric.ball (0 : V) 1 →
    let O := Metric.ball x₀ R
    let muO := (volume : Measure V).restrict O
    ∀ K : Set V, IsCompact K → K ⊆ O →
    let muK := (volume : Measure V).restrict K
    ∀ (k : ℕ) (a b : ℕ → Slots O),
    (∀ n, OrderedWeakJets O k (a n) ∧ OrderedWeakJets O k (b n)) →
    (∀ l : List (Fin 4), l.length ≤ k →
      CauchySeq (fun n => a n l) ∧ CauchySeq (fun n => b n l)) →
    (∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ x ∂muO,
       (∀ n, ‖a n [] x‖ ≤ D ∧ ‖b n [] x‖ ≤ D) ∧
       CauchySeq (fun n => a n [] x) ∧ CauchySeq (fun n => b n [] x)) →
    ∀ (T : V → C →L[ℝ] C →L[ℝ] C), ContinuousOn T K →
    ∀ l s : List (Fin 4), l.length + s.length ≤ k →
      ∃ v : ℕ → Lp C 2 muK, CauchySeq v ∧
        ∀ n, (fun x => v n x) =ᵐ[muK] fun x => T x (a n l x) (b n s x) := by
  intro x₀ R hR hbox hball O muO K hK hKO muK k a b hj hc hzero T hT l s hls
  obtain ⟨D, hD, hbase⟩ := hzero
  by_cases hl : l = []
  · subst l
    have ha : ∀ᵐ x ∂muO, (∀ n, ‖a n [] x‖ ≤ D) ∧
        CauchySeq (fun n => a n [] x) := by
      filter_upwards [hbase] with x hx
      exact ⟨fun n => (hx.1 n).1, hx.2.1⟩
    have hs : s.length ≤ k := by
      simpa only [List.length_nil, zero_add] using hls
    exact bounded_left_factor hK hKO
      (fun n => a n []) (fun n => b n s)
      D hD ha (hc s hs).2 T hT
  by_cases hs : s = []
  · subst s
    have hb : ∀ᵐ x ∂muO, (∀ n, ‖b n [] x‖ ≤ D) ∧
        CauchySeq (fun n => b n [] x) := by
      filter_upwards [hbase] with x hx
      exact ⟨fun n => (hx.1 n).2, hx.2.2⟩
    have hlen : l.length ≤ k := by
      simpa only [List.length_nil, add_zero] using hls
    let U : V → C →L[ℝ] C →L[ℝ] C := fun x => (T x).flip
    have hU : ContinuousOn U K :=
      (ContinuousLinearMap.flipₗᵢ ℝ C C C).continuous.comp_continuousOn hT
    obtain ⟨v, hv, hrep⟩ := bounded_left_factor hK hKO
      (fun n => b n []) (fun n => a n l)
      D hD hb (hc l hlen).1 U hU
    refine ⟨v, hv, ?_⟩
    intro n
    exact hrep n
  have hlpos : 0 < l.length := List.length_pos_of_ne_nil hl
  have hspos : 0 < s.length := List.length_pos_of_ne_nil hs
  have hlk : l.length < k := by omega
  have hsk : s.length < k := by omega
  exact product_with_one_derivative_left x₀ R hR hbox hball
    K hK hKO k a b hj hc T hT l s hlk hsk

end KnotHolonomy.ProofExecution20261113.OriginalStrongWeakColorWordsKeepEveryAdmissibleVariableBilinearProductInTheInterior
