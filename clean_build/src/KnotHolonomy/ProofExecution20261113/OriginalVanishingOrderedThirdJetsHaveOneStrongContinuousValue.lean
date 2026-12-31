import KnotHolonomy.ProofExecution20261113.OriginalActualCompactNativeChartJetsHaveTheirContinuousValue
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

noncomputable section
open Set Filter Function MeasureTheory
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
  (E4 Flat OrderedWeakJets same_fixed_linear_read_preserves_every_actual_ordered_weak_jet)
open OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl (Ball)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (C Slots)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

namespace KnotHolonomy.ProofExecution20261113.OriginalVanishingOrderedThirdJetsHaveOneStrongContinuousValue

open OriginalActualCompactNativeChartJetsHaveTheirContinuousValue

section Restriction

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {O U : Set E4}

/-- Restrict in the original target, before choosing a color reading. -/
private def restrictRow (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (h : U ⊆ O) : Lp F 2 (Flat O) →L[ℝ] Lp F 2 (Flat U) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using
      (Measure.restrict_mono h le_rfl : Flat U ≤ Flat O))

private theorem restrictRow_value (h : U ⊆ O) (a : Lp F 2 (Flat O)) :
    ⇑(restrictRow F h a) =ᵐ[Flat U] ⇑a := by
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using
      (Measure.restrict_mono h le_rfl : Flat U ≤ Flat O)) a

private theorem supported_pair (a : E4 → F) (v : E4 → F)
    (hs : tsupport v ⊆ U) :
    (∫ z, inner ℝ (a z) (v z) ∂(Flat U)) =
      ∫ z, inner ℝ (a z) (v z) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hv : v z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hs h))
  rw [hv, inner_zero_right]

private theorem restrictRow_pair (h : U ⊆ O) (a : Lp F 2 (Flat O))
    (v : E4 → F) (hs : tsupport v ⊆ U) :
    (∫ z, inner ℝ (restrictRow F h a z) (v z) ∂(Flat U)) =
      ∫ z, inner ℝ (a z) (v z) ∂(Flat O) := by
  calc
    _ = ∫ z, inner ℝ (a z) (v z) ∂(Flat U) := by
      apply integral_congr_ae
      filter_upwards [restrictRow_value h a] with z hz
      rw [hz]
    _ = ∫ z, inner ℝ (a z) (v z) := supported_pair a v hs
    _ = _ := (supported_pair a v (hs.trans h)).symm

/-- The derivative of each test stays supported in the smaller patch. -/
private theorem restrictRow_weak (h : U ⊆ O) {k : ℕ}
    (a : List (Fin 4) → Lp F 2 (Flat O)) (ha : OrderedWeakJets O k a) :
    OrderedWeakJets U k (fun w => restrictRow F h (a w)) := by
  intro w i hi v hv hc hs
  have hd : tsupport (fun z => fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hs
  rw [restrictRow_pair h (a (i :: w)) v hs,
    restrictRow_pair h (a w) _ hd]
  exact ha w i hi v hv hc (hs.trans h)

private def readRow (h : U ⊆ O) (L : F →L[ℝ] C) :
    Lp F 2 (Flat O) →L[ℝ] Lp C 2 (Flat U) :=
  (L.compLpL 2 (Flat U)).comp (restrictRow F h)

private theorem readRow_weak [CompleteSpace F] (h : U ⊆ O) (L : F →L[ℝ] C) {k : ℕ}
    (a : List (Fin 4) → Lp F 2 (Flat O)) (ha : OrderedWeakJets O k a) :
    OrderedWeakJets U k (fun w => readRow h L (a w)) := by
  exact same_fixed_linear_read_preserves_every_actual_ordered_weak_jet
    L U k _ (restrictRow_weak h a ha)

private theorem readRow_value (h : U ⊆ O) (L : F →L[ℝ] C)
    (a : Lp F 2 (Flat O)) (g : E4 → F) (hg : ⇑a =ᵐ[Flat U] g) :
    ⇑(readRow h L a) =ᵐ[Flat U] fun z => L (g z) := by
  have hv := (restrictRow_value h a).trans hg
  refine (L.coeFn_compLpL (restrictRow F h a)).trans ?_
  filter_upwards [hv] with z hz
  exact congrArg L hz

private theorem readRow_cauchy (h : U ⊆ O) (L : F →L[ℝ] C)
    (a : ℕ → Lp F 2 (Flat O))
    (ha : Tendsto (fun n => ‖a n‖) atTop (𝓝 0)) :
    CauchySeq (fun n => readRow h L (a n)) := by
  have ht : Tendsto a atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr ha
  exact (readRow h L).uniformContinuous.comp_cauchySeq ht.cauchySeq

end Restriction

section Bounds

variable {F : Type} [NormedAddCommGroup F]
variable {O : Set E4}

/-- Use exactly the words and multiplicities in the compact chart estimate. -/
private def wordSum (a : List (Fin 4) → Lp F 2 (Flat O)) : ℝ :=
  ∑ j : Fin 4, ∑ b : Fin j.val → Fin 4, ‖a (List.ofFn b)‖

private theorem wordSum_limit (a : ℕ → List (Fin 4) → Lp F 2 (Flat O))
    (ht : ∀ w : List (Fin 4), w.length ≤ 3 →
      Tendsto (fun n => ‖a n w‖) atTop (𝓝 0)) :
    Tendsto (fun n => wordSum (a n)) atTop (𝓝 0) := by
  have hs (j : Fin 4) (b : Fin j.val → Fin 4) :
      Tendsto (fun n => ‖a n (List.ofFn b)‖) atTop (𝓝 0) := by
    apply ht
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ j.isLt
  have hj (j : Fin 4) :
      Tendsto (fun n => ∑ b : Fin j.val → Fin 4, ‖a n (List.ofFn b)‖)
        atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun b _ => hs j b)
  simpa only [wordSum, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun j _ => hj j)

private theorem uniform_of_bound (G : ℕ → E4 → F) (b : ℕ → ℝ)
    (ht : Tendsto b atTop (𝓝 0)) (hb : ∀ n z, ‖G n z‖ ≤ b n) :
    TendstoUniformly G (fun _ => 0) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro z
  rw [dist_zero_left]
  exact (hb n z).trans_lt hn

private theorem chart_values [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    (x : E4) (R : ℝ) (hr : 0 < R) (hball : Metric.closedBall x R ⊆ Ball)
    (Q : Set E4) (hq : IsCompact Q) (hqo : Q ⊆ Metric.ball x R)
    (a : ℕ → List (Fin 4) → Lp F 2 (Flat (Metric.ball x R)))
    (ha : ∀ n, OrderedWeakJets (Metric.ball x R) 3 (a n))
    (ht : ∀ w : List (Fin 4), w.length ≤ 3 →
      Tendsto (fun n => ‖a n w‖) atTop (𝓝 0)) :
    ∃ G : ℕ → E4 → F,
      (∀ n, Continuous (G n) ∧ G n =ᵐ[Flat Q] ⇑(a n [])) ∧
      TendstoUniformly G (fun _ => 0) atTop ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ n z, ‖G n z‖ ≤ B := by
  obtain ⟨D, _, hD⟩ :=
    the_actual_ordered_h3_chart_rows_have_their_same_continuous_zero_value
      F x R Q hr hball hq hqo
  let b (n : ℕ) := D * wordSum (a n)
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [b, mul_zero] using (wordSum_limit a ht).const_mul D
  have each (n : ℕ) :
      ∃ g : E4 → F, Continuous g ∧ g =ᵐ[Flat Q] ⇑(a n []) ∧
        ∀ z, ‖g z‖ ≤ b n := by
    obtain ⟨g, hc, he, hg, _⟩ := hD (a n) (ha n)
    exact ⟨g, hc, he, hg⟩
  choose G hc he hg using each
  obtain ⟨B, hB⟩ := hb.bddAbove_range
  refine ⟨G, fun n => ⟨hc n, he n⟩, uniform_of_bound G b hb hg,
    max 0 B, le_max_left _ _, ?_⟩
  intro n z
  exact (hg n z).trans ((hB (mem_range_self n)).trans (le_max_right _ _))

end Bounds

section Readings

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- All readings use one patch and the very same restricted sequence.
The chosen local extension only enters through its values on this patch. -/
private theorem strong_on_patch
    (x : E4) (r : ℝ) (hr : 0 < r) (hball : Metric.closedBall x r ⊆ Ball)
    {O : Set E4} (h : Metric.ball x r ⊆ O)
    (a : ℕ → List (Fin 4) → Lp F 2 (Flat O))
    (ha : ∀ n, OrderedWeakJets O 3 (a n))
    (ht : ∀ w : List (Fin 4), w.length ≤ 3 →
      Tendsto (fun n => ‖a n w‖) atTop (𝓝 0))
    (g : ℕ → E4 → F)
    (hc : ∀ n, ContinuousOn (g n) (Metric.ball x r))
    (he : ∀ n, ⇑(a n []) =ᵐ[Flat (Metric.ball x r)] g n)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ n, ∀ z ∈ Metric.ball x r, ‖g n z‖ ≤ B)
    (hg : ∀ z ∈ Metric.ball x r, Tendsto (fun n => g n z) atTop (𝓝 0)) :
    StrongReadAt 3 x g := by
  intro L
  let U := Metric.ball x r
  let b : ℕ → Slots U := fun n w => readRow h L (a n w)
  have hcL (n : ℕ) : ContinuousOn (fun z => L (g n z)) U :=
    L.continuous.comp_continuousOn (hc n)
  have hbL (n : ℕ) (z : E4) (hz : z ∈ U) :
      ‖L (g n z)‖ ≤ ‖L‖ * B :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb n z hz) (norm_nonneg _))
  have hgL (z : E4) (hz : z ∈ U) : CauchySeq (fun n => L (g n z)) :=
    L.uniformContinuous.comp_cauchySeq (hg z hz).cauchySeq
  refine ⟨r, hr, hball, hcL, ⟨‖L‖ * B, mul_nonneg (norm_nonneg _) hB, hbL⟩,
    hgL, b, ?_, ?_⟩
  · intro n
    exact ⟨readRow_weak h L (a n) (ha n),
      readRow_value h L (a n []) (g n) (he n)⟩
  · intro w hw
    exact readRow_cauchy h L (fun n => a n w) (ht w hw)

/-- Pass from the local zero extension to the continuous chart value by
one neighborhood equality, simultaneous in the sequence index. -/
private theorem strong_chart
    (x : E4) (r : ℝ) (hr : 0 < r) (hball : Metric.closedBall x r ⊆ Ball)
    {O : Set E4} (h : Metric.ball x r ⊆ O)
    (a : ℕ → List (Fin 4) → Lp F 2 (Flat O))
    (ha : ∀ n, OrderedWeakJets O 3 (a n))
    (ht : ∀ w : List (Fin 4), w.length ≤ 3 →
      Tendsto (fun n => ‖a n w‖) atTop (𝓝 0))
    (G : ℕ → E4 → F)
    (hv : ∀ n, Continuous (G n) ∧ G n =ᵐ[Flat (Metric.closedBall x r)] ⇑(a n []))
    (hu : TendstoUniformly G (fun _ => 0) atTop)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ n z, ‖G n z‖ ≤ B) :
    StrongReadAt 3 x G := by
  let U := Metric.ball x r
  let g (n : ℕ) := U.indicator (G n)
  have eq (z : E4) (hz : z ∈ U) (n : ℕ) : g n z = G n z :=
    Set.indicator_of_mem hz _
  have hc (n : ℕ) : ContinuousOn (g n) U :=
    (hv n).1.continuousOn.congr fun z hz => eq z hz n
  have he (n : ℕ) : ⇑(a n []) =ᵐ[Flat U] g n := by
    have hs : U ⊆ Metric.closedBall x r := Metric.ball_subset_closedBall
    have hvU : ⇑(a n []) =ᵐ[Flat U] G n :=
      ae_restrict_of_ae_restrict_of_subset hs (hv n).2.symm
    refine hvU.trans ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4))
      (s := U) Metric.isOpen_ball.measurableSet] with z hz
    exact (eq z hz n).symm
  have hbg (n : ℕ) (z : E4) (hz : z ∈ U) : ‖g n z‖ ≤ B := by
    rw [eq z hz n]
    exact hb n z
  have hg (z : E4) (hz : z ∈ U) :
      Tendsto (fun n => g n z) atTop (𝓝 0) := by
    exact (hu.tendsto_at z).congr (fun n => (eq z hz n).symm)
  have localRead := strong_on_patch x r hr hball h a ha ht g hc he B hB hbg hg
  have hx : x ∈ Ball := hball (Metric.mem_closedBall_self hr.le)
  apply (local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
    3 x hx).1 g G localRead
  filter_upwards [Metric.ball_mem_nhds x hr] with z hz
  exact eq z hz

end Readings

theorem vanishing_ordered_third_jets_have_one_strong_continuous_value :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [FiniteDimensional ℝ F] (x : E4) (R : ℝ),
      0 < R → Metric.closedBall x R ⊆ Ball →
      let O := Metric.ball x R
      ∀ (a : ℕ → List (Fin 4) → Lp F 2 (Flat O)) (f : ℕ → E4 → F),
        (∀ n, OrderedWeakJets O 3 (a n) ∧ ⇑(a n []) =ᵐ[Flat O] f n) →
        (∀ w : List (Fin 4), w.length ≤ 3 →
          Tendsto (fun n => ‖a n w‖) atTop (𝓝 0)) →
        ∃ G : ℕ → E4 → F,
          (∀ n, Continuous (G n) ∧ G n =ᵐ[Flat (Metric.closedBall x (R / 2))] f n) ∧
          TendstoUniformly G (fun _ => 0) atTop ∧ StrongReadAt 3 x G := by
  intro F _ _ _ _ x R hr hball O a f ha ht
  let Q := Metric.closedBall x (R / 2)
  have hq : IsCompact Q := isCompact_closedBall _ _
  have hqo : Q ⊆ O := Metric.closedBall_subset_ball (half_lt_self hr)
  have hsmall : Q ⊆ Ball :=
    (Metric.closedBall_subset_closedBall (half_lt_self hr).le).trans hball
  have hu : Metric.ball x (R / 2) ⊆ O :=
    Metric.ball_subset_closedBall.trans hqo
  have hw (n : ℕ) : OrderedWeakJets O 3 (a n) := (ha n).1
  obtain ⟨G, hv, htG, B, hB, hb⟩ := chart_values x R hr hball Q hq hqo a hw ht
  refine ⟨G, ?_, htG, ?_⟩
  · intro n
    have he : ⇑(a n []) =ᵐ[Flat Q] f n :=
      ae_restrict_of_ae_restrict_of_subset hqo (ha n).2
    exact ⟨(hv n).1, (hv n).2.trans he⟩
  · exact strong_chart x (R / 2) (half_pos hr) hsmall hu a hw ht G hv htG B hB hb

private theorem checkedExpected :
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [FiniteDimensional ℝ F] (x : E4) (R : ℝ),
      0 < R → Metric.closedBall x R ⊆ Ball →
      let O := Metric.ball x R
      ∀ (a : ℕ → List (Fin 4) → Lp F 2 (Flat O)) (f : ℕ → E4 → F),
        (∀ n, OrderedWeakJets O 3 (a n) ∧ ⇑(a n []) =ᵐ[Flat O] f n) →
        (∀ w : List (Fin 4), w.length ≤ 3 →
          Tendsto (fun n => ‖a n w‖) atTop (𝓝 0)) →
        ∃ G : ℕ → E4 → F,
          (∀ n, Continuous (G n) ∧ G n =ᵐ[Flat (Metric.closedBall x (R / 2))] f n) ∧
          TendstoUniformly G (fun _ => 0) atTop ∧ StrongReadAt 3 x G := vanishing_ordered_third_jets_have_one_strong_continuous_value

end KnotHolonomy.ProofExecution20261113.OriginalVanishingOrderedThirdJetsHaveOneStrongContinuousValue
