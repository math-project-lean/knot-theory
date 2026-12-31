import KnotHolonomy.ProofExecution20261113.OriginalActualCompactNativeChartJetsHaveTheirContinuousValue
import KnotHolonomy.ProofExecution20261113.OriginalVanishingOrderedThirdJetsHaveOneStrongContinuousValue

noncomputable section
open Set Filter Function MeasureTheory
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (E4 Flat OrderedWeakJets)
open OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl (Ball)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (C Slots)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalActualCompactNativeChartJetsHaveTheirContinuousValue
open private readRow readRow_weak readRow_value from
  KnotHolonomy.ProofExecution20261113.OriginalVanishingOrderedThirdJetsHaveOneStrongContinuousValue

namespace KnotHolonomy.ProofExecution20261113.OriginalCauchyThirdJetsHaveOneUniformlyCauchyPhysicalReading

section Differences

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {O : Set E4}

/-- Subtract representatives under the integral only after verifying both
pairings with the test are integrable. -/
private theorem sub_pair (a b : Lp F 2 (Flat O)) (v : E4 → F)
    (hv : MemLp v 2 (Flat O)) :
    (∫ z, inner ℝ ((a - b) z) (v z) ∂(Flat O)) =
      (∫ z, inner ℝ (a z) (v z) ∂(Flat O)) -
        ∫ z, inner ℝ (b z) (v z) ∂(Flat O) := by
  have hp (c : Lp F 2 (Flat O)) :
      Integrable (fun z => inner ℝ (c z) (v z)) (Flat O) :=
    (L2.integrable_inner (𝕜 := ℝ) c (hv.toLp v)).congr
      (hv.coeFn_toLp.mono fun z hz => congrArg (inner ℝ (c z)) hz)
  rw [← integral_sub (hp a) (hp b)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub a b] with z hz
  simp only [hz, Pi.sub_apply, inner_sub_left]

private theorem sub_weak {k : ℕ}
    {a b : List (Fin 4) → Lp F 2 (Flat O)}
    (ha : OrderedWeakJets O k a) (hb : OrderedWeakJets O k b) :
    OrderedWeakJets O k (fun w => a w - b w) := by
  intro w i hw v hv hc hs
  let d : E4 → F := fun z => fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))
  have hd : ContDiff ℝ ∞ d := (hv.fderiv_right (by simp)).clm_apply contDiff_const
  have hv₂ : MemLp v 2 (Flat O) := hv.continuous.memLp_of_hasCompactSupport hc
  have hd₂ : MemLp d 2 (Flat O) :=
    hd.continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  change (∫ z, inner ℝ ((a (i :: w) - b (i :: w)) z) (v z) ∂(Flat O)) =
    -(∫ z, inner ℝ ((a w - b w) z) (d z) ∂(Flat O))
  rw [sub_pair _ _ v hv₂, sub_pair _ _ d hd₂,
    ha w i hw v hv hc hs, hb w i hw v hv hc hs]
  ring

end Differences

section Bounds

variable {F : Type} [NormedAddCommGroup F]
variable {O : Set E4}

private def sizeOfRow (v : List (Fin 4) → Lp F 2 (Flat O)) : ℝ :=
  ∑ j : Fin 4, ∑ b : Fin j.val → Fin 4, ‖v (List.ofFn b)‖

/-- The summation retains every ordered word in the chart estimate.
The same statement works for a sequence and for its two-index differences. -/
private theorem size_limit {ι : Type} {l : Filter ι}
    (v : ι → List (Fin 4) → Lp F 2 (Flat O))
    (s : List (Fin 4) → ℝ)
    (h : ∀ w : List (Fin 4), w.length ≤ 3 →
      Tendsto (fun i => ‖v i w‖) l (𝓝 (s w))) :
    Tendsto (fun i => sizeOfRow (v i)) l
      (𝓝 (∑ j : Fin 4, ∑ b : Fin j.val → Fin 4, s (List.ofFn b))) := by
  have hw (j : Fin 4) (b : Fin j.val → Fin 4) :
      Tendsto (fun i => ‖v i (List.ofFn b)‖) l (𝓝 (s (List.ofFn b))) := by
    apply h
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ j.isLt
  have hj (j : Fin 4) :
      Tendsto (fun i => ∑ b : Fin j.val → Fin 4, ‖v i (List.ofFn b)‖) l
        (𝓝 (∑ b : Fin j.val → Fin 4, s (List.ofFn b))) :=
    tendsto_finsetSum Finset.univ (fun b _ => hw j b)
  exact tendsto_finsetSum Finset.univ (fun j _ => hj j)

variable [CompleteSpace F]

private theorem bounded_sizes
    (D : ℝ) (a : ℕ → List (Fin 4) → Lp F 2 (Flat O))
    (ht : ∀ w : List (Fin 4), w.length ≤ 3 → CauchySeq (fun n => a n w)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, D * sizeOfRow (a n) ≤ B := by
  have lims (w : List (Fin 4)) :
      ∃ s : ℝ, w.length ≤ 3 → Tendsto (fun n => ‖a n w‖) atTop (𝓝 s) := by
    by_cases h : w.length ≤ 3
    · obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (ht w h)
      exact ⟨‖v‖, fun _ => hv.norm⟩
    · exact ⟨0, fun hw => (h hw).elim⟩
  choose s hs using lims
  obtain ⟨B, hB⟩ := ((size_limit a s hs).const_mul D).bddAbove_range
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro n
  exact (hB (mem_range_self n)).trans (le_max_right _ _)

private theorem difference_limit
    (a : ℕ → List (Fin 4) → Lp F 2 (Flat O))
    (ht : ∀ w : List (Fin 4), w.length ≤ 3 → CauchySeq (fun n => a n w)) :
    Tendsto (fun p : ℕ × ℕ => sizeOfRow (fun w => a p.1 w - a p.2 w))
      atTop (𝓝 0) := by
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  let v (p : ℕ × ℕ) (w : List (Fin 4)) := a p.1 w - a p.2 w
  have h (w : List (Fin 4)) (hw : w.length ≤ 3) :
      Tendsto (fun p => ‖v p w‖) atTop (𝓝 0) := by
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (ht w hw)
    have hd := (hu.comp hfst).sub (hu.comp hsnd)
    simpa only [v, Function.comp_def, sub_self, norm_zero] using hd.norm
  simpa only [Finset.sum_const_zero] using size_limit v (fun _ => 0) h

private theorem uniform_tail
    (D : ℝ) (a : ℕ → List (Fin 4) → Lp F 2 (Flat O))
    (ht : ∀ w : List (Fin 4), w.length ≤ 3 → CauchySeq (fun n => a n w))
    (U : Set E4) (G : ℕ → E4 → F)
    (hd : ∀ n m, ∀ z ∈ U,
      dist (G n z) (G m z) ≤ D * sizeOfRow (fun w => a n w - a m w)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ z ∈ U,
      dist (G n z) (G m z) < ε := by
  intro ε hε
  have hlim : Tendsto
      (fun p : ℕ × ℕ => D * sizeOfRow (fun w => a p.1 w - a p.2 w))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (difference_limit a ht).const_mul D
  obtain ⟨p, hp⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max p.1 p.2, ?_⟩
  intro n hn m hm z hz
  have hpn : p.1 ≤ n := (le_max_left _ _).trans hn
  have hpm : p.2 ≤ m := (le_max_right _ _).trans hm
  exact (hd n m z hz).trans_lt (hp (n, m) ⟨hpn, hpm⟩)

end Bounds

section Chart

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {O Q U : Set E4}

omit [InnerProductSpace ℝ F] in
/-- A compact-chart representative of a difference agrees everywhere
on the interior patch with the difference of the chosen representatives. -/
private theorem difference_eq
    (hU : IsOpen U) (huq : U ⊆ Q) (huo : U ⊆ O)
    (a b : Lp F 2 (Flat O)) (g h d : E4 → F)
    (hg : Continuous g) (hh : Continuous h) (hd : Continuous d)
    (hga : g =ᵐ[Flat Q] ⇑a) (hhb : h =ᵐ[Flat Q] ⇑b)
    (hsub : d =ᵐ[Flat Q] ⇑(a - b)) :
    EqOn (fun z => g z - h z) d U := by
  have he : (fun z => g z - h z) =ᵐ[Flat U] d := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset huq hga,
      ae_restrict_of_ae_restrict_of_subset huq hhb,
      ae_restrict_of_ae_restrict_of_subset huq hsub,
      ae_restrict_of_ae_restrict_of_subset huo (Lp.coeFn_sub a b)] with z ha hb hd' hs
    simp only [ha, hb, hd', hs, Pi.sub_apply]
  exact Measure.eqOn_of_ae_eq he (hg.sub hh).continuousOn hd.continuousOn
    (by rw [hU.interior_eq]; exact subset_closure)

private theorem chart_estimates [CompleteSpace F] [FiniteDimensional ℝ F]
    (x : E4) (R : ℝ) (hr : 0 < R) (hball : Metric.closedBall x R ⊆ Ball)
    (hq : IsCompact Q) (hqo : Q ⊆ Metric.ball x R)
    (hU : IsOpen U) (huq : U ⊆ Q)
    (a : ℕ → List (Fin 4) → Lp F 2 (Flat (Metric.ball x R)))
    (ha : ∀ n, OrderedWeakJets (Metric.ball x R) 3 (a n)) :
    ∃ (D : ℝ) (G : ℕ → E4 → F),
      (∀ n, Continuous (G n) ∧ G n =ᵐ[Flat U] ⇑(a n [])) ∧
      (∀ n z, ‖G n z‖ ≤ D * sizeOfRow (a n)) ∧
      ∀ n m, ∀ z ∈ U,
        dist (G n z) (G m z) ≤ D * sizeOfRow (fun w => a n w - a m w) := by
  obtain ⟨D, _, hD⟩ :=
    the_actual_ordered_h3_chart_rows_have_their_same_continuous_zero_value
      F x R Q hr hball hq hqo
  have each (n : ℕ) : ∃ g : E4 → F, Continuous g ∧
      g =ᵐ[Flat Q] ⇑(a n []) ∧ ∀ z, ‖g z‖ ≤ D * sizeOfRow (a n) := by
    obtain ⟨g, hc, he, hb, _⟩ := hD (a n) (ha n)
    exact ⟨g, hc, he, hb⟩
  choose G hc he hb using each
  refine ⟨D, G, ?_, hb, ?_⟩
  · exact fun n => ⟨hc n, ae_restrict_of_ae_restrict_of_subset huq (he n)⟩
  · intro n m z hz
    obtain ⟨d, hd, hs, hbound, _⟩ :=
      hD (fun w => a n w - a m w) (sub_weak (ha n) (ha m))
    have hdiff := difference_eq hU huq (huq.trans hqo)
      (a n []) (a m []) (G n) (G m) d (hc n) (hc m) hd (he n) (he m) hs
    have heq : G n z - G m z = d z := hdiff hz
    rw [dist_eq_norm, heq]
    exact hbound z

end Chart

section Readings

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Restriction and each color projection act on the original Cauchy
sequence of slots. The radius does not depend on the projection. -/
private theorem strong_on_patch
    (x : E4) (r : ℝ) (hr : 0 < r) (hball : Metric.closedBall x r ⊆ Ball)
    {O : Set E4} (h : Metric.ball x r ⊆ O)
    (a : ℕ → List (Fin 4) → Lp F 2 (Flat O))
    (ha : ∀ n, OrderedWeakJets O 3 (a n))
    (ht : ∀ w : List (Fin 4), w.length ≤ 3 → CauchySeq (fun n => a n w))
    (G : ℕ → E4 → F)
    (hv : ∀ n, Continuous (G n) ∧ G n =ᵐ[Flat (Metric.ball x r)] ⇑(a n []))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ n, ∀ z ∈ Metric.ball x r, ‖G n z‖ ≤ B)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      ∀ z ∈ Metric.ball x r, dist (G n z) (G m z) < ε) :
    StrongReadAt 3 x G := by
  intro L
  let U := Metric.ball x r
  let b : ℕ → Slots U := fun n w => readRow h L (a n w)
  have hcL (n : ℕ) : ContinuousOn (fun z => L (G n z)) U :=
    (L.continuous.comp (hv n).1).continuousOn
  have hbL (n : ℕ) (z : E4) (hz : z ∈ U) :
      ‖L (G n z)‖ ≤ ‖L‖ * B :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb n z hz) (norm_nonneg _))
  have hg (z : E4) (hz : z ∈ U) : CauchySeq (fun n => G n z) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun n hn m hm => hN n hn m hm z hz⟩
  have hgL (z : E4) (hz : z ∈ U) : CauchySeq (fun n => L (G n z)) :=
    L.uniformContinuous.comp_cauchySeq (hg z hz)
  refine ⟨r, hr, hball, hcL, ⟨‖L‖ * B, mul_nonneg (norm_nonneg _) hB, hbL⟩,
    hgL, b, ?_, ?_⟩
  · intro n
    exact ⟨readRow_weak h L (a n) (ha n),
      readRow_value h L (a n []) (G n) (hv n).2.symm⟩
  · intro w hw
    exact (readRow h L).uniformContinuous.comp_cauchySeq (ht w hw)

end Readings

theorem cauchy_third_jets_have_one_uniformly_cauchy_physical_reading :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [FiniteDimensional ℝ F] (x : E4) (R : ℝ),
      0 < R → Metric.closedBall x R ⊆ Ball →
      let O := Metric.ball x R
      ∀ (a : ℕ → List (Fin 4) → Lp F 2 (Flat O)) (f : ℕ → E4 → F),
        (∀ n, OrderedWeakJets O 3 (a n) ∧ ⇑(a n []) =ᵐ[Flat O] f n) →
        (∀ u : List (Fin 4), u.length ≤ 3 → CauchySeq (fun n => a n u)) →
        let U := Metric.ball x (R / 2)
        ∃ G : ℕ → E4 → F,
          (∀ n, Continuous (G n) ∧ G n =ᵐ[Flat U] f n) ∧
          (∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ U, ‖G n z‖ ≤ B) ∧
          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ z ∈ U,
            dist (G n z) (G m z) < ε) ∧ StrongReadAt 3 x G := by
  intro F _ _ _ _ x R hr hball O a f ha ht U
  let Q := Metric.closedBall x (R / 2)
  have hq : IsCompact Q := isCompact_closedBall _ _
  have hqo : Q ⊆ O := Metric.closedBall_subset_ball (half_lt_self hr)
  have hsmall : Q ⊆ Ball :=
    (Metric.closedBall_subset_closedBall (half_lt_self hr).le).trans hball
  have huq : U ⊆ Q := Metric.ball_subset_closedBall
  have huo : U ⊆ O := huq.trans hqo
  have hw (n : ℕ) : OrderedWeakJets O 3 (a n) := (ha n).1
  obtain ⟨D, G, hv, hb, hd⟩ :=
    chart_estimates x R hr hball hq hqo Metric.isOpen_ball huq a hw
  obtain ⟨B, hB, hbound⟩ := bounded_sizes D a ht
  have hG (n : ℕ) (z : E4) (_hz : z ∈ U) : ‖G n z‖ ≤ B :=
    (hb n z).trans (hbound n)
  have hu := uniform_tail D a ht U G hd
  refine ⟨G, ?_, ⟨B, hB, hG⟩, hu, ?_⟩
  · intro n
    have he : ⇑(a n []) =ᵐ[Flat U] f n :=
      ae_restrict_of_ae_restrict_of_subset huo (ha n).2
    exact ⟨(hv n).1, (hv n).2.trans he⟩
  · exact strong_on_patch x (R / 2) (half_pos hr) hsmall huo a hw ht G hv B hB hG hu

private theorem checkedExpected :
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [FiniteDimensional ℝ F] (x : E4) (R : ℝ),
      0 < R → Metric.closedBall x R ⊆ Ball →
      let O := Metric.ball x R
      ∀ (a : ℕ → List (Fin 4) → Lp F 2 (Flat O)) (f : ℕ → E4 → F),
        (∀ n, OrderedWeakJets O 3 (a n) ∧ ⇑(a n []) =ᵐ[Flat O] f n) →
        (∀ u : List (Fin 4), u.length ≤ 3 → CauchySeq (fun n => a n u)) →
        let U := Metric.ball x (R / 2)
        ∃ G : ℕ → E4 → F,
          (∀ n, Continuous (G n) ∧ G n =ᵐ[Flat U] f n) ∧
          (∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ U, ‖G n z‖ ≤ B) ∧
          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ z ∈ U,
            dist (G n z) (G m z) < ε) ∧ StrongReadAt 3 x G := cauchy_third_jets_have_one_uniformly_cauchy_physical_reading

end KnotHolonomy.ProofExecution20261113.OriginalCauchyThirdJetsHaveOneUniformlyCauchyPhysicalReading
