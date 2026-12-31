import KnotHolonomy.ProofExecution20261113.OriginalASDAlignedExtractionWindowsUseTheirActualProductJets

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar

universe u v w z

open OriginalASDAlignedExtractionWindowsUseTheirActualProductJets (shiftMap)

def radius (n : ℕ) : ℝ := (1 + (n : ℝ))⁻¹

def ranked {X : Type u} {M : Type w} {P : Type z}
    (q : X → M) (label : P → X → ℕ → Prop) (middle : P → X → ℝ)
    (high : P → ℕ → X → ℝ) (length : P → X → ℝ) (p : P) (n : ℕ) : Set M :=
  OriginalASDStrictWindowsGiveItsActualExtractionBasis.originalRankedStrictWindow
    q (label p) (middle p) (high p) (length p) (radius n) n n

def liftTail {X : Type u} {P : Type z} (label : P → X → ℕ → Prop)
    (middle : P → X → ℝ) (high : P → ℕ → X → ℝ) (length : P → X → ℝ)
    (p : P) (y : ℕ → X) : Prop :=
  (∀ n, label p (y n) n) ∧
  Tendsto (fun n => middle p (y n)) atTop (nhds 0) ∧
  (∀ i, Tendsto (fun n => high p i (y n)) atTop (nhds 0)) ∧
  Tendsto (fun n => length p (y n)) atTop atTop

def recovery {X : Type u} {M : Type w} {P : Type z}
    (q : X → M) (label : P → X → ℕ → Prop) (middle : P → X → ℝ)
    (high : P → ℕ → X → ℝ) (length : P → X → ℝ) (γ : P → ℝ → M) : Prop :=
  ∀ p (y : ℕ → X), liftTail label middle high length p y →
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ᶠ n in atTop, q (y n) = γ p (t n)

def forwardProfiles {X : Type u} {M : Type w} {P : Type z}
    (q : X → M) (label : P → X → ℕ → Prop) (middle : P → X → ℝ)
    (high : P → ℕ → X → ℝ) (length : P → X → ℝ) (γ : P → ℝ → M)
    (y : P → ℝ → X) : Prop :=
  (∀ p, ∀ᶠ t in atTop, q (y p t) = γ p t) ∧
  (∀ p n, ∀ᶠ t in atTop, label p (y p t) n) ∧
  (∀ p, Tendsto (fun t => middle p (y p t)) atTop (nhds 0)) ∧
  (∀ p i, Tendsto (fun t => high p i (y p t)) atTop (nhds 0)) ∧
  ∀ p, Tendsto (fun t => length p (y p t)) atTop atTop

def interiorLengthBound {X : Type u} {M : Type w} {P : Type z} [TopologicalSpace M]
    (q : X → M) (label : P → X → ℕ → Prop) (length : P → X → ℝ) : Prop :=
  ∀ (p : P) (a : M), ∃ (U : Set M) (R : ℝ), U ∈ nhds a ∧
    ∀ x n, q x ∈ U → label p x n → length p x ≤ R

private theorem setIntegral_lp_zero_norm_sq
    {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [NormedAddCommGroup E]
    (μ : Measure Ω) (W : Set Ω) :
    ∫ t in W, ‖(0 : Lp E 2 μ) t‖ ^ 2 ∂μ = 0 := by
  have hAe : (fun t => ‖(0 : Lp E 2 μ) t‖ ^ 2) =ᵐ[μ.restrict W] 0 := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero E 2 μ)] with t ht
    change ‖((0 : Lp E 2 μ) : Ω → E) t‖ ^ 2 = 0
    rw [ht]
    simp
  exact integral_eq_zero_of_ae hAe

private theorem setIntegral_lp_two_norm_sq_bound
    {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [NormedAddCommGroup E]
    (μ : Measure Ω) (W : Set Ω) (hW : MeasurableSet W) (b : Lp E 2 μ) :
    0 ≤ (∫ t in W, ‖b t‖ ^ 2 ∂μ) ∧ (∫ t in W, ‖b t‖ ^ 2 ∂μ) ≤ ‖b‖ ^ 2 := by
  let time : Ω → ℝ := W.indicator (fun _ => (1 : ℝ))
  have hTimeMeas : Measurable time := measurable_const.indicator hW
  have hSetEq : {q : Ω | (1 : ℝ) ≤ time q} = W := by
    ext q
    by_cases hq : q ∈ W <;> simp [time, hq]
  have hTailEq : ∀ c : Lp E 2 μ,
      OriginalASDStrictWindowsGiveItsActualExtractionBasis.actualTemporalTail time c 1 =
        ∫ t in W, ‖c t‖ ^ 2 ∂μ := by
    intro c
    unfold OriginalASDStrictWindowsGiveItsActualExtractionBasis.actualTemporalTail
    rw [hSetEq]
  have hRes :=
    OriginalASDStrictWindowsGiveItsActualExtractionBasis.the_actual_temporal_tail_and_middle_preserve_energy_and_the_l2_difference
      Ω E μ time hTimeMeas b 0 1 1
  have hNonneg : 0 ≤ ∫ t in W, ‖b t‖ ^ 2 ∂μ := by
    simpa only [hTailEq b] using hRes.1
  have hDiff : |∫ t in W, ‖b t‖ ^ 2 ∂μ - ∫ t in W, ‖(0 : Lp E 2 μ) t‖ ^ 2 ∂μ| ≤
      (‖b‖ + ‖(0 : Lp E 2 μ)‖) * ‖b - 0‖ := by
    simpa only [hTailEq b, hTailEq 0] using hRes.2.2.2.1
  rw [setIntegral_lp_zero_norm_sq μ W, sub_zero, abs_of_nonneg hNonneg,
    norm_zero, add_zero, sub_zero, ← sq] at hDiff
  exact ⟨hNonneg, hDiff⟩

theorem the_actual_rank_radii_are_positive_antitone_and_tend_to_zero :
    (∀ n, 0 < radius n) ∧ Antitone radius ∧ Tendsto radius atTop (nhds 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold radius
    positivity
  · intro m n hmn
    unfold radius
    have hm : (0 : ℝ) < 1 + (m : ℝ) := by positivity
    have hle : 1 + (m : ℝ) ≤ 1 + (n : ℝ) := by
      gcongr
    exact inv_anti₀ hm hle
  · have hAdd : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ => by linarith) tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hAdd

theorem the_same_ranked_windows_choose_one_actual_witness_per_rank :
∀ (X : Type u) (M : Type w) (P : Type z)
    (q : X → M) (label : P → X → ℕ → Prop) (middle : P → X → ℝ)
    (high : P → ℕ → X → ℝ) (length : P → X → ℝ)
    (p : P) (x : ℕ → M),
    (∀ n, x n ∈ ranked q label middle high length p n) ↔
    ∃ y : ℕ → X, ∀ n, q (y n) = x n ∧ label p (y n) n ∧
      middle p (y n) < radius n ∧
      (∀ i < n, high p i (y n) < radius n) ∧ (n : ℝ) < length p (y n) := by
  intro X M P q label middle high length p x
  constructor
  · intro hx
    have hEx : ∀ n, ∃ y : X, q y = x n ∧ label p y n ∧
        middle p y < radius n ∧
        (∀ i < n, high p i y < radius n) ∧ (n : ℝ) < length p y := by
      intro n
      rcases hx n with ⟨y, ⟨hLab, hMid, hHigh, hLen⟩, hqy⟩
      exact ⟨y, hqy, hLab, hMid, hHigh, hLen⟩
    exact ⟨fun n => Classical.choose (hEx n), fun n => Classical.choose_spec (hEx n)⟩
  · rintro ⟨y, hy⟩ n
    obtain ⟨hqy, hLab, hMid, hHigh, hLen⟩ := hy n
    exact ⟨y n, ⟨hLab, hMid, hHigh, hLen⟩, hqy⟩

theorem the_same_ranked_lifts_give_all_physical_defect_limits :
∀ (X : Type u) (P : Type z) (label : P → X → ℕ → Prop)
    (middle : P → X → ℝ) (high : P → ℕ → X → ℝ) (length : P → X → ℝ)
    (p : P) (y : ℕ → X),
    (∀ n, 0 ≤ middle p (y n) ∧ ∀ i, 0 ≤ high p i (y n)) →
    (∀ n, label p (y n) n ∧ middle p (y n) < radius n ∧
      (∀ i < n, high p i (y n) < radius n) ∧ (n : ℝ) < length p (y n)) →
    liftTail label middle high length p y := by
  intro X P label middle high length p y hNonneg hRank
  have hRadTend : Tendsto radius atTop (nhds 0) :=
    the_actual_rank_radii_are_positive_antitone_and_tend_to_zero.2.2
  refine ⟨fun n => (hRank n).1, ?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRadTend
      (fun n => (hNonneg n).1) (fun n => (hRank n).2.1.le)
  · intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRadTend
      (Eventually.of_forall fun n => (hNonneg n).2 i) ?_
    refine Filter.eventually_atTop.mpr ⟨i + 1, fun n hn => ?_⟩
    exact ((hRank n).2.2.1 i (Nat.lt_of_succ_le hn)).le
  · exact tendsto_atTop_mono (fun n => (hRank n).2.2.2.le) tendsto_natCast_atTop_atTop

theorem the_same_moving_alignment_preserves_actual_product_jet_limits :
∀ (Y : Type u) [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [R1Space Y]
    (σ : Measure Y) [SigmaFinite σ]
    [((volume : Measure ℝ).prod σ).InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure ((volume : Measure ℝ).prod σ)]
    (E : Type v) [NormedAddCommGroup E] (m : ℕ)
    (s : ℕ → ℝ) (s₀ : ℝ)
    (jet : ℕ → Fin m → Lp E 2 ((volume : Measure ℝ).prod σ))
    (J : Fin m → Lp E 2 ((volume : Measure ℝ).prod σ)) (W : Fin m → Set (ℝ × Y)),
    Tendsto s atTop (nhds s₀) → (∀ i, Tendsto (fun n => jet n i) atTop (nhds (J i))) →
    (∀ i, MeasurableSet (W i)) →
    ∃ hShift : ∀ t : ℝ,
      MeasurePreserving (shiftMap (Y := Y) t) ((volume : Measure ℝ).prod σ) ((volume : Measure ℝ).prod σ),
      let d := fun n i => Lp.compMeasurePreserving (shiftMap (s n)) (hShift (s n)) (jet n i) -
        Lp.compMeasurePreserving (shiftMap s₀) (hShift s₀) (J i)
      (∀ i, Tendsto (fun n => d n i) atTop (nhds 0)) ∧
      (∀ i, Tendsto (fun n => ∫ t in W i, ‖d n i t‖ ^ 2 ∂((volume : Measure ℝ).prod σ)) atTop (nhds 0)) ∧
      Tendsto (fun n => ∑ i : Fin m, ∫ t in W i, ‖d n i t‖ ^ 2 ∂((volume : Measure ℝ).prod σ))
        atTop (nhds 0) := by
  intro Y _ _ _ _ σ _ _ _ E _ m s s₀ jet J W hs hJet hW
  have hShift0 : ∀ t : ℝ,
      MeasurePreserving (shiftMap (Y := Y) t) ((volume : Measure ℝ).prod σ)
        ((volume : Measure ℝ).prod σ) :=
    (OriginalASDAlignedExtractionWindowsUseTheirActualProductJets.the_actual_product_time_shift_preserves_the_same_measure
      Y σ).1
  let d : ℕ → Fin m → Lp E 2 ((volume : Measure ℝ).prod σ) := fun n i =>
    Lp.compMeasurePreserving (shiftMap (s n)) (hShift0 (s n)) (jet n i) -
      Lp.compMeasurePreserving (shiftMap s₀) (hShift0 s₀) (J i)
  have hdTend : ∀ i : Fin m, Tendsto (fun n => d n i) atTop (nhds 0) := by
    obtain ⟨hShift, hdCont, _, _⟩ :=
      OriginalASDAlignedExtractionWindowsUseTheirActualProductJets.the_same_ordered_product_jets_have_joint_aligned_window_energy
        Y σ E m (ℝ × (Fin m → Lp E 2 ((volume : Measure ℝ).prod σ))) Prod.fst Prod.snd
        (fun j => Lp.compMeasurePreserving (shiftMap s₀) (hShift0 s₀) (J j)) W
        continuous_fst continuous_snd hW
    have hxTend : Tendsto (fun n => (s n, jet n)) atTop (nhds (s₀, J)) :=
      hs.prodMk_nhds (tendsto_pi_nhds.mpr hJet)
    intro i
    have hT := ((hdCont i).tendsto (s₀, J)).comp hxTend
    have h0 : Lp.compMeasurePreserving (shiftMap s₀) (hShift s₀) (J i) -
        Lp.compMeasurePreserving (shiftMap s₀) (hShift0 s₀) (J i) = 0 := sub_self _
    simpa only [Function.comp_def, h0] using hT
  have hIntTend : ∀ i : Fin m,
      Tendsto (fun n => ∫ t in W i, ‖d n i t‖ ^ 2 ∂((volume : Measure ℝ).prod σ))
        atTop (nhds 0) := by
    intro i
    have hBound : ∀ n, 0 ≤ ∫ t in W i, ‖d n i t‖ ^ 2 ∂((volume : Measure ℝ).prod σ) ∧
        (∫ t in W i, ‖d n i t‖ ^ 2 ∂((volume : Measure ℝ).prod σ)) ≤ ‖d n i‖ ^ 2 :=
      fun n => setIntegral_lp_two_norm_sq_bound ((volume : Measure ℝ).prod σ) (W i) (hW i) (d n i)
    have hNormSq : Tendsto (fun n => ‖d n i‖ ^ 2) atTop (nhds 0) := by
      have h0 : (‖(0 : Lp E 2 ((volume : Measure ℝ).prod σ))‖ ^ 2 : ℝ) = 0 := by simp
      simpa only [h0] using ((hdTend i).norm).pow 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hNormSq
      (fun n => (hBound n).1) (fun n => (hBound n).2)
  refine ⟨hShift0, hdTend, hIntTend, ?_⟩
  have hSum : Tendsto
      (fun n => ∑ i : Fin m, ∫ t in W i, ‖d n i t‖ ^ 2 ∂((volume : Measure ℝ).prod σ))
      atTop (nhds (∑ _i : Fin m, (0 : ℝ))) :=
    tendsto_finsetSum Finset.univ fun i _ => hIntTend i
  simpa only [Finset.sum_const_zero] using hSum

theorem the_actual_moving_window_error_is_dominated_by_the_same_full_l2_norm :
∀ (Ω : Type u) [MeasurableSpace Ω] (E : Type v) [NormedAddCommGroup E]
    (μ : Measure Ω) (d : ℕ → Lp E 2 μ) (W : ℕ → Set Ω),
    Tendsto d atTop (nhds 0) → (∀ n, MeasurableSet (W n)) →
    (∀ n, 0 ≤ (∫ t in W n, ‖d n t‖ ^ 2 ∂μ) ∧
      (∫ t in W n, ‖d n t‖ ^ 2 ∂μ) ≤ ‖d n‖ ^ 2) ∧
    Tendsto (fun n => ∫ t in W n, ‖d n t‖ ^ 2 ∂μ) atTop (nhds 0) := by
  intro Ω _ E _ μ d W hd hW
  have hBound : ∀ n, 0 ≤ (∫ t in W n, ‖d n t‖ ^ 2 ∂μ) ∧
      (∫ t in W n, ‖d n t‖ ^ 2 ∂μ) ≤ ‖d n‖ ^ 2 :=
    fun n => setIntegral_lp_two_norm_sq_bound μ (W n) (hW n) (d n)
  refine ⟨hBound, ?_⟩
  have hNormSq : Tendsto (fun n => ‖d n‖ ^ 2) atTop (nhds 0) := by
    have h0 : (‖(0 : Lp E 2 μ)‖ ^ 2 : ℝ) = 0 := by simp
    simpa only [h0] using (hd.norm).pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hNormSq
    (fun n => (hBound n).1) (fun n => (hBound n).2)

theorem the_same_forward_physical_profiles_enter_the_actual_ranked_windows :
∀ (X : Type u) (M : Type w) (P : Type z)
    (q : X → M) (label : P → X → ℕ → Prop) (middle : P → X → ℝ)
    (high : P → ℕ → X → ℝ) (length : P → X → ℝ)
    (γ : P → ℝ → M) (y : P → ℝ → X),
    forwardProfiles q label middle high length γ y →
    ∀ p, Tendsto (γ p) atTop (Filter.generate (Set.range (ranked q label middle high length p))) := by
  intro X M P q label middle high length γ y hFwd p
  obtain ⟨hEq, hLab, hMid, hHigh, hLen⟩ := hFwd
  refine Filter.le_generate_iff.mpr ?_
  rintro s ⟨n, rfl⟩
  have hRadPos : 0 < radius n :=
    the_actual_rank_radii_are_positive_antitone_and_tend_to_zero.1 n
  have hMidEv : ∀ᶠ t in atTop, middle p (y p t) < radius n :=
    (hMid p).eventually (Iio_mem_nhds hRadPos)
  have hLenEv : ∀ᶠ t in atTop, (n : ℝ) < length p (y p t) :=
    (hLen p).eventually (Ioi_mem_atTop (n : ℝ))
  have hHighEv : ∀ m : ℕ, ∀ᶠ t in atTop, ∀ i < m, high p i (y p t) < radius n := by
    intro m
    induction m with
    | zero => exact Eventually.of_forall fun _ _ hi => (Nat.not_lt_zero _ hi).elim
    | succ k ih =>
      have hk : ∀ᶠ t in atTop, high p k (y p t) < radius n :=
        (hHigh p k).eventually (Iio_mem_nhds hRadPos)
      filter_upwards [ih, hk] with t ht htk i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ht i hlt
      · exact htk
  change ∀ᶠ t in atTop, γ p t ∈ ranked q label middle high length p n
  filter_upwards [hEq p, hLab p n, hMidEv, hHighEv n, hLenEv] with t hqt hlt hmt hht hlent
  exact ⟨y p t, ⟨hlt, hmt, hht, hlent⟩, hqt⟩

theorem the_same_recovered_quotient_classes_enter_the_exact_original_tail :
∀ (X : Type u) (M : Type w) (P : Type z)
    (q : X → M) (label : P → X → ℕ → Prop) (middle : P → X → ℝ)
    (high : P → ℕ → X → ℝ) (length : P → X → ℝ) (γ : P → ℝ → M),
    (∀ p x, 0 ≤ middle p x ∧ ∀ i, 0 ≤ high p i x) →
    recovery q label middle high length γ →
    ∀ p (x : ℕ → M), (∀ n, x n ∈ ranked q label middle high length p n) →
      ∀ T : ℝ, ∀ᶠ n in atTop, x n ∈ γ p '' Ioi T := by
  intro X M P q label middle high length γ hNonneg hRec p x hx T
  obtain ⟨y, hy⟩ :=
    (the_same_ranked_windows_choose_one_actual_witness_per_rank
      X M P q label middle high length p x).mp hx
  have hTail : liftTail label middle high length p y :=
    the_same_ranked_lifts_give_all_physical_defect_limits
      X P label middle high length p y (fun n => hNonneg p (y n)) (fun n => (hy n).2)
  obtain ⟨t, htTend, htEq⟩ := hRec p y hTail
  have htGt : ∀ᶠ n in atTop, T < t n := htTend.eventually (Ioi_mem_atTop T)
  filter_upwards [htEq, htGt] with n hqEq htn
  refine ⟨t n, htn, ?_⟩
  rw [← hqEq, (hy n).1]

theorem the_same_actual_length_separates_interior_from_ranked_boundary :
∀ (X : Type u) (M : Type w) [TopologicalSpace M] (P : Type z)
    (q : X → M) (label : P → X → ℕ → Prop) (middle : P → X → ℝ)
    (high : P → ℕ → X → ℝ) (length : P → X → ℝ),
    interiorLengthBound q label length →
    ∀ p (x : ℕ → M) (a : M), (∀ n, x n ∈ ranked q label middle high length p n) →
      ¬ Tendsto x atTop (nhds a) := by
  intro X M _ P q label middle high length hBound p x a hx hTend
  obtain ⟨U, R, hU, hLenBound⟩ := hBound p a
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hTend.eventually hU)
  obtain ⟨k, hk⟩ := exists_nat_gt R
  let n : ℕ := max N k
  have hxnU : x n ∈ U := hN n (le_max_left N k)
  rcases hx n with ⟨y, ⟨hLab, _, _, hLenGt⟩, hqy⟩
  have hLenLe : length p y ≤ R := hLenBound y n (hqy.symm ▸ hxnU) hLab
  have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right N k)
  linarith

theorem the_same_original_quotient_reads_separate_the_two_ranked_ends :
∀ (X : Type u) (M : Type w) (P : Type z)
    (q : X → M) (label : P → X → ℕ → Prop) (middle : P → X → ℝ)
    (high : P → ℕ → X → ℝ) (length : P → X → ℝ)
    (test : ℕ → M → ℝ) (ref : P → ℕ → ℝ),
    (∀ p q' : P, p ≠ q' → ∃ i, ref p i ≠ ref q' i) →
    (∀ p x n, label p x n → ∀ i < n, |test i (q x) - ref p i| ≤ high p i x) →
    ∀ p q' : P, p ≠ q' →
      (∃ N : ℕ, ∀ n ≥ N,
        Disjoint (ranked q label middle high length p n) (ranked q label middle high length q' n)) ∧
      ∀ x : ℕ → M,
        ¬ (∀ n, x n ∈ ranked q label middle high length p n ∩ ranked q label middle high length q' n) := by
  intro X M P q label middle high length test ref hSepRef hTestLe p q' hpq
  obtain ⟨i, hiNe⟩ := hSepRef p q' hpq
  have hPos : 0 < |ref p i - ref q' i| / 2 := by
    have hAbsPos : 0 < |ref p i - ref q' i| := abs_pos.mpr (sub_ne_zero.mpr hiNe)
    linarith
  have hRadTend : Tendsto radius atTop (nhds 0) :=
    the_actual_rank_radii_are_positive_antitone_and_tend_to_zero.2.2
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hRadTend.eventually (Iio_mem_nhds hPos))
  let N : ℕ := max N₀ (i + 1)
  have hDisj : ∀ n ≥ N,
      Disjoint (ranked q label middle high length p n) (ranked q label middle high length q' n) := by
    intro n hn
    rw [Set.disjoint_left]
    intro m hmp hmq
    have hiLt : i < n := Nat.lt_of_succ_le (le_trans (le_max_right N₀ (i + 1)) hn)
    have hRadLt : radius n < |ref p i - ref q' i| / 2 :=
      hN₀ n (le_trans (le_max_left N₀ (i + 1)) hn)
    rcases hmp with ⟨x₁, ⟨hLab₁, _, hHigh₁, _⟩, hqx₁⟩
    rcases hmq with ⟨x₂, ⟨hLab₂, _, hHigh₂, _⟩, hqx₂⟩
    have h1 : |test i m - ref p i| < radius n := by
      have hle := hTestLe p x₁ n hLab₁ i hiLt
      rw [hqx₁] at hle
      exact lt_of_le_of_lt hle (hHigh₁ i hiLt)
    have h2 : |test i m - ref q' i| < radius n := by
      have hle := hTestLe q' x₂ n hLab₂ i hiLt
      rw [hqx₂] at hle
      exact lt_of_le_of_lt hle (hHigh₂ i hiLt)
    have hTri : |ref p i - ref q' i| ≤ |ref p i - test i m| + |test i m - ref q' i| :=
      abs_sub_le (ref p i) (test i m) (ref q' i)
    rw [abs_sub_comm (ref p i) (test i m)] at hTri
    linarith
  refine ⟨⟨N, hDisj⟩, ?_⟩
  intro x hx
  exact Set.disjoint_left.mp (hDisj N le_rfl) (hx N).1 (hx N).2

theorem the_actual_physical_profile_limits_supply_the_same_original_collar :
∀ (X : Type u) (M : Type w) (P : Type z) [TopologicalSpace X] [TopologicalSpace M]
    [T2Space M] [FirstCountableTopology M]
    (q : X → M) (label : P → X → ℕ → Prop) (middle : P → X → ℝ)
    (high : P → ℕ → X → ℝ) (length : P → X → ℝ)
    (T₀ : P → ℝ) (γ : P → ℝ → M) (c : ℝ)
    (y : P → ℝ → X) (test : ℕ → M → ℝ) (ref : P → ℕ → ℝ),
    IsOpenMap q → 0 < c →
    (∀ p n, IsOpen {x | label p x n}) →
    (∀ p x i j, i ≤ j → label p x j → label p x i) →
    (∀ p, Continuous (middle p)) → (∀ p i, Continuous (high p i)) →
    (∀ p, Continuous (length p)) →
    (∀ p x, 0 ≤ middle p x ∧ ∀ i, 0 ≤ high p i x) →
    (∀ p, Topology.IsOpenEmbedding (fun T : Ioi (T₀ p) => γ p T.val)) →
    forwardProfiles q label middle high length γ y →
    recovery q label middle high length γ →
    interiorLengthBound q label length →
    (∀ p q' : P, p ≠ q' → ∃ i, ref p i ≠ ref q' i) →
    (∀ p x n, label p x n → ∀ i < n, |test i (q x) - ref p i| ≤ high p i x) →
    ∃ t : TopologicalSpace (M ⊕ P),
      letI : TopologicalSpace (M ⊕ P) := t
      (∀ U : Set (M ⊕ P), IsOpen U ↔
        OriginalASDLongNeckGivesItsActualCollar.originalExtractionOpen
          (ranked q label middle high length) U) ∧
      T2Space (M ⊕ P) ∧
      Topology.IsOpenEmbedding (Sum.inl : M → M ⊕ P) ∧
      (∀ p : P, ∃ e : OpenPartialHomeomorph (M ⊕ P) NNReal,
        e.source = OriginalASDLongNeckGivesItsActualCollar.originalCollarSource (γ p) p (T₀ p) ∧
        e.target = Iio (OriginalASDLongNeckGivesItsActualCollar.originalCollarCoordinate c (T₀ p)) ∧
        e (Sum.inr p) = 0 ∧
        ∀ T > T₀ p, e (Sum.inl (γ p T)) =
          OriginalASDLongNeckGivesItsActualCollar.originalCollarCoordinate c T) := by
  intro X M P _ _ _ _ q label middle high length T₀ γ c y test ref
    hqOpen hc hLabelOpen hLabelMono hMiddle hHigh hLength hNonneg
    hγEmb hFwd hRec hIntBound hSepRef hTestLe
  have hFwdGen : ∀ p,
      Tendsto (γ p) atTop (Filter.generate (Set.range (ranked q label middle high length p))) :=
    the_same_forward_physical_profiles_enter_the_actual_ranked_windows
      X M P q label middle high length γ y hFwd
  have hBwdTail : ∀ p (x : ℕ → M), (∀ n, x n ∈ ranked q label middle high length p n) →
      ∀ T > T₀ p, ∀ᶠ n in atTop, x n ∈ γ p '' Ioi T :=
    fun p x hx T _ =>
      the_same_recovered_quotient_classes_enter_the_exact_original_tail
        X M P q label middle high length γ hNonneg hRec p x hx T
  have hSepMP : ∀ p (x : ℕ → M) (a : M), (∀ n, x n ∈ ranked q label middle high length p n) →
      ¬ Tendsto x atTop (nhds a) :=
    the_same_actual_length_separates_interior_from_ranked_boundary
      X M P q label middle high length hIntBound
  have hSepPP : ∀ p q' : P, p ≠ q' → ∀ x : ℕ → M,
      ¬ (∀ n, x n ∈ ranked q label middle high length p n ∩ ranked q label middle high length q' n) :=
    fun p q' hpq =>
      (the_same_original_quotient_reads_separate_the_two_ranked_ends
        X M P q label middle high length test ref hSepRef hTestLe p q' hpq).2
  exact OriginalASDAlignedExtractionWindowsUseTheirActualProductJets.the_same_sequential_extraction_supplies_the_original_ranked_collar
    X M P q label middle high length T₀ γ c
    hqOpen hc hLabelOpen hLabelMono hMiddle hHigh hLength
    hγEmb hFwdGen hBwdTail hSepMP hSepPP

end KnotHolonomy.ProofExecution20261113.OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar
