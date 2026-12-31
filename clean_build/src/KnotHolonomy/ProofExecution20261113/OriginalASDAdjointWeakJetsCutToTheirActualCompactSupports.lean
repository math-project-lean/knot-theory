import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsHaveUniformFullAxisCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 280000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports
universe u

open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

private theorem band_n_le_height {height : ℝ} {m : ℕ}
    (hm : height ∈ Set.Icc ((3 / 2 : ℝ) + m) (3 + m)) :
    (m : ℝ) ≤ height := by
  linarith [hm.1]

private theorem bands_locallyFinite {Q : Type u} [TopologicalSpace Q]
    (height : Q → ℝ) (hheight : Continuous height) (B : Bool → ℕ → Set Q)
    (hB : ∀ e m x, x ∈ B e m →
      height x ∈ Set.Icc ((3 / 2 : ℝ) + m) (3 + m)) (e : Bool) :
    LocallyFinite (B e) := by
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (height x)
  let U := height ⁻¹' Set.Iio (N : ℝ)
  have hU : IsOpen U := isOpen_Iio.preimage hheight
  have hx : x ∈ U := hN
  refine ⟨U, hU.mem_nhds hx, (Set.finite_lt_nat N).subset ?_⟩
  intro m hm
  obtain ⟨y, hyB, hyU⟩ := hm
  exact_mod_cast (band_n_le_height (hB e m y hyB)).trans_lt hyU

private theorem no_tail_ambient_closed {Q : Type u} [TopologicalSpace Q] [T2Space Q]
    (height : Q → ℝ) (hheight : Continuous height) (B : Bool → ℕ → Set Q)
    (hB : ∀ e m x, x ∈ B e m →
      height x ∈ Set.Icc ((3 / 2 : ℝ) + m) (3 + m))
    (hCompact : ∀ e m, IsCompact (B e m)) (n : ℕ) :
    IsClosed {x : Q | ∃ e m, n ≤ m ∧ x ∈ B e m} := by
  let U : Bool → Set Q := fun e => ⋃ m : {m : ℕ // n ≤ m}, B e m.val
  have hU (e : Bool) : IsClosed (U e) :=
    ((bands_locallyFinite height hheight B hB e).comp_injective Subtype.val_injective).isClosed_iUnion
      (fun m => (hCompact e m.val).isClosed)
  have hset : {x : Q | ∃ e m, n ≤ m ∧ x ∈ B e m} = U false ∪ U true := by
    ext x
    constructor
    · rintro ⟨e,m,hm,hx⟩
      cases e
      · exact Or.inl (mem_iUnion.2 ⟨⟨m,hm⟩,hx⟩)
      · exact Or.inr (mem_iUnion.2 ⟨⟨m,hm⟩,hx⟩)
    · rintro (hx | hx)
      · obtain ⟨m,hm⟩ := mem_iUnion.1 hx
        exact ⟨false,m,m.property,hm⟩
      · obtain ⟨m,hm⟩ := mem_iUnion.1 hx
        exact ⟨true,m,m.property,hm⟩
  rw [hset]
  exact (hU false).union (hU true)

private theorem band_active_card_le {Q : Type u} (height : Q → ℝ)
    (B : Bool → ℕ → Set Q)
    (hB : ∀ e m x, x ∈ B e m →
      height x ∈ Set.Icc ((3 / 2 : ℝ) + m) (3 + m))
    (e : Bool) (x : Q) (n : ℕ) :
    (letI : DecidablePred (fun m => x ∈ B e m) := Classical.decPred _;
      ((Finset.range n).filter fun m => x ∈ B e m).card ≤ 2) := by
  classical
  let K := (Finset.range n).filter fun m => x ∈ B e m
  change K.card ≤ 2
  by_cases hK : K.Nonempty
  · let m₀ := K.min' hK
    have hm₀ := hB e m₀ x (Finset.mem_filter.1 (K.min'_mem hK)).2
    have hsub : K ⊆ Finset.Icc m₀ (m₀ + 1) := by
      intro m hm
      have hmin := K.min'_le m hm
      have hmt := hB e m x (Finset.mem_filter.1 hm).2
      have hmax : m ≤ m₀ + 1 := by
        by_contra! hmax
        have hcast : (m₀ : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hmax
        linarith [hmt.1, hm₀.2]
      exact Finset.mem_Icc.2 ⟨hmin,hmax⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hK]
    simp

private theorem finite_cut_is_one
    {Q : Type u} (B : Bool → ℕ → Set Q) (body : Q → ℝ) (strip : Bool → ℕ → Q → ℝ)
    (hzero : ∀ e m x, x ∉ B e m → strip e m x = 0)
    (hpartition : ∀ x, body x ^ 2 + (∑' m, strip false m x) +
      (∑' m, strip true m x) = 1)
    (n : ℕ) (x : Q) (hx : x ∉ {q : Q | ∃ e m, n ≤ m ∧ q ∈ B e m}) :
    body x ^ 2 + ((∑ m ∈ Finset.range n, strip false m x) +
      (∑ m ∈ Finset.range n, strip true m x)) = 1 := by
  have hsum (e : Bool) : (∑' m, strip e m x) = ∑ m ∈ Finset.range n, strip e m x :=
    tsum_eq_sum (fun m hm => hzero e m x (fun h => hx ⟨e,m,
      Nat.le_of_not_gt (fun hlt => hm (Finset.mem_range.mpr hlt)),h⟩))
  simpa only [hsum, add_assoc] using hpartition x

section LocalTests

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasureSpace X] [BorelSpace X]
variable [IsFiniteMeasureOnCompacts (volume : Measure X)]

private def LocalL2 (U : Set X) (u : X → ℝ) : Prop :=
  ∀ K : Set X, IsCompact K → K ⊆ U → MemLp u 2 (volume.restrict K)

omit [NormedSpace ℝ X] [IsFiniteMeasureOnCompacts (volume : Measure X)] in
private theorem continuous_compact_mul_memLp {K : Set X} (hK : IsCompact K)
    {a u : X → ℝ} (ha : ContinuousOn a K)
    (hu : MemLp u 2 (volume.restrict K)) :
    MemLp (fun x => a x * u x) 2 (volume.restrict K) := by
  have hKm := hK.isClosed.measurableSet
  have hmeas : AEStronglyMeasurable a (volume.restrict K) :=
    ha.aestronglyMeasurable hKm
  obtain ⟨B, hB⟩ := hK.bddAbove_image ha.norm
  refine hu.of_le_mul (c := B) (hmeas.mul hu.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hKm] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB ⟨x,hx,rfl⟩) (norm_nonneg _)

omit [NormedSpace ℝ X] [IsFiniteMeasureOnCompacts (volume : Measure X)] in
private theorem continuous_times_localL2 {U : Set X} {a u : X → ℝ}
    (ha : ContinuousOn a U) (hu : LocalL2 U u) :
    LocalL2 U (fun x => a x * u x) :=
  fun K hK hKU => continuous_compact_mul_memLp hK (ha.mono hKU) (hu K hK hKU)

omit [NormedSpace ℝ X] in
private theorem test_integrable_from_localL2 {U : Set X} {a u t : X → ℝ}
    (hu : LocalL2 U u) (ha : ContinuousOn a U)
    (ht : Continuous t) (htc : HasCompactSupport t) (htU : tsupport t ⊆ U) :
    Integrable (fun x => t x * (a x * u x)) := by
  let K := tsupport t
  have hK : IsCompact K := htc
  have hKm := hK.isClosed.measurableSet
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  have hLp : MemLp (fun x => t x * (a x * u x)) 2 (volume.restrict K) :=
    continuous_compact_mul_memLp hK ((ht.continuousOn : ContinuousOn t K))
      (continuous_compact_mul_memLp hK (ha.mono htU) (hu K hK htU))
  have hI : Integrable (fun x => t x * (a x * u x)) (volume.restrict K) :=
    hLp.integrable (by norm_num)
  have hIndicator :
      K.indicator (fun x => t x * (a x * u x)) = fun x => t x * (a x * u x) := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · have ht0 : t x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hx, ht0]
  rw [← hIndicator]
  exact (integrable_indicator_iff hKm).2 hI

omit [MeasureSpace X] [BorelSpace X] in
private theorem cutoff_test_smooth {U : Set X} (hU : IsOpen U) {a t : X → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (ht : ContDiff ℝ ∞ t)
    (htU : tsupport t ⊆ U) :
    ContDiff ℝ ∞ (fun x => a x * t x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact (ha.contDiffAt (hU.mem_nhds hx)).mul ht.contDiffAt
  · have hne : x ∉ tsupport t := fun hx' => hx (htU hx')
    have hzero : (fun y => a y * t y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport t).isOpen_compl.mem_nhds hne] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

omit [NormedSpace ℝ X] [MeasureSpace X] [BorelSpace X] in
private theorem test_support_mul_right {a t : X → ℝ} :
    tsupport (fun x => a x * t x) ⊆ tsupport t := by
  apply closure_mono
  exact fun x hx => fun hz => hx (by simp [hz])

private theorem tested_weak_partial_mul {U : Set X} (hU : IsOpen U)
    {a u du : X → ℝ} (v : X) (ha : ContDiffOn ℝ ∞ a U)
    (hL : LocalL2 U u)
    (hDu : LocalL2 U du)
    (hWeak : ∀ t : X → ℝ, ContDiff ℝ ∞ t → HasCompactSupport t → tsupport t ⊆ U →
      (∫ x, du x * t x) = -(∫ x, u x * fderiv ℝ t x v))
    (t : X → ℝ) (ht : ContDiff ℝ ∞ t) (htc : HasCompactSupport t)
    (htU : tsupport t ⊆ U) :
    (∫ x, (a x * du x + fderiv ℝ a x v * u x) * t x) =
      -(∫ x, (a x * u x) * fderiv ℝ t x v) := by
  let atest : X → ℝ := fun x => a x * t x
  have hsc : ContDiff ℝ ∞ atest := cutoff_test_smooth hU ha ht htU
  have hsup : tsupport atest ⊆ tsupport t := test_support_mul_right
  have hsupport : HasCompactSupport atest :=
    htc.of_isClosed_subset (isClosed_tsupport _) hsup
  have hmain := hWeak atest hsc hsupport (hsup.trans htU)
  have haD : ContinuousOn (fun x => fderiv ℝ a x v) U :=
    (ha.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hd₁ : Integrable (fun x => fderiv ℝ a x v * u x * t x) := by
    simpa only [mul_comm _ (t _)] using test_integrable_from_localL2 hL haD ht.continuous htc htU
  have hd₂ : Integrable (fun x => a x * u x * fderiv ℝ t x v) := by
    simpa only [mul_comm _ (fderiv ℝ t _ v)] using test_integrable_from_localL2 hL ha.continuousOn
      ((ht.continuous_fderiv (by simp)).clm_apply continuous_const) (htc.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ v).trans htU)
  have hf : (fun x => u x * fderiv ℝ atest x v) =
      fun x => fderiv ℝ a x v * u x * t x + a x * u x * fderiv ℝ t x v := by
    funext x
    by_cases hx : x ∈ U
    · have hda := ((ha.contDiffAt (hU.mem_nhds hx)).differentiableAt
        (by simp)).hasFDerivAt
      have hdt := (ht.differentiable (by simp) x).hasFDerivAt
      change u x * fderiv ℝ (a * t) x v = _
      rw [(hda.mul hdt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    · have ht0 : x ∉ tsupport t := fun hs => hx (htU hs)
      have ha0 : x ∉ tsupport atest := fun hs => ht0 (hsup hs)
      have hv₁ := image_eq_zero_of_notMem_tsupport ht0
      have hv₂ : fderiv ℝ t x = 0 := notMem_support.mp (fun h => ht0 (support_fderiv_subset ℝ h))
      have hv₃ : fderiv ℝ atest x = 0 := notMem_support.mp (fun h => ha0 (support_fderiv_subset ℝ h))
      simp [hv₁,hv₂,hv₃]
  rw [hf, integral_add hd₁ hd₂] at hmain
  have hsum : (fun x => (a x * du x + fderiv ℝ a x v * u x) * t x) =
      fun x => du x * atest x + fderiv ℝ a x v * u x * t x := by
    funext x
    dsimp [atest]
    ring
  have hdu : Integrable (fun x => du x * atest x) := by
    simpa only [one_mul, mul_comm (atest _)] using test_integrable_from_localL2 hDu
      (continuousOn_const (c := (1 : ℝ))) hsc.continuous hsupport (hsup.trans htU)
  rw [hsum, integral_add hdu hd₁, hmain]
  ring

end LocalTests

private def stripStep (t : ℝ) : ℝ := Real.smoothTransition (2 * (t - 3 / 2))
private def endCutWeight (t : ℝ) : ℝ :=
  Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2))
private def cutoffProfile (n : ℕ) (t : ℝ) : ℝ :=
  1 - endCutWeight t ^ 2 * stripStep (t - n)

private theorem stripStep_eq_zero {t : ℝ} (h : t ≤ 3 / 2) :
    stripStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem stripStep_eq_one {t : ℝ} (h : 2 ≤ t) :
    stripStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem endCutWeight_eq_zero {t : ℝ} (h : t ≤ 2) :
    endCutWeight t = 0 := by
  simp [endCutWeight, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]

private theorem endCutWeight_eq_one {t : ℝ} (h : 3 ≤ t) :
    endCutWeight t = 1 := by
  simp [endCutWeight, Real.smoothTransition.one_of_one_le (show 1 ≤ t - 2 by linarith),
    Real.sin_pi_div_two]

private theorem cutoffProfile_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoffProfile n) := by
  unfold cutoffProfile endCutWeight stripStep
  fun_prop

private theorem cutoffProfile_deep {n : ℕ} (hn : 2 ≤ n) :
    cutoffProfile n = fun t => 1 - stripStep (t - n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  funext t
  by_cases ht : 3 ≤ t
  · simp [cutoffProfile, endCutWeight_eq_one ht]
  · have hs : t - (n : ℝ) ≤ 3 / 2 := by linarith
    simp [cutoffProfile, stripStep_eq_zero hs]

private theorem cutoffProfile_sum (n : ℕ) (t : ℝ) :
    Real.cos ((Real.pi / 2) * Real.smoothTransition (t - 2)) ^ 2 +
      ∑ m ∈ Finset.range n, endCutWeight t ^ 2 *
        (stripStep (t - m) - stripStep (t - (m+1 : ℕ))) =
      cutoffProfile n t := by
  have hTel : (∑ m ∈ Finset.range n, endCutWeight t ^ 2 *
      (stripStep (t - m) - stripStep (t - (m+1 : ℕ)))) =
      endCutWeight t ^ 2 * (stripStep t - stripStep (t - n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [hTel]
  have hstart : endCutWeight t ^ 2 * stripStep t = endCutWeight t ^ 2 := by
    by_cases ht : 2 ≤ t
    · simp [stripStep_eq_one ht]
    · simp [endCutWeight_eq_zero (le_of_not_ge ht)]
  have hsum := Real.sin_sq_add_cos_sq ((Real.pi / 2) * Real.smoothTransition (t - 2))
  change endCutWeight t ^ 2 +
    Real.cos ((Real.pi / 2) * Real.smoothTransition (t - 2)) ^ 2 = 1 at hsum
  dsimp only [cutoffProfile]
  linarith only [hsum,hstart]

private theorem cutoffProfile_eq_one_of_low {n : ℕ} {t : ℝ} (ht : t ≤ 3 / 2) :
    cutoffProfile n t = 1 := by
  simp [cutoffProfile, endCutWeight_eq_zero (ht.trans (by norm_num))]

private theorem cutoffProfile_eq_zero_of_high {n : ℕ} {t : ℝ}
    (ht : max (3 : ℝ) (2 + n) ≤ t) :
    cutoffProfile n t = 0 := by
  have h₁ : 3 ≤ t := (le_max_left _ _).trans ht
  have h₂ : 2 ≤ t - (n : ℝ) := by linarith [(le_max_right (3 : ℝ) (2+n)).trans ht]
  simp [cutoffProfile, endCutWeight_eq_one h₁, stripStep_eq_one h₂]

private theorem derivative_bound_between_plateaus {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (a b : ℝ) (c₁ c₂ : ℝ)
    (h₁ : ∀ t < a, f t = c₁) (h₂ : ∀ t > b, f t = c₂) (j : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t, ‖iteratedDeriv j f t‖ ≤ B := by
  have hcont := (hf.continuous_iteratedDeriv j (by simp)).norm
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hcont.continuousOn
  let C := max 1 (max B (max ‖c₁‖ ‖c₂‖))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro t
  by_cases ht : t ∈ Icc a b
  · exact (hB ⟨t,ht,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hSides : t < a ∨ b < t := by
      rcases not_and_or.mp (show ¬ (a ≤ t ∧ t ≤ b) from ht) with h | h
      · exact Or.inl (lt_of_not_ge h)
      · exact Or.inr (lt_of_not_ge h)
    rcases hSides with ht | ht
    · have he : f =ᶠ[𝓝 t] fun _ => c₁ := by
        filter_upwards [Iio_mem_nhds ht] with y hy
        exact h₁ y hy
      rw [he.iteratedDeriv_eq j, iteratedDeriv_const]
      split <;> simp [C, le_max_iff]
    · have he : f =ᶠ[𝓝 t] fun _ => c₂ := by
        filter_upwards [Ioi_mem_nhds ht] with y hy
        exact h₂ y hy
      rw [he.iteratedDeriv_eq j, iteratedDeriv_const]
      split <;> simp [C, le_max_iff]

private theorem cutoffProfile_uniform_iteratedDeriv (j : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n t, ‖iteratedDeriv j (cutoffProfile n) t‖ ≤ B := by
  obtain ⟨B0,hB0,h0⟩ :=
    derivative_bound_between_plateaus (cutoffProfile_smooth 0) (3/2) 3 1 0
      (fun _ ht => cutoffProfile_eq_one_of_low ht.le)
      (fun _ ht => cutoffProfile_eq_zero_of_high (by norm_num; exact ht.le)) j
  obtain ⟨B1,hB1,h1⟩ :=
    derivative_bound_between_plateaus (cutoffProfile_smooth 1) (3/2) 3 1 0
      (fun _ ht => cutoffProfile_eq_one_of_low ht.le)
      (fun _ ht => cutoffProfile_eq_zero_of_high (by norm_num; exact ht.le)) j
  let f : ℝ → ℝ := fun t => 1 - stripStep t
  have hf : ContDiff ℝ ∞ f := by
    unfold f stripStep
    fun_prop
  obtain ⟨B2,hB2,h2⟩ := derivative_bound_between_plateaus hf (3/2) 2 1 0
    (fun _ ht => by simp [f, stripStep_eq_zero ht.le])
    (fun _ ht => by simp [f, stripStep_eq_one ht.le]) j
  refine ⟨max B0 (max B1 B2), hB0.trans (le_max_left _ _), ?_⟩
  intro n t
  rcases n with _ | n
  · exact (h0 t).trans (le_max_left _ _)
  rcases n with _ | n
  · exact (h1 t).trans ((le_max_left _ _).trans (le_max_right _ _))
  rw [cutoffProfile_deep (show 2 ≤ n.succ.succ by omega)]
  change ‖iteratedDeriv j (fun y => f (y - (n.succ.succ : ℕ))) t‖ ≤ _
  rw [iteratedDeriv_comp_sub_const]
  exact (h2 _).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem cutoffProfile_pos_iteratedDeriv_zero
    {j n : ℕ} (hj : 0 < j) {t : ℝ} (ht : t < 3/2) :
    iteratedDeriv j (cutoffProfile n) t = 0 := by
  have he : cutoffProfile n =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with y hy
    exact cutoffProfile_eq_one_of_low hy.le
  rw [he.iteratedDeriv_eq j, iteratedDeriv_const]
  simp [Nat.ne_of_gt hj]

private theorem original_cutoff_family :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    let Q := Completion.Ambient disk;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace M := borel M;
    let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
    let Band := fun (e : Bool) (m : ℕ) =>
      em e '' {z : UnitS3 × Completion.PositiveTime |
        z.2.val ∈ Set.Icc ((3 / 2 : ℝ) + m) (3 + m)};
    let Tail := fun n : ℕ => {q : M | ∃ (e : Bool) (m : ℕ), n ≤ m ∧ q.val ∈ Band e m};
    let cut := fun t : ℝ => Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2));
    let bodyProf := fun t : ℝ => Real.cos ((Real.pi / 2) * Real.smoothTransition (t - 2));
    let step := fun t : ℝ => Real.smoothTransition (2 * (t - 3 / 2));
    S.GeometryConditions →
    ∃ (body : Q → ℝ) (strip : Bool → ℕ → Q → ℝ) (χ : ℕ → Q → ℝ),
      (∀ e (z : UnitS3 × Completion.PositiveTime), body (em e z) = bodyProf z.2.val) ∧
      (∀ e m (z : UnitS3 × Completion.PositiveTime), strip e m (em e z) =
        cut z.2.val ^ 2 * (step (z.2.val - m) - step (z.2.val - (m + 1 : ℕ)))) ∧
      (∀ e m q, q ∉ Band e m → strip e m q = 0) ∧
      (∀ n q, χ n q = body q ^ 2 + ((∑ m ∈ Finset.range n, strip false m q) +
        (∑ m ∈ Finset.range n, strip true m q))) ∧
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
        ASDDomains.OrbifoldScalar S.bundle S.atlas (fun q : M => χ n q.val) ∧
        (∀ q, 0 ≤ χ n q ∧ χ n q ≤ 1) ∧ MeasurableSet (Tail n)) ∧
      (∀ q : M, ∀ᶠ n in atTop, q ∉ Tail n) ∧
      (∀ n (q : M), q ∉ Tail n → χ n =ᶠ[𝓝 q.val] fun _ => 1) ∧
      (∀ n e (z : UnitS3 × Completion.PositiveTime), χ n (em e z) = cutoffProfile n z.2.val) ∧
      (∀ n (q : M), actualCompletedHeight disk q.val < 3 / 2 →
        (fun y : M => χ n y.val) =ᶠ[𝓝 q] fun _ => 1) := by
  intro K disk ν omega S G M Q
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  intro em Band Tail cut bodyProf step hGeom
  classical
  obtain ⟨hBands, endWeight, body, localCut, hEndSmooth, hBodySmooth, hBodyCompact,
    hAtEnd, hBodyOutside, hStrip, hSum, hPartition, Ds, hDs, hAxis⟩ :=
    OriginalASDPhysicalEndStripCutoffsHaveUniformFullAxisCovariantJets.the_same_original_end_strip_cutoffs_have_supported_uniform_full_axis_covariant_jets
      S hGeom
  let strip : Bool → ℕ → Q → ℝ := fun e m => localCut e (1 : Fin 2) m
  let χ : ℕ → Q → ℝ := fun n q => body q ^ 2 +
    ((∑ m ∈ Finset.range n, strip false m q) + ∑ m ∈ Finset.range n, strip true m q)
  have heightBand : ∀ e m x, x ∈ Band e m →
      actualCompletedHeight disk x ∈ Set.Icc ((3 / 2 : ℝ) + m) (3 + m) := by
    rintro e m x ⟨z,hz,rfl⟩
    simpa only [em, actualCompletedHeight_openEnd, Set.mem_ofPred_eq] using hz
  have hzero (e m x) (hx : x ∉ Band e m) : strip e m x = 0 :=
    (hStrip e (1 : Fin 2) m).2.2.2.2.2 x hx
  have hχ (n : ℕ) (x : Q) (hx : x ∉ {q : Q | ∃ e m, n ≤ m ∧ q ∈ Band e m}) :
      χ n x = 1 := finite_cut_is_one Band body strip hzero hPartition n x hx
  have hTailCl (n : ℕ) : IsClosed (Tail n) :=
    (no_tail_ambient_closed _ (actualCompletedHeight_continuous disk) Band heightBand
      (fun e m => (hBands e m).1) n).preimage continuous_subtype_val
  have hTailEv (q : M) : ∀ᶠ n in atTop, q ∉ Tail n := by
    obtain ⟨N, hN⟩ := exists_nat_gt (actualCompletedHeight disk q.val)
    filter_upwards [eventually_ge_atTop N] with n hn
    rintro ⟨e,m,hm,hq⟩
    have hNm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn.trans hm
    exact (not_lt_of_ge (hNm.trans (band_n_le_height (heightBand e m q.val hq)))) hN
  obtain ⟨_,_,_,_,_,_,_,_,_,_, body', _, _, _, _, _, hAtEnd', hOutside', _, _, _, hLifts⟩ :=
    OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets.the_same_original_end_and_body_cutoffs_have_actual_full_axis_covariant_jets
      S hGeom
  have hBodyEq : body = body' := by
    funext x
    by_cases h : x ∈ Set.range (em false) ∪ Set.range (em true)
    · rcases h with ⟨z,rfl⟩ | ⟨z,rfl⟩
      · exact (hAtEnd false z).2.2.trans (hAtEnd' false z).2.2.symm
      · exact (hAtEnd true z).2.2.trans (hAtEnd' true z).2.2.symm
    · exact (hBodyOutside x h).1.trans (hOutside' x h).1.symm
  refine ⟨body, strip, χ, fun e z => (hAtEnd e z).2.2, ?_, hzero, fun _ _ => rfl,
    ?_, hTailEv, ?_, ?_, ?_⟩
  · intro e m z
    simpa [strip, em, cut, step] using (hStrip e (1 : Fin 2) m).2.2.2.2.1 z
  · intro n
    have hSmooth (e : Bool) (m : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (strip e m) :=
      (hStrip e (1 : Fin 2) m).1
    have hComp (e : Bool) (m : ℕ) : HasCompactSupport (strip e m) :=
      (hStrip e (1 : Fin 2) m).2.1
    have hSumSmooth (e : Bool) :
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun x => ∑ m ∈ Finset.range n, strip e m x) :=
      contMDiff_finsetSum (fun m _ => hSmooth e m)
    have hSumComp (e : Bool) :
        HasCompactSupport (fun x => ∑ m ∈ Finset.range n, strip e m x) := by
      rw [show (fun x : Q => ∑ m ∈ Finset.range n, strip e m x) =
          ∑ m ∈ Finset.range n, strip e m by funext x; simp only [Finset.sum_apply]]
      exact (HasCompactSupport.finset_sum (s := Finset.range n) (fun m _ => hComp e m))
    refine ⟨(hBodySmooth.pow 2).add ((hSumSmooth false).add (hSumSmooth true)), ?_, ?_,
      ?_, (hTailCl n).measurableSet⟩
    · have hb : HasCompactSupport (fun x => body x ^ 2) := by
        simp only [pow_two]
        change HasCompactSupport (body * body)
        exact hBodyCompact.mul_right
      exact hb.add ((hSumComp false).add (hSumComp true))
    · intro s
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      let F := ASDGeometry.uniformizingMap G ν C
      have hB : ContDiffOn ℝ ∞ (body ∘ F) U ∧ ∀ l : ℤ,
          Set.EqOn ((body ∘ F) ∘ ASDAdjoint.deckCoordinates ν l) (body ∘ F) U := by
        rw [hBodyEq]
        exact ⟨(hLifts s).1, fun l => ((hLifts s).2.2.1 l).1⟩
      have hL (e : Bool) (m : ℕ) : ContDiffOn ℝ ∞ (strip e m ∘ F) U ∧
          ∀ l : ℤ, Set.EqOn ((strip e m ∘ F) ∘ ASDAdjoint.deckCoordinates ν l) (strip e m ∘ F) U := by
        obtain ⟨gc, _, hh⟩ := hAxis s e
        exact ⟨(hh (1 : Fin 2) m).1, (hh (1 : Fin 2) m).2.1⟩
      refine ⟨χ n ∘ F, ?_, fun z => rfl, ?_⟩
      · have hs (e : Bool) :
            ContDiffOn ℝ ∞ (fun z => ∑ m ∈ Finset.range n, strip e m (F z)) U := by
          simpa only [Finset.sum_apply, Function.comp_apply] using
            (ContDiffOn.sum (s := Finset.range n) (fun m _ => (hL e m).1))
        exact (hB.1.pow 2).add ((hs false).add (hs true))
      · intro l z hz
        change body (F (ASDAdjoint.deckCoordinates ν l z)) ^ 2 + _ =
          body (F z) ^ 2 + _
        have hb := hB.2 l hz
        change body (F (ASDAdjoint.deckCoordinates ν l z)) = body (F z) at hb
        rw [hb]
        congr 1
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl (fun m _ => (hL false m).2 l hz))
          (Finset.sum_congr rfl (fun m _ => (hL true m).2 l hz))
    · intro x
      have h_nonneg (e : Bool) (m : ℕ) : 0 ≤ strip e m x :=
        ((hStrip e (1 : Fin 2) m).2.2.2.1 x).1
      have hle (e : Bool) : (∑ m ∈ Finset.range n, strip e m x) ≤
          ∑' m, strip e m x :=
        (hSum e (1 : Fin 2) x).summable.sum_le_tsum _ (fun m _ => h_nonneg e m)
      refine ⟨add_nonneg (sq_nonneg _) (add_nonneg (Finset.sum_nonneg (fun m _ => h_nonneg false m))
        (Finset.sum_nonneg (fun m _ => h_nonneg true m))), ?_⟩
      change body x ^ 2 + ((∑ m ∈ Finset.range n, strip false m x) +
        ∑ m ∈ Finset.range n, strip true m x) ≤ 1
      rw [← add_assoc, ← hPartition x]
      exact add_le_add (add_le_add_right (hle false) (body x ^ 2)) (hle true)
  · intro n q hq
    have hClosed := no_tail_ambient_closed _ (actualCompletedHeight_continuous disk) Band heightBand
      (fun e m => (hBands e m).1) n
    filter_upwards [hClosed.isOpen_compl.mem_nhds hq] with y hy
    exact hχ n y hy
  · intro n e z
    have hOpp (m : ℕ) : strip (!e) m (em e z) = 0 := by
      have hS := hSum (!e) (1 : Fin 2) (em e z)
      have hbound := hS.summable.le_tsum m (fun j _ =>
        ((hStrip (!e) (1 : Fin 2) j).2.2.2.1 (em e z)).1)
      have h0 := (hAtEnd e z).2.1
      rw [hS.tsum_eq, h0] at hbound
      exact le_antisymm (by simpa [strip] using hbound)
        (((hStrip (!e) (1 : Fin 2) m).2.2.2.1 (em e z)).1)
    have hE (m : ℕ) : strip e m (em e z) =
        endCutWeight z.2.val ^ 2 * (stripStep (z.2.val - m) - stripStep (z.2.val - (m+1 : ℕ))) := by
      simpa [strip, em, endCutWeight, stripStep] using (hStrip e (1 : Fin 2) m).2.2.2.2.1 z
    have hBodyValue : body (em e z) =
        Real.cos ((Real.pi / 2) * Real.smoothTransition (z.2.val - 2)) := (hAtEnd e z).2.2
    cases e <;> simp only [Bool.not_false, Bool.not_true] at hOpp
    · simp only [χ, hBodyValue, hE, hOpp, Finset.sum_const_zero, add_zero]
      exact cutoffProfile_sum n z.2.val
    · simp only [χ, hBodyValue, hE, hOpp, Finset.sum_const_zero, zero_add]
      exact cutoffProfile_sum n z.2.val
  · intro n q hq
    have hOpen : IsOpen {x : M | actualCompletedHeight disk x.val < 3 / 2} :=
      isOpen_lt ((actualCompletedHeight_continuous disk).comp continuous_subtype_val) continuous_const
    filter_upwards [hOpen.mem_nhds hq] with y hy
    apply hχ n y.val
    rintro ⟨e,m,hm,hyB⟩
    have hymin := (heightBand e m y.val hyB).1
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    exact (not_lt_of_ge (by linarith : 3 / 2 ≤ actualCompletedHeight disk y.val)) hy

section OrderedProduct

variable {L V : Type*} [AddCommMonoid L] [Module ℝ L] [TopologicalSpace L]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The slot order here is the B1490 order: left and right slots are read in
their original order, using the shuffle to recover the original word. -/
private def shuffleProduct {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin a => L) ℝ)
    (g : ContinuousMultilinearMap ℝ (fun _ : Fin b => L) V) :
    ContinuousMultilinearMap ℝ (fun _ : Fin c => L) V where
  toMultilinearMap :=
    ((f.toMultilinearMap.smulRight g.toMultilinearMap).uncurrySum).domDomCongr e
  cont :=
    (f.cont.comp (continuous_pi fun i => continuous_apply (e (.inl i)))).smul
      (g.cont.comp (continuous_pi fun i => continuous_apply (e (.inr i))))

@[simp] private theorem shuffleProduct_apply {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin a => L) ℝ)
    (g : ContinuousMultilinearMap ℝ (fun _ : Fin b => L) V) (w : Fin c → L) :
    shuffleProduct e f g w = f (fun i => w (e (.inl i))) • g (fun i => w (e (.inr i))) := rfl

private def splitLeftNext {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c) :
    Fin (a+1) ⊕ Fin b ≃ Fin (c+1) where
  toFun :=
    Sum.elim (Fin.cases 0 (fun i => (e (.inl i)).succ)) (fun j => (e (.inr j)).succ)
  invFun :=
    Fin.cases (.inl 0) (fun k => (e.symm k).map Fin.succ id)
  left_inv := by
    rintro (i | j)
    · refine Fin.cases ?_ (fun k => ?_) i
      · rfl
      · change (e.symm (e (.inl k))).map Fin.succ id = .inl k.succ
        rw [e.symm_apply_apply]
        rfl
    · change (e.symm (e (.inr j))).map Fin.succ id = .inr j
      rw [e.symm_apply_apply]
      rfl
  right_inv := by
    refine Fin.cases ?_ (fun k => ?_)
    · rfl
    · generalize he : e.symm k = l
      have hh : e l = k := by rw [← he, e.apply_symm_apply]
      cases l <;> simpa [he] using congrArg Fin.succ hh

private def splitRightNext {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c) :
    Fin a ⊕ Fin (b+1) ≃ Fin (c+1) where
  toFun :=
    Sum.elim (fun i => (e (.inl i)).succ) (Fin.cases 0 (fun j => (e (.inr j)).succ))
  invFun :=
    Fin.cases (.inr 0) (fun k => (e.symm k).map id Fin.succ)
  left_inv := by
    rintro (i | j)
    · change (e.symm (e (.inl i))).map id Fin.succ = .inl i
      rw [e.symm_apply_apply]
      rfl
    · refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · change (e.symm (e (.inr k))).map id Fin.succ = .inr k.succ
        rw [e.symm_apply_apply]
        rfl
  right_inv := by
    refine Fin.cases ?_ (fun k => ?_)
    · rfl
    · generalize he : e.symm k = l
      have hh : e l = k := by rw [← he, e.apply_symm_apply]
      cases l <;> simpa [he] using congrArg Fin.succ hh

private theorem update_split_left {a b c : ℕ} {β : Type*}
    (e : Fin a ⊕ Fin b ≃ Fin c) (w : Fin c → β)
    (j : Fin a) (y : β) :
    (fun i => (Function.update w (e (.inl j)) y) (e (.inl i))) =
      Function.update (fun i => w (e (.inl i))) j y := by
  funext i
  simp [Function.update_apply, e.injective.eq_iff]

private theorem update_split_right {a b c : ℕ} {β : Type*}
    (e : Fin a ⊕ Fin b ≃ Fin c) (w : Fin c → β)
    (j : Fin b) (y : β) :
    (fun i => (Function.update w (e (.inr j)) y) (e (.inr i))) =
      Function.update (fun i => w (e (.inr i))) j y := by
  funext i
  simp [Function.update_apply, e.injective.eq_iff]

private theorem update_other_left {a b c : ℕ} {β : Type*}
    (e : Fin a ⊕ Fin b ≃ Fin c) (w : Fin c → β)
    (j : Fin a) (y : β) :
    (fun i => (Function.update w (e (.inl j)) y) (e (.inr i))) =
      fun i => w (e (.inr i)) := by
  funext i
  simp [e.injective.eq_iff]

private theorem update_other_right {a b c : ℕ} {β : Type*}
    (e : Fin a ⊕ Fin b ≃ Fin c) (w : Fin c → β)
    (j : Fin b) (y : β) :
    (fun i => (Function.update w (e (.inr j)) y) (e (.inl i))) =
      fun i => w (e (.inl i)) := by
  funext i
  simp [e.injective.eq_iff]

end OrderedProduct

section StrongLimit

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}
variable {ι : Type*} [Fintype ι] {Y : ι → Type*}
variable [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)]

open private lp_norm_sq_eq_integral from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

private theorem finite_slots_dominated_limit
    (f : ℕ → (j : ι) → P → Y j) (g : (j : ι) → P → Y j)
    (hf : ∀ n j, MemLp (f n j) 2 μ) (hg : ∀ j, MemLp (g j) 2 μ)
    (C : ℝ) (hC : 0 ≤ C)
    (hle : ∀ n j x, ‖f n j x - g j x‖ ≤ C * ∑ i, ‖g i x‖)
    (hEq : ∀ j x, ∀ᶠ n in atTop, f n j x = g j x) :
    Tendsto (fun n => (WithLp.toLp 2 fun j => (hf n j).toLp (f n j) :
      PiLp 2 (fun j => Lp (Y j) 2 μ))) atTop
      (𝓝 (WithLp.toLp 2 fun j => (hg j).toLp (g j))) := by
  let U n j := (hf n j).toLp (f n j)
  let W j := (hg j).toLp (g j)
  let majorant : P → ℝ := fun x => C * ∑ i, ‖g i x‖
  have hmaj : MemLp majorant 2 μ := by
    change MemLp (fun x => C * ∑ i, ‖g i x‖) 2 μ
    apply MemLp.const_mul
    simpa only [Finset.sum_apply] using
      (memLp_finsetSum Finset.univ (fun i _ => (hg i).norm))
  have hmaj2 : Integrable (fun x => ‖majorant x‖ ^ 2) μ :=
    hmaj.integrable_norm_pow (p := 2) (by decide)
  have hslot j : Tendsto (fun n => ‖U n j - W j‖ ^ 2) atTop (𝓝 0) := by
    let e : ℕ → P → ℝ := fun n x => ‖f n j x - g j x‖ ^ 2
    have hconv : Tendsto (fun n => ∫ x, e n x ∂μ) atTop (𝓝 0) := by
      simpa only [integral_zero] using
        (tendsto_integral_of_dominated_convergence (F := e) (f := fun _ => (0 : ℝ))
          (fun x => ‖majorant x‖ ^ 2)
          (fun n => by
            have hsq : Continuous (fun x : ℝ => x ^ 2) := continuous_id.pow 2
            exact hsq.comp_aestronglyMeasurable (((hf n j).sub (hg j)).aestronglyMeasurable.norm))
          hmaj2
          (fun n => Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) ((hle n j x).trans (le_abs_self _)) _)
          (Filter.Eventually.of_forall fun x => by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hEq j x] with n hn
            simp [e,hn]))
    refine hconv.congr fun n => ?_
    rw [lp_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U n j) (W j), (hf n j).coeFn_toLp, (hg j).coeFn_toLp]
      with x hx hf' hg'
    change ((U n j - W j : Lp (Y j) 2 μ) x) = U n j x - W j x at hx
    simp only [e, hx, U, W, hf', hg']
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n =>
      ‖(WithLp.toLp 2 (U n) : PiLp 2 (fun j => Lp (Y j) 2 μ)) - WithLp.toLp 2 W‖ ^ 2)
      atTop (𝓝 0) := by
    have hsum : Tendsto (fun n => ∑ j, ‖U n j - W j‖ ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun j _ => hslot j)
    exact hsum.congr fun n => (PiLp.norm_sq_eq_of_L2
      (fun j => Lp (Y j) 2 μ) (WithLp.toLp 2 (U n) - WithLp.toLp 2 W)).symm
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h

end StrongLimit

section LocalProductFormula

variable {n a b c r : ℕ}

private def correction {s : ℕ}
    (Γ : Fin n → Fin n → ℝ) (w : Fin s → Fin n) (u : (Fin s → Fin n) → ℝ) :
    ℝ :=
  ∑ l : Fin s, ∑ j : Fin n, Γ j (w l) * u (Function.update w l j)

private theorem correction_shuffle
    (e : Fin a ⊕ Fin b ≃ Fin c) (Γ : Fin n → Fin n → ℝ) (w : Fin c → Fin n)
    (A : (Fin a → Fin n) → ℝ) (U : (Fin b → Fin n) → ℝ) :
    correction Γ w (fun v => A (fun i => v (e (.inl i))) * U (fun i => v (e (.inr i)))) =
      correction Γ (fun i => w (e (.inl i))) A * U (fun i => w (e (.inr i))) +
      A (fun i => w (e (.inl i))) * correction Γ (fun i => w (e (.inr i))) U := by
  classical
  let L := fun i : Fin a => w (e (.inl i))
  let R := fun i : Fin b => w (e (.inr i))
  unfold correction
  rw [← Fintype.sum_equiv e (fun l => ∑ j : Fin n, Γ j (w (e l)) *
    (A (fun i => Function.update w (e l) j (e (.inl i))) *
      U (fun i => Function.update w (e l) j (e (.inr i)))))
    _ (fun _ => rfl), Fintype.sum_sum_type]
  have hLeft (l : Fin a) (j : Fin n) :
      Γ j (w (e (.inl l))) *
        (A (fun i => Function.update w (e (.inl l)) j (e (.inl i))) *
          U (fun i => Function.update w (e (.inl l)) j (e (.inr i)))) =
        (Γ j (L l) * A (Function.update L l j)) * U R := by
    rw [update_split_left, update_other_left]
    exact (mul_assoc _ _ _).symm
  have hRight (l : Fin b) (j : Fin n) :
      Γ j (w (e (.inr l))) *
        (A (fun i => Function.update w (e (.inr l)) j (e (.inl i))) *
          U (fun i => Function.update w (e (.inr l)) j (e (.inr i)))) =
        A L * (Γ j (R l) * U (Function.update R l j)) := by
    rw [update_other_right, update_split_right]
    ring
  simp only [hLeft, hRight, Finset.sum_mul, Finset.mul_sum, L, R]

private theorem corrected_product_partial
    (e : Fin a ⊕ Fin b ≃ Fin c) (Γ : Fin n → Fin n → ℝ) (w : Fin c → Fin n)
    (A : (Fin a → Fin n) → ℝ)
    (U : (Fin b → Fin n) → Fin r → ℝ)
    (connection : Fin r → ℝ) (l : Fin r) (dA dU : ℝ) :
    let L := fun i : Fin a => w (e (.inl i));
    let R := fun i : Fin b => w (e (.inr i));
    (dA * U R l + A L * dU) - (∑ t : Fin r, connection t * (A L * U R t)) +
      correction Γ w (fun v => A (fun i => v (e (.inl i))) * U (fun i => v (e (.inr i))) l) =
      A L * (dU - (∑ t : Fin r, connection t * U R t) + correction Γ R (fun v => U v l)) +
        (dA + correction Γ L A) * U R l := by
  intro L R
  rw [correction_shuffle e Γ w A (fun v => U v l)]
  have hconn :
      (∑ t : Fin r, connection t * (A L * U R t)) =
        A L * (∑ t : Fin r, connection t * U R t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hconn]
  ring

end LocalProductFormula

section NativeWeakProduct

open CovariantSobolev CovariantWeakSobolev

variable {n r : ℕ} {P : Type u} [TopologicalSpace P]
variable [ChartedSpace (Model n) P] [IsManifold (𝓡 n) ∞ P]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {W : P → Type*} [∀ q, NormedAddCommGroup (W q)] [∀ q, InnerProductSpace ℝ (W q)]
variable [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]
variable [ContMDiffVectorBundle ∞ F W (𝓡 n)]
variable (g : SmoothMetric (n := n) P) (A : CovariantDerivative (𝓡 n) F W)
variable (basis : Module.Basis (Fin r) ℝ F)

private abbrev ScalarT (p : ℕ) := CovariantSobolev.Tensor (n := n) (V := Bundle.Trivial P ℝ) p
private abbrev AdjointT (p : ℕ) := CovariantSobolev.Tensor (n := n) (V := W) p

private def realCoeff {p : ℕ} (a : ScalarT (n := n) (P := P) p) (q : P)
    (w : Fin p → Fin n) (z : Model n) : ℝ :=
  a ((extChartAt (𝓡 n) q).symm z) (fun i => chartFrame q z (w i))

private def mixedTensor {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c)
    (α : ScalarT (n := n) (P := P) a) (T : AdjointT (n := n) (W := W) b) : AdjointT (n := n) (W := W) c :=
  fun q => shuffleProduct e (α q) (T q)

set_option maxHeartbeats 700000 in
private theorem tensorCoefficient_mixed {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c)
    (α : ScalarT (n := n) (P := P) a) (T : AdjointT (n := n) (W := W) b)
    (q : P) (w : Fin c → Fin n) (l : Fin r) (z : Model n)
    (hz : z ∈ chartDomain (n := n) F (V := W) q) :
    tensorCoefficient F basis (mixedTensor e α T) q w l z =
      realCoeff α q (fun i => w (e (.inl i))) z *
        tensorCoefficient F basis T q (fun i => w (e (.inr i))) l z := by
  let x := (extChartAt (𝓡 n) q).symm z
  let eW := trivializationAt F W q
  let bL := eW.continuousLinearMapAt ℝ x
  let f := realCoeff α q (fun i => w (e (.inl i))) z
  let v := T x (fun i => chartFrame q z (w (e (.inr i))))
  have hx : x ∈ eW.baseSet := hz.2
  have hl (y : W x) : bL y = (eW ⟨x,y⟩).2 :=
    eW.continuousLinearMapAt_apply_of_mem ℝ hx y
  change basis.repr (eW ⟨x, shuffleProduct e (α x) (T x) (fun i => chartFrame q z (w i))⟩).2 l =
    f * basis.repr (eW ⟨x,v⟩).2 l
  rw [shuffleProduct_apply]
  change basis.repr (eW ⟨x,f • v⟩).2 l = f * basis.repr (eW ⟨x,v⟩).2 l
  rw [← hl, ← hl, map_smul, map_smul]
  simp

set_option maxHeartbeats 700000 in
private theorem tensorCoefficient_add {p : ℕ} (T U : AdjointT (n := n) (W := W) p)
    (q : P) (w : Fin p → Fin n) (l : Fin r) (z : Model n)
    (hz : z ∈ chartDomain (n := n) F (V := W) q) :
    tensorCoefficient F basis (T + U) q w l z =
      tensorCoefficient F basis T q w l z + tensorCoefficient F basis U q w l z := by
  let x := (extChartAt (𝓡 n) q).symm z
  let e := trivializationAt F W q
  let d := fun i => chartFrame q z (w i)
  let L := e.continuousLinearMapAt ℝ x
  have hx : x ∈ e.baseSet := hz.2
  have he (y : W x) : L y = (e ⟨x,y⟩).2 :=
    e.continuousLinearMapAt_apply_of_mem ℝ hx y
  change basis.repr (e ⟨x,T x d + U x d⟩).2 l =
    basis.repr (e ⟨x,T x d⟩).2 l + basis.repr (e ⟨x,U x d⟩).2 l
  rw [← he, ← he, ← he, map_add, map_add]
  rfl

private theorem tested_equality_on_support {f h t : Model n → ℝ}
    {U : Set (Model n)} (heq : EqOn f h U) (ht : tsupport t ⊆ U) :
    (fun z => f z * t z) = fun z => h z * t z := by
  funext z
  by_cases hz : z ∈ U
  · rw [heq hz]
  · have h0 : t z = 0 := image_eq_zero_of_notMem_tsupport (fun ht' => hz (ht ht'))
    rw [h0, mul_zero, mul_zero]

private theorem localL2_congr {f h : Model n → ℝ} {U : Set (Model n)}
    (heq : EqOn f h U) (hh : LocallyL2 U h) :
    LocallyL2 U f := by
  intro K hK hKU
  have hp : MemLp h 2 (volume.restrict K) := hh K hK hKU
  apply (memLp_congr_ae (f := f) (g := h) ?_).mpr hp
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with z hz
  exact heq (hKU hz)

private theorem localL2_add {f h : Model n → ℝ} {U : Set (Model n)}
    (hf : LocallyL2 U f) (hh : LocallyL2 U h) :
    LocallyL2 U (fun z => f z + h z) :=
  fun K hK hKU => (hf K hK hKU).add (hh K hK hKU)

private theorem localL2_sub {f h : Model n → ℝ} {U : Set (Model n)}
    (hf : LocallyL2 U f) (hh : LocallyL2 U h) :
    LocallyL2 U (fun z => f z - h z) :=
  fun K hK hKU => (hf K hK hKU).sub (hh K hK hKU)

private theorem localL2_sum {U : Set (Model n)} {ι : Type*} [Fintype ι]
    (f : ι → Model n → ℝ) (hf : ∀ j, LocallyL2 U (f j)) :
    LocallyL2 U (fun z => ∑ j, f j z) := by
  intro K hK hKU
  simpa only [Finset.sum_apply] using memLp_finsetSum Finset.univ (fun j _ => hf j K hK hKU)

set_option maxHeartbeats 700000 in
private theorem correct_partial_locallyL2
    (hc : ∀ (q : P) (i : Fin n) (l m : Fin r),
      ContinuousOn (connectionCoefficient F A basis q i l m)
        (chartDomain (n := n) F (V := W) q))
    (hΓ : ∀ (q : P) (i j l : Fin n),
      ContinuousOn (fun z => christoffel g q z i j l) (chartDomain (n := n) F (V := W) q))
    {p : ℕ} {T : AdjointT (n := n) (W := W) p} {dT : AdjointT (n := n) (W := W) (p+1)}
    (hT : WeakCovariantDerivative F g A basis T dT)
    (q : P) (i : Fin n) (w : Fin p → Fin n) (l : Fin r) :
    LocallyL2 (chartDomain (n := n) F (V := W) q) (weakPartialCoefficient F g A basis T dT q i w l) := by
  let U := chartDomain (n := n) F (V := W) q
  have h1 : LocallyL2 U (tensorCoefficient F basis dT q (Fin.cases i w) l) := hT.2.1 q _ l
  have h2 : LocallyL2 U (fun z => ∑ m : Fin r,
      connectionCoefficient F A basis q i l m z * tensorCoefficient F basis T q w m z) := by
    apply localL2_sum
    intro m
    exact continuous_times_localL2 (hc q i l m) (hT.1 q w m)
  have h3 : LocallyL2 U (fun z => ∑ s : Fin p, ∑ j : Fin n,
      christoffel g q z j i (w s) *
        tensorCoefficient F basis T q (Function.update w s j) l z) := by
    apply localL2_sum
    intro s
    apply localL2_sum
    intro j
    exact continuous_times_localL2 (hΓ q j i (w s)) (hT.1 q (Function.update w s j) l)
  exact localL2_add (localL2_sub h1 h2) h3

private theorem leftNext_left {a b c n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c)
    (i : Fin n) (w : Fin c → Fin n) :
    (fun j => Fin.cases i w (splitLeftNext e (.inl j))) =
      Fin.cases i (fun j => w (e (.inl j))) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

private theorem rightNext_right {a b c n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c)
    (i : Fin n) (w : Fin c → Fin n) :
    (fun j => Fin.cases i w (splitRightNext e (.inr j))) =
      Fin.cases i (fun j => w (e (.inr j))) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

set_option maxHeartbeats 700000 in
private theorem weak_mixed_tensor
    (hOpen : ∀ q : P, IsOpen (chartDomain (n := n) F (V := W) q))
    (hC : ∀ (q : P) (i : Fin n) (l m : Fin r),
      ContinuousOn (connectionCoefficient F A basis q i l m)
        (chartDomain (n := n) F (V := W) q))
    (hΓ : ∀ (q : P) (i j l : Fin n),
      ContinuousOn (fun z => christoffel g q z i j l) (chartDomain (n := n) F (V := W) q))
    {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c)
    (α : ScalarT (n := n) (P := P) a) (dα : ScalarT (n := n) (P := P) (a+1))
    (T : AdjointT (n := n) (W := W) b) (dT : AdjointT (n := n) (W := W) (b+1))
    (hα : ∀ q w, ContDiffOn ℝ ∞ (realCoeff α q w) (chartDomain (n := n) F (V := W) q))
    (hdα : ∀ q w, ContDiffOn ℝ ∞ (realCoeff dα q w) (chartDomain (n := n) F (V := W) q))
    (hDα : ∀ q i w z, z ∈ chartDomain (n := n) F (V := W) q →
      fderiv ℝ (realCoeff α q w) z (EuclideanSpace.basisFun (Fin n) ℝ i) =
        realCoeff dα q (Fin.cases i w) z +
          correction (fun j k => christoffel g q z j i k) w (fun v => realCoeff α q v z))
    (hT : WeakCovariantDerivative F g A basis T dT) :
    WeakCovariantDerivative F g A basis (mixedTensor e α T)
      (mixedTensor (splitLeftNext e) dα T + mixedTensor (splitRightNext e) α dT) := by
  have hmulL {a' b' c' : ℕ} (e' : Fin a' ⊕ Fin b' ≃ Fin c')
      (α' : ScalarT (n := n) (P := P) a') (T' : AdjointT (n := n) (W := W) b')
      (hA' : ∀ q w, ContDiffOn ℝ ∞ (realCoeff α' q w) (chartDomain (n := n) F (V := W) q))
      (hT' : ∀ q w l, LocallyL2 (chartDomain (n := n) F (V := W) q)
        (tensorCoefficient F basis T' q w l))
      (q : P) (w : Fin c' → Fin n) (l : Fin r) :
      LocallyL2 (chartDomain (n := n) F (V := W) q)
        (tensorCoefficient F basis (mixedTensor e' α' T') q w l) := by
    apply localL2_congr (fun z hz => tensorCoefficient_mixed basis e' α' T' q w l z hz)
    exact continuous_times_localL2 (hA' q _).continuousOn (hT' q _ l)
  refine ⟨hmulL e α T hα hT.1, ?_, ?_⟩
  · intro q w l
    apply localL2_congr (fun z hz => tensorCoefficient_add basis _ _ q w l z hz)
    exact localL2_add
      (hmulL (splitLeftNext e) dα T hdα hT.1 q w l)
      (hmulL (splitRightNext e) α dT hα hT.2.1 q w l)
  · intro q i w l test htest htestc htestU
    let U := chartDomain (n := n) F (V := W) q
    let L := fun j : Fin a => w (e (.inl j))
    let R := fun j : Fin b => w (e (.inr j))
    let d := EuclideanSpace.basisFun (Fin n) ℝ i
    let aa := realCoeff α q L
    let u := tensorCoefficient F basis T q R l
    let du := weakPartialCoefficient F g A basis T dT q i R l
    let B := mixedTensor (splitLeftNext e) dα T + mixedTensor (splitRightNext e) α dT
    have hGreen :
        (∫ z, (aa z * du z + fderiv ℝ aa z d * u z) * test z) =
          -(∫ z, (aa z * u z) * fderiv ℝ test z d) :=
      tested_weak_partial_mul (hOpen q) d (hα q L) (hT.1 q R l)
        (correct_partial_locallyL2 g A basis hC hΓ hT q i R l)
        (hT.2.2 q i R l) test htest htestc htestU
    have hpartial : EqOn (weakPartialCoefficient F g A basis (mixedTensor e α T) B q i w l)
        (fun z => aa z * du z + fderiv ℝ aa z d * u z) U := by
      intro z hz
      have hzD : z ∈ chartDomain (n := n) F (V := W) q := hz
      have hL' : (fun j => Fin.cases i w (splitLeftNext e (.inl j))) = Fin.cases i L :=
        leftNext_left e i w
      have hR' : (fun j => Fin.cases i w (splitRightNext e (.inr j))) = Fin.cases i R :=
        rightNext_right e i w
      have hR₀ : (fun j => Fin.cases i w (splitLeftNext e (.inr j))) = R := rfl
      have hL₀ : (fun j => Fin.cases i w (splitRightNext e (.inl j))) = L := rfl
      have hP := corrected_product_partial e (fun j k => christoffel g q z j i k) w
        (fun v => realCoeff α q v z) (fun v l => tensorCoefficient F basis T q v l z)
        (fun t => connectionCoefficient F A basis q i l t z) l
        (realCoeff dα q (Fin.cases i L) z) (tensorCoefficient F basis dT q (Fin.cases i R) l z)
      change weakPartialCoefficient F g A basis (mixedTensor e α T) B q i w l z =
        aa z * du z + fderiv ℝ aa z d * u z
      rw [show fderiv ℝ aa z d = realCoeff dα q (Fin.cases i L) z +
        correction (fun j k => christoffel g q z j i k) L (fun v => realCoeff α q v z)
        from hDα q i L z hz]
      have hsum : tensorCoefficient F basis B q (Fin.cases i w) l z =
          realCoeff dα q (Fin.cases i L) z * u z +
            aa z * tensorCoefficient F basis dT q (Fin.cases i R) l z := by
        dsimp only [B]
        rw [tensorCoefficient_add basis _ _ _ _ _ _ hz,
          tensorCoefficient_mixed basis _ _ _ _ _ _ _ hz,
          tensorCoefficient_mixed basis _ _ _ _ _ _ _ hz, hL', hR', hR₀, hL₀]
      simp only [weakPartialCoefficient, hsum, aa, u, du, tensorCoefficient_mixed, hzD]
      exact hP
    have hleft := tested_equality_on_support hpartial htestU
    have hright := tested_equality_on_support
      (fun z hz => tensorCoefficient_mixed basis e α T q w l z hz)
      ((tsupport_fderiv_apply_subset ℝ d).trans htestU)
    change (∫ z, weakPartialCoefficient F g A basis (mixedTensor e α T) B q i w l z * test z) =
      -(∫ z, tensorCoefficient F basis (mixedTensor e α T) q w l z * fderiv ℝ test z d)
    rw [hleft, hright]
    exact hGreen

private theorem tensorCoefficient_zero {p : ℕ}
    (q : P) (w : Fin p → Fin n) (l : Fin r) (z : Model n)
    (hz : z ∈ chartDomain (n := n) F (V := W) q) :
    tensorCoefficient F basis (0 : AdjointT (n := n) (W := W) p) q w l z = 0 := by
  let x := (extChartAt (𝓡 n) q).symm z
  let e := trivializationAt F W q
  have hx : x ∈ e.baseSet := hz.2
  have he := e.continuousLinearMapAt_apply_of_mem (R := ℝ) hx (0 : W x)
  change basis.repr (e ⟨x, (0 : W x)⟩).2 l = 0
  rw [← he, map_zero, map_zero]
  rfl

set_option maxHeartbeats 700000 in
private theorem weak_zero (p : ℕ) :
    WeakCovariantDerivative F g A basis (0 : AdjointT (n := n) (W := W) p) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro q w l
    exact localL2_congr (fun z hz => tensorCoefficient_zero basis q w l z hz)
      (fun K hK hKU => MemLp.zero)
  · intro q w l
    exact localL2_congr (fun z hz => tensorCoefficient_zero basis q w l z hz)
      (fun K hK hKU => MemLp.zero)
  · intro q i w l test hts htc htU
    have hpartial : EqOn
        (weakPartialCoefficient F g A basis (0 : AdjointT (n := n) (W := W) p) 0 q i w l)
        (fun _ => 0) (chartDomain (n := n) F (V := W) q) := by
      intro z hz
      simp [weakPartialCoefficient, tensorCoefficient_zero, hz]
    have hleft := tested_equality_on_support hpartial htU
    have hright := tested_equality_on_support
      (fun z hz => tensorCoefficient_zero basis q w l z hz)
      ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)).trans htU)
    rw [hleft, hright]
    simp

set_option maxHeartbeats 700000 in
private theorem weak_add
    (hC : ∀ (q : P) (i : Fin n) (l m : Fin r),
      ContinuousOn (connectionCoefficient F A basis q i l m)
        (chartDomain (n := n) F (V := W) q))
    (hΓ : ∀ (q : P) (i j l : Fin n),
      ContinuousOn (fun z => christoffel g q z i j l) (chartDomain (n := n) F (V := W) q))
    {p : ℕ} {T U : AdjointT (n := n) (W := W) p} {dT dU : AdjointT (n := n) (W := W) (p+1)}
    (hT : WeakCovariantDerivative F g A basis T dT) (hU : WeakCovariantDerivative F g A basis U dU) :
    WeakCovariantDerivative F g A basis (T+U) (dT+dU) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q w l
    exact localL2_congr (fun z hz => tensorCoefficient_add basis T U q w l z hz)
      (localL2_add (hT.1 q w l) (hU.1 q w l))
  · intro q w l
    exact localL2_congr (fun z hz => tensorCoefficient_add basis dT dU q w l z hz)
      (localL2_add (hT.2.1 q w l) (hU.2.1 q w l))
  · intro q i w l test hts htc htU
    let D := chartDomain (n := n) F (V := W) q
    let t := tensorCoefficient F basis T q w l
    let u := tensorCoefficient F basis U q w l
    let dt := weakPartialCoefficient F g A basis T dT q i w l
    let du := weakPartialCoefficient F g A basis U dU q i w l
    let dir := EuclideanSpace.basisFun (Fin n) ℝ i
    let test' : Model n → ℝ := fun z => fderiv ℝ test z dir
    have hpsum : EqOn (weakPartialCoefficient F g A basis (T+U) (dT+dU) q i w l)
        (fun z => dt z + du z) D := by
      intro z hz
      change weakPartialCoefficient F g A basis (T+U) (dT+dU) q i w l z = dt z + du z
      have hz' : z ∈ chartDomain (n := n) F (V := W) q := hz
      simp only [dt, du, weakPartialCoefficient, tensorCoefficient_add, hz', mul_add, Finset.sum_add_distrib]
      ring
    have hleft := tested_equality_on_support hpsum htU
    have ht'U : tsupport test' ⊆ D := (tsupport_fderiv_apply_subset ℝ dir).trans htU
    have hright := tested_equality_on_support
      (fun z hz => tensorCoefficient_add basis T U q w l z hz) ht'U
    have htimes {a v : Model n → ℝ} (ha : LocallyL2 D a)
        (hv : Continuous v) (hvc : HasCompactSupport v) (hvD : tsupport v ⊆ D) :
        Integrable (fun z => a z * v z) := by
      simpa only [one_mul, mul_comm (v _)] using
        test_integrable_from_localL2 ha (continuousOn_const (c := (1 : ℝ))) hv hvc hvD
    have hdt := htimes (correct_partial_locallyL2 g A basis hC hΓ hT q i w l) hts.continuous htc htU
    have hdu := htimes (correct_partial_locallyL2 g A basis hC hΓ hU q i w l) hts.continuous htc htU
    have htest' : Continuous test' := ((hts.continuous_fderiv (by simp)).clm_apply continuous_const)
    have htest'c : HasCompactSupport test' := htc.fderiv_apply ℝ dir
    have ht := htimes (hT.1 q w l) htest' htest'c ht'U
    have hu := htimes (hU.1 q w l) htest' htest'c ht'U
    rw [hleft, hright]
    simp only [add_mul]
    rw [integral_add hdt hdu, integral_add ht hu, hT.2.2 q i w l test hts htc htU,
      hU.2.2 q i w l test hts htc htU]
    ring

end NativeWeakProduct

private structure JetSplit (p j : ℕ) where
  left : ℕ
  right : ℕ
  total : left + right = j
  slots : Fin (CovariantSobolev.tensorRank 0 left) ⊕
    Fin (CovariantSobolev.tensorRank p right) ≃ Fin (CovariantSobolev.tensorRank p j)

private def splitStart (p : ℕ) : JetSplit p 0 where
  left := 0
  right := 0
  total := rfl
  slots :=
    { toFun := Sum.elim Fin.elim0 id
      invFun := Sum.inr
      left_inv := by rintro (i | j); exact Fin.elim0 i; rfl
      right_inv := fun _ => rfl }

private def splitPrependLeft {p j : ℕ} (s : JetSplit p j) : JetSplit p (j+1) where
  left := s.left + 1
  right := s.right
  total := by have := s.total; omega
  slots := splitLeftNext s.slots

private def splitPrependRight {p j : ℕ} (s : JetSplit p j) : JetSplit p (j+1) where
  left := s.left
  right := s.right + 1
  total := by have := s.total; omega
  slots := splitRightNext s.slots

private def jetSplits (p : ℕ) : (j : ℕ) → List (JetSplit p j)
  | 0 => [splitStart p]
  | j+1 => (jetSplits p j).flatMap fun s => [splitPrependLeft s, splitPrependRight s]

private theorem jetSplits_length (p j : ℕ) : (jetSplits p j).length = 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [jetSplits, List.length_flatMap]
    have hm : (fun a : JetSplit p j => [splitPrependLeft a, splitPrependRight a].length) =
        Function.const (JetSplit p j) 2 := rfl
    rw [hm, List.map_const, List.sum_replicate, ih, pow_succ]
    simp

private theorem split_left_le {p j : ℕ} (s : JetSplit p j) : s.left ≤ j := by
  have := s.total
  omega

private theorem split_right_le {p j : ℕ} (s : JetSplit p j) : s.right ≤ j := by
  have := s.total
  omega

private abbrev ScalarFamily {n : ℕ} (P : Type u) [TopologicalSpace P]
    [ChartedSpace (Model n) P] [IsManifold (𝓡 n) ∞ P] (k : ℕ) :=
  (j : Fin (k+1)) → CovariantSobolev.Tensor (n := n) (V := Bundle.Trivial P ℝ)
    (CovariantSobolev.tensorRank 0 j.val)

section SplitJetFamily

variable {n p k : ℕ} {P : Type u} [TopologicalSpace P]
variable [ChartedSpace (Model n) P] [IsManifold (𝓡 n) ∞ P]
variable {W : P → Type*} [∀ q, NormedAddCommGroup (W q)] [∀ q, InnerProductSpace ℝ (W q)]

private def splitJetTerm (α : ScalarFamily (n := n) P k)
    (T : CovariantWeakSobolev.WeakJetFamily (n := n) (V := W) p k)
    {j : Fin (k+1)} (s : JetSplit p j.val) :
    CovariantSobolev.Tensor (n := n) (V := W) (CovariantSobolev.tensorRank p j.val) :=
  mixedTensor s.slots
    (α ⟨s.left, (split_left_le s).trans_lt j.isLt⟩)
    (T ⟨s.right, (split_right_le s).trans_lt j.isLt⟩)

private def weakCutFamily (α : ScalarFamily (n := n) P k)
    (T : CovariantWeakSobolev.WeakJetFamily (n := n) (V := W) p k) :
    CovariantWeakSobolev.WeakJetFamily (n := n) (V := W) p k :=
  fun j => ((jetSplits p j.val).map (splitJetTerm α T)).sum

private theorem splitJetTerm_prepend_left
    (α : ScalarFamily (n := n) P k) (T : CovariantWeakSobolev.WeakJetFamily (n := n) (V := W) p k)
    (j : Fin k) (s : JetSplit p j.val) :
    splitJetTerm α T (j := j.succ) (splitPrependLeft s) =
      mixedTensor (splitLeftNext s.slots)
        (α ⟨s.left + 1, Nat.succ_lt_succ ((split_left_le s).trans_lt j.isLt)⟩)
        (T ⟨s.right, (split_right_le s).trans_lt j.castSucc.isLt⟩) := rfl

private theorem splitJetTerm_prepend_right
    (α : ScalarFamily (n := n) P k) (T : CovariantWeakSobolev.WeakJetFamily (n := n) (V := W) p k)
    (j : Fin k) (s : JetSplit p j.val) :
    splitJetTerm α T (j := j.succ) (splitPrependRight s) =
      mixedTensor (splitRightNext s.slots)
        (α ⟨s.left, (split_left_le s).trans_lt j.castSucc.isLt⟩)
        (T ⟨s.right + 1, Nat.succ_lt_succ ((split_right_le s).trans_lt j.isLt)⟩) := rfl

private theorem weakCutFamily_initial_tensor (α : ScalarFamily (n := n) P k)
    (T : CovariantWeakSobolev.WeakJetFamily (n := n) (V := W) p k) :
    weakCutFamily α T 0 = mixedTensor (splitStart p).slots (α 0) (T 0) := by
  change [splitJetTerm α T (j := 0) (splitStart p)].sum =
    mixedTensor (splitStart p).slots (α 0) (T 0)
  simp [splitJetTerm, splitStart]

private theorem weakCutFamily_zero (α : ScalarFamily (n := n) P k)
    (T : CovariantWeakSobolev.WeakJetFamily (n := n) (V := W) p k)
    (q : P) :
    weakCutFamily α T 0 q = α 0 q Fin.elim0 • T 0 q := by
  rw [weakCutFamily_initial_tensor]
  ext v
  change shuffleProduct (splitStart p).slots (α 0 q) (T 0 q) v = _
  rw [shuffleProduct_apply]
  have h0 : (fun i : Fin 0 => v ((splitStart p).slots (.inl i))) =
      (Fin.elim0 : Fin 0 → TangentSpace (𝓡 n) q) :=
    Subsingleton.elim _ _
  exact congrArg (fun a : ℝ => a • T 0 q v)
    (congrArg (fun t : Fin 0 → TangentSpace (𝓡 n) q => α 0 q t) h0)

private theorem list_tensor_eval_sum {d : ℕ}
    (xs : List (CovariantSobolev.Tensor (n := n) (V := W) d)) (q : P)
    (v : Fin d → TangentSpace (𝓡 n) q) :
    xs.sum q v = (xs.map fun t => t q v).sum := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    change t q v + xs.sum q v = t q v + (xs.map fun t => t q v).sum
    rw [ih]

private theorem weakCutFamily_zero_of_scalar_zero (α : ScalarFamily (n := n) P k)
    (T : CovariantWeakSobolev.WeakJetFamily (n := n) (V := W) p k) (q : P)
    (hα : ∀ j, α j q = 0) (j : Fin (k+1)) :
    weakCutFamily α T j q = 0 := by
  ext v
  rw [weakCutFamily, list_tensor_eval_sum, List.map_map]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨s,hs,rfl⟩ := List.mem_map.1 hx
  simp [splitJetTerm, mixedTensor, hα]

end SplitJetFamily

private def onlyRightSplit (p : ℕ) : (j : ℕ) → JetSplit p j
  | 0 => splitStart p
  | j+1 => splitPrependRight (onlyRightSplit p j)

private theorem onlyRightSplit_left (p j : ℕ) : (onlyRightSplit p j).left = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

private theorem onlyRightSplit_right (p j : ℕ) : (onlyRightSplit p j).right = j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg Nat.succ ih

private theorem onlyRightSplit_reads (p j : ℕ) (i : Fin (CovariantSobolev.tensorRank p j)) :
    (onlyRightSplit p j).slots (.inr (Fin.cast
      (congrArg (CovariantSobolev.tensorRank p) (onlyRightSplit_right p j).symm) i)) = i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · have h : (Fin.cast (congrArg (CovariantSobolev.tensorRank p)
          (onlyRightSplit_right p (j+1)).symm) i.succ) =
        (Fin.cast (congrArg (CovariantSobolev.tensorRank p)
          (onlyRightSplit_right p j).symm) i).succ := by
        ext
        rfl
      rw [h]
      exact congrArg Fin.succ (ih i)

private theorem jetSplits_filter_onlyRight (p j : ℕ) :
    ((jetSplits p j).filter fun s => s.left == 0) = [onlyRightSplit p j] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hfilter (xs : List (JetSplit p j)) :
        (xs.flatMap (fun s => [splitPrependLeft s, splitPrependRight s])).filter (fun s => s.left == 0) =
          (xs.filter (fun s => s.left == 0)).map splitPrependRight := by
      induction xs with
      | nil => rfl
      | cons s rest ih' =>
        rw [List.flatMap_cons, List.filter_append, ih']
        by_cases h : s.left = 0 <;>
          simp [splitPrependLeft, splitPrependRight, h]
    rw [jetSplits, hfilter, ih]
    rfl

section ConstantCutFamily

variable {n p k : ℕ} {P : Type u} [TopologicalSpace P]
variable [ChartedSpace (Model n) P] [IsManifold (𝓡 n) ∞ P]
variable {W : P → Type*} [∀ q, NormedAddCommGroup (W q)] [∀ q, InnerProductSpace ℝ (W q)]

private theorem cut_slot_transport
    (T : CovariantWeakSobolev.WeakJetFamily (n := n) (V := W) p k)
    (i j : Fin (k+1)) (h : i = j) (q : P)
    (v : Fin (CovariantSobolev.tensorRank p j.val) → TangentSpace (𝓡 n) q) :
    T i q (fun s => v (Fin.cast (congrArg (fun a : Fin (k+1) =>
      CovariantSobolev.tensorRank p a.val) h) s)) = T j q v := by
  subst i
  rfl

set_option maxHeartbeats 1600000 in
private theorem weakCutFamily_constant_scalar
    (α : ScalarFamily (n := n) P k)
    (T : CovariantWeakSobolev.WeakJetFamily (n := n) (V := W) p k)
    (q : P) (c : ℝ) (h0 : α 0 q Fin.elim0 = c)
    (hpos : ∀ j : Fin (k+1), 0 < j.val → α j q = 0) (j : Fin (k+1)) :
    weakCutFamily α T j q = c • T j q := by
  classical
  ext v
  rw [weakCutFamily, list_tensor_eval_sum, List.map_map]
  have hsum (xs : List (JetSplit p j.val)) :
      (xs.map (fun s => splitJetTerm α T (j := j) s q v)).sum =
        ((xs.filter (fun s => s.left == 0)).map (fun s => splitJetTerm α T (j := j) s q v)).sum := by
    induction xs with
    | nil => rfl
    | cons s rest ih =>
      by_cases h : s.left = 0
      · simp [h, ih]
      · have hℓ := hpos ⟨s.left, (split_left_le s).trans_lt j.isLt⟩ (Nat.pos_of_ne_zero h)
        have hz : splitJetTerm α T (j := j) s q v = 0 := by
          simp [splitJetTerm, mixedTensor, hℓ]
        simp [h, hz, ih]
  rw [show ((fun t : CovariantSobolev.Tensor (n := n) (V := W) _ => t q v) ∘
      splitJetTerm α T (j := j)) = (fun s => splitJetTerm α T (j := j) s q v) from rfl,
    hsum, jetSplits_filter_onlyRight]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    splitJetTerm, mixedTensor, shuffleProduct_apply]
  have hL (w : Fin (CovariantSobolev.tensorRank 0 (onlyRightSplit p j.val).left) →
        TangentSpace (𝓡 n) q) :
      α ⟨(onlyRightSplit p j.val).left, (split_left_le _).trans_lt j.isLt⟩ q w = c := by
    let l : Fin (k+1) := ⟨(onlyRightSplit p j.val).left, (split_left_le _).trans_lt j.isLt⟩
    have hl : l = 0 := Fin.ext (onlyRightSplit_left p j.val)
    revert w
    change ∀ w : Fin (CovariantSobolev.tensorRank 0 l.val) → TangentSpace (𝓡 n) q,
      α l q w = c
    rw [hl]
    intro w
    have hw : w = Fin.elim0 := by
      funext i
      exact Fin.elim0 (show Fin 0 from i)
    exact (congrArg (α 0 q) hw).trans h0
  rw [hL]
  have hr := onlyRightSplit_right p j.val
  let j' : Fin (k+1) := ⟨(onlyRightSplit p j.val).right, (split_right_le _).trans_lt j.isLt⟩
  have hj' : j' = j := Fin.ext hr
  have he : (T j' q) (fun i => v ((onlyRightSplit p j.val).slots (.inr i))) = T j q v := by
    have hread : (fun i => v ((onlyRightSplit p j.val).slots (.inr i))) =
        (fun i : Fin (CovariantSobolev.tensorRank p j'.val) =>
          v (Fin.cast (congrArg (CovariantSobolev.tensorRank p) hr) i)) := by
      funext i
      congr 1
      simpa [j'] using onlyRightSplit_reads p j.val (Fin.cast (congrArg (CovariantSobolev.tensorRank p) hr) i)
    rw [hread]
    exact cut_slot_transport T j' j hj' q v
  rw [he]
  rfl

end ConstantCutFamily

section SplitWeakDerivatives

open CovariantSobolev CovariantWeakSobolev

variable {n r p k : ℕ} {P : Type u} [TopologicalSpace P]
variable [ChartedSpace (Model n) P] [IsManifold (𝓡 n) ∞ P]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {W : P → Type*} [∀ q, NormedAddCommGroup (W q)] [∀ q, InnerProductSpace ℝ (W q)]
variable [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]
variable [ContMDiffVectorBundle ∞ F W (𝓡 n)]
variable (g : SmoothMetric (n := n) P) (A : CovariantDerivative (𝓡 n) F W)
variable (basis : Module.Basis (Fin r) ℝ F)

private theorem weak_cut_each_successor
    (hOpen : ∀ q : P, IsOpen (chartDomain (n := n) F (V := W) q))
    (hC : ∀ (q : P) (i : Fin n) (l m : Fin r),
      ContinuousOn (connectionCoefficient F A basis q i l m)
        (chartDomain (n := n) F (V := W) q))
    (hΓ : ∀ (q : P) (i j l : Fin n),
      ContinuousOn (fun z => christoffel g q z i j l) (chartDomain (n := n) F (V := W) q))
    (α : ScalarFamily (n := n) P k)
    (T : WeakJetFamily (n := n) (V := W) p k)
    (hα : ∀ j q w, ContDiffOn ℝ ∞ (realCoeff (α j) q w) (chartDomain (n := n) F (V := W) q))
    (hDα : ∀ (j : Fin k) q i w z, z ∈ chartDomain (n := n) F (V := W) q →
      fderiv ℝ (realCoeff (α j.castSucc) q w) z (EuclideanSpace.basisFun (Fin n) ℝ i) =
        realCoeff (α j.succ) q (Fin.cases i w) z +
          correction (fun l m => christoffel g q z l i m) w (fun v => realCoeff (α j.castSucc) q v z))
    (hT : ∀ j : Fin k, WeakCovariantDerivative F g A basis (T j.castSucc) (T j.succ))
    (j : Fin k) :
    WeakCovariantDerivative F g A basis (weakCutFamily α T j.castSucc) (weakCutFamily α T j.succ) := by
  have hterm (s : JetSplit p j.val) :
      WeakCovariantDerivative F g A basis (splitJetTerm α T (j := j.castSucc) s)
        (splitJetTerm α T (j := j.succ) (splitPrependLeft s) +
          splitJetTerm α T (j := j.succ) (splitPrependRight s)) := by
    rw [splitJetTerm_prepend_left, splitJetTerm_prepend_right]
    let l : Fin k := ⟨s.left, (split_left_le s).trans_lt j.isLt⟩
    let r : Fin k := ⟨s.right, (split_right_le s).trans_lt j.isLt⟩
    change WeakCovariantDerivative F g A basis
      (mixedTensor s.slots (α l.castSucc) (T r.castSucc))
      (mixedTensor (splitLeftNext s.slots) (α l.succ) (T r.castSucc) +
        mixedTensor (splitRightNext s.slots) (α l.castSucc) (T r.succ))
    exact weak_mixed_tensor g A basis hOpen hC hΓ s.slots _ _ _ _
      (hα l.castSucc) (hα l.succ) (hDα l) (hT r)
  have hsum (ι : List (JetSplit p j.val)) :
      WeakCovariantDerivative F g A basis
        (ι.map (splitJetTerm α T (j := j.castSucc))).sum
        ((ι.flatMap (fun s => [splitPrependLeft s, splitPrependRight s])).map
          (splitJetTerm α T (j := j.succ))).sum := by
    induction ι with
    | nil => exact weak_zero g A basis _
    | cons s rest ih =>
      simpa only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] using weak_add g A basis hC hΓ (hterm s) ih
  exact hsum (jetSplits p j.val)

end SplitWeakDerivatives

section WeightedCut

open CovariantSobolev CovariantWeakSobolev
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n r p k : ℕ} {P : Type u} [TopologicalSpace P] [MeasurableSpace P]
variable [ChartedSpace (Model n) P] [IsManifold (𝓡 n) ∞ P]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {W : P → Type*} [∀ q, NormedAddCommGroup (W q)] [∀ q, InnerProductSpace ℝ (W q)]
variable [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]
variable [ContMDiffVectorBundle ∞ F W (𝓡 n)]
variable (g : SmoothMetric (n := n) P) (basis : Module.Basis (Fin r) ℝ F)

private def unitRead {a : ℕ} (T : AdjointT (n := n) (W := W) a) (q : P) :
    EuclideanSpace ℝ ((Fin a → Fin n) × Fin r) :=
  CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) T q

private def metricFiberRead (q : P) (l : Fin r) : W q →ₗ[ℝ] ℝ :=
  let C : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt (fiberGram F (V := W) basis q)
  ∑ j : Fin r, C l j • (basis.coord j).comp (fiberCoordinates F (V := W) q).toLinearMap

private theorem metricFiberRead_eq (q : P) (l : Fin r) (v : W q) :
    metricFiberRead basis q l v = metricFiberCoefficient F basis q v l := by
  unfold metricFiberRead metricFiberCoefficient
  rw [LinearMap.sum_apply]
  rfl

private theorem metricFiberCoefficient_smul (q : P) (f : ℝ) (v : W q) (l : Fin r) :
    metricFiberCoefficient F basis q (f • v) l = f * metricFiberCoefficient F basis q v l := by
  rw [← metricFiberRead_eq, ← metricFiberRead_eq, map_smul, smul_eq_mul]

private theorem metricFiberCoefficient_add (q : P) (v w : W q) (l : Fin r) :
    metricFiberCoefficient F basis q (v+w) l =
      metricFiberCoefficient F basis q v l + metricFiberCoefficient F basis q w l := by
  simp_rw [← metricFiberRead_eq]
  exact map_add _ _ _

private theorem metricFiberCoefficient_zero (q : P) (l : Fin r) :
    metricFiberCoefficient F basis q (0 : W q) l = 0 := by
  rw [← metricFiberRead_eq, map_zero]

private theorem unitRead_mixed {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c)
    (α : ScalarT (n := n) (P := P) a) (T : AdjointT (n := n) (W := W) b)
    (q : P) (w : Fin c → Fin n) (l : Fin r) :
    (unitRead g basis (mixedTensor e α T) q).ofLp (w,l) =
      α q (fun i => metricFrame g q (w (e (.inl i)))) *
        (unitRead g basis T q).ofLp ((fun i => w (e (.inr i))),l) := by
  simp only [unitRead, weightedTensor, WithLp.ofLp_toLp, one_mul, mixedTensor,
    shuffleProduct_apply, metricFiberCoefficient_smul]

private theorem unitRead_sum {a : ℕ} (ts : List (AdjointT (n := n) (W := W) a))
    (q : P) (i : (Fin a → Fin n) × Fin r) :
    (unitRead g basis ts.sum q).ofLp i =
      (ts.map fun t => (unitRead g basis t q).ofLp i).sum := by
  induction ts with
  | nil =>
    simp only [List.map_nil, List.sum_nil, unitRead, weightedTensor, WithLp.ofLp_toLp, one_mul]
    rw [show (0 : AdjointT (n := n) (W := W) a) q
      (fun j => metricFrame g q (i.1 j)) = 0 by simp]
    exact metricFiberCoefficient_zero (F := F) (W := W) basis q i.2
  | cons T rest ih =>
    simp only [List.sum_cons, List.map_cons, unitRead, weightedTensor, WithLp.ofLp_toLp,
      one_mul] at ih ⊢
    change metricFiberCoefficient F basis q
      (T q (fun j => metricFrame g q (i.1 j)) +
        rest.sum q (fun j => metricFrame g q (i.1 j))) i.2 = _
    rw [metricFiberCoefficient_add, ih]

private theorem EuclideanSpace.norm_le_card_of_coords {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι)
    (B : ℝ) (hB : ∀ i, ‖x.ofLp i‖ ≤ B) :
    ‖x‖ ≤ (Fintype.card ι : ℝ) * B := by
  classical
  let b := EuclideanSpace.basisFun ι ℝ
  calc
    ‖x‖ = ‖∑ i, b.repr x i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖b.repr x i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, B := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [norm_smul, b.norm_eq_one, mul_one, b, EuclideanSpace.basisFun_repr] using hB i
    _ = (Fintype.card ι : ℝ) * B := by simp

private theorem slot_aestrong_from_read
    {ι : Type*} [Fintype ι] {μ : Measure P}
    (v : P → EuclideanSpace ℝ ι) (hv : ∀ i, AEStronglyMeasurable (fun q => (v q).ofLp i) μ) :
    AEStronglyMeasurable v μ := by
  classical
  let b := EuclideanSpace.basisFun ι ℝ
  have hsum : AEStronglyMeasurable (fun q => ∑ i, (v q).ofLp i • b i) μ := by
    exact Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (hv i).smul aestronglyMeasurable_const)
  have hvalue : (fun q => ∑ i, (v q).ofLp i • b i) = v := by
    funext q
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr (v q)
  rwa [hvalue] at hsum

end WeightedCut

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.GaugeGeometry

section ActualCoordinateLeviCivita

open CovariantSobolev
variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}

private theorem scalarCoordinate_chain :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (f : ASDGeometry.Complement G → ℝ)
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ) f ((extChartAt (𝓡 4) a).symm z) →
      ∀ (v : Model 4),
      mvfderiv (𝓡 4) f ((extChartAt (𝓡 4) a).symm z)
        (nativeChartCoordinateField (𝓡 4) a v ((extChartAt (𝓡 4) a).symm z)) =
        fderiv ℝ (f ∘ (extChartAt (𝓡 4) a).symm) z v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro a f z hz hf v
  rw [nativeChartCoordinateField_inverseChart (𝓡 4) a v hz]
  have hinv : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4)
      (extChartAt (𝓡 4) a).symm z := by
    exact ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a z hz).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz)).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply z hf hinv
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  rw [mvfderiv_eq_fderiv] at h
  have hv : (NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) = v :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).apply_symm_apply v
  simp only [ContinuousLinearMap.comp_apply] at h
  change fderiv ℝ (f ∘ (extChartAt (𝓡 4) a).symm) z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) = _ at h
  rw [hv] at h
  exact h.symm

private theorem cutoff_chart_gram_reconstruct :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (V : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G))
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target →
      V ((extChartAt (𝓡 4) a).symm z) =
        ∑ i : Fin 4, (∑ j : Fin 4, (chartMetric g a z)⁻¹ i j *
          g.tensor ((extChartAt (𝓡 4) a).symm z)
            (V ((extChartAt (𝓡 4) a).symm z))
            (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j)
              ((extChartAt (𝓡 4) a).symm z))) • chartFrame a z i := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro g a V z hz
  let c : Fin 4 → ℝ := fun i => (chartVector a V z) i
  let k : Fin 4 → ℝ := fun j => g.tensor ((extChartAt (𝓡 4) a).symm z)
    (V ((extChartAt (𝓡 4) a).symm z))
    (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j)
      ((extChartAt (𝓡 4) a).symm z))
  have hk : k = (chartMetric g a z).mulVec c := by
    funext j
    have hf : nativeChartCoordinateField (𝓡 4) a
        (EuclideanSpace.basisFun (Fin 4) ℝ j)
        ((extChartAt (𝓡 4) a).symm z) = chartFrame a z j := by
      simpa only [chartFrame] using
        (nativeChartCoordinateField_inverseChart (𝓡 4) a
          (EuclideanSpace.basisFun (Fin 4) ℝ j) hz)
    dsimp only [k]
    rw [hf, g.symmetric _ (V ((extChartAt (𝓡 4) a).symm z)) (chartFrame a z j),
      ← FirstCovariantTensor.chartFrame_reconstruct a V z hz]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, c, chartMetric]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hc : (chartMetric g a z)⁻¹.mulVec k = c := by
    rw [hk, Matrix.mulVec_mulVec, ChartLeviCivita.chartMetric_inverse_mul g a z hz, Matrix.one_mulVec]
  conv_lhs => rw [← FirstCovariantTensor.chartFrame_reconstruct a V z hz]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have h := congrFun hc i
  simpa only [Matrix.mulVec, dotProduct, c, k] using h.symm

private theorem cutoff_chart_fields_commute :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ (extChartAt (𝓡 4) a).target → ∀ (i j : Fin 4),
      _root_.VectorField.mlieBracket (𝓡 4)
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i))
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j))
        ((extChartAt (𝓡 4) a).symm z) = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro a z hz i j
  exact nativeChartCoordinateField_mlieBracket (𝓡 4) a _ _
    ((extChartAt (𝓡 4) a).map_target hz)

private theorem cutoff_chart_metric_directional :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target → ∀ (i j k : Fin 4),
      mvfderiv (𝓡 4) (fun x => g.tensor x
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j) x)
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ k) x))
        ((extChartAt (𝓡 4) a).symm z)
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i)
          ((extChartAt (𝓡 4) a).symm z)) =
      fderiv ℝ (fun y => chartMetric g a y j k) z (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro g a z hz i j k
  let e := extChartAt (𝓡 4) a
  let X : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun l => nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ l)
  have hX (l : Fin 4) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, X l x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) e.source := by
    intro x hx
    exact (LeviCivitaSmooth.coordinateField_smoothAt a _ hx).contMDiffWithinAt
  let f : ASDGeometry.Complement G → ℝ := fun x => g.tensor x (X j x) (X k x)
  have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ) f (e.symm z) := by
    have hs := LeviCivitaSmooth.metric_pairing_contMDiffOn g e.source
      (isOpen_extChartAt_source (I := 𝓡 4) a) (X j) (X k) (hX j) (hX k)
    exact ((hs (e.symm z) (e.map_target hz)).contMDiffAt
      ((isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds (e.map_target hz))).mdifferentiableAt (by simp)
  have hc := scalarCoordinate_chain a f z hz hf (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have he : (f ∘ e.symm) =ᶠ[nhds z] (fun y => chartMetric g a y j k) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz] with y hy
    dsimp only [e]
    simp only [Function.comp_apply, f, X, chartMetric,
      nativeChartCoordinateField_inverseChart (𝓡 4) a _ hy, chartFrame]
  rw [he.fderiv_eq] at hc
  exact hc

private theorem cutoff_chart_leviCivita_pairing :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target → ∀ (i j k : Fin 4),
      g.tensor ((extChartAt (𝓡 4) a).symm z)
        (leviCivitaFormula g
          (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j))
          (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i))
          ((extChartAt (𝓡 4) a).symm z))
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ k)
          ((extChartAt (𝓡 4) a).symm z)) =
      (fderiv ℝ (fun y => chartMetric g a y j k) z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
       fderiv ℝ (fun y => chartMetric g a y k i) z (EuclideanSpace.basisFun (Fin 4) ℝ j) -
       fderiv ℝ (fun y => chartMetric g a y i j) z (EuclideanSpace.basisFun (Fin 4) ℝ k)) / 2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro g a z hz i j k
  let x := (extChartAt (𝓡 4) a).symm z
  let X : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun l => nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ l)
  have hx : x ∈ (extChartAt (𝓡 4) a).source := (extChartAt (𝓡 4) a).map_target hz
  have hX (l : Fin 4) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun y => (⟨y, X l y⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) x :=
    (LeviCivitaSmooth.coordinateField_smoothAt a _ hx).mdifferentiableAt (by simp)
  have hk := LeviCivitaKoszul.koszul g x (X i) (X j) (X k) (hX i) (hX j) (hX k)
  have hb (s t : Fin 4) : _root_.VectorField.mlieBracket (𝓡 4) (X s) (X t) x = 0 :=
    cutoff_chart_fields_commute a z hz s t
  have hd (s t v : Fin 4) : mvfderiv (𝓡 4) (fun y => g.tensor y (X s y) (X t y)) x (X v x) =
      fderiv ℝ (fun y => chartMetric g a y s t) z (EuclideanSpace.basisFun (Fin 4) ℝ v) :=
    cutoff_chart_metric_directional g a z hz v s t
  simpa only [hb, hd, map_zero, zero_apply, sub_zero, add_zero, x, X] using hk

private theorem cutoff_chart_leviCivita :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target → ∀ (i j : Fin 4),
      leviCivitaFormula g
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j))
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i))
        ((extChartAt (𝓡 4) a).symm z) =
      ∑ k : Fin 4, christoffel g a z k i j • chartFrame a z k := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro g a z hz i j
  let X : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun l => nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ l)
  let V := leviCivitaFormula g (X j) (X i)
  change V ((extChartAt (𝓡 4) a).symm z) = _
  rw [cutoff_chart_gram_reconstruct g a V z hz]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  have hsym (l : Fin 4) : (fun y => chartMetric g a y l i) =
      (fun y => chartMetric g a y i l) := by
    funext y
    exact g.symmetric _ (chartFrame a y l) (chartFrame a y i)
  unfold christoffel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  change (chartMetric g a z)⁻¹ k l *
    g.tensor ((extChartAt (𝓡 4) a).symm z) (V ((extChartAt (𝓡 4) a).symm z))
      (X l ((extChartAt (𝓡 4) a).symm z)) = _
  rw [cutoff_chart_leviCivita_pairing g a z hz i j l, hsym l]
  have hsym' : (fun y => chartMetric g a y j l) = (fun y => chartMetric g a y l j) := by
    funext y
    exact g.symmetric _ (chartFrame a y j) (chartFrame a y l)
  rw [hsym']
  ring

end ActualCoordinateLeviCivita

set_option maxHeartbeats 1600000 in
private theorem smooth_real_first_chart_formula :
    ∀ {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk),
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ (g : ASDGeometry.Metric G) {a : ℕ} (u : ScalarT (n := 4) (P := P) a)
      (hu : CovariantSobolev.SmoothTensor ℝ u)
      (q : P) (i : Fin 4) (w : Fin a → Fin 4)
      (z : Model 4), z ∈ (extChartAt (𝓡 4) q).target →
      let d := FirstCovariantTensor.firstTensor ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ) u hu;
      fderiv ℝ (realCoeff u q w) z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
        realCoeff d q (Fin.cases i w) z +
          correction (fun j k => CovariantSobolev.christoffel g q z j i k) w
            (fun v => realCoeff u q v z) := by
  intro K disk G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro g a u hu q i w z hz d
  classical
  let e := extChartAt (𝓡 4) q
  let x := e.symm z
  let Y : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := P) :=
    fun j => nativeChartCoordinateField (𝓡 4) q (EuclideanSpace.basisFun (Fin 4) ℝ j)
  let Z : Fin (a+1) → CovariantSobolev.VectorField (n := 4) (M := P) :=
    Fin.cons (Y i) (fun j => Y (w j))
  let σ : P → ℝ := fun y => u y (fun j => Y (w j) y)
  have hx : x ∈ e.source := e.map_target hz
  have hz' : e x = z := e.right_inv hz
  have hY (j : Fin 4) : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y,Y j y⟩ : TangentBundle (𝓡 4) P)) x :=
    LeviCivitaSmooth.coordinateField_smoothAt q (EuclideanSpace.basisFun (Fin 4) ℝ j) hx
  have hZ (j : Fin (a+1)) : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y,Z j y⟩ : TangentBundle (𝓡 4) P)) x :=
    Fin.cases (hY i) (fun j => hY (w j)) j
  have hEval (j : Fin 4) (y : Model 4) (hy : y ∈ e.target) :
      Y j (e.symm y) = chartFrame q y j :=
    nativeChartCoordinateField_inverseChart (𝓡 4) q _ hy
  have hσEq : σ ∘ e.symm =ᶠ[𝓝 z] realCoeff u q w := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 4) q).mem_nhds hz] with y hy
    change u (e.symm y) (fun j => Y (w j) (e.symm y)) =
      u (e.symm y) (fun j => chartFrame q y (w j))
    exact congrArg (u (e.symm y)) (funext fun j => hEval (w j) y hy)
  have hcoord : ContDiffOn ℝ ∞ (realCoeff u q w) e.target :=
    (TrivialTensorChartSmoothness.original_smooth_iff_chart ℝ u).mp hu q w
  have hσ : MDifferentiableAt (𝓡 4) 𝓘(ℝ) σ x := by
    have he : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ e x :=
      contMDiffAt_extChartAt' (I := 𝓡 4) (n := ∞)
        (by simpa only [e, extChartAt_source] using hx)
    have hc : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ℝ) ∞ (realCoeff u q w) (e x) := by
      rw [hz']
      exact (hcoord.contDiffAt ((isOpen_extChartAt_target (I := 𝓡 4) q).mem_nhds hz)).contMDiffAt
    have hcomp : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ ((realCoeff u q w) ∘ e) x :=
      hc.comp x he
    have heq : (realCoeff u q w) ∘ e =ᶠ[𝓝 x] σ := by
      filter_upwards [(isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds hx] with y hy
      change u (e.symm (e y)) (fun j => chartFrame q (e y) (w j)) =
        u y (fun j => Y (w j) y)
      have hl := e.left_inv hy
      rw [hl]
      apply congrArg (u y)
      funext j
      have hj := hEval (w j) (e y) (e.map_source hy)
      rw [hl] at hj
      exact hj.symm
    exact (hcomp.congr_of_eventuallyEq heq.symm).mdifferentiableAt (by simp)
  have hderiv := scalarCoordinate_chain q σ z hz hσ (EuclideanSpace.basisFun (Fin 4) ℝ i)
  rw [hσEq.fderiv_eq] at hderiv
  have hstep := FirstCovariantTensor.covariantStep_eq_firstTensor ℝ g
    (trivialNativeCovariantDerivative (𝓡 4) ℝ) u hu x Z hZ
  have hCorr (j : Fin a) :
      u x (fun k => Function.update (fun t => Y (w t)) j
        (CovariantSobolev.leviCivitaFormula g (Y (w j)) (Y i)) k x) =
        ∑ l : Fin 4, CovariantSobolev.christoffel g q z l i (w j) *
          realCoeff u q (Function.update w j l) z := by
    let v := fun k => Y (w k) x
    let h := CovariantSobolev.leviCivitaFormula g (Y (w j)) (Y i) x
    have hu' : (fun k => Function.update (fun t => Y (w t)) j
        (CovariantSobolev.leviCivitaFormula g (Y (w j)) (Y i)) k x) =
        Function.update v j h := by
      funext k
      by_cases hk : k = j <;> simp [hk, v, h]
    have hh : h = ∑ l : Fin 4, CovariantSobolev.christoffel g q z l i (w j) • Y l x := by
      simpa only [h, Y, x, e, ← hEval _ _ hz] using
        (cutoff_chart_leviCivita g q z hz i (w j))
    rw [hu', hh]
    change (u x).toMultilinearMap (Function.update v j
      (∑ l : Fin 4, CovariantSobolev.christoffel g q z l i (w j) • Y l x)) = _
    rw [MultilinearMap.map_update_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [MultilinearMap.map_update_smul]
    congr 1
    apply congrArg (u x)
    funext k
    by_cases hk : k = j
    · simp only [hk, Function.update_self]
      exact hEval l z hz
    · simp only [Function.update_of_ne hk, v]
      exact hEval (w k) z hz
  have htuple : (fun j : Fin (a+1) => Z j x) =
      (fun j : Fin (a+1) => chartFrame q z
        (Fin.cons (α := fun _ : Fin (a+1) => Fin 4) i w j)) := by
    funext j
    cases j using Fin.cases with
    | zero => exact hEval i z hz
    | succ k => exact hEval (w k) z hz
  rw [htuple] at hstep
  simp only [CovariantSobolev.covariantStep, Z, Fin.cons_zero, Fin.cons_succ] at hstep
  simp_rw [hCorr] at hstep
  change mvfderiv (𝓡 4) σ x (Y i x) - _ = realCoeff d q (Fin.cases i w) z at hstep
  change mvfderiv (𝓡 4) σ x (Y i x) =
    fderiv ℝ (realCoeff u q w) z (EuclideanSpace.basisFun (Fin 4) ℝ i) at hderiv
  rw [hderiv] at hstep
  exact eq_add_of_sub_eq hstep

private def timeProfile (t : ℝ) : ℝ :=
  t * Real.smoothTransition (4 * (t - 1))

private theorem timeProfile_smooth : ContDiff ℝ ∞ timeProfile := by
  unfold timeProfile
  fun_prop

private theorem timeProfile_eq_zero {t : ℝ} (ht : t ≤ 1) : timeProfile t = 0 := by
  unfold timeProfile
  rw [Real.smoothTransition.zero_of_nonpos (show 4 * (t - 1) ≤ 0 by linarith), mul_zero]

private theorem timeProfile_eq_time {t : ℝ} (ht : 5 / 4 ≤ t) : timeProfile t = t := by
  unfold timeProfile
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * (t - 1) by linarith), mul_one]

private theorem timeProfile_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) : timeProfile t ≤ t := by
  calc
    timeProfile t ≤ t * 1 := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) ht
    _ = t := mul_one _

private theorem original_point_in_high_end
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (q : ASDGeometry.Complement G) (R : ℝ) (hR : 0 ≤ R)
    (hq : R < actualCompletedHeight disk q.val) :
    ∃ (e : Bool) (z : UnitS3 × Completion.PositiveTime),
      R < z.2.val ∧ ASDGeometry.openEndMap (d := disk) e z = q.val := by
  apply original_completion_outside_compact_body_on_original_open_end G R hR q
  rintro (⟨x,hx⟩ | ⟨⟨a,t⟩,ht,he⟩)
  · rw [← hx, actualCompletedHeight_core] at hq
    exact (not_lt_of_ge hR) hq
  · have htime : actualCompletedHeight disk (Completion.ambientEnd disk (a,t)) = t.val := rfl
    rw [← he, htime] at hq
    exact (not_lt_of_ge ht.2) hq

set_option maxHeartbeats 1600000 in
private theorem same_smoothed_time_native :
    ∀ {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk),
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => timeProfile (actualCompletedHeight disk q.val)) := by
  intro K disk G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  let τ : P → ℝ := fun q => timeProfile (actualCompletedHeight disk q.val)
  intro q
  by_cases hq : actualCompletedHeight disk q.val < (3 / 4 : ℝ)
  · have hOpen : IsOpen {x : P | actualCompletedHeight disk x.val < (3 / 4 : ℝ)} :=
      isOpen_lt ((actualCompletedHeight_continuous disk).comp continuous_subtype_val) continuous_const
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hOpen.mem_nhds hq] with x hx
    exact timeProfile_eq_zero (hx.le.trans (by norm_num))
  · have hpos : (1 / 2 : ℝ) < actualCompletedHeight disk q.val :=
      lt_of_lt_of_le (by norm_num) (le_of_not_gt hq)
    obtain ⟨side,z,_,hval⟩ := original_point_in_high_end G q (1/2) (by norm_num) hpos
    obtain ⟨e,hE,hSource,_,hInv⟩ := original_actual_open_end_has_smooth_inverse_coordinates G side z
    have hz : z ∈ e.source := by rw [hSource]; exact mem_univ _
    have hqT : q.val ∈ e.target := by
      rw [← hval, ← hE z]
      exact e.map_source hz
    let f : UnitS3 × Completion.PositiveTime → ℝ := fun w => timeProfile w.2.val
    have hf : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞ f :=
      timeProfile_smooth.contMDiff.comp ((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ))
        (U := Completion.positiveTimeOpen)).comp contMDiff_snd)
    have hvalSmooth : ContMDiff (𝓡 4) (𝓡 4) ∞ (Subtype.val : P → Completion.Ambient disk) :=
      contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)
    have hm : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞
        (fun x : P => f (e.symm x.val)) q :=
      hf.contMDiffAt.comp q ((hInv q.val hqT).comp q hvalSmooth.contMDiffAt)
    apply hm.congr_of_eventuallyEq
    filter_upwards [(e.open_target.preimage continuous_subtype_val).mem_nhds hqT] with x hx
    change τ x = f (e.symm x.val)
    have he := (hE (e.symm x.val)).symm.trans (e.right_inv hx)
    calc
      τ x = timeProfile (actualCompletedHeight disk (ASDGeometry.openEndMap side (e.symm x.val))) :=
        congrArg (timeProfile ∘ actualCompletedHeight disk) he.symm
      _ = f (e.symm x.val) := by rw [actualCompletedHeight_openEnd]

open private native_end_profile_differential from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets

set_option maxHeartbeats 1600000 in
private theorem smoothed_native_time_is_parallel_where_high :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let g := S.metricData.metric;
    let τ : P → ℝ := fun q => timeProfile (actualCompletedHeight disk q.val);
    let hτ := same_smoothed_time_native G;
    S.GeometryConditions →
    ∀ q : P, (5 / 4 : ℝ) < actualCompletedHeight disk q.val →
      originalRealScalarJet g τ hτ 2 q = 0 ∧
      ∀ v : TangentSpace (𝓡 4) q, g.tensor q v v ≤ 1 →
        ‖mvfderiv (𝓡 4) τ q v‖ ≤ 1 := by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro g τ hτ hGeom q hq
  have hhigh (t : ℝ) (ht : (5 / 4 : ℝ) < t) :
      deriv timeProfile t = 1 ∧ deriv (deriv timeProfile) t = 0 := by
    have he : timeProfile =ᶠ[𝓝 t] (id : ℝ → ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      exact timeProfile_eq_time hy.le
    exact ⟨by rw [he.deriv_eq, deriv_id], by rw [he.deriv.deriv_eq, deriv_id', deriv_const]⟩
  obtain ⟨e,z,hz,hval⟩ := original_point_in_high_end G q (5/4) (by norm_num) hq
  let em := ASDGeometry.openEndMap (d := disk) e
  have hzOff : em z ∉ range (Completion.surfaceMap disk) :=
    fun h => q.property (hval ▸ h)
  have hq' : ASDGeometry.endPoint G e z hzOff = q := Subtype.ext hval
  subst q
  let U := (Subtype.val : P → Completion.Ambient disk) ⁻¹'
    (em '' {w : UnitS3 × Completion.PositiveTime | 1 < w.2.val})
  have hE : Topology.IsOpenEmbedding em := by
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have hU : IsOpen U := (hE.isOpenMap _
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))).preimage continuous_subtype_val
  have hread (q : P) : q ∈ U ↔ ∃ (w : UnitS3 × Completion.PositiveTime)
      (hw : em w ∉ range (Completion.surfaceMap disk)),
        1 < w.2.val ∧ ASDGeometry.endPoint G e w hw = q := by
    constructor
    · rintro ⟨w,hwt,hw⟩
      have hwOff : em w ∉ range (Completion.surfaceMap disk) := by
        rw [hw]
        exact q.property
      exact ⟨w,hwOff,hwt,Subtype.ext hw⟩
    · rintro ⟨w,hw,hwt,rfl⟩
      exact ⟨w,hwt,rfl⟩
  have hτat (w : UnitS3 × Completion.PositiveTime)
      (hw : em w ∉ range (Completion.surfaceMap disk)) (_ : 1 < w.2.val) :
      τ (ASDGeometry.endPoint G e w hw) = timeProfile w.2.val := by
    change timeProfile (actualCompletedHeight disk (ASDGeometry.openEndMap (d := disk) e w)) = _
    rw [actualCompletedHeight_openEnd]
  have ht : 1 < z.2.val := lt_trans (by norm_num) hz
  have hH := (OriginalASDEndTimeProfileHasItsExactProductHessian.actual_end_time_profile_has_its_native_product_hessian_and_negative_trace
    S hGeom e U hU hread τ hτ timeProfile timeProfile_smooth hτat z hzOff ht).1
  refine ⟨?_, ?_⟩
  · ext v
    obtain ⟨L,hL⟩ := original_actual_endVector_is_continuous_linear_equivalence G e z hzOff
    let x := L.symm (v (0 : Fin 2))
    let y := L.symm (v (1 : Fin 2))
    have hv : (v : Fin 2 → _) =
        ![ASDGeometry.endVector G e z hzOff x, ASDGeometry.endVector G e z hzOff y] := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · change v (0 : Fin 2) = ASDGeometry.endVector G e z hzOff x
        rw [← hL]
        exact (L.apply_symm_apply (v (0 : Fin 2))).symm
      · have hj : j = (0 : Fin 1) := Fin.eq_zero j
        subst j
        change v (1 : Fin 2) = ASDGeometry.endVector G e z hzOff y
        rw [← hL]
        exact (L.apply_symm_apply (v (1 : Fin 2))).symm
    rw [hv]
    simpa only [(hhigh z.2.val hz).2, zero_mul, zero_apply] using hH x y
  · intro v hv
    obtain ⟨x,rfl,hx⟩ := original_actual_end_native_unit_vector_has_unit_time_lift
      G ν S.metricData hGeom.metric e z ht hzOff v hv
    rw [native_end_profile_differential G τ hτ e timeProfile timeProfile_smooth hτat z hzOff ht,
      (hhigh z.2.val hz).1, one_mul, Real.norm_eq_abs]
    exact hx

section ActualScalarFamily

open CovariantSobolev

variable {P : Type u} [TopologicalSpace P]
variable [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]

private def timeCutTensor (τ : P → ℝ) (η : ℝ → ℝ) (j : ℕ) :
    ScalarT (n := 4) (P := P) (tensorRank 0 j) := fun q =>
  (iteratedDeriv j η (τ q)) •
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin (tensorRank 0 j)) ℝ).compContinuousLinearMap
      (fun _ => mvfderiv (𝓡 4) τ q))

private theorem timeCutTensor_apply (τ : P → ℝ) (η : ℝ → ℝ) (j : ℕ)
    (q : P) (v : Fin (tensorRank 0 j) → TangentSpace (𝓡 4) q) :
    timeCutTensor τ η j q v =
      iteratedDeriv j η (τ q) * ∏ i, mvfderiv (𝓡 4) τ q (v i) := rfl

private theorem timeCutTensor_zero_order (τ : P → ℝ) (η : ℝ → ℝ) (q : P) :
    timeCutTensor τ η 0 q Fin.elim0 = η (τ q) := by
  rw [timeCutTensor_apply, iteratedDeriv_zero]
  have hE : IsEmpty (Fin (tensorRank 0 0)) := by
    change IsEmpty (Fin 0)
    infer_instance
  rw [Finset.prod_of_isEmpty, mul_one]

private def timeCoeff (τ : P → ℝ) (q : P) (i : Fin 4) (z : Model 4) : ℝ :=
  mvfderiv (𝓡 4) τ ((extChartAt (𝓡 4) q).symm z) (chartFrame q z i)

private theorem firstTime_realCoeff (g : SmoothMetric (n := 4) P)
    (τ : P → ℝ) (hτ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ) (q : P) (i : Fin 4) :
    realCoeff (originalRealScalarJet g τ hτ 1) q (fun (_ : Fin 1) => i) = timeCoeff τ q i := by
  funext z
  let x := (extChartAt (𝓡 4) q).symm z
  let v := chartFrame q z i
  let A : ScalarT (n := 4) (P := P) 1 := originalRealScalarJet g τ hτ 1
  have hv : (fun (_ : Fin 1) => v) = ![v] := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  change A x (fun (_ : Fin 1) => v) = mvfderiv (𝓡 4) τ x v
  exact (congrArg (A x) hv).trans
    (original_real_first_scalar_jet_eq_native_differential g τ hτ x v)

set_option maxHeartbeats 1600000 in
private theorem timeCoeff_is_smooth (g : SmoothMetric (n := 4) P)
    (τ : P → ℝ) (hτ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ) (q : P) (i : Fin 4) :
    ContDiffOn ℝ ∞ (timeCoeff τ q i) (extChartAt (𝓡 4) q).target := by
  let dt := originalRealScalarJet g τ hτ 1
  have h := (TrivialTensorChartSmoothness.original_smooth_iff_chart ℝ dt).mp
    (original_real_scalar_jet_smooth g τ hτ 1) q (fun _ => i)
  have he : realCoeff dt q (fun _ => i) = timeCoeff τ q i :=
    firstTime_realCoeff g τ hτ q i
  change ContDiffOn ℝ ∞ (realCoeff dt q (fun _ => i)) _ at h
  exact he ▸ h

private theorem timeCutTensor_realCoeff (τ : P → ℝ) (η : ℝ → ℝ) (j : ℕ)
    (q : P) (w : Fin (tensorRank 0 j) → Fin 4) (z : Model 4) :
    realCoeff (timeCutTensor τ η j) q w z =
      iteratedDeriv j η (τ ((extChartAt (𝓡 4) q).symm z)) *
        ∏ i, timeCoeff τ q (w i) z := by
  rfl

set_option maxHeartbeats 1600000 in
private theorem timeCutTensor_chart_smooth (g : SmoothMetric (n := 4) P)
    (τ : P → ℝ) (hτ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (j : ℕ) (q : P)
    (w : Fin (tensorRank 0 j) → Fin 4) :
    ContDiffOn ℝ ∞ (realCoeff (timeCutTensor τ η j) q w) (extChartAt (𝓡 4) q).target := by
  have hηj : ContDiff ℝ ∞ (iteratedDeriv j η) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hη
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact ContDiff.deriv' (by simpa using ih)
  have ht : ContDiffOn ℝ ∞ (fun z => τ ((extChartAt (𝓡 4) q).symm z))
      (extChartAt (𝓡 4) q).target :=
    (hτ.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓡 4) q)).contDiffOn
  rw [show realCoeff (timeCutTensor τ η j) q w = _ from
    funext (timeCutTensor_realCoeff τ η j q w)]
  exact (hηj.comp_contDiffOn ht).mul
    (contDiffOn_prod (fun i _ => timeCoeff_is_smooth g τ hτ q (w i)))

end ActualScalarFamily

open CovariantSobolev in
set_option maxHeartbeats 1600000 in
private theorem time_coeff_product_derivative {a : ℕ}
    (v : Fin 4 → Model 4 → ℝ) (w : Fin a → Fin 4)
    (τ : Model 4 → ℝ) (f : ℝ → ℝ) (z : Model 4)
    (i : Fin 4) (dir : Model 4) (Γ : Fin 4 → Fin 4 → ℝ)
    (hτ : DifferentiableAt ℝ τ z) (hf : DifferentiableAt ℝ f (τ z))
    (hv : ∀ l, DifferentiableAt ℝ (v l) z)
    (htime : fderiv ℝ τ z dir = v i z)
    (hparallel : ∀ l, fderiv ℝ (v l) z dir = ∑ s : Fin 4, Γ s l * v s z) :
    fderiv ℝ (fun x => f (τ x) * ∏ j, v (w j) x) z dir =
      deriv f (τ z) * (v i z * ∏ j, v (w j) z) +
        correction Γ w (fun w' => f (τ z) * ∏ j, v (w' j) z) := by
  classical
  have hτf := (hf.hasDerivAt.hasFDerivAt.comp z hτ.hasFDerivAt)
  have hp := HasFDerivAt.finsetProd (u := Finset.univ)
    (fun j _ => (hv (w j)).hasFDerivAt)
  have hfderiv := DFunLike.congr_fun (hτf.mul hp).fderiv dir
  change fderiv ℝ (fun x => f (τ x) * ∏ j, v (w j) x) z dir = _ at hfderiv
  have hUpdate (j : Fin a) (s : Fin 4) :
      (∏ l, v ((Function.update w j s) l) z) =
        (∏ l ∈ Finset.univ.erase j, v (w l) z) * v s z := by
    have hcomp : (fun l => v ((Function.update w j s) l) z) =
        Function.update (fun l => v (w l) z) j (v s z) := by
      funext l
      by_cases hl : l = j <;> simp [hl]
    rw [hcomp, Finset.prod_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
    exact mul_comm _ _
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, htime, hparallel] at hfderiv
  rw [hfderiv]
  change (f (τ z) * _) + _ = _
  unfold correction
  simp_rw [hUpdate]
  have hc : f (τ z) *
      (∑ j : Fin a, (∏ l ∈ Finset.univ.erase j, v (w l) z) *
        ∑ s : Fin 4, Γ s (w j) * v s z) =
      ∑ j : Fin a, ∑ s : Fin 4, Γ s (w j) *
        (f (τ z) * ((∏ l ∈ Finset.univ.erase j, v (w l) z) * v s z)) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring
  rw [hc]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
private theorem native_cutoff_scalar_step :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let g := S.metricData.metric;
    let τ : P → ℝ := fun q => timeProfile (actualCompletedHeight disk q.val);
    S.GeometryConditions →
    ∀ (n j : ℕ) (q : P) (i : Fin 4)
      (w : Fin (CovariantSobolev.tensorRank 0 j) → Fin 4) (z : Model 4),
      z ∈ (extChartAt (𝓡 4) q).target →
      fderiv ℝ (realCoeff (timeCutTensor τ (cutoffProfile n) j) q w) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i) =
        realCoeff (timeCutTensor τ (cutoffProfile n) (j+1)) q (Fin.cases i w) z +
          correction (fun l s => CovariantSobolev.christoffel g q z l i s) w
            (fun v => realCoeff (timeCutTensor τ (cutoffProfile n) j) q v z) := by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro g τ hGeom n j q i w z hz
  classical
  let η := cutoffProfile n
  let e := extChartAt (𝓡 4) q
  let x := e.symm z
  let dir := EuclideanSpace.basisFun (Fin 4) ℝ i
  let hτ := same_smoothed_time_native G
  by_cases hhigh : (5/4 : ℝ) < actualCompletedHeight disk x.val
  · have hH := (smoothed_native_time_is_parallel_where_high S hGeom x hhigh).1
    let dt : ScalarT (n := 4) (P := P) 1 := originalRealScalarJet g τ hτ 1
    let dt2 : ScalarT (n := 4) (P := P) 2 := originalRealScalarJet g τ hτ 2
    have hnext : dt2 = FirstCovariantTensor.firstTensor ℝ g
        (trivialNativeCovariantDerivative (𝓡 4) ℝ) dt
        (original_real_scalar_jet_smooth g τ hτ 1) := by
      exact OriginalRealHigherJets.smoothJetTensor_succ ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ)
        (originalRealScalarTensor τ) (original_real_scalar_tensor_smooth τ hτ)
        original_real_trivial_covariant_derivative_smooth_on 1
    have hCoeff (l : Fin 4) : realCoeff dt q (fun _ => l) = timeCoeff τ q l :=
      firstTime_realCoeff g τ hτ q l
    have hparallel (l : Fin 4) : fderiv ℝ (timeCoeff τ q l) z dir =
        ∑ s : Fin 4, CovariantSobolev.christoffel g q z s i l * timeCoeff τ q s z := by
      have h := smooth_real_first_chart_formula G g dt (original_real_scalar_jet_smooth g τ hτ 1)
        q i (fun _ => l) z hz
      change fderiv ℝ (realCoeff dt q (fun (_ : Fin 1) => l)) z dir =
        realCoeff (FirstCovariantTensor.firstTensor ℝ g
          (trivialNativeCovariantDerivative (𝓡 4) ℝ) dt
          (original_real_scalar_jet_smooth g τ hτ 1)) q
          (Fin.cases i (fun (_ : Fin 1) => l)) z +
          correction (fun j k => CovariantSobolev.christoffel g q z j i k)
            (fun (_ : Fin 1) => l) (fun v => realCoeff dt q v z) at h
      rw [hCoeff l, ← hnext] at h
      have hzero : realCoeff dt2 q (Fin.cases i (fun (_ : Fin 1) => l)) z = 0 := by
        change dt2 x _ = 0
        rw [show dt2 x = 0 from hH]
        rfl
      rw [hzero, zero_add] at h
      unfold correction at h
      rw [Fin.sum_univ_one] at h
      simpa only [dir, show ∀ s : Fin 4, Function.update (fun (_ : Fin 1) => l) 0 s =
          (fun _ => s) by intro s; funext t; fin_cases t; simp, hCoeff] using h
    have htd := scalarCoordinate_chain q τ z hz (hτ.contMDiffAt.mdifferentiableAt (by simp)) dir
    have htime : fderiv ℝ (τ ∘ e.symm) z dir = timeCoeff τ q i z := by
      rw [nativeChartCoordinateField_inverseChart (𝓡 4) q _ hz] at htd
      exact htd.symm
    have hn : (extChartAt (𝓡 4) q).target ∈ 𝓝 z :=
      (isOpen_extChartAt_target (I := 𝓡 4) q).mem_nhds hz
    have hτChart : DifferentiableAt ℝ (τ ∘ e.symm) z :=
      ((hτ.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓡 4) q)).contDiffOn.contDiffAt hn)
        |>.differentiableAt (by simp)
    have hηj : DifferentiableAt ℝ (iteratedDeriv j η) (τ x) :=
      (cutoffProfile_smooth n).differentiable_iteratedDeriv j
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) (τ x)
    have hv (l : Fin 4) : DifferentiableAt ℝ (timeCoeff τ q l) z :=
      ((timeCoeff_is_smooth g τ hτ q l).contDiffAt hn).differentiableAt (by simp)
    simp_rw [timeCutTensor_realCoeff]
    change fderiv ℝ (fun y => iteratedDeriv j η ((τ ∘ e.symm) y) *
       ∏ l, timeCoeff τ q (w l) y) z dir = _
    rw [time_coeff_product_derivative (timeCoeff τ q) w (τ ∘ e.symm) (iteratedDeriv j η)
      z i dir (fun l s => CovariantSobolev.christoffel g q z l i s) hτChart hηj hv htime hparallel]
    have hProd :
        (∏ l : Fin (CovariantSobolev.tensorRank 0 (j+1)), timeCoeff τ q (Fin.cons (α := fun _ : Fin (CovariantSobolev.tensorRank 0 j + 1) => Fin 4) i w l) z) =
          timeCoeff τ q i z * ∏ l, timeCoeff τ q (w l) z := by
      change (∏ l : Fin (CovariantSobolev.tensorRank 0 j + 1),
        timeCoeff τ q (Fin.cons (α := fun _ : Fin (CovariantSobolev.tensorRank 0 j + 1) => Fin 4) i w l) z) = _
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [iteratedDeriv_succ]
    change _ = deriv (iteratedDeriv j η) (τ (e.symm z)) *
      (∏ l : Fin (CovariantSobolev.tensorRank 0 (j+1)), timeCoeff τ q (Fin.cons (α := fun _ : Fin (CovariantSobolev.tensorRank 0 j + 1) => Fin 4) i w l) z) + _
    rw [hProd]
    rfl
  · have hlow : τ x < 3 / 2 := by
      by_cases h0 : 0 ≤ actualCompletedHeight disk x.val
      · exact lt_of_le_of_lt (timeProfile_le_of_nonneg h0)
          ((le_of_not_gt hhigh).trans_lt (by norm_num))
      · change timeProfile _ < _
        rw [timeProfile_eq_zero ((le_of_not_ge h0).trans (by norm_num))]
        norm_num
    have htime :
        ∀ᶠ y in 𝓝 z, τ (e.symm y) < 3 / 2 := by
      have hC : ContinuousAt (τ ∘ e.symm) z :=
        hτ.continuous.continuousAt.comp ((continuousOn_extChartAt_symm (I := 𝓡 4) q).continuousAt
          ((isOpen_extChartAt_target (I := 𝓡 4) q).mem_nhds hz))
      exact hC.eventually_lt continuousAt_const hlow
    have hsucc :
        realCoeff (timeCutTensor τ η (j+1)) q (Fin.cases i w) z = 0 := by
      rw [timeCutTensor_realCoeff, cutoffProfile_pos_iteratedDeriv_zero (Nat.succ_pos j) hlow,
        zero_mul]
    have hconst (v : Fin (CovariantSobolev.tensorRank 0 j) → Fin 4) :
        realCoeff (timeCutTensor τ η j) q v =ᶠ[𝓝 z] fun _ => if j = 0 then 1 else 0 := by
      filter_upwards [htime] with y hy
      rw [timeCutTensor_realCoeff]
      change iteratedDeriv j (cutoffProfile n) (τ (e.symm y)) *
        (∏ i, timeCoeff τ q (v i) y) = _
      cases j with
      | zero =>
        have hE : IsEmpty (Fin (CovariantSobolev.tensorRank 0 0)) := by
          change IsEmpty (Fin 0)
          infer_instance
        rw [iteratedDeriv_zero, cutoffProfile_eq_one_of_low hy.le, Finset.prod_of_isEmpty, mul_one]
        simp
      | succ j =>
        rw [cutoffProfile_pos_iteratedDeriv_zero (Nat.succ_pos j) hy, zero_mul]
        simp
    have hDf := (hconst w).fderiv_eq (𝕜 := ℝ)
    rw [hDf, fderiv_const_apply, hsucc, zero_add]
    unfold correction
    cases j with
    | zero => simp [CovariantSobolev.tensorRank]
    | succ j =>
      apply Eq.symm
      apply Finset.sum_eq_zero
      intro k hk
      apply Finset.sum_eq_zero
      intro l hl
      have hzCoeff :
          realCoeff (timeCutTensor τ η (j + 1)) q (Function.update w k l) z = 0 := by
        simpa only [Nat.add_one_ne_zero, ite_false] using
          (hconst (Function.update w k l)).eq_of_nhds
      exact mul_eq_zero.mpr (Or.inr hzCoeff)

set_option maxHeartbeats 1600000 in
private theorem cutoffTime_l2_coefficients :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let Z := Model 4;
    let Tan := TangentSpace (𝓡 4) (M := P);
    let g := S.metricData.metric;
    let τ : P → ℝ := fun q => timeProfile (actualCompletedHeight disk q.val);
    S.GeometryConditions →
    (∀ a : P, @Measurable P (Z →L[ℝ] Z) (borel P) (borel (Z →L[ℝ] Z))
      (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan q).symmL ℝ q))) →
    ∀ k : ℕ, ∃ B : ℝ, 1 ≤ B ∧
      ∀ (n : ℕ) (j : Fin (k+1)) (w : Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4),
        let read := fun q => timeCutTensor τ (cutoffProfile n) j.val q
          (fun s => CovariantSobolev.metricFrame g q (w s));
        Measurable read ∧ ∀ q, ‖read q‖ ≤ B := by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro Z Tan g τ hGeom hTan k
  classical
  choose B hB1 hB using cutoffProfile_uniform_iteratedDeriv
  let C := ∑ j : Fin (k+1), B j.val
  have hBC (j : Fin (k+1)) : B j.val ≤ C :=
    Finset.single_le_sum (fun l _ => (zero_le_one.trans (hB1 l.val))) (Finset.mem_univ j)
  refine ⟨C, (hB1 0).trans (hBC 0), ?_⟩
  intro n j w read
  have hτ := same_smoothed_time_native G
  have hD := original_actual_preferred_scalar_differential_coefficients_measurable g hTan τ hτ
  let h (q : P) (i : Fin 4) := mvfderiv (𝓡 4) τ q (CovariantSobolev.metricFrame g q i)
  have hRead : read = fun q => iteratedDeriv j.val (cutoffProfile n) (τ q) *
      ∏ s, h q (w s) := by
    funext q
    exact timeCutTensor_apply _ _ _ _ _
  rw [hRead]
  refine ⟨?_, ?_⟩
  · have hη := (cutoffProfile_smooth n).continuous_iteratedDeriv j.val (by simp)
    exact (hη.measurable.comp hτ.continuous.measurable).mul (Finset.measurable_fun_prod _ (fun s _ => hD.eval))
  · intro q
    by_cases hhigh : (5 / 4 : ℝ) < actualCompletedHeight disk q.val
    · have hpoint := (smoothed_native_time_is_parallel_where_high S hGeom q hhigh).2
      have hunit (i : Fin 4) : ‖h q i‖ ≤ 1 :=
        hpoint _ (le_of_eq (original_preferred_metric_frame_has_native_unit_length g q i))
      rw [norm_mul, norm_prod]
      apply le_trans _ (hBC j)
      have hp : (∏ s, ‖h q (w s)‖) ≤ ∏ _s : Fin (CovariantSobolev.tensorRank 0 j.val), (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun s _ => hunit (w s))
      calc
        ‖iteratedDeriv j.val (cutoffProfile n) (τ q)‖ *
            ∏ s, ‖h q (w s)‖ ≤ B j.val * ∏ _s, 1 :=
          mul_le_mul (hB j.val n (τ q)) hp (by positivity) (zero_le_one.trans (hB1 j.val))
        _ = B j.val := by simp
    · have hlow : τ q < 3 / 2 := by
        by_cases h0 : 0 ≤ actualCompletedHeight disk q.val
        · exact lt_of_le_of_lt (timeProfile_le_of_nonneg h0)
            ((le_of_not_gt hhigh).trans_lt (by norm_num))
        · change timeProfile _ < _
          rw [timeProfile_eq_zero ((le_of_not_ge h0).trans (by norm_num))]
          norm_num
      change ‖iteratedDeriv j.val (cutoffProfile n) (τ q) * ∏ s, h q (w s)‖ ≤ C
      by_cases hj : j.val = 0
      · have hp : (∏ s, h q (w s)) = 1 := by
          have hEmpty : IsEmpty (Fin (CovariantSobolev.tensorRank 0 j.val)) := by
            rw [hj]
            change IsEmpty (Fin 0)
            infer_instance
          exact Finset.prod_of_isEmpty _
        have hj' : iteratedDeriv j.val (cutoffProfile n) (τ q) = 1 := by
          rw [hj, iteratedDeriv_zero, cutoffProfile_eq_one_of_low hlow.le]
        rw [hj', hp, mul_one, norm_one]
        exact (hB1 j.val).trans (hBC j)
      · rw [cutoffProfile_pos_iteratedDeriv_zero (Nat.pos_of_ne_zero hj) hlow, zero_mul, norm_zero]
        exact zero_le_one.trans ((hB1 j.val).trans (hBC j))

set_option maxHeartbeats 1600000 in
private theorem native_adjoint_weak_coefficients_continuous :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    let E := S.bundle;
    let J := S.adjoint;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    let F := ASDAdjoint.AdjointModel;
    let W := ASDAdjoint.Fiber E;
    let b := ASDDomains.coefficientBasis;
    let r := ASDDomains.coefficientDimension;
    let U := fun q => CovariantWeakSobolev.chartDomain (n := 4) F (V := W) q;
    (∀ q : P, IsOpen (U q)) ∧
    (∀ (q : P) (i : Fin 4) (l m : Fin r),
      ContinuousOn (CovariantWeakSobolev.connectionCoefficient F S.nativeAdjoint.val b q i l m) (U q)) ∧
    (∀ (q : P) (i j l : Fin 4),
      ContinuousOn (fun z => CovariantSobolev.christoffel S.metricData.metric q z i j l) (U q)) := by
  intro K disk ν omega S G P E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro F W b r U
  refine ⟨?_, ?_, fun q i j l =>
    (ChartLeviCivita.christoffel_smooth S.metricData.metric q i j l).continuousOn.mono (fun _ hz => hz.1)⟩
  · intro q
    exact (continuousOn_extChartAt_symm (I := 𝓡 4) q).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 4) q) (trivializationAt F W q).open_baseSet
  · intro q i l m
    let e := extChartAt (𝓡 4) q
    let t := trivializationAt F W q
    let V : Set P := e.source ∩ t.baseSet
    let Y := nativeChartCoordinateField (𝓡 4) q (EuclideanSpace.basisFun (Fin 4) ℝ i)
    let s := t.localFrame b m
    have hV : IsOpen V := (isOpen_extChartAt_source (I := 𝓡 4) q).inter t.open_baseSet
    have hY : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x,Y x⟩ : TangentBundle (𝓡 4) P)) V :=
      fun x hx => (LeviCivitaSmooth.coordinateField_smoothAt q _ hx.1).contMDiffWithinAt
    have hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
        (fun x => (⟨x,s x⟩ : TotalSpace F W)) V :=
      (t.contMDiffOn_localFrame_baseSet ∞ b m).mono inter_subset_right
    have hD := AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn E J
      S.reference.val.val S.nativeAdjoint V hV
    have hσ := (hD.contMDiff (σ := s) hs).clm_bundle_apply hY
    have hc := contMDiffOn_localFrameCoeff b hV inter_subset_right hσ l
    have hI : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ e.symm (U q) :=
      (contMDiffOn_extChartAt_symm (I := 𝓡 4) q).mono (fun _ hz => hz.1)
    have hMap : MapsTo e.symm (U q) V :=
      fun z hz => ⟨e.map_target hz.1, hz.2⟩
    have hc' := (hc.comp hI hMap).contDiffOn
    have heq : ∀ x ∈ t.baseSet, CovariantWeakSobolev.frameSection F b q m x = s x := by
      intro x hx
      change t.symm x (b m) = t.localFrame b m x
      rw [t.localFrame_apply_of_mem_baseSet b hx]
      simp only [Trivialization.basisAt, Module.Basis.map_apply,
        Trivialization.linearEquivAt_symm_apply]
      rfl
    apply hc'.continuousOn.congr
    intro z hz
    let x := e.symm z
    have hxV : x ∈ V := hMap hz
    have hx : x ∈ t.baseSet := hz.2
    have hGerm : ∀ᶠ y in 𝓝 x, CovariantWeakSobolev.frameSection F b q m y = s y := by
      filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
      exact heq y hy
    have hsAt := ((hs x hxV).contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)
    have hFAt := hsAt.congr_of_eventuallyEq (hGerm.mono fun y hy =>
      congrArg (fun w : W y => (⟨y,w⟩ : TotalSpace F W)) hy)
    have hDval := S.nativeAdjoint.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hFAt hsAt Filter.univ_mem hGerm
    change b.repr (t ⟨x,S.nativeAdjoint.val (CovariantWeakSobolev.frameSection F b q m)
      x (chartFrame q z i)⟩).2 l =
      (t.localFrameCoeff (𝓡 4) b l x) (S.nativeAdjoint.val s x (Y x))
    have hYval : Y x = chartFrame q z i :=
      nativeChartCoordinateField_inverseChart (𝓡 4) q _ hz.1
    rw [hDval, ← hYval]
    exact (t.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b)
      (s := fun y => S.nativeAdjoint.val s y (Y y)) hx).symm

set_option maxHeartbeats 1600000 in
private theorem cutoff_germs_read_same_scalar_slots :
    ∀ {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk),
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let τ : P → ℝ := fun q => timeProfile (actualCompletedHeight disk q.val);
    ∀ (χ : ℕ → Completion.Ambient disk → ℝ),
      (∀ n e (z : UnitS3 × Completion.PositiveTime),
        χ n (ASDGeometry.openEndMap (d := disk) e z) = cutoffProfile n z.2.val) →
      (∀ n (q : P), actualCompletedHeight disk q.val < 3 / 2 → χ n q.val = 1) →
    ∀ n (q : P), timeCutTensor τ (cutoffProfile n) 0 q Fin.elim0 = χ n q.val ∧
      ∀ c : ℝ, χ n =ᶠ[𝓝 q.val] (fun _ => c) →
        ∀ j : ℕ, 0 < j → timeCutTensor τ (cutoffProfile n) j q = 0 := by
  intro K disk G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro τ χ hProfile hLow n q
  by_cases hhigh : (5/4 : ℝ) < actualCompletedHeight disk q.val
  · obtain ⟨e,z,hz,hv⟩ := original_point_in_high_end G q (5/4) (by norm_num) hhigh
    have ht : τ q = z.2.val := by
      change timeProfile (actualCompletedHeight disk q.val) = z.2.val
      rw [← hv, actualCompletedHeight_openEnd, timeProfile_eq_time hz.le]
    refine ⟨?_, ?_⟩
    · rw [timeCutTensor_zero_order, ht, ← hProfile n e z, hv]
    · intro c hc j hj
      let a := z.2.val / 2
      have ha : 0 < a := half_pos z.2.property
      have hlt : a < z.2.val := half_lt_self z.2.property
      let Z : ℝ → UnitS3 × Completion.PositiveTime :=
        fun t => (z.1, ⟨max a t, lt_of_lt_of_le ha (le_max_left _ _)⟩)
      have hZ : Continuous Z :=
        continuous_const.prodMk ((continuous_const.max continuous_id).subtype_mk _)
      have hZ0 : Z z.2.val = z := Prod.ext rfl (Subtype.ext (max_eq_right hlt.le))
      let F := ASDGeometry.openEndMap (d := disk) e ∘ Z
      have hF : Continuous F := (by
        cases e
        · exact G.innerOpenEnd_openEmbedding.continuous.comp hZ
        · exact G.outerOpenEnd_openEmbedding.continuous.comp hZ)
      have hF0 : F z.2.val = q.val := by
        change ASDGeometry.openEndMap e (Z z.2.val) = q.val
        rw [hZ0,hv]
      have hGerm : cutoffProfile n =ᶠ[𝓝 z.2.val] fun _ => c := by
        have hT : Tendsto F (𝓝 z.2.val) (𝓝 q.val) := hF0 ▸ hF.continuousAt.tendsto
        filter_upwards [hc.comp_tendsto hT, Ioi_mem_nhds hlt] with t hct hta
        change χ n (ASDGeometry.openEndMap (d := disk) e (Z t)) = c at hct
        rw [hProfile n e (Z t), show (Z t).2.val = t from max_eq_right hta.le] at hct
        exact hct
      have hZero : iteratedDeriv j (cutoffProfile n) (τ q) = 0 := by
        rw [ht, hGerm.iteratedDeriv_eq j, iteratedDeriv_const]
        simp [Nat.ne_of_gt hj]
      ext v
      rw [timeCutTensor_apply, hZero, zero_mul]
      rfl
  · have hqLow : actualCompletedHeight disk q.val < 3 / 2 :=
      (le_of_not_gt hhigh).trans_lt (by norm_num)
    have ht : τ q < 3 / 2 := by
      by_cases hP : 0 ≤ actualCompletedHeight disk q.val
      · exact (timeProfile_le_of_nonneg hP).trans_lt hqLow
      · change timeProfile _ < _
        rw [timeProfile_eq_zero ((le_of_not_ge hP).trans (by norm_num))]
        norm_num
    refine ⟨?_, ?_⟩
    · rw [timeCutTensor_zero_order, hLow n q hqLow, cutoffProfile_eq_one_of_low ht.le]
    · intro c hc j hj
      ext v
      rw [timeCutTensor_apply, cutoffProfile_pos_iteratedDeriv_zero hj ht, zero_mul]
      rfl

section WeakCutEnergy

open CovariantSobolev CovariantWeakSobolev

variable {n r p k : ℕ} {P : Type u} [TopologicalSpace P] [MeasurableSpace P]
variable [ChartedSpace (Model n) P] [IsManifold (𝓡 n) ∞ P]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {W : P → Type*} [∀ q, NormedAddCommGroup (W q)] [∀ q, InnerProductSpace ℝ (W q)]
variable [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]
variable [ContMDiffVectorBundle ∞ F W (𝓡 n)]
variable (g : SmoothMetric (n := n) P) (basis : Module.Basis (Fin r) ℝ F)

private theorem real_list_sum_bound (l : List ℝ) (B : ℝ)
    (h : ∀ x ∈ l, ‖x‖ ≤ B) : ‖l.sum‖ ≤ (l.length : ℝ) * B := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    calc
      ‖(x :: rest).sum‖ ≤ ‖x‖ + ‖rest.sum‖ := norm_add_le _ _
      _ ≤ B + (rest.length : ℝ) * B :=
        add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
      _ = ((x :: rest).length : ℝ) * B := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring

set_option maxHeartbeats 1600000 in
private theorem weak_cut_slot_bound
    (α : ScalarFamily (n := n) P k)
    (T : WeakJetFamily (n := n) (V := W) p k) (B : ℝ) (hB : 0 ≤ B)
    (hα : ∀ j (d : Fin (tensorRank 0 j.val) → Fin n) q,
      ‖α j q (fun i => metricFrame g q (d i))‖ ≤ B)
    (j : Fin (k+1)) (q : P) :
    ‖unitRead g basis (weakCutFamily α T j) q‖ ≤
      ((Fintype.card ((Fin (tensorRank p j.val) → Fin n) × Fin r) : ℝ) *
        (2 : ℝ)^j.val * B) * ∑ s : Fin (k+1), ‖unitRead g basis (T s) q‖ := by
  classical
  let R := ∑ s : Fin (k+1), ‖unitRead g basis (T s) q‖
  have hR (s : Fin (k+1)) : ‖unitRead g basis (T s) q‖ ≤ R :=
    Finset.single_le_sum (fun i _ => norm_nonneg (unitRead g basis (T i) q)) (Finset.mem_univ s)
  have hi (a : (Fin (tensorRank p j.val) → Fin n) × Fin r) :
      ‖(unitRead g basis (weakCutFamily α T j) q).ofLp a‖ ≤ (2 : ℝ)^j.val * (B * R) := by
    rw [weakCutFamily, unitRead_sum, List.map_map]
    let L := jetSplits p j.val
    let f := fun s => (unitRead g basis (splitJetTerm α T (j := j) s) q).ofLp a
    have hTerm (s : JetSplit p j.val) : ‖f s‖ ≤ B * R := by
      let left : Fin (k+1) := ⟨s.left,(split_left_le s).trans_lt j.isLt⟩
      let right : Fin (k+1) := ⟨s.right,(split_right_le s).trans_lt j.isLt⟩
      change ‖(unitRead g basis (mixedTensor s.slots (α left) (T right)) q).ofLp
        (a.1,a.2)‖ ≤ _
      rw [unitRead_mixed, norm_mul]
      exact mul_le_mul (hα left _ q)
        ((PiLp.norm_apply_le (unitRead g basis (T right) q) _).trans (hR right))
        (norm_nonneg _) hB
    have hsum := real_list_sum_bound (L.map f) (B * R) (by
      intro x hx
      obtain ⟨s,_,rfl⟩ := List.mem_map.1 hx
      exact hTerm s)
    change ‖(L.map f).sum‖ ≤ _
    simpa only [L,List.length_map,jetSplits_length,Nat.cast_pow,Nat.cast_ofNat] using hsum
  have h := EuclideanSpace.norm_le_card_of_coords (unitRead g basis (weakCutFamily α T j) q) _ hi
  simpa only [mul_assoc,R] using h

set_option maxHeartbeats 1600000 in
private theorem weak_cut_slot_memLp {μ : Measure P}
    (α : ScalarFamily (n := n) P k)
    (T : WeakJetFamily (n := n) (V := W) p k) (B : ℝ) (hB : 0 ≤ B)
    (hα : ∀ j (d : Fin (tensorRank 0 j.val) → Fin n),
        let f := fun q => α j q (fun i => metricFrame g q (d i));
        Measurable f ∧ ∀ q, ‖f q‖ ≤ B)
    (hT : ∀ j, MemLp (unitRead g basis (T j)) 2 μ) (j : Fin (k+1)) :
    MemLp (unitRead g basis (weakCutFamily α T j)) 2 μ := by
  classical
  let M : P → ℝ := fun q => ∑ s : Fin (k+1), ‖unitRead g basis (T s) q‖
  have hM : MemLp M 2 μ := by
    simpa only [M, Finset.sum_apply] using
      (memLp_finsetSum Finset.univ (fun i _ => (hT i).norm))
  let C : ℝ := (Fintype.card ((Fin (tensorRank p j.val) → Fin n) × Fin r) : ℝ) *
    (2 : ℝ)^j.val * B
  refine hM.of_le_mul (c := C) ?_ (Filter.Eventually.of_forall fun q =>
    (weak_cut_slot_bound g basis α T B hB (fun i d => (hα i d).2) j q).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)))
  apply slot_aestrong_from_read
  intro a
  have hterms (s : JetSplit p j.val) :
      AEStronglyMeasurable (fun q => (unitRead g basis (splitJetTerm α T (j := j) s) q).ofLp a) μ := by
    let left : Fin (k+1) := ⟨s.left,(split_left_le s).trans_lt j.isLt⟩
    let right : Fin (k+1) := ⟨s.right,(split_right_le s).trans_lt j.isLt⟩
    let w₁ := fun i => a.1 (s.slots (.inl i))
    let w₂ := fun i => a.1 (s.slots (.inr i))
    have hread : AEStronglyMeasurable
        (fun q => (unitRead g basis (T right) q).ofLp (w₂,a.2)) μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (w₂,a.2)).continuous.comp_aestronglyMeasurable
        (hT right).aestronglyMeasurable
    have hm := (hα left w₁).1.aestronglyMeasurable.mul hread
    exact hm.congr (Filter.Eventually.of_forall fun q =>
      (unitRead_mixed g basis s.slots (α left) (T right) q a.1 a.2).symm)
  have hList (L : List (JetSplit p j.val)) :
      AEStronglyMeasurable
        (fun q => (L.map fun s => (unitRead g basis (splitJetTerm α T (j := j) s) q).ofLp a).sum) μ := by
    induction L with
    | nil => exact aestronglyMeasurable_const
    | cons s L ih => exact (hterms s).add ih
  exact (hList (jetSplits p j.val)).congr (Filter.Eventually.of_forall fun q => by
    symm
    dsimp only
    rw [weakCutFamily, unitRead_sum, List.map_map]
    rfl)

end WeakCutEnergy

set_option maxHeartbeats 4500000 in
theorem the_same_original_adjoint_weak_jets_cut_to_actual_compact_supports :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace M := borel M;
  let Q := Completion.Ambient disk;
  let g := S.metricData.metric;
  let μ := S.measure;
  let D := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Band := fun (e : Bool) (m : ℕ) => em e '' {z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime |
    z.2.val ∈ Set.Icc ((3 / 2 : ℝ) + m) (3 + m)};
  let Tail := fun n : ℕ => {q : M | ∃ (e : Bool) (m : ℕ), n ≤ m ∧ q.val ∈ Band e m};
  let cut := fun t : ℝ => Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2));
  let bodyProf := fun t : ℝ => Real.cos ((Real.pi / 2) * Real.smoothTransition (t - 2));
  let step := fun t : ℝ => Real.smoothTransition (2 * (t - 3 / 2));
  S.GeometryConditions →
  let FrameZ := Model 4;
  let FrameTan := TangentSpace (𝓡 4) (M := M);
  let FiberMap := F →L[ℝ] F;
  let TangentMap := FrameZ →L[ℝ] FrameZ;
  (∀ a : M,
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan a).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan q).symmL ℝ q))) →
  ∃ (body : Q → ℝ) (strip : Bool → ℕ → Q → ℝ) (χ : ℕ → Q → ℝ),
    (∀ e (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime), body (em e z) = bodyProf z.2.val) ∧
    (∀ e m (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime), strip e m (em e z) =
      cut z.2.val ^ 2 * (step (z.2.val - m) - step (z.2.val - (m + 1 : ℕ)))) ∧
    (∀ e m q, q ∉ Band e m → strip e m q = 0) ∧
    (∀ n q, χ n q = body q ^ 2 + (∑ m ∈ Finset.range n, strip false m q) +
      (∑ m ∈ Finset.range n, strip true m q)) ∧
    (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
      ASDDomains.OrbifoldScalar E S.atlas (fun q : M => χ n q.val) ∧
      (∀ q, 0 ≤ χ n q ∧ χ n q ≤ 1) ∧ MeasurableSet (Tail n)) ∧
    (∀ q : M, ∀ᶠ n in atTop, q ∉ Tail n) ∧
    ∀ (p k : ℕ),
      let Weak := CovariantWeakSobolev.WeakJetWitness (n := 4) (V := W)
        F g D.val b μ (fun _ => 1) p k;
      let eval := fun (T : Weak) (j : Fin (k+1)) (q : M) =>
        CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (T.val j) q;
      let jet := CovariantWeakSobolev.weakJetLpMap (n := 4) (V := W)
        F g D.val b μ (fun _ => 1) p k;
      ∃ C : ℝ, 0 < C ∧
        ∀ T : Weak, ∃ Tn : ℕ → Weak,
          (∀ n q, (Tn n).val 0 q = χ n q.val • T.val 0 q) ∧
          (∀ n j q, q.val ∉ tsupport (χ n) → (Tn n).val j q = 0) ∧
          (∀ n j q, q ∉ Tail n → (Tn n).val j q = T.val j q) ∧
          (∀ n j q, ‖eval (Tn n) j q - eval T j q‖ ≤ C * ∑ i : Fin (k+1), ‖eval T i q‖) ∧
          Tendsto (fun n => jet (Tn n)) atTop (𝓝 (jet T))

 := by
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  intro J F W
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace M := borel M
  intro Q g μ D b em Band Tail cut bodyProf step hGeom FrameZ FrameTan FiberMap TangentMap hFrames
  classical
  obtain ⟨body,strip,χ,hBody,hStrip,hVan,hRead,hOrb,hFinite,hGerm,hProfile,hLow⟩ :=
    original_cutoff_family S hGeom
  refine ⟨body,strip,χ,hBody,hStrip,hVan,(fun n q => by simpa only [add_assoc] using hRead n q),
    hOrb,hFinite,?_⟩
  intro p k Weak eval jet
  have hTan a := (hFrames a).2.2.2
  obtain ⟨B,hB,hReadB⟩ := cutoffTime_l2_coefficients S hGeom hTan k
  let τ : M → ℝ := fun q => timeProfile (actualCompletedHeight disk q.val)
  let α (n : ℕ) : ScalarFamily (n := 4) M k := fun j => timeCutTensor τ (cutoffProfile n) j.val
  let dim := ASDDomains.coefficientDimension
  let slotConstant (j : Fin (k+1)) :=
    (Fintype.card ((Fin (CovariantSobolev.tensorRank p j.val) → Fin 4) × Fin dim) : ℝ) *
      (2 : ℝ)^j.val * B
  let C := 1 + ∑ j, slotConstant j
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hC₀ (j : Fin (k+1)) : 0 ≤ slotConstant j := by
    dsimp only [slotConstant]
    positivity
  have hCpos : 0 < C := by
    have hsum : 0 ≤ ∑ j, slotConstant j := Finset.sum_nonneg (fun j _ => hC₀ j)
    dsimp only [C]
    linarith
  have hC (j : Fin (k+1)) : slotConstant j + 1 ≤ C := by
    have hsum := Finset.single_le_sum (fun s _ => hC₀ s) (Finset.mem_univ j)
    dsimp only [C]
    linarith
  have hSlot := cutoff_germs_read_same_scalar_slots G χ hProfile
    (fun n q hq => (hLow n q hq).eq_of_nhds)
  obtain ⟨hOpen,hConnection,hGamma⟩ := native_adjoint_weak_coefficients_continuous S
  refine ⟨C,hCpos,?_⟩
  intro T
  have hOld (j : Fin (k+1)) : MemLp (unitRead g b (T.val j)) 2 μ :=
    T.property.2.2 j
  have hNew (n : ℕ) (j : Fin (k+1)) :
      MemLp (unitRead g b (weakCutFamily (α n) T.val j)) 2 μ :=
    weak_cut_slot_memLp g b (α n) T.val B hB₀ (hReadB n) hOld j
  have hAlphaChart (n : ℕ) (j : Fin (k+1)) (q : M)
      (w : Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4) :
      ContDiffOn ℝ ∞ (realCoeff (α n j) q w)
        (CovariantWeakSobolev.chartDomain (n := 4) F (V := W) q) :=
    (timeCutTensor_chart_smooth g τ (same_smoothed_time_native G) (cutoffProfile n)
      (cutoffProfile_smooth n) j.val q w).mono (fun _ hz => hz.1)
  have hBaseLocal (n : ℕ) (q : M) (w : Fin p → Fin 4) (l : Fin dim) :
      CovariantWeakSobolev.LocallyL2 (CovariantWeakSobolev.chartDomain (n := 4) F (V := W) q)
        (CovariantWeakSobolev.tensorCoefficient F b (weakCutFamily (α n) T.val 0) q w l) := by
    rw [weakCutFamily_initial_tensor]
    apply localL2_congr (fun z hz => tensorCoefficient_mixed b _ _ _ q w l z hz)
    change LocalL2 _ (fun z =>
      realCoeff (α n 0) q (fun i => w ((splitStart p).slots (.inl i))) z *
        CovariantWeakSobolev.tensorCoefficient F b (T.val 0) q w l z)
    exact continuous_times_localL2 (hAlphaChart n 0 q _).continuousOn (T.property.1 q w l)
  let Tn (n : ℕ) : Weak := ⟨weakCutFamily (α n) T.val,
    hBaseLocal n,
    weak_cut_each_successor g D.val b hOpen hConnection hGamma (α n) T.val (hAlphaChart n)
      (fun j q i w z hz => native_cutoff_scalar_step S hGeom n j.val q i w z hz.1) T.property.2.1,
    hNew n⟩
  have h0 (n : ℕ) (q : M) : (Tn n).val 0 q = χ n q.val • T.val 0 q := by
    change weakCutFamily (α n) T.val 0 q = _
    exact (weakCutFamily_zero (α n) T.val q).trans
      (congrArg (fun c : ℝ => c • T.val 0 q) (hSlot n q).1)
  have hconst (n : ℕ) (j : Fin (k+1)) (q : M) (c : ℝ)
      (hc : χ n =ᶠ[𝓝 q.val] fun _ => c) :
      (Tn n).val j q = c • T.val j q := by
    apply weakCutFamily_constant_scalar (α n) T.val q c ((hSlot n q).1.trans hc.eq_of_nhds)
      (fun s hs => (hSlot n q).2 c hc s.val hs) j
  have hSupp (n : ℕ) (j : Fin (k+1)) (q : M) (hq : q.val ∉ tsupport (χ n)) :
      (Tn n).val j q = 0 := by
    have hZero : χ n =ᶠ[𝓝 q.val] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport (χ n)).isOpen_compl.mem_nhds hq] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    apply ContinuousMultilinearMap.ext
    intro v
    have h := congrArg (fun m : ContinuousMultilinearMap ℝ
      (fun _ : Fin (CovariantSobolev.tensorRank p j.val) => TangentSpace (𝓡 4) q) (W q) =>
      m v) (hconst n j q 0 hZero)
    simpa only [smul_apply,zero_smul,zero_apply] using h
  have hSame (n : ℕ) (j : Fin (k+1)) (q : M) (hq : q ∉ Tail n) :
      (Tn n).val j q = T.val j q := by
    apply ContinuousMultilinearMap.ext
    intro v
    have h := congrArg (fun m : ContinuousMultilinearMap ℝ
      (fun _ : Fin (CovariantSobolev.tensorRank p j.val) => TangentSpace (𝓡 4) q) (W q) =>
      m v) (hconst n j q 1 (hGerm n q hq))
    simpa only [smul_apply,one_smul] using h
  have hDiff (n : ℕ) (j : Fin (k+1)) (q : M) :
      ‖eval (Tn n) j q - eval T j q‖ ≤ C * ∑ s, ‖eval T s q‖ := by
    let R := ∑ s, ‖eval T s q‖
    have hR : 0 ≤ R := Finset.sum_nonneg (fun s _ => norm_nonneg _)
    have hJ := Finset.single_le_sum (fun s _ => norm_nonneg (eval T s q)) (Finset.mem_univ j)
    have hNew' : ‖eval (Tn n) j q‖ ≤ slotConstant j * R :=
      weak_cut_slot_bound g b (α n) T.val B hB₀
        (fun s w => (hReadB n s w).2) j q
    calc
      _ ≤ ‖eval (Tn n) j q‖ + ‖eval T j q‖ := norm_sub_le _ _
      _ ≤ slotConstant j * R + R := add_le_add hNew' hJ
      _ = (slotConstant j + 1) * R := by ring
      _ ≤ C * R := mul_le_mul_of_nonneg_right (hC j) hR
  have hEq (j : Fin (k+1)) (q : M) : ∀ᶠ n in atTop, eval (Tn n) j q = eval T j q := by
    filter_upwards [hFinite q] with n hq
    change CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) ((Tn n).val j) q =
      CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (T.val j) q
    unfold CovariantWeakSobolev.weightedTensor
    apply congrArg (WithLp.toLp 2)
    funext a
    rw [hSame n j q hq]
  refine ⟨Tn,h0,hSupp,hSame,hDiff,?_⟩
  exact finite_slots_dominated_limit (fun n j => eval (Tn n) j) (eval T)
    hNew hOld C hCpos.le hDiff hEq

end KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports
