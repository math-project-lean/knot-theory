import Lean
import Lean.Util.CollectAxioms
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyCutCompletesInItsTrueZeroOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFiberRead
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Pro002Resume.ProductL2Profile

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalBodyTemporalSobolevTraceAuthoring

private theorem ordered_pointwise_increment_le
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (f df : ℝ → H) {entry s t : ℝ} (hs : entry < s) (hst : s ≤ t)
    (hDer : ∀ u, entry < u → HasDerivAt f (df u) u)
    (hCont : ContinuousOn df (Ioi entry))
    (hEnergy : Integrable (fun u => ‖df u‖ ^ 2) ((volume : Measure ℝ).restrict (Ioi entry))) :
    ‖f t - f s‖ ^ 2 ≤ (t - s) *
      ∫ u in Ioi entry, ‖df u‖ ^ 2 := by
  let η := (volume : Measure ℝ).restrict (Ioc s t)
  have hST : Ioc s t ⊆ Ioi entry := fun _ hu => hs.trans hu.1
  have hST' : uIcc s t ⊆ Ioi entry := by
    rw [uIcc_of_le hst]
    exact fun u hu => hs.trans_le hu.1
  have hContI : ContinuousOn df (uIcc s t) := hCont.mono hST'
  have hDF : IntervalIntegrable df volume s t := hContI.intervalIntegrable
  have hdInt : Integrable df η := by
    simpa only [η, uIoc_of_le hst, IntegrableOn] using hDF.1
  have hsqInt : Integrable (fun u => ‖df u‖ ^ 2) η :=
    hEnergy.mono_measure (Measure.restrict_mono hST le_rfl)
  have hNormLp : MemLp (fun u => ‖df u‖) 2 η := by
    apply (memLp_two_iff_integrable_sq_norm hdInt.aestronglyMeasurable.norm).mpr
    apply hsqInt.congr
    filter_upwards with u
    rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hηfin : η Set.univ < ⊤ := by
    simp [η, Measure.restrict_apply, Real.volume_Ioc]
  letI : IsFiniteMeasure η := ⟨hηfin⟩
  have hOneLp : MemLp (fun _ : ℝ => (1 : ℝ)) 2 η := memLp_const _
  have hHolder :
      (∫ u, ‖df u‖ ∂η) ≤
        Real.sqrt (∫ u, ‖df u‖ ^ 2 ∂η) * Real.sqrt (∫ _, (1 : ℝ) ∂η) := by
    have hNormLp' : MemLp (fun u => ‖df u‖) (ENNReal.ofReal (2 : ℝ)) η := by simpa using hNormLp
    have hOneLp' : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) η := by simpa using hOneLp
    simpa only [Real.rpow_two, one_pow, mul_one, ← Real.sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Eventually.of_forall fun u => norm_nonneg (df u))
        (Eventually.of_forall fun _ => zero_le_one) hNormLp' hOneLp'
  have hLen : (∫ _, (1 : ℝ) ∂η) = t - s := by
    change (∫ _ in Ioc s t, (1 : ℝ)) = t - s
    rw [← intervalIntegral.integral_of_le hst]
    simp
  have hFund : (∫ u, df u ∂η) = f t - f s := by
    change (∫ u in Ioc s t, df u) = f t - f s
    rw [← intervalIntegral.integral_of_le hst]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hDer u (hST' hu)) hDF
  have hBound := (norm_integral_le_integral_norm (μ := η) df).trans hHolder
  rw [hFund, hLen] at hBound
  have hSq := pow_le_pow_left₀ (norm_nonneg (f t - f s)) hBound 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (sub_nonneg.mpr hst)] at hSq
  rw [mul_comm] at hSq
  refine hSq.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hst))
  exact setIntegral_mono_set hEnergy (Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall hST)

/-- Uniform in both evaluation times. The integrability is along a single actual
axial line and will be provided almost everywhere by original product Fubini. -/
theorem pointwise_increment_squared_le_tail_energy
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (f df : ℝ → H) {entry s t : ℝ} (hs : entry < s) (ht : entry < t)
    (hDer : ∀ u, entry < u → HasDerivAt f (df u) u)
    (hCont : ContinuousOn df (Ioi entry))
    (hEnergy : Integrable (fun u => ‖df u‖ ^ 2) ((volume : Measure ℝ).restrict (Ioi entry))) :
    ‖f t - f s‖ ^ 2 ≤ |t - s| *
      ∫ u in Ioi entry, ‖df u‖ ^ 2 := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact ordered_pointwise_increment_le f df hs hst hDer hCont hEnergy
  · rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub, norm_sub_rev]
    exact ordered_pointwise_increment_le f df ht hts hDer hCont hEnergy

end KnotHolonomy.ProofExecution20261113.OriginalBodyTemporalSobolevTraceAuthoring



namespace KnotHolonomy.ProofExecution20261113.OriginalBodyTemporalSobolevTraceAuthoring

open Pro002Resume.ProductL2Profile

/-- qEnergy is the exact pointwise-in-space temporal L² energy, obtained
from the product class of the actual derivative, not from pointwise uniform bounds. -/
private def qEnergy {Y E : Type*} [NormedAddCommGroup E]
    (entry : ℝ) (df : ℝ → Y → E) (y : Y) : ℝ :=
  ∫ t in Ioi entry, ‖df t y‖ ^ 2

private theorem nearTail_has_full_measure_seed (entry : ℝ) {P : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi entry), P t) :
    ∃ t, entry < t ∧ P t := by
  let τ : Measure ℝ := volume.restrict (Ioi entry)
  have hτ : τ ≠ 0 := by
    intro e
    have hVal := congrArg (fun m : Measure ℝ => m (Ioc (entry+1) (entry+2))) e
    have hsub : Ioc (entry+1) (entry+2) ⊆ Ioi entry := by
      intro x hx
      exact (show entry < entry+1 by linarith).trans hx.1
    simp [τ, Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left hsub,
      Real.volume_Ioc] at hVal
  have ht : ∀ᵐ t ∂τ, t ∈ Ioi entry := ae_restrict_mem measurableSet_Ioi
  by_contra he
  have hn : ∀ᵐ t ∂τ, False := (ht.and h).mono (fun t ht' => he ⟨t,ht'.1,ht'.2⟩)
  have hz : τ univ = 0 := by simpa [ae_iff] using hn
  exact hτ (Measure.measure_univ_eq_zero.mp hz)

/-- One true joint L² derivative and one joint L² value give their actual
spatial L² class for every time in the open physical half-cylinder. -/
theorem all_axial_slices_have_same_native_L2_of_true_product_jets
    {Y E : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (entry : ℝ) (f df : ℝ → Y → E)
    (hf : MemLp (fun p : Y × ℝ => f p.2 p.1) 2 (μ.prod (volume.restrict (Ioi entry))))
    (hd : MemLp (fun p : Y × ℝ => df p.2 p.1) 2 (μ.prod (volume.restrict (Ioi entry))))
    (hMeas : ∀ t, entry < t → AEStronglyMeasurable (f t) μ)
    (hDer : ∀ t, entry < t → ∀ y, HasDerivAt (fun r => f r y) (df t y) t)
    (hCont : ∀ y, ContinuousOn (fun t => df t y) (Ioi entry)) :
    ∃ hLp : ∀ t, entry < t → MemLp (f t) 2 μ,
      ∀ (s t : ℝ) (hs : entry < s) (ht : entry < t),
        ‖(hLp t ht).toLp (f t) - (hLp s hs).toLp (f s)‖ ^ 2 ≤
          |t-s| * ∫ y, qEnergy entry df y ∂μ := by
  let τ : Measure ℝ := volume.restrict (Ioi entry)
  let en := qEnergy entry df
  have hsq : Integrable (fun p : Y × ℝ => ‖df p.2 p.1‖ ^ 2) (μ.prod τ) :=
    hd.norm.integrable_sq
  have hEN : Integrable en μ := hsq.integral_prod_left
  have hLine : ∀ᵐ y ∂μ, Integrable (fun t => ‖df t y‖ ^ 2) τ :=
    hsq.prod_right_ae
  obtain ⟨s, hs, hsLp⟩ := nearTail_has_full_measure_seed entry
    (Pro002Resume.ProductL2Slices.literal_product_L2_has_boundary_slices hf).1
  have hPoint (a b : ℝ) (ha : entry < a) (hb : entry < b) :
      ∀ᵐ y ∂μ, ‖f b y - f a y‖ ^ 2 ≤ |b - a| * en y := by
    filter_upwards [hLine] with y hy
    exact pointwise_increment_squared_le_tail_energy
      (fun r => f r y) (fun r => df r y) ha hb
      (fun r hr => hDer r hr y) (hCont y) hy
  have hLp (t : ℝ) (ht : entry < t) : MemLp (f t) 2 μ := by
    have hMe := (hMeas t ht).sub (hMeas s hs)
    have hGap : MemLp (fun y => f t y - f s y) 2 μ := by
      apply (memLp_two_iff_integrable_sq_norm hMe).mpr
      refine (hEN.const_mul |t-s|).mono' (hMe.norm.pow 2) ?_
      filter_upwards [hPoint s t hs ht] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hy
    exact MemLp.ae_eq (Eventually.of_forall fun y => sub_add_cancel (f t y) (f s y)) (hGap.add hsLp)
  refine ⟨hLp,?_⟩
  intro a b ha hb
  rw [← MemLp.toLp_sub, toLp_norm_sq]
  rw [← integral_const_mul]
  exact integral_mono_ae (((hLp b hb).sub (hLp a ha)).norm.integrable_sq)
    (hEN.const_mul |b-a|) (hPoint a b ha hb)

end KnotHolonomy.ProofExecution20261113.OriginalBodyTemporalSobolevTraceAuthoring

namespace KnotHolonomy.ProofExecution20261113.OriginalBodyTemporalSobolevTraceAuthoring
open Pro002Resume.ProductL2Profile

/-- A pointwise remainder whose coefficient is the physical time-two energy,
and whose scalar sign uses t-s. On the lower side of s the same estimate
uses the unordered real interval. -/
private theorem axial_pointwise_taylor_remainder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f df ddf : ℝ → E) {entry s t : ℝ} (hs : entry < s) (ht : entry < t)
    (hF : ∀ u, entry < u → HasDerivAt f (df u) u)
    (hD : ∀ u, entry < u → HasDerivAt df (ddf u) u)
    (hC : ContinuousOn ddf (Ioi entry))
    (hE : Integrable (fun u => ‖ddf u‖ ^ 2) ((volume : Measure ℝ).restrict (Ioi entry))) :
    ‖f t - f s - (t - s) • df s‖ ^ 2 ≤ |t-s| ^ 3 *
      ∫ u in Ioi entry, ‖ddf u‖ ^ 2 := by
  let energy := ∫ u in Ioi entry, ‖ddf u‖ ^ 2
  have he : 0 ≤ energy := integral_nonneg fun _ => sq_nonneg _
  have hSub : uIcc s t ⊆ Ioi entry := by
    rw [uIcc]
    intro u hu
    exact (lt_min hs ht).trans_le hu.1
  let F (u : ℝ) := f u - (u - s) • df s
  have hFD (u : ℝ) (hu : u ∈ uIcc s t) :
      HasDerivWithinAt F (df u - df s) (uIcc s t) u := by
    have hu' : entry < u := hSub hu
    have hLin : HasDerivAt (fun x : ℝ => (x - s) • df s) (df s) u := by
      simpa only [one_smul] using ((hasDerivAt_id' u).sub_const s).smul_const (df s)
    exact ((hF u hu').fun_sub hLin).hasDerivWithinAt
  have hLocal (u : ℝ) (hu : u ∈ uIcc s t) :
      ‖df u - df s‖ ≤ Real.sqrt (|t-s| * energy) := by
    have h0 := pointwise_increment_squared_le_tail_energy df ddf hs (hSub hu) hD hC hE
    have h1 := h0.trans (mul_le_mul_of_nonneg_right (abs_sub_left_of_mem_uIcc hu) he)
    have h2 := Real.sq_sqrt (mul_nonneg (abs_nonneg (t-s)) he)
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (h1.trans_eq h2.symm)
  have hMv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hFD hLocal (convex_uIcc s t) left_mem_uIcc right_mem_uIcc
  have hNorm : ‖f t - f s - (t - s) • df s‖ ≤ Real.sqrt (|t-s| * energy) * |t-s| := by
    simpa only [F, sub_self, zero_smul, sub_zero, sub_right_comm, Real.norm_eq_abs] using hMv
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (abs_nonneg (t-s)) he)] at hSq
  convert hSq using 1
  ring

/-- True cubic square-remainder in the same spatial Hilbert L² carrier. -/
theorem actual_native_axial_L2_taylor_remainder
    {Y E : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (entry : ℝ) (f df ddf : ℝ → Y → E)
    (hDD : MemLp (fun p : Y × ℝ => ddf p.2 p.1) 2 (μ.prod (volume.restrict (Ioi entry))))
    (hF : ∀ u, entry < u → ∀ y, HasDerivAt (fun r => f r y) (df u y) u)
    (hDF : ∀ u, entry < u → ∀ y, HasDerivAt (fun r => df r y) (ddf u y) u)
    (hCont : ∀ y, ContinuousOn (fun r => ddf r y) (Ioi entry))
    {s t : ℝ} (hs : entry < s) (ht : entry < t)
    (hLs : MemLp (f s) 2 μ) (hLt : MemLp (f t) 2 μ) (hLDs : MemLp (df s) 2 μ) :
    ‖hLt.toLp (f t) - hLs.toLp (f s) - (t-s) • hLDs.toLp (df s)‖ ^ 2 ≤
      |t-s| ^ 3 * ∫ y, qEnergy entry ddf y ∂μ := by
  have hsq : Integrable (fun p : Y × ℝ => ‖ddf p.2 p.1‖ ^ 2)
      (μ.prod ((volume : Measure ℝ).restrict (Ioi entry))) := hDD.norm.integrable_sq
  have hEN : Integrable (qEnergy entry ddf) μ := hsq.integral_prod_left
  have hpoint : ∀ᵐ y ∂μ, ‖f t y - f s y - (t-s) • df s y‖ ^ 2 ≤
      |t-s| ^ 3 * qEnergy entry ddf y := by
    filter_upwards [hsq.prod_right_ae] with y hy
    exact axial_pointwise_taylor_remainder (fun r => f r y) (fun r => df r y) (fun r => ddf r y)
      hs ht (fun u hu => hF u hu y) (fun u hu => hDF u hu y) (hCont y) hy
  let R (y : Y) := f t y - f s y - (t-s) • df s y
  have hR : MemLp R 2 μ := (hLt.sub hLs).sub (hLDs.const_smul (t-s))
  have hto : hR.toLp R = hLt.toLp (f t) - hLs.toLp (f s) - (t-s) • hLDs.toLp (df s) := by
    change ((hLt.sub hLs).sub (hLDs.const_smul (t-s))).toLp
      ((f t - f s) - (t-s) • df s) = _
    rw [MemLp.toLp_sub (hLt.sub hLs) (hLDs.const_smul (t-s)),
      MemLp.toLp_sub hLt hLs, MemLp.toLp_const_smul (t-s) hLDs]
  rw [← hto, toLp_norm_sq, ← integral_const_mul]
  exact integral_mono_ae hR.norm.integrable_sq (hEN.const_mul _) hpoint

end KnotHolonomy.ProofExecution20261113.OriginalBodyTemporalSobolevTraceAuthoring


namespace KnotHolonomy.ProofExecution20261113.OriginalBodyTemporalSobolevTraceAuthoring

/-- Continuous right endpoint of an actual 1/2-Hölder Hilbert (or Banach)
curve, extended constantly to the left. No evaluation of the geometric
profile at the endpoint is used. -/
theorem continuous_const_extension_of_axial_energy
    {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    (entry : ℝ) (F : ℝ → H) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ s t, entry < s → entry < t → ‖F t - F s‖ ^ 2 ≤ |t-s| * C) :
    ∃ G : ℝ → H, Continuous G ∧ (∀ t, entry < t → G t = F t) ∧
      ∀ t, t ≤ entry → G t = G entry := by
  let r (n : ℕ) : ℝ := entry + 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hr (n : ℕ) : entry < r n := lt_add_of_pos_right _ (one_div_pos.mpr (hpos n))
  have hn0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hr0 : Tendsto r atTop (𝓝 entry) := by
    simpa only [r, add_zero] using tendsto_const_nhds.add hn0
  have hSQ (s t : ℝ) (hs : entry < s) (ht : entry < t) :
      ‖F t - F s‖ ≤ Real.sqrt (|t-s| * C) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg (abs_nonneg _) hC)]
    exact h s t hs ht
  let b (n : ℕ) := Real.sqrt (C * (1 / ((n : ℝ) + 1)))
  have hb0 : Tendsto b atTop (𝓝 0) := by
    simpa only [b, Function.comp_def, mul_zero, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (C * 0)).comp (hn0.const_mul C)
  have hseq : CauchySeq (fun n : ℕ => F (r n)) := by
    refine cauchySeq_of_le_tendsto_0' b ?_ hb0
    intro n m hnm
    have hm : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have hOrd : r m ≤ r n := by
      dsimp only [r]
      exact add_le_add (le_refl entry) (one_div_le_one_div_of_le (hpos n) (by linarith [hm]))
    rw [dist_comm,dist_eq_norm]
    refine (hSQ (r n) (r m) (hr n) (hr m)).trans (Real.sqrt_le_sqrt ?_)
    rw [abs_of_nonpos (sub_nonpos.mpr hOrd), neg_sub, mul_comm]
    exact mul_le_mul_of_nonneg_left (by
      change r n - r m ≤ 1 / ((n : ℝ) + 1)
      dsimp only [r]
      linarith [one_div_pos.mpr (hpos m)]) hC
  obtain ⟨lim,hlim⟩ := cauchySeq_tendsto_of_complete hseq
  have hLimSq (s : ℝ) (hs : entry < s) : ‖F s - lim‖ ^ 2 ≤ (s-entry)*C := by
    have hConst : Tendsto (fun _ : ℕ => F s) atTop (𝓝 (F s)) := tendsto_const_nhds
    have hLeft : Tendsto (fun n => ‖F s - F (r n)‖ ^ 2) atTop (𝓝 (‖F s - lim‖ ^ 2)) :=
      ((hConst.sub hlim).norm.pow 2)
    have hRight : Tendsto (fun n => |s-r n| * C) atTop (𝓝 ((s-entry)*C)) := by
      have hConst : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
      simpa only [abs_of_pos (sub_pos.mpr hs)] using ((hConst.sub hr0).abs.mul_const C)
    exact le_of_tendsto_of_tendsto hLeft hRight (Eventually.of_forall fun n => h (r n) s (hr n) hs)
  let G (t : ℝ) := if entry < t then F t else lim
  have hGl (t : ℝ) (hl : t ≤ entry) : G t = lim := ite_eq_right (not_lt.mpr hl)
  have hGr (t : ℝ) (hr : entry < t) : G t = F t := ite_eq_left hr
  have hOrd (s t : ℝ) (hst : s ≤ t) : ‖G t - G s‖ ^ 2 ≤ |t-s| * C := by
    by_cases hs : entry < s
    · have ht : entry < t := hs.trans_le hst
      rw [hGr s hs,hGr t ht]
      exact h s t hs ht
    have hs' : s ≤ entry := le_of_not_gt hs
    by_cases ht : entry < t
    · rw [hGl s hs', hGr t ht, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact (hLimSq t ht).trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hs' t) hC)
    rw [hGl s hs',hGl t (le_of_not_gt ht), sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (abs_nonneg _) hC
  have hAll (s t : ℝ) : ‖G t - G s‖ ^ 2 ≤ |t-s| * C := by
    rcases le_total s t with hst | hts
    · exact hOrd s t hst
    simpa only [norm_sub_rev (G s) (G t), abs_sub_comm s t] using hOrd t s hts
  refine ⟨G, ?_, hGr, fun t ht => (hGl t ht).trans (hGl entry le_rfl).symm⟩
  rw [continuous_iff_continuousAt]
  intro s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hBd : ∀ t, ‖G t - G s‖ ≤ Real.sqrt (|t-s| * C) := by
    intro t
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg (abs_nonneg _) hC)]
    exact hAll s t
  have hc : Continuous (fun t : ℝ => Real.sqrt (|t-s| * C)) :=
    Real.continuous_sqrt.comp (((continuous_id.sub continuous_const).abs).mul continuous_const)
  have ht : Tendsto (fun t : ℝ => Real.sqrt (|t-s| * C)) (𝓝 s) (𝓝 0) := by
    simpa only [sub_self, abs_zero, zero_mul, Real.sqrt_zero] using hc.tendsto s
  exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg (G t-G s)) (Eventually.of_forall hBd) ht

end KnotHolonomy.ProofExecution20261113.OriginalBodyTemporalSobolevTraceAuthoring

namespace KnotHolonomy.ProofExecution20261113.OriginalBodyTemporalSobolevTraceAuthoring
open Pro002Resume.ProductL2Profile

/-- Native product H² rows supply the actual all-time strong Hilbert value and
velocity and two nested L² representatives. Derivatives below entry are not
claimed and the body core need not have compact support. -/
theorem actual_product_H2_supplies_native_strong_L2_trace
    {Y E : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] [IsSeparable μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (entry : ℝ) (f df ddf : ℝ → Y → E) :
    let σ := (volume : Measure ℝ).restrict (Ioi entry)
    let H := Lp E 2 μ
    MemLp (fun p : Y × ℝ => f p.2 p.1) 2 (μ.prod σ) →
    MemLp (fun p : Y × ℝ => df p.2 p.1) 2 (μ.prod σ) →
    MemLp (fun p : Y × ℝ => ddf p.2 p.1) 2 (μ.prod σ) →
    (∀ t, entry < t → AEStronglyMeasurable (f t) μ ∧ AEStronglyMeasurable (df t) μ) →
    (∀ t, entry < t → ∀ y, HasDerivAt (fun r => f r y) (df t y) t ∧
      HasDerivAt (fun r => df r y) (ddf t y) t) →
    (∀ y, ContinuousOn (fun r => ddf r y) (Ioi entry)) →
    ∃ (P DP : ℝ → H) (U : Bool → Lp H 2 σ),
      Continuous P ∧ Continuous DP ∧
      (∀ t, entry < t →
        (fun y => P t y) =ᵐ[μ] f t ∧ (fun y => DP t y) =ᵐ[μ] df t ∧
        HasDerivAt P (DP t) t) ∧
      (fun t => U false t) =ᵐ[σ] P ∧ (fun t => U true t) =ᵐ[σ] DP := by
  classical
  intro σ H hf hdf hddf hMeas hDer hCont
  have hDfCont (y : Y) : ContinuousOn (fun r => df r y) (Ioi entry) :=
    fun t ht => ((hDer t ht y).2.continuousAt).continuousWithinAt
  obtain ⟨hfL, hfMod⟩ := all_axial_slices_have_same_native_L2_of_true_product_jets
    entry f df hf hdf (fun t ht => (hMeas t ht).1) (fun t ht y => (hDer t ht y).1) hDfCont
  obtain ⟨hdL, hdMod⟩ := all_axial_slices_have_same_native_L2_of_true_product_jets
    entry df ddf hdf hddf (fun t ht => (hMeas t ht).2) (fun t ht y => (hDer t ht y).2) hCont
  let F (t : ℝ) : H := if ht : entry < t then (hfL t ht).toLp (f t) else 0
  let D (t : ℝ) : H := if ht : entry < t then (hdL t ht).toLp (df t) else 0
  let C (g : ℝ → Y → E) := ∫ y, qEnergy entry g y ∂μ
  have hC (g : ℝ → Y → E) : 0 ≤ C g :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  obtain ⟨P,hPC,hPF,_⟩ := continuous_const_extension_of_axial_energy entry F (C df) (hC df)
    (fun s t hs ht => by simpa only [F,dite_eq_left hs,dite_eq_left ht] using hfMod s t hs ht)
  obtain ⟨DP,hDPC,hDPF,_⟩ := continuous_const_extension_of_axial_energy entry D (C ddf) (hC ddf)
    (fun s t hs ht => by simpa only [D,dite_eq_left hs,dite_eq_left ht] using hdMod s t hs ht)
  have hP (t : ℝ) (ht : entry < t) : P t = (hfL t ht).toLp (f t) := by
    simpa only [F,dite_eq_left ht] using hPF t ht
  have hDP (t : ℝ) (ht : entry < t) : DP t = (hdL t ht).toLp (df t) := by
    simpa only [D,dite_eq_left ht] using hDPF t ht
  have hDiff (s : ℝ) (hs : entry < s) : HasDerivAt P (DP s) s := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    let δ := ε ^ 2 / (C ddf + 1)
    have hδ : 0 < δ := div_pos (pow_pos hε 2) (by linarith [hC ddf])
    have hδC : δ * C ddf ≤ ε ^ 2 := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hC ddf] : 0 < C ddf + 1)]
      nlinarith [sq_nonneg ε]
    filter_upwards [Ioi_mem_nhds hs, Metric.ball_mem_nhds s hδ] with t ht hb
    have ht' : entry < t := ht
    have hb' : |t-s| ≤ δ := (by simpa only [Metric.mem_ball,Real.dist_eq] using hb : |t-s| < δ).le
    rw [hP t ht', hP s hs, hDP s hs, Real.norm_eq_abs]
    have hR := actual_native_axial_L2_taylor_remainder entry f df ddf hddf
      (fun u hu y => (hDer u hu y).1) (fun u hu y => (hDer u hu y).2) hCont
      hs ht' (hfL s hs) (hfL t ht') (hdL s hs)
    have hProd : |t-s| * C ddf ≤ ε^2 :=
      (mul_le_mul_of_nonneg_right hb' (hC ddf)).trans hδC
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε.le (abs_nonneg _))).mp
    refine hR.trans ?_
    rw [mul_pow]
    calc
      |t-s| ^ 3 * C ddf = |t-s| ^ 2 * (|t-s| * C ddf) := by ring
      _ ≤ |t-s| ^ 2 * ε^2 := mul_le_mul_of_nonneg_left hProd (sq_nonneg _)
      _ = ε^2 * |t-s| ^ 2 := mul_comm _ _
  let p₀ := boundaryProfile μ (fun p : Y × ℝ => f p.2 p.1)
  let p₁ := boundaryProfile μ (fun p : Y × ℝ => df p.2 p.1)
  obtain ⟨hU₀,hRead₀,_⟩ := literal_product_L2_has_its_same_boundary_profile hf
  obtain ⟨hU₁,hRead₁,_⟩ := literal_product_L2_has_its_same_boundary_profile hdf
  let U : Bool → Lp H 2 σ := fun b => if b then hU₁.toLp p₁ else hU₀.toLp p₀
  have hLong : ∀ᵐ t ∂σ, t ∈ Ioi entry := ae_restrict_mem measurableSet_Ioi
  refine ⟨P,DP,U,hPC,hDPC,?_,?_,?_⟩
  · intro t ht
    exact ⟨by rw [hP t ht]; exact (hfL t ht).coeFn_toLp,
      by rw [hDP t ht]; exact (hdL t ht).coeFn_toLp, hDiff t ht⟩
  · refine (hU₀.coeFn_toLp).trans ?_
    filter_upwards [hLong,hRead₀] with t ht he
    rw [hP t ht]
    apply Lp.ext
    exact he.trans (hfL t ht).coeFn_toLp.symm
  · refine (hU₁.coeFn_toLp).trans ?_
    filter_upwards [hLong,hRead₁] with t ht he
    rw [hDP t ht]
    apply Lp.ext
    exact he.trans (hdL t ht).coeFn_toLp.symm

end KnotHolonomy.ProofExecution20261113.OriginalBodyTemporalSobolevTraceAuthoring

open Lean in
run_cmd do
  let env ← getEnv
  let std := #[``Classical.choice,``propext,``Quot.sound]
  let heads := #[``KnotHolonomy.ProofExecution20261113.OriginalBodyTemporalSobolevTraceAuthoring.pointwise_increment_squared_le_tail_energy,
    ``KnotHolonomy.ProofExecution20261113.OriginalBodyTemporalSobolevTraceAuthoring.all_axial_slices_have_same_native_L2_of_true_product_jets,
    ``KnotHolonomy.ProofExecution20261113.OriginalBodyTemporalSobolevTraceAuthoring.actual_native_axial_L2_taylor_remainder,
    ``KnotHolonomy.ProofExecution20261113.OriginalBodyTemporalSobolevTraceAuthoring.continuous_const_extension_of_axial_energy,
    ``KnotHolonomy.ProofExecution20261113.OriginalBodyTemporalSobolevTraceAuthoring.actual_product_H2_supplies_native_strong_L2_trace]
  for n in heads do
    let some h := env.find? n | throwError m!"B2775 analytic leaf missing {n}"
    let some body := h.value? (allowOpaque := true) | throwError "B2775 analytic proof body missing"
    let axioms ← collectAxioms n
    if h.type.hasSorry || body.hasSorry || body.hasMVar || !axioms.all std.contains then
      logInfo m!"B2775_ANALYTIC_LEAF_NOT_CLEAN {n}"
    else
      logInfo m!"B2775_ANALYTIC_LEAF_STD3 {n}"
