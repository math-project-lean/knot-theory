import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators Pointwise InnerProductSpace ENNReal NNReal
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)

namespace KnotHolonomy.ProofExecution20261113.OriginalStrongCompactCoefficientApproximationDifferentiatesTheWeakRowProduct

private abbrev Op := C4 →L[ℂ] C4
private abbrev dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E4 → E) (i : Fin 4) (x : E4) := fderiv ℝ f x (S4StereographicMetric.basis i)
private abbrev act (H : E4 → Op) (u : E4 → C4) (x : E4) := H x (u x)
private def pair (f g : E4 → C4) : ℂ := ∫ x, inner ℂ (f x) (g x)

local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  change (((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹) = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
  norm_cast
  norm_num⟩

private theorem eval_continuous : Continuous (fun p : Op × C4 => p.1 p.2) :=
  continuous_fst.clm_apply continuous_snd

private theorem act_meas {H : E4 → Op} {u : E4 → C4}
    (hH : AEStronglyMeasurable H volume) (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (act H u) volume :=
  eval_continuous.comp_aestronglyMeasurable (hH.prodMk hu)

private theorem act_bound {K : Set E4} {H : E4 → Op} {u : E4 → C4}
    {C : ℝ} (hs : Function.support u ⊆ K) (hb : ∀ x ∈ K, ‖H x‖ ≤ C) (x : E4) :
    ‖act H u x‖ ≤ C * ‖u x‖ := by
  by_cases hx : x ∈ K
  · exact ((H x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _))
  · have hz : u x = 0 := by
      by_contra hn
      exact hx (hs hn)
    simp [act, hz]

private theorem bounded_action {K : Set E4} {H : E4 → Op} {u : E4 → C4}
    {C : ℝ} (hH : Continuous H) (hs : Function.support u ⊆ K)
    (hu : MemLp u 2 volume) (hC : 0 ≤ C) (hb : ∀ x ∈ K, ‖H x‖ ≤ C) :
    MemLp (act H u) 2 volume ∧
    (eLpNorm (act H u) 2 volume).toReal ≤ C * (eLpNorm u 2 volume).toReal := by
  have hm := act_meas hH.aestronglyMeasurable hu.aestronglyMeasurable
  have hh : ∀ᵐ x ∂volume, ‖act H u x‖ ≤ C * ‖u x‖ :=
    Eventually.of_forall (act_bound hs hb)
  refine ⟨hu.of_le_mul hm hh, ?_⟩
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hh 2)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hn

private theorem compact_action {K : Set E4} {H : E4 → Op} {u : E4 → C4}
    (hK : IsCompact K) (hH : Continuous H) (hs : Function.support u ⊆ K)
    (hu : MemLp u 2 volume) : MemLp (act H u) 2 volume := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hH.norm.continuousOn
  exact (bounded_action hH hs hu (le_max_right C 0)
    (fun x hx => (hC ⟨x, hx, rfl⟩).trans (le_max_left C 0))).1

private theorem fourth_action_bound {G : E4 → Op} {u : E4 → C4}
    (hG : AEStronglyMeasurable G volume) (hu : AEStronglyMeasurable u volume) :
    eLpNorm (act G u) 2 volume ≤ eLpNorm G 4 volume * eLpNorm u 4 volume := by
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2)
    (fun (T : Op) (v : C4) => T v) 1 eval_continuous hG hu
    (Eventually.of_forall fun x => by simpa using (G x).le_opNorm (u x))
  simpa only [ENNReal.coe_one, one_mul] using h

private theorem fourth_action {G : E4 → Op} {u : E4 → C4}
    (hG : MemLp G 4 volume) (hu : MemLp u 4 volume) :
    MemLp (act G u) 2 volume ∧
    (eLpNorm (act G u) 2 volume).toReal ≤
      (eLpNorm G 4 volume).toReal * (eLpNorm u 4 volume).toReal := by
  have h := fourth_action_bound hG.aestronglyMeasurable hu.aestronglyMeasurable
  have ht := ENNReal.mul_ne_top hG.eLpNorm_ne_top hu.eLpNorm_ne_top
  refine ⟨memLp_iff.mpr (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr ht)), ?_⟩
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono ht h

private theorem uniform_action_limit {K : Set E4} {H : E4 → Op}
    {F : ℕ → E4 → Op} {u : E4 → C4} (hH : Continuous H) (hF : ∀ n, Continuous (F n))
    (hlim : TendstoUniformlyOn F H atTop K) (hs : Function.support u ⊆ K)
    (hu : MemLp u 2 volume) (hf : ∀ n, MemLp (act (F n) u) 2 volume)
    (hg : MemLp (act H u) 2 volume) :
    Tendsto (fun n => (hf n).toLp _) atTop (𝓝 (hg.toLp _)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B := (eLpNorm u 2 volume).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  let δ := ε / (B + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hsmall : δ * B < ε := by
    calc
      _ < δ * (B + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
      _ = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with n hn
  have hb (x : E4) (hx : x ∈ K) : ‖(F n - H) x‖ ≤ δ := by
    rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact (hn x hx).le
  have hd := (bounded_action ((hF n).sub hH) hs hu hδ.le hb).2
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  have he : act (F n) u - act H u = act (F n - H) u := by
    funext x
    rfl
  rw [he]
  exact hd.trans_lt hsmall

private theorem fourth_action_limit {K : Set E4} {G : E4 → Op}
    {F : ℕ → E4 → Op} {u : E4 → C4} (hK : MeasurableSet K)
    (hG : MemLp G 4 volume) (hF : ∀ n, Continuous (F n))
    (hlim : Tendsto (fun n => eLpNorm (F n - G) 4 (volume.restrict K)) atTop (𝓝 0))
    (hs : Function.support u ⊆ K) (hu : MemLp u 4 volume)
    (hf : ∀ n, MemLp (act (F n) u) 2 volume) (hg : MemLp (act G u) 2 volume) :
    Tendsto (fun n => (hf n).toLp _) atTop (𝓝 (hg.toLp _)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf _ hg).mpr
  have ht := ENNReal.Tendsto.mul_const hlim (Or.inr hu.eLpNorm_ne_top)
  rw [zero_mul] at ht
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.mp ht ε hε] with n hn
  have he : act (F n) u - act G u = act (K.indicator (F n - G)) u := by
    funext x
    by_cases hx : x ∈ K
    · simp [act, hx]
    · have hz : u x = 0 := by
        by_contra h
        exact hx (hs h)
      simp [act, hz]
  have hm : AEStronglyMeasurable (K.indicator (F n - G)) volume :=
    ((hF n).aestronglyMeasurable.sub hG.aestronglyMeasurable).indicator hK
  have hb := fourth_action_bound hm hu.aestronglyMeasurable
  have hind : eLpNorm (K.indicator (F n - G)) 4 volume =
      eLpNorm (F n - G) 4 (volume.restrict K) :=
    eLpNorm_indicator_eq_eLpNorm_restrict (f := F n - G) (p := 4) (μ := volume) hK
  have hmul := congrArg (fun z : ℝ≥0∞ => z * eLpNorm u 4 volume) hind
  rw [he]
  exact hb.trans (hmul.le.trans hn)

private theorem dx_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E4 → E} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (dx f i) :=
  (ContinuousLinearMap.apply ℝ E (S4StereographicMetric.basis i)).contDiff.comp
    (hf.fderiv_right (by simp))

private theorem integral_pair_lp
    {f g : E4 → C4} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, inner ℂ (f x) (g x)) = inner ℂ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

private theorem integrable_pair
    {f g : E4 → C4} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => inner ℂ (f x) (g x)) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

private theorem clm_dx {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : E4 → E} (hf : ContDiff ℝ ∞ f) (i : Fin 4) (x : E4) :
    dx (fun y => L (f y)) i x = L (dx f i x) := by
  change fderiv ℝ (L ∘ f) x (S4StereographicMetric.basis i) = _
  rw [(L.hasFDerivAt.comp x ((hf.differentiable (by simp)) x).hasFDerivAt).fderiv]
  rfl

private def adjointRealL : Op →L[ℝ] Op :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.adjoint
      map_add' := map_add _
      map_smul' := by
        intro a L
        change ContinuousLinearMap.adjoint (a • L) = a • ContinuousLinearMap.adjoint L
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) a L,
          RCLike.real_smul_eq_coe_smul (K := ℂ) a (ContinuousLinearMap.adjoint L)]
        exact (map_smulₛₗ ContinuousLinearMap.adjoint (a : ℂ) L).trans (by simp) }
    1 (fun L => by simp)

private theorem adjoint_apply_smooth
    {A : E4 → Op} {φ : E4 → C4}
    (hA : ContDiff ℝ ∞ A) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x => (A x).adjoint (φ x)) := by
  let restr := ContinuousLinearMap.restrictScalarsL ℂ (C4) (C4) ℝ ℝ
  exact (restr.contDiff.comp ((adjointRealL).contDiff.comp hA)).clm_apply hφ

private theorem adjoint_apply_compact
    (A : E4 → Op) {φ : E4 → C4} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun x => (A x).adjoint (φ x)) :=
  hφ.mono (fun x hx h0 => hx (by simp [h0]))

private theorem dx_adjoint_apply {M : E4 → Op} {φ : E4 → C4}
    (hM : ContDiff ℝ ∞ M) (hφ : ContDiff ℝ ∞ φ) (j : Fin 4) :
    dx (fun x => (M x).adjoint (φ x)) j =
      (fun x => (M x).adjoint (dx φ j x)) + (fun x => (dx M j x).adjoint (φ x)) := by
  let restr := ContinuousLinearMap.restrictScalarsL ℂ C4 C4 ℝ ℝ
  let coef := restr.comp (adjointRealL)
  have hs : ContDiff ℝ ∞ (fun x => coef (M x)) := coef.contDiff.comp hM
  funext x
  change dx (fun y => coef (M y) (φ y)) j x = _
  have hcomp := clm_dx coef hM j x
  unfold dx at *
  rw [fderiv_clm_apply (hs.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
  change (M x).adjoint (fderiv ℝ φ x (S4StereographicMetric.basis j)) +
    (fderiv ℝ (fun y => coef (M y)) x (S4StereographicMetric.basis j)) (φ x) = _
  rw [hcomp]
  rfl

private theorem pair_add_left {u w v : E4 → C4} (hu : MemLp u 2 volume)
    (hw : MemLp w 2 volume) (hv : MemLp v 2 volume) :
    pair (u + w) v = pair u v + pair w v := by
  simp only [pair, Pi.add_apply, inner_add_left]
  exact integral_add (integrable_pair hu hv) (integrable_pair hw hv)

private theorem pair_add_right {u v w : E4 → C4} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    pair u (v + w) = pair u v + pair u w := by
  simp only [pair, Pi.add_apply, inner_add_right]
  exact integral_add (integrable_pair hu hv) (integrable_pair hu hw)

private theorem smooth_lp {f : E4 → C4} (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp f 2 volume :=
  h.continuous.memLp_of_hasCompactSupport hc

private theorem smooth_dx_lp {f : E4 → C4} (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i : Fin 4) : MemLp (dx f i) 2 volume :=
  smooth_lp (dx_smooth h i) (hc.fderiv_apply ℝ (S4StereographicMetric.basis i))

private theorem dx_compact {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hc : HasCompactSupport f) (i : Fin 4) : HasCompactSupport (dx f i) :=
  hc.fderiv_apply ℝ (S4StereographicMetric.basis i)

private theorem pair_adjoint (M : E4 → Op) (φ u : E4 → C4) :
    pair (fun x => (M x).adjoint (φ x)) u = pair φ (fun x => M x (u x)) := by
  simp only [pair, ContinuousLinearMap.adjoint_inner_left]

private theorem firstWeakJet_coefficient {M : E4 → Op} {v V : E4 → C4} {k : Fin 4}
    (hM : ContDiff ℝ ∞ M) {K : Set E4} (hK : IsCompact K)
    (hs : Function.support v ⊆ K) (hS : Function.support V ⊆ K)
    (hv : MemLp v 2 volume) (hV : MemLp V 2 volume) (h : firstWeakJet v V k) :
    firstWeakJet (fun x => M x (v x))
      (fun x => M x (V x) + dx M k x (v x)) k := by
  intro φ hφ hc
  let F (x : E4) := (M x).adjoint (φ x)
  let U (x : E4) := (M x).adjoint (dx φ k x)
  let W (x : E4) := (dx M k x).adjoint (φ x)
  let u (x : E4) := dx M k x (v x)
  let w (x : E4) := M x (V x)
  have hF := adjoint_apply_smooth hM hφ
  have hFc := adjoint_apply_compact M hc
  have hU := smooth_lp (adjoint_apply_smooth hM (dx_smooth hφ k))
    (adjoint_apply_compact M (dx_compact hc k))
  have hW := smooth_lp (adjoint_apply_smooth (dx_smooth hM k) hφ)
    (adjoint_apply_compact _ hc)
  have hu := compact_action hK (dx_smooth hM k).continuous hs hv
  have hw := compact_action hK hM.continuous hS hV
  have hEq : pair F V = -pair (dx F k) v := h F hF hFc
  change pair φ (w + u) = -pair (dx φ k) (fun x => M x (v x))
  rw [pair_add_right (smooth_lp hφ hc) hw hu,
    ← pair_adjoint (dx M k) φ v, ← pair_adjoint M φ V, ← pair_adjoint M (dx φ k) v]
  change pair F V + pair W v = -pair U v
  rw [hEq]
  have hderiv : dx F k = U + W := dx_adjoint_apply hM hφ k
  rw [hderiv, pair_add_left hU hW hv]
  abel


private theorem pair_limit {φ v : E4 → C4} {V : ℕ → E4 → C4}
    (hφ : MemLp φ 2 volume) (hv : MemLp v 2 volume) (hV : ∀ n, MemLp (V n) 2 volume)
    (ht : Tendsto (fun n => (hV n).toLp _) atTop (𝓝 (hv.toLp _))) :
    Tendsto (fun n => pair φ (V n)) atTop (𝓝 (pair φ v)) := by
  have he (w : E4 → C4) (hw : MemLp w 2 volume) :
      pair φ w = inner ℂ (hφ.toLp φ) (hw.toLp w) := integral_pair_lp hφ hw
  rw [he v hv]
  exact ((tendsto_const_nhds (x := hφ.toLp φ)).inner (𝕜 := ℂ) ht).congr
    (fun n => (he _ (hV n)).symm)

private theorem weak_limit {K : Set E4} {u U : E4 → C4} {i : Fin 4}
    {H G : E4 → Op} {F : ℕ → E4 → Op}
    (hK : IsCompact K) (hs : Function.support u ⊆ K) (hS : Function.support U ⊆ K)
    (hu : MemLp u 2 volume) (hU : MemLp U 2 volume) (hu4 : MemLp u 4 volume)
    (hw : firstWeakJet u U i) (hH : Continuous H) (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (ha : TendstoUniformlyOn F H atTop K) (hG : MemLp G 4 volume)
    (hb : Tendsto (fun n => eLpNorm (dx (F n) i - G) 4 (volume.restrict K)) atTop (𝓝 0))
    (hp : MemLp (act H u) 2 volume) (hQ : MemLp (act H U) 2 volume)
    (hD : MemLp (act G u) 2 volume) :
    firstWeakJet (act H u) (act H U + act G u) i := by
  intro φ hφ hc
  have hFc (n : ℕ) := (hF n).continuous
  have hdc (n : ℕ) := (dx_smooth (hF n) i).continuous
  have hf (n : ℕ) := compact_action hK (hFc n) hs hu
  have hq (n : ℕ) := compact_action hK (hFc n) hS hU
  have hdq (n : ℕ) := compact_action hK (hdc n) hs hu
  have hl := uniform_action_limit hH hFc ha hS hU hq hQ
  have hr := uniform_action_limit hH hFc ha hs hu hf hp
  have hg := fourth_action_limit hK.measurableSet hG hdc hb hs hu4 hdq hD
  have hsum (n : ℕ) : MemLp (act (F n) U + act (dx (F n) i) u) 2 volume :=
    (hq n).add (hdq n)
  have hsumLim : Tendsto (fun n => (hsum n).toLp _) atTop (𝓝 ((hQ.add hD).toLp _)) :=
    hl.add hg
  have hleft := pair_limit (smooth_lp hφ hc) (hQ.add hD) hsum hsumLim
  have hright := pair_limit (smooth_dx_lp hφ hc i) hp hf hr
  have he (n : ℕ) :
      pair φ (act (F n) U + act (dx (F n) i) u) = -pair (dx φ i) (act (F n) u) :=
    firstWeakJet_coefficient (hF n) hK hs hS hu hU hw φ hφ hc
  exact tendsto_nhds_unique hleft (hright.neg.congr (fun n => (he n).symm))

theorem compact_strong_approximation_differentiates_the_weak_product :
    ∀ (K : Set E4) (u U : E4 → C4) (i : Fin 4)
      (H G : E4 → C4 →L[ℂ] C4) (F : ℕ → E4 → C4 →L[ℂ] C4) (C : ℝ),
    IsCompact K → Function.support u ⊆ K → Function.support U ⊆ K →
    MemLp u 2 volume → MemLp U 2 volume → MemLp u 4 volume →
    firstWeakJet u U i → Continuous H → (∀ n, ContDiff ℝ ∞ (F n)) →
    TendstoUniformlyOn F H atTop K → MemLp G 4 volume →
    Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F n) x (S4StereographicMetric.basis i) - G x)
      4 (volume.restrict K)) atTop (𝓝 0) →
    0 ≤ C → (∀ x ∈ K, ‖H x‖ ≤ C) →
    let p := fun x => H x (u x)
    let P := fun x => H x (U x) + G x (u x)
    Function.support p ⊆ K ∧ Function.support P ⊆ K ∧
    MemLp p 2 volume ∧ MemLp P 2 volume ∧ firstWeakJet p P i ∧
    (eLpNorm p 2 volume).toReal ≤ C * (eLpNorm u 2 volume).toReal ∧
    (eLpNorm P 2 volume).toReal ≤ C * (eLpNorm U 2 volume).toReal +
      (eLpNorm G 4 volume).toReal * (eLpNorm u 4 volume).toReal := by
  intro K u U i H G F C hK hs hS hu hU hu4 hw hH hF ha hG hb hC hc p P
  obtain ⟨hp, hpc⟩ := bounded_action hH hs hu hC hc
  obtain ⟨hQ, hQc⟩ := bounded_action hH hS hU hC hc
  obtain ⟨hD, hDc⟩ := fourth_action hG hu4
  have hP : MemLp (act H U + act G u) 2 volume := hQ.add hD
  have h0 {f : E4 → C4} (hf : Function.support f ⊆ K) (x : E4) (hx : x ∉ K) :
      f x = 0 := by
    by_contra hn
    exact hx (hf hn)
  refine ⟨?_, ?_, hp, hP, weak_limit hK hs hS hu hU hu4 hw hH hF ha hG hb hp hQ hD,
    hpc, ?_⟩
  · intro x hx
    by_contra hn
    exact hx (by simp [p, h0 hs x hn])
  · intro x hx
    by_contra hn
    exact hx (by simp [P, h0 hs x hn, h0 hS x hn])
  · have ht := norm_add_le (hQ.toLp _) (hD.toLp _)
    rw [← MemLp.toLp_add, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at ht
    exact ht.trans (add_le_add hQc hDc)

private theorem checkedExpected :
  ∀ (K : Set E4) (u U : E4 → C4) (i : Fin 4)
      (H G : E4 → C4 →L[ℂ] C4) (F : ℕ → E4 → C4 →L[ℂ] C4) (C : ℝ),
    IsCompact K → Function.support u ⊆ K → Function.support U ⊆ K →
    MemLp u 2 volume → MemLp U 2 volume → MemLp u 4 volume →
    firstWeakJet u U i → Continuous H → (∀ n, ContDiff ℝ ∞ (F n)) →
    TendstoUniformlyOn F H atTop K → MemLp G 4 volume →
    Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F n) x (S4StereographicMetric.basis i) - G x)
      4 (volume.restrict K)) atTop (𝓝 0) →
    0 ≤ C → (∀ x ∈ K, ‖H x‖ ≤ C) →
    let p := fun x => H x (u x)
    let P := fun x => H x (U x) + G x (u x)
    Function.support p ⊆ K ∧ Function.support P ⊆ K ∧
    MemLp p 2 volume ∧ MemLp P 2 volume ∧ firstWeakJet p P i ∧
    (eLpNorm p 2 volume).toReal ≤ C * (eLpNorm u 2 volume).toReal ∧
    (eLpNorm P 2 volume).toReal ≤ C * (eLpNorm U 2 volume).toReal +
      (eLpNorm G 4 volume).toReal * (eLpNorm u 4 volume).toReal := compact_strong_approximation_differentiates_the_weak_product

end KnotHolonomy.ProofExecution20261113.OriginalStrongCompactCoefficientApproximationDifferentiatesTheWeakRowProduct
