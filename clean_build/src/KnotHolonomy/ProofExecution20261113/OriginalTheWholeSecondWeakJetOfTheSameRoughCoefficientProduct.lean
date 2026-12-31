import KnotHolonomy.ProofExecution20261113.OriginalStrongCompactCoefficientApproximationDifferentiatesTheWeakRowProduct
import KnotHolonomy.ProofExecution20261113.OriginalTwoFourthMomentRowsHaveAnActualSecondOrderLeibnizSlot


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

open OriginalStrongCompactCoefficientApproximationDifferentiatesTheWeakRowProduct
open OriginalTwoFourthMomentRowsHaveAnActualSecondOrderLeibnizSlot

namespace KnotHolonomy.ProofExecution20261113.OriginalTheWholeSecondWeakJetOfTheSameRoughCoefficientProduct

private abbrev Op := C4 →L[ℂ] C4
private abbrev dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E4 → E) (i : Fin 4) (x : E4) := fderiv ℝ f x (S4StereographicMetric.basis i)
private abbrev act (H : E4 → Op) (u : E4 → C4) (x : E4) := H x (u x)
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

private theorem dx_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E4 → E} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (dx f i) :=
  (ContinuousLinearMap.apply ℝ E (S4StereographicMetric.basis i)).contDiff.comp
    (hf.fderiv_right (by simp))

private theorem integrable_pair
    {f g : E4 → C4} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => inner ℂ (f x) (g x)) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

private theorem add_jet {v a w b : E4 → C4} {k : Fin 4}
    (hv : MemLp v 2 volume) (ha : MemLp a 2 volume)
    (hw : MemLp w 2 volume) (hb : MemLp b 2 volume)
    (h : firstWeakJet v a k) (g : firstWeakJet w b k) :
    firstWeakJet (v + w) (a + b) k := by
  intro φ hφ hc
  have h0 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have h1 : MemLp (dx φ k) 2 volume :=
    (dx_smooth hφ k).continuous.memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (S4StereographicMetric.basis k))
  change (∫ x, inner ℂ (φ x) ((a + b) x)) =
    -(∫ x, inner ℂ (dx φ k x) ((v + w) x))
  simp only [Pi.add_apply, inner_add_right]
  rw [integral_add (integrable_pair h0 ha) (integrable_pair h0 hb),
      integral_add (integrable_pair h1 hv) (integrable_pair h1 hw),
      h φ hφ hc, g φ hφ hc]
  simp only [dx]
  abel

private theorem add_support {v w : E4 → C4} {K : Set E4}
    (hv : Function.support v ⊆ K) (hw : Function.support w ⊆ K) :
    Function.support (v + w) ⊆ K := by
  intro x hx
  by_contra hn
  have h₁ : v x = 0 := by
    by_contra h
    exact hn (hv h)
  have h₂ : w x = 0 := by
    by_contra h
    exact hn (hw h)
  exact hx (by simp [h₁, h₂])

private abbrev sq (v : E4 → C4) := (eLpNorm v 2 volume).toReal
private abbrev fourth (v : E4 → C4) := (eLpNorm v 4 volume).toReal

private theorem add_cost {v w : E4 → C4}
    (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    sq (v + w) ≤ sq v + sq w := by
  have ht := norm_add_le (hv.toLp _) (hw.toLp _)
  rw [← MemLp.toLp_add, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at ht
  exact ht

private abbrev mixed (H B C Z : E4 → Op) (w a b v : E4 → C4) :=
  (act H w + act B a) + (act C b + act Z v)

private theorem mixed_cost {K : Set E4} {H B C Z : E4 → Op}
    {w a b v : E4 → C4} {L : ℝ}
    (hw : Function.support w ⊆ K) (hw2 : MemLp w 2 volume)
    (ha : MemLp a 4 volume) (hb : MemLp b 4 volume) (hv : MemLp v 4 volume)
    (hH : Continuous H) (hB : MemLp B 4 volume) (hC : MemLp C 4 volume)
    (hZ : MemLp Z 4 volume) (hL : 0 ≤ L) (h0 : ∀ x ∈ K, ‖H x‖ ≤ L)
    (h1 : (eLpNorm B 4 volume).toReal ≤ L) (h2 : (eLpNorm C 4 volume).toReal ≤ L)
    (h3 : (eLpNorm Z 4 volume).toReal ≤ L) :
    MemLp (mixed H B C Z w a b v) 2 volume ∧
    sq (mixed H B C Z w a b v) ≤ L * (sq w + fourth a + fourth b + fourth v) := by
  obtain ⟨mw, cw⟩ := bounded_action hH hw hw2 hL h0
  obtain ⟨ma, ca⟩ := fourth_action hB ha
  obtain ⟨mb, cb⟩ := fourth_action hC hb
  obtain ⟨mv, cv⟩ := fourth_action hZ hv
  have ea := ca.trans (mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg)
  have eb := cb.trans (mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg)
  have ev := cv.trans (mul_le_mul_of_nonneg_right h3 ENNReal.toReal_nonneg)
  refine ⟨(mw.add ma).add (mb.add mv), (add_cost (mw.add ma) (mb.add mv)).trans ?_⟩
  rw [add_assoc (sq w + fourth a), mul_add, mul_add L (sq w), mul_add L (fourth b)]
  exact add_le_add ((add_cost mw ma).trans (add_le_add cw ea))
    ((add_cost mb mv).trans (add_le_add eb ev))

private theorem mixed_split (H B C Z A B' C' Z' : E4 → Op)
    (w a b v w' a' b' v' : E4 → C4) :
    mixed H B C Z w a b v - mixed A B' C' Z' w' a' b' v' =
      mixed H B C Z (w - w') (a - a') (b - b') (v - v') +
      mixed (H - A) (B - B') (C - C') (Z - Z') w' a' b' v' := by
  funext x
  simp only [mixed, act, Pi.add_apply, Pi.sub_apply, map_sub, sub_apply]
  abel

private theorem sub_support {v w : E4 → C4} {K : Set E4}
    (hv : Function.support v ⊆ K) (hw : Function.support w ⊆ K) :
    Function.support (v - w) ⊆ K := by
  rw [sub_eq_add_neg]
  apply add_support hv
  intro x hx
  apply hw
  intro hz
  exact hx (by simp [hz])

private theorem next_jet {K : Set E4} {u a b w : E4 → C4} {j k : Fin 4}
    {H B C Z : E4 → Op} {F : ℕ → E4 → Op} {L : ℝ}
    (hK : IsCompact K) (su : Function.support u ⊆ K) (sa : Function.support a ⊆ K)
    (sb : Function.support b ⊆ K) (sw : Function.support w ⊆ K)
    (hu : MemLp u 2 volume) (ha : MemLp a 2 volume)
    (hb : MemLp b 2 volume) (hw : MemLp w 2 volume)
    (fu : MemLp u 4 volume) (fa : MemLp a 4 volume) (fb : MemLp b 4 volume)
    (hu' : firstWeakJet u b k) (ha' : firstWeakJet a w k)
    (hH : Continuous H) (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hU : TendstoUniformlyOn F H atTop K)
    (hB : MemLp B 4 volume) (hC : MemLp C 4 volume) (hZ : MemLp Z 4 volume)
    (tB : Tendsto (fun n => eLpNorm (dx (F n) k - B) 4 (volume.restrict K)) atTop (𝓝 0))
    (tC : Tendsto (fun n => eLpNorm (dx (F n) j - C) 4 (volume.restrict K)) atTop (𝓝 0))
    (tZ : Tendsto (fun n => eLpNorm (dx (dx (F n) j) k - Z) 4
      (volume.restrict K)) atTop (𝓝 0))
    (hL : 0 ≤ L) (cH : ∀ x ∈ K, ‖H x‖ ≤ L)
    (cB : (eLpNorm B 4 volume).toReal ≤ L) (cC : (eLpNorm C 4 volume).toReal ≤ L)
    (cZ : (eLpNorm Z 4 volume).toReal ≤ L) :
    Function.support (mixed H B C Z w a b u) ⊆ K ∧
    MemLp (mixed H B C Z w a b u) 2 volume ∧
    firstWeakJet (act H a + act C u) (mixed H B C Z w a b u) k ∧
    sq (mixed H B C Z w a b u) ≤ L * (sq w + fourth a + fourth b + fourth u) := by
  obtain ⟨_, s₁, m₁, n₁, d₁, _, e₁⟩ :=
    compact_strong_approximation_differentiates_the_weak_product K a w k H B F L
      hK sa sw ha hw fa ha' hH hF hU hB tB hL cH
  obtain ⟨_, s₂, m₂, n₂, d₂, _, e₂, _⟩ :=
    two_fourth_moment_rows_have_a_weak_leibniz_slot K u b k C Z (fun n => dx (F n) j)
      hK su sb hu hb fu fb hu' hC hZ (fun n => dx_smooth (hF n) j) tC tZ
  refine ⟨add_support s₁ s₂, n₁.add n₂, add_jet m₁ n₁ m₂ n₂ d₁ d₂,
    (add_cost n₁ n₂).trans ?_⟩
  have eB := mul_le_mul_of_nonneg_right cB (show 0 ≤ fourth a from ENNReal.toReal_nonneg)
  have eC := mul_le_mul_of_nonneg_right cC (show 0 ≤ fourth b from ENNReal.toReal_nonneg)
  have eZ := mul_le_mul_of_nonneg_right cZ (show 0 ≤ fourth u from ENNReal.toReal_nonneg)
  rw [add_assoc (sq w + fourth a), mul_add, mul_add L (sq w), mul_add L (fourth b)]
  exact add_le_add (e₁.trans (add_le_add le_rfl eB)) (e₂.trans (add_le_add eC eZ))

theorem whole_second_weak_jet_of_the_same_rough_coefficient_product :
∀ (K : Set E4) (u : E4 → C4) (U : Fin 4 → E4 → C4) (D : Fin 4 → Fin 4 → E4 → C4)
  (H : E4 → C4 →L[ℂ] C4) (G : Fin 4 → E4 → C4 →L[ℂ] C4)
  (T : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4) (F : ℕ → E4 → C4 →L[ℂ] C4) (L : ℝ),
  IsCompact K → Function.support u ⊆ K → (∀ j, Function.support (U j) ⊆ K) →
  (∀ j k, Function.support (D j k) ⊆ K) →
  MemLp u 2 volume → (∀ j, MemLp (U j) 2 volume) → (∀ j k, MemLp (D j k) 2 volume) →
  MemLp u 4 volume → (∀ j, MemLp (U j) 4 volume) →
  (∀ j, firstWeakJet u (U j) j) → (∀ j k, firstWeakJet (U j) (D j k) k) →
  Continuous H → (∀ n, ContDiff ℝ ∞ (F n)) → TendstoUniformlyOn F H atTop K →
  (∀ j, MemLp (G j) 4 volume) → (∀ j k, MemLp (T j k) 4 volume) →
  (∀ j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F n) x
    (S4StereographicMetric.basis j) - G j x) 4 (volume.restrict K)) atTop (𝓝 0)) →
  (∀ j k, Tendsto (fun n => eLpNorm (fun x =>
    fderiv ℝ (fun y => fderiv ℝ (F n) y (S4StereographicMetric.basis j)) x
      (S4StereographicMetric.basis k) - T j k x) 4 (volume.restrict K)) atTop (𝓝 0)) →
  0 ≤ L → (∀ x ∈ K, ‖H x‖ ≤ L) →
  (∀ j, (eLpNorm (G j) 4 volume).toReal ≤ L) →
  (∀ j k, (eLpNorm (T j k) 4 volume).toReal ≤ L) →
  let p := fun x => H x (u x)
  let P := fun j x => H x (U j x) + G j x (u x)
  let Q := fun j k x => (H x (D j k x) + G k x (U j x)) + (G j x (U k x) + T j k x (u x))
  Function.support p ⊆ K ∧ (∀ j, Function.support (P j) ⊆ K) ∧
  (∀ j k, Function.support (Q j k) ⊆ K) ∧
  MemLp p 2 volume ∧ (∀ j, MemLp (P j) 2 volume) ∧ (∀ j k, MemLp (Q j k) 2 volume) ∧
  (∀ j, firstWeakJet p (P j) j) ∧ (∀ j k, firstWeakJet (P j) (Q j k) k) ∧
  (eLpNorm p 2 volume).toReal ≤ L * (eLpNorm u 2 volume).toReal ∧
  (∀ j, (eLpNorm (P j) 2 volume).toReal ≤ L *
    ((eLpNorm (U j) 2 volume).toReal + (eLpNorm u 4 volume).toReal)) ∧
  (∀ j k, (eLpNorm (Q j k) 2 volume).toReal ≤ L *
    ((eLpNorm (D j k) 2 volume).toReal + (eLpNorm (U j) 4 volume).toReal +
     (eLpNorm (U k) 4 volume).toReal + (eLpNorm u 4 volume).toReal)) ∧
  ∀ (j k : Fin 4) (v a b w : E4 → C4) (A B C Z : E4 → C4 →L[ℂ] C4) (M : ℝ),
    Function.support w ⊆ K → MemLp w 2 volume →
    MemLp a 4 volume → MemLp b 4 volume → MemLp v 4 volume →
    Continuous A → MemLp B 4 volume → MemLp C 4 volume → MemLp Z 4 volume →
    0 ≤ M → (∀ x ∈ K, ‖H x - A x‖ ≤ M) →
    (eLpNorm (G k - B) 4 volume).toReal ≤ M →
    (eLpNorm (G j - C) 4 volume).toReal ≤ M →
    (eLpNorm (T j k - Z) 4 volume).toReal ≤ M →
    let q := fun x => (A x (w x) + B x (a x)) + (C x (b x) + Z x (v x))
    (eLpNorm (Q j k - q) 2 volume).toReal ≤
      L * ((eLpNorm (D j k - w) 2 volume).toReal + (eLpNorm (U j - a) 4 volume).toReal +
        (eLpNorm (U k - b) 4 volume).toReal + (eLpNorm (u - v) 4 volume).toReal) +
      M * ((eLpNorm w 2 volume).toReal + (eLpNorm a 4 volume).toReal +
        (eLpNorm b 4 volume).toReal + (eLpNorm v 4 volume).toReal) := by
  intro K u U D H G T F L hK su sU sD hu hU hD fu fU d d' hH hF hlim hG hT
    tG tT hL cH cG cT p P Q
  have firstPart (j : Fin 4) :=
    compact_strong_approximation_differentiates_the_weak_product K u (U j) j H (G j) F L
      hK su (sU j) hu (hU j) fu (d j) hH hF hlim (hG j) (tG j) hL cH
  have secondPart (j k : Fin 4) :=
    next_jet (j := j) (k := k) (F := F) hK su (sU j) (sU k) (sD j k)
      hu (hU j) (hU k) (hD j k) fu (fU j) (fU k) (d k) (d' j k)
      hH hF hlim (hG k) (hG j) (hT j k) (tG k) (tG j) (tT j k)
      hL cH (cG k) (cG j) (cT j k)
  obtain ⟨sp, _, mp, _, _, ep, _⟩ := firstPart 0
  refine ⟨sp, fun j => (firstPart j).2.1, fun j k => (secondPart j k).1,
    mp, fun j => (firstPart j).2.2.2.1, fun j k => (secondPart j k).2.1,
    fun j => (firstPart j).2.2.2.2.1, fun j k => (secondPart j k).2.2.1,
    ep, ?_, fun j k => (secondPart j k).2.2.2, ?_⟩
  · intro j
    rw [mul_add]
    exact (firstPart j).2.2.2.2.2.2.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (cG j) ENNReal.toReal_nonneg))
  · intro j k v a b w A B C Z M sw hw ha hb hv hA hB hC hZ hM bA bB bC bZ q
    obtain ⟨m₁, e₁⟩ := mixed_cost (sub_support (sD j k) sw) ((hD j k).sub hw)
      ((fU j).sub ha) ((fU k).sub hb) (fu.sub hv)
      hH (hG k) (hG j) (hT j k) hL cH (cG k) (cG j) (cT j k)
    obtain ⟨m₂, e₂⟩ := mixed_cost sw hw ha hb hv (hH.sub hA)
      ((hG k).sub hB) ((hG j).sub hC) ((hT j k).sub hZ) hM bA bB bC bZ
    change sq (mixed H (G k) (G j) (T j k) (D j k) (U j) (U k) u -
      mixed A B C Z w a b v) ≤ _
    rw [mixed_split]
    exact (add_cost m₁ m₂).trans (add_le_add e₁ e₂)

private theorem checkedExpected :
  ∀ (K : Set E4) (u : E4 → C4) (U : Fin 4 → E4 → C4) (D : Fin 4 → Fin 4 → E4 → C4)
  (H : E4 → C4 →L[ℂ] C4) (G : Fin 4 → E4 → C4 →L[ℂ] C4)
  (T : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4) (F : ℕ → E4 → C4 →L[ℂ] C4) (L : ℝ),
  IsCompact K → Function.support u ⊆ K → (∀ j, Function.support (U j) ⊆ K) →
  (∀ j k, Function.support (D j k) ⊆ K) →
  MemLp u 2 volume → (∀ j, MemLp (U j) 2 volume) → (∀ j k, MemLp (D j k) 2 volume) →
  MemLp u 4 volume → (∀ j, MemLp (U j) 4 volume) →
  (∀ j, firstWeakJet u (U j) j) → (∀ j k, firstWeakJet (U j) (D j k) k) →
  Continuous H → (∀ n, ContDiff ℝ ∞ (F n)) → TendstoUniformlyOn F H atTop K →
  (∀ j, MemLp (G j) 4 volume) → (∀ j k, MemLp (T j k) 4 volume) →
  (∀ j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F n) x
    (S4StereographicMetric.basis j) - G j x) 4 (volume.restrict K)) atTop (𝓝 0)) →
  (∀ j k, Tendsto (fun n => eLpNorm (fun x =>
    fderiv ℝ (fun y => fderiv ℝ (F n) y (S4StereographicMetric.basis j)) x
      (S4StereographicMetric.basis k) - T j k x) 4 (volume.restrict K)) atTop (𝓝 0)) →
  0 ≤ L → (∀ x ∈ K, ‖H x‖ ≤ L) →
  (∀ j, (eLpNorm (G j) 4 volume).toReal ≤ L) →
  (∀ j k, (eLpNorm (T j k) 4 volume).toReal ≤ L) →
  let p := fun x => H x (u x)
  let P := fun j x => H x (U j x) + G j x (u x)
  let Q := fun j k x => (H x (D j k x) + G k x (U j x)) + (G j x (U k x) + T j k x (u x))
  Function.support p ⊆ K ∧ (∀ j, Function.support (P j) ⊆ K) ∧
  (∀ j k, Function.support (Q j k) ⊆ K) ∧
  MemLp p 2 volume ∧ (∀ j, MemLp (P j) 2 volume) ∧ (∀ j k, MemLp (Q j k) 2 volume) ∧
  (∀ j, firstWeakJet p (P j) j) ∧ (∀ j k, firstWeakJet (P j) (Q j k) k) ∧
  (eLpNorm p 2 volume).toReal ≤ L * (eLpNorm u 2 volume).toReal ∧
  (∀ j, (eLpNorm (P j) 2 volume).toReal ≤ L *
    ((eLpNorm (U j) 2 volume).toReal + (eLpNorm u 4 volume).toReal)) ∧
  (∀ j k, (eLpNorm (Q j k) 2 volume).toReal ≤ L *
    ((eLpNorm (D j k) 2 volume).toReal + (eLpNorm (U j) 4 volume).toReal +
     (eLpNorm (U k) 4 volume).toReal + (eLpNorm u 4 volume).toReal)) ∧
  ∀ (j k : Fin 4) (v a b w : E4 → C4) (A B C Z : E4 → C4 →L[ℂ] C4) (M : ℝ),
    Function.support w ⊆ K → MemLp w 2 volume →
    MemLp a 4 volume → MemLp b 4 volume → MemLp v 4 volume →
    Continuous A → MemLp B 4 volume → MemLp C 4 volume → MemLp Z 4 volume →
    0 ≤ M → (∀ x ∈ K, ‖H x - A x‖ ≤ M) →
    (eLpNorm (G k - B) 4 volume).toReal ≤ M →
    (eLpNorm (G j - C) 4 volume).toReal ≤ M →
    (eLpNorm (T j k - Z) 4 volume).toReal ≤ M →
    let q := fun x => (A x (w x) + B x (a x)) + (C x (b x) + Z x (v x))
    (eLpNorm (Q j k - q) 2 volume).toReal ≤
      L * ((eLpNorm (D j k - w) 2 volume).toReal + (eLpNorm (U j - a) 4 volume).toReal +
        (eLpNorm (U k - b) 4 volume).toReal + (eLpNorm (u - v) 4 volume).toReal) +
      M * ((eLpNorm w 2 volume).toReal + (eLpNorm a 4 volume).toReal +
        (eLpNorm b 4 volume).toReal + (eLpNorm v 4 volume).toReal) := whole_second_weak_jet_of_the_same_rough_coefficient_product

end KnotHolonomy.ProofExecution20261113.OriginalTheWholeSecondWeakJetOfTheSameRoughCoefficientProduct
