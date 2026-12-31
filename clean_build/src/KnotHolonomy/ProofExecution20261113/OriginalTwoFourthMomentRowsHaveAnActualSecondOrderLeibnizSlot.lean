import KnotHolonomy.ProofExecution20261113.OriginalStrongCompactCoefficientApproximationDifferentiatesTheWeakRowProduct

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoFourthMomentRowsHaveAnActualSecondOrderLeibnizSlot

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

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


private theorem off_support {K : Set E4} {u : E4 → C4}
    (hs : Function.support u ⊆ K) {x : E4} (hx : x ∉ K) : u x = 0 := by
  by_contra h
  exact hx (hs h)

private theorem cut_action {K : Set E4} (T : E4 → Op) {u : E4 → C4}
    (hs : Function.support u ⊆ K) :
    act (K.indicator T) u = act T u := by
  funext x
  by_cases hx : x ∈ K
  · exact congrArg (fun L : Op => L (u x)) (Set.indicator_of_mem hx T)
  · change (K.indicator T x) (u x) = T x (u x)
    rw [off_support hs hx, map_zero, map_zero]

-- A smooth operator on the ambient space need not have a finite global fourth moment.
private theorem compact_fourth {E : Type} [NormedAddCommGroup E]
    {K : Set E4} {T : E4 → E} (hK : IsCompact K) (hT : Continuous T) :
    MemLp (K.indicator T) 4 volume := by
  let μ : Measure E4 := volume.restrict K
  let : IsFiniteMeasure μ := ⟨by
    change volume.restrict K Set.univ < (⊤ : ℝ≥0∞)
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  obtain ⟨B, hB⟩ := hK.bddAbove_image hT.norm.continuousOn
  have hb : MemLp (fun _ : E4 => B) 4 μ := memLp_const B
  have hnorm : ∀ᵐ x ∂μ, ‖T x‖ ≤ B :=
    (ae_restrict_mem (μ := volume) hK.measurableSet).mono
      (fun x hx => hB ⟨x, hx, rfl⟩)
  have hm : AEStronglyMeasurable T μ := hT.aestronglyMeasurable
  exact (memLp_indicator_iff_restrict hK.measurableSet).mpr (hb.mono' hm hnorm)

private theorem cut_error {E : Type} [NormedAddCommGroup E]
    {K : Set E4} (hK : MeasurableSet K) (T : E4 → E) :
    Tendsto (fun _ : ℕ => eLpNorm (T - K.indicator T) 4 (volume.restrict K))
      atTop (𝓝 0) := by
  have he : T - K.indicator T =ᵐ[volume.restrict K] 0 := by
    filter_upwards [ae_restrict_mem hK] with x hx
    change T x - K.indicator T x = 0
    exact sub_eq_zero.mpr (Set.indicator_of_mem hx T).symm
  have hz : eLpNorm (T - K.indicator T) 4 (volume.restrict K) = 0 :=
    (eLpNorm_eq_zero_iff (by norm_num : (4 : ℝ≥0∞) ≠ 0)).mpr he
  exact (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr (fun _ => hz.symm)

private def row (v V : E4 → C4) (i : Fin 4) : Prop :=
  MemLp v 2 volume ∧ MemLp V 2 volume ∧ firstWeakJet v V i

-- Project the parent before substituting an indicator or a derivative for D.
private theorem constant_sequence {K : Set E4} {u U : E4 → C4} {i : Fin 4}
    {T D : E4 → Op} (hK : IsCompact K)
    (hs : Function.support u ⊆ K) (hS : Function.support U ⊆ K)
    (hu : MemLp u 2 volume) (hU : MemLp U 2 volume) (hu4 : MemLp u 4 volume)
    (hw : firstWeakJet u U i) (hT : ContDiff ℝ ∞ T) (hD : MemLp D 4 volume)
    (hlim : Tendsto (fun _ : ℕ => eLpNorm (dx T i - D) 4 (volume.restrict K))
      atTop (𝓝 0)) : row (act T u) (act T U + act D u) i := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image hT.continuous.norm.continuousOn
  have hbound (x : E4) (hx : x ∈ K) : ‖T x‖ ≤ max B 0 :=
    (hB ⟨x, hx, rfl⟩).trans (le_max_left B 0)
  have hconst : TendstoUniformlyOn (fun _ : ℕ => T) T atTop K :=
    fun _ he => Eventually.of_forall fun _ _ _ => refl_mem_uniformity he
  have parent :=
    compact_strong_approximation_differentiates_the_weak_product
      K u U i T D (fun _ => T) (max B 0)
      hK hs hS hu hU hu4 hw hT.continuous (fun _ => hT) hconst hD hlim
      (le_max_right B 0) hbound
  exact And.intro parent.2.2.1 (And.intro parent.2.2.2.1 parent.2.2.2.2.1)

private theorem remove_cut {v A B C : E4 → C4} {i : Fin 4}
    (h : row v (A + B) i) (e : B = C) : row v (A + C) i :=
  e ▸ h

private theorem smooth_product {K : Set E4} {u U : E4 → C4} {i : Fin 4}
    {T : E4 → Op} (hK : IsCompact K)
    (hs : Function.support u ⊆ K) (hS : Function.support U ⊆ K)
    (hu : MemLp u 2 volume) (hU : MemLp U 2 volume) (hu4 : MemLp u 4 volume)
    (hw : firstWeakJet u U i) (hT : ContDiff ℝ ∞ T) :
    row (act T u) (act T U + act (dx T i) u) i := by
  let D : E4 → Op := dx T i
  have hc : Continuous D := (dx_smooth (E := Op) hT i).continuous
  have hD : MemLp (K.indicator D) 4 volume := compact_fourth (E := Op) hK hc
  have h := constant_sequence (T := T) (D := K.indicator D) (i := i)
    hK hs hS hu hU hu4 hw hT hD (cut_error (E := Op) hK.measurableSet D)
  exact remove_cut (A := act T U) (B := act (K.indicator D) u)
    (C := act D u) h (cut_action D hs)

private theorem fourth_action_limit {K : Set E4} {G : E4 → Op}
    {F : ℕ → E4 → Op} {u : E4 → C4} (hK : MeasurableSet K)
    (hG : MemLp G 4 volume) (hF : ∀ n, Continuous (F n))
    (hlim : Tendsto (fun n => eLpNorm (F n - G) 4 (volume.restrict K)) atTop (𝓝 0))
    (hs : Function.support u ⊆ K) (hu : MemLp u 4 volume)
    : Tendsto (fun n => eLpNorm (act (F n) u - act G u) 2 volume) atTop (𝓝 0) := by
  have ht := ENNReal.Tendsto.mul_const hlim (Or.inr hu.eLpNorm_ne_top)
  rw [zero_mul] at ht
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.mp ht ε hε] with n hn
  have he : act (F n) u - act G u = act (K.indicator (F n - G)) u := by
    exact (cut_action (F n - G) hs).symm
  have hm : AEStronglyMeasurable (K.indicator (F n - G)) volume :=
    ((hF n).aestronglyMeasurable.sub hG.aestronglyMeasurable).indicator hK
  have hb := fourth_action_bound hm hu.aestronglyMeasurable
  have hind : eLpNorm (K.indicator (F n - G)) 4 volume =
      eLpNorm (F n - G) 4 (volume.restrict K) :=
    eLpNorm_indicator_eq_eLpNorm_restrict (f := F n - G) (p := 4) (μ := volume) hK
  have hmul := congrArg (fun z : ℝ≥0∞ => z * eLpNorm u 4 volume) hind
  rw [he]
  exact hb.trans (hmul.le.trans hn)

private theorem integral_pair_lp
    {f g : E4 → C4} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, inner ℂ (f x) (g x)) = inner ℂ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

private theorem smooth_lp {f : E4 → C4} (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp f 2 volume :=
  h.continuous.memLp_of_hasCompactSupport hc

private theorem smooth_dx_lp {f : E4 → C4} (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i : Fin 4) : MemLp (dx f i) 2 volume :=
  smooth_lp (dx_smooth h i) (hc.fderiv_apply ℝ (S4StereographicMetric.basis i))

private theorem pair_limit {φ v : E4 → C4} {V : ℕ → E4 → C4}
    (hφ : MemLp φ 2 volume) (hv : MemLp v 2 volume) (hV : ∀ n, MemLp (V n) 2 volume)
    (ht : Tendsto (fun n => (hV n).toLp _) atTop (𝓝 (hv.toLp _))) :
    Tendsto (fun n => pair φ (V n)) atTop (𝓝 (pair φ v)) := by
  have he (w : E4 → C4) (hw : MemLp w 2 volume) :
      pair φ w = inner ℂ (hφ.toLp φ) (hw.toLp w) := integral_pair_lp hφ hw
  rw [he v hv]
  exact ((tendsto_const_nhds (x := hφ.toLp φ)).inner (𝕜 := ℂ) ht).congr
    (fun n => (he _ (hV n)).symm)

private theorem limit_jet {p P : E4 → C4} {q Q : ℕ → E4 → C4} {i : Fin 4}
    (hp : MemLp p 2 volume) (hP : MemLp P 2 volume)
    (hq : ∀ n, MemLp (q n) 2 volume) (hQ : ∀ n, MemLp (Q n) 2 volume)
    (hj : ∀ n, firstWeakJet (q n) (Q n) i)
    (hv : Tendsto (fun n => eLpNorm (q n - p) 2 volume) atTop (𝓝 0))
    (hd : Tendsto (fun n => eLpNorm (Q n - P) 2 volume) atTop (𝓝 0)) :
    firstWeakJet p P i := by
  intro φ hφ hc
  have left := pair_limit (smooth_lp hφ hc) hP hQ
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Q hQ P hP).mpr hd)
  have right := pair_limit (smooth_dx_lp hφ hc i) hp hq
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' q hq p hp).mpr hv)
  have he (n : ℕ) : pair φ (Q n) = -pair (dx φ i) (q n) :=
    hj n φ hφ hc
  exact tendsto_nhds_unique left
    (right.neg.congr (fun n => (he n).symm))

-- Stay in eLpNorm until testing the jet. The smooth coefficient need not be
-- globally integrable, and we need no Lp representatives for either summand.
private theorem sum_limit {A B : ℕ → E4 → C4} {a b : E4 → C4}
    (ha : Tendsto (fun n => eLpNorm (A n - a) 2 volume) atTop (𝓝 0))
    (hb : Tendsto (fun n => eLpNorm (B n - b) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (A n + B n - (a + b)) 2 volume) atTop (𝓝 0) := by
  have h := ha.add hb
  rw [zero_add] at h
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.mp h ε hε] with n hn
  rw [add_sub_add_comm]
  exact (eLpNorm_add_le (f := A n - a) (g := B n - b) (μ := volume)
    (by norm_num : 1 ≤ (2 : ℝ≥0∞))).trans hn

private theorem derivative_limit {K : Set E4} {u U : E4 → C4}
    {H G : E4 → Op} {F D : ℕ → E4 → Op}
    (hK : MeasurableSet K) (hs : Function.support u ⊆ K) (hS : Function.support U ⊆ K)
    (hu : MemLp u 4 volume) (hU : MemLp U 4 volume)
    (hH : MemLp H 4 volume) (hG : MemLp G 4 volume)
    (hc : ∀ n, Continuous (F n)) (hd : ∀ n, Continuous (D n))
    (ha : Tendsto (fun n => eLpNorm (F n - H) 4 (volume.restrict K)) atTop (𝓝 0))
    (hb : Tendsto (fun n => eLpNorm (D n - G) 4 (volume.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (act (F n) U + act (D n) u -
      (act H U + act G u)) 2 volume) atTop (𝓝 0) :=
  sum_limit (A := fun n => act (F n) U) (B := fun n => act (D n) u)
    (a := act H U) (b := act G u)
    (fourth_action_limit (F := F) (G := H) (u := U) hK hH hc ha hS hU)
    (fourth_action_limit (F := D) (G := G) (u := u) hK hG hd hb hs hu)

private theorem derivative_estimate {H G : E4 → Op} {u U : E4 → C4}
    (hA : MemLp (act H U) 2 volume) (hB : MemLp (act G u) 2 volume)
    (bA : (eLpNorm (act H U) 2 volume).toReal ≤
      (eLpNorm H 4 volume).toReal * (eLpNorm U 4 volume).toReal)
    (bB : (eLpNorm (act G u) 2 volume).toReal ≤
      (eLpNorm G 4 volume).toReal * (eLpNorm u 4 volume).toReal) :
    (eLpNorm (act H U + act G u) 2 volume).toReal ≤
      (eLpNorm H 4 volume).toReal * (eLpNorm U 4 volume).toReal +
      (eLpNorm G 4 volume).toReal * (eLpNorm u 4 volume).toReal := by
  have ht := eLpNorm_add_le (f := act H U) (g := act G u) (μ := volume)
    (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hA.eLpNorm_ne_top, hB.eLpNorm_ne_top⟩) ht
  rw [ENNReal.toReal_add hA.eLpNorm_ne_top hB.eLpNorm_ne_top] at h
  exact h.trans (add_le_add bA bB)

private theorem product_support {K : Set E4} {u U : E4 → C4}
    (H G : E4 → Op) (hs : Function.support u ⊆ K) (hS : Function.support U ⊆ K) :
    Function.support (act H u) ⊆ K ∧
    Function.support (act H U + act G u) ⊆ K := by
  constructor
  · intro x hx
    by_contra hn
    apply hx
    change H x (u x) = 0
    exact (congrArg (fun v : C4 => H x v) (off_support hs hn)).trans (map_zero (H x))
  · intro x hx
    by_contra hn
    apply hx
    change H x (U x) + G x (u x) = 0
    rw [off_support hS hn, off_support hs hn, map_zero, map_zero, add_zero]

theorem two_fourth_moment_rows_have_a_weak_leibniz_slot :
    ∀ (K : Set E4) (u U : E4 → C4) (i : Fin 4)
      (H G : E4 → C4 →L[ℂ] C4) (F : ℕ → E4 → C4 →L[ℂ] C4),
      IsCompact K → Function.support u ⊆ K → Function.support U ⊆ K →
      MemLp u 2 volume → MemLp U 2 volume → MemLp u 4 volume → MemLp U 4 volume →
      firstWeakJet u U i → MemLp H 4 volume → MemLp G 4 volume →
      (∀ n, ContDiff ℝ ∞ (F n)) →
      Tendsto (fun n => eLpNorm (fun x => F n x - H x) 4 (volume.restrict K)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F n) x (S4StereographicMetric.basis i) - G x)
        4 (volume.restrict K)) atTop (𝓝 0) →
      let p := fun x => H x (u x)
      let P := fun x => H x (U x) + G x (u x)
      let q := fun n x => F n x (u x)
      let Q := fun n x => F n x (U x) + fderiv ℝ (F n) x (S4StereographicMetric.basis i) (u x)
      Function.support p ⊆ K ∧ Function.support P ⊆ K ∧
      MemLp p 2 volume ∧ MemLp P 2 volume ∧ firstWeakJet p P i ∧
      (eLpNorm p 2 volume).toReal ≤ (eLpNorm H 4 volume).toReal * (eLpNorm u 4 volume).toReal ∧
      (eLpNorm P 2 volume).toReal ≤ (eLpNorm H 4 volume).toReal * (eLpNorm U 4 volume).toReal +
        (eLpNorm G 4 volume).toReal * (eLpNorm u 4 volume).toReal ∧
      (∀ n, MemLp (q n) 2 volume ∧ MemLp (Q n) 2 volume) ∧
      Tendsto (fun n => eLpNorm (q n - p) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (Q n - P) 2 volume) atTop (𝓝 0) := by
  intro K u U i H G F hK hs hS hu hU hu4 hU4 hw hH hG hF ha hb p P q Q
  have supportRows := product_support H G hs hS
  have val := fourth_action (G := H) (u := u) hH hu4
  have termA := fourth_action (G := H) (u := U) hH hU4
  have termB := fourth_action (G := G) (u := u) hG hu4
  have hp : MemLp p 2 volume := val.1
  have hP : MemLp P 2 volume := termA.1.add termB.1
  have bP := derivative_estimate (H := H) (G := G) (u := u) (U := U)
    termA.1 termB.1 termA.2 termB.2
  have rows (n : ℕ) :
      MemLp (q n) 2 volume ∧ MemLp (Q n) 2 volume ∧ firstWeakJet (q n) (Q n) i :=
    smooth_product (T := F n) (i := i) (u := u) (U := U) hK hs hS hu hU hu4 hw (hF n)
  have hc (n : ℕ) : Continuous (F n) := (hF n).continuous
  let D : ℕ → E4 → Op := fun n => dx (F n) i
  have dc (n : ℕ) : Continuous (D n) := (dx_smooth (E := Op) (hF n) i).continuous
  have hv : Tendsto (fun n => eLpNorm (q n - p) 2 volume) atTop (𝓝 0) :=
    fourth_action_limit (F := F) (G := H) (u := u) hK.measurableSet hH hc ha hs hu4
  have hd : Tendsto (fun n => eLpNorm (Q n - P) 2 volume) atTop (𝓝 0) :=
    derivative_limit (F := F) (D := D) (H := H) (G := G) (u := u) (U := U)
      hK.measurableSet hs hS hu4 hU4 hH hG hc dc ha hb
  have hj : firstWeakJet p P i :=
    limit_jet (p := p) (P := P) (q := q) (Q := Q) (i := i) hp hP
      (fun n => (rows n).1) (fun n => (rows n).2.1) (fun n => (rows n).2.2) hv hd
  exact ⟨supportRows.1, supportRows.2, hp, hP, hj, val.2, bP,
    fun n => ⟨(rows n).1, (rows n).2.1⟩, hv, hd⟩

private theorem checkedExpected :
  ∀ (K : Set E4) (u U : E4 → C4) (i : Fin 4)
      (H G : E4 → C4 →L[ℂ] C4) (F : ℕ → E4 → C4 →L[ℂ] C4),
      IsCompact K → Function.support u ⊆ K → Function.support U ⊆ K →
      MemLp u 2 volume → MemLp U 2 volume → MemLp u 4 volume → MemLp U 4 volume →
      firstWeakJet u U i → MemLp H 4 volume → MemLp G 4 volume →
      (∀ n, ContDiff ℝ ∞ (F n)) →
      Tendsto (fun n => eLpNorm (fun x => F n x - H x) 4 (volume.restrict K)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F n) x (S4StereographicMetric.basis i) - G x)
        4 (volume.restrict K)) atTop (𝓝 0) →
      let p := fun x => H x (u x)
      let P := fun x => H x (U x) + G x (u x)
      let q := fun n x => F n x (u x)
      let Q := fun n x => F n x (U x) + fderiv ℝ (F n) x (S4StereographicMetric.basis i) (u x)
      Function.support p ⊆ K ∧ Function.support P ⊆ K ∧
      MemLp p 2 volume ∧ MemLp P 2 volume ∧ firstWeakJet p P i ∧
      (eLpNorm p 2 volume).toReal ≤ (eLpNorm H 4 volume).toReal * (eLpNorm u 4 volume).toReal ∧
      (eLpNorm P 2 volume).toReal ≤ (eLpNorm H 4 volume).toReal * (eLpNorm U 4 volume).toReal +
        (eLpNorm G 4 volume).toReal * (eLpNorm u 4 volume).toReal ∧
      (∀ n, MemLp (q n) 2 volume ∧ MemLp (Q n) 2 volume) ∧
      Tendsto (fun n => eLpNorm (q n - p) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (Q n - P) 2 volume) atTop (𝓝 0) := two_fourth_moment_rows_have_a_weak_leibniz_slot

end KnotHolonomy.ProofExecution20261113.OriginalTwoFourthMomentRowsHaveAnActualSecondOrderLeibnizSlot
