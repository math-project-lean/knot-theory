import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal Interval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4StrongActionVolterraCancellation

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B672:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_38ea92063826_B672_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B672" then
    IO.FS.withFile "B672_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev openTimeMeasure (t : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioo 0 t)

private abbrev positiveBand : Set ℝ := Ioc 0 1

private abbrev admissible {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : ℝ → H →L[ℂ] H) : Prop :=
  (∀ x : H, ContinuousOn (fun s : ℝ => A s x) positiveBand) ∧
  ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ positiveBand, ‖A s‖ ≤ M

private theorem continuousOn_strong_apply {Z : Type*} {H : Type u} [PseudoMetricSpace Z]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {D : Set Z}
    {A : ℝ → H →L[ℂ] H} (hA : admissible A) {a : Z → ℝ} {f : Z → H}
    (ha : ContinuousOn a D) (haD : MapsTo a D positiveBand)
    (hf : ContinuousOn f D) : ContinuousOn (fun z => A (a z) (f z)) D := by
  obtain ⟨M, hM, hbound⟩ := hA.2
  let K := M + 1
  have hK : 0 < K := by dsimp [K]; linarith
  rw [Metric.continuousOn_iff]
  intro z₀ hz₀ ε hε
  have hp : 0 < ε / (2 * K) := div_pos hε (by positivity)
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousOn_iff.mp hf z₀ hz₀ _ hp
  have hfixed : ContinuousOn (fun z => A (a z) (f z₀)) D :=
    (hA.1 (f z₀)).comp ha haD
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousOn_iff.mp hfixed z₀ hz₀ (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hdist => ?_⟩
  have hd₁ := h₁ z hz (hdist.trans_le (min_le_left _ _))
  have hd₂ := h₂ z hz (hdist.trans_le (min_le_right _ _))
  have hop : dist (A (a z) (f z)) (A (a z) (f z₀)) ≤ K * dist (f z) (f z₀) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    refine ((A (a z)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (hbound (a z) (haD hz)).trans (by dsimp [K]; linarith)
  have hsplit : K * (ε / (2 * K)) = ε / 2 := by
    field_simp [ne_of_gt hK]
  calc
    _ ≤ dist (A (a z) (f z)) (A (a z) (f z₀)) +
        dist (A (a z) (f z₀)) (A (a z₀) (f z₀)) := dist_triangle _ _ _
    _ ≤ K * dist (f z) (f z₀) + dist (A (a z) (f z₀)) (A (a z₀) (f z₀)) :=
      add_le_add hop le_rfl
    _ < K * (ε / (2 * K)) + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hd₁ hK) hd₂
    _ = ε := by rw [hsplit]; ring

private theorem binary_integrable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {A B : ℝ → H →L[ℂ] H} (hA : admissible A) (hB : admissible B)
    {t : ℝ} (ht : t ≤ 1) (x : H) :
    Integrable (fun s => A (t-s) (B s x)) (openTimeMeasure t) := by
  have hmem : MapsTo id (Ioo 0 t) positiveBand := fun _ hs => ⟨hs.1, hs.2.le.trans ht⟩
  have htime : MapsTo (fun s : ℝ => t-s) (Ioo 0 t) positiveBand := fun s hs =>
    ⟨sub_pos.mpr hs.2, (sub_le_self t hs.1.le).trans ht⟩
  have hc : ContinuousOn (fun s => A (t-s) (B s x)) (Ioo 0 t) :=
    continuousOn_strong_apply hA (continuous_const.sub continuous_id).continuousOn htime
      ((hB.1 x).mono hmem)
  obtain ⟨M, hM, hMb⟩ := hA.2
  obtain ⟨N, _, hNb⟩ := hB.2
  refine Integrable.of_bound (hc.aestronglyMeasurable measurableSet_Ioo) (M * (N * ‖x‖)) ?_
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
  exact ((A (t-s)).le_opNorm _).trans <|
    (mul_le_mul_of_nonneg_right (hMb _ (htime hs)) (norm_nonneg _)).trans <|
      mul_le_mul_of_nonneg_left
        (((B s).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hNb _ (hmem hs)) (norm_nonneg _)))
        hM

private theorem integral_translate_open_interval {H : Type u}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (g : ℝ → H) (r t : ℝ) :
    (∫ s in Ioo r t, g s) = ∫ v in Ioo 0 (t-r), g (v+r) := by
  let f := (Ioo r t).indicator g
  calc
    _ = ∫ s : ℝ, f s := (integral_indicator measurableSet_Ioo).symm
    _ = ∫ v : ℝ, f (v+r) := by
      have hemb : MeasurableEmbedding (fun v : ℝ => v+r) :=
        (MeasurableEquiv.addRight r).measurableEmbedding
      rw [← hemb.integral_map, map_add_right_eq_self]
    _ = ∫ v : ℝ, (Ioo 0 (t-r)).indicator (fun v => g (v+r)) v := by
      apply integral_congr_ae
      filter_upwards with v
      have hmem : v + r ∈ Ioo r t ↔ v ∈ Ioo 0 (t-r) := by
        constructor
        · rintro ⟨h₁, h₂⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h₁, h₂⟩
          exact ⟨by linarith, by linarith⟩
      by_cases hv : v ∈ Ioo 0 (t-r)
      · rw [show f (v+r) = g (v+r) from indicator_of_mem (hmem.mpr hv) _, indicator_of_mem hv]
      · rw [show f (v+r) = 0 from indicator_of_notMem (fun h => hv (hmem.mp h)) _,
          indicator_of_notMem hv]
    _ = _ := integral_indicator measurableSet_Ioo

run_cmd recordBoundary "STRONG_ACTION_BOUNDS_AND_OPEN_TRANSLATION"


theorem strongly_continuous_volterra_actions_associate_on_the_positive_time_triangle :
    ∀ (H : Type u) [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H],
    let mt := fun t : ℝ => (volume : Measure ℝ).restrict (Ioo (0 : ℝ) t)
    let band := Ioc (0 : ℝ) 1
    let adm := fun (K : ℝ → H →L[ℂ] H) =>
      (∀ x : H, ContinuousOn (fun s : ℝ => K s x) band) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ band, ‖K s‖ ≤ M
    ∀ (A B C : ℝ → H →L[ℂ] H), adm A → adm B → adm C →
    ∀ (t : ℝ) (x : H), 0 < t → t ≤ 1 →
    let lhs := fun s : ℝ => A (t-s) (∫ r, B (s-r) (C r x) ∂(mt s))
    let rhs := fun r : ℝ => (∫ v, A (t-r-v) (B v (C r x)) ∂(mt (t-r)));
    Integrable (fun s : ℝ => A (t-s) (B s x)) (mt t) ∧
    Integrable lhs (mt t) ∧ Integrable rhs (mt t) ∧
    (∫ s, lhs s ∂(mt t)) = (∫ r, rhs r ∂(mt t)) := by
  dsimp only
  intro H _ _ _ A B C hA hB hC t x _ ht
  let μ := openTimeMeasure t
  let D : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo 0 t ∧ p.2 ∈ Ioo 0 p.1}
  let G : ℝ × ℝ → H := fun p => A (t-p.1) (B (p.1-p.2) (C p.2 x))
  let F := D.indicator G
  have hD : MeasurableSet D := by
    refine IsOpen.measurableSet ?_
    exact (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst))
  have ha : MapsTo (fun p : ℝ × ℝ => t-p.1) D positiveBand := fun p hp =>
    ⟨sub_pos.mpr hp.1.2, (sub_le_self t hp.1.1.le).trans ht⟩
  have hb : MapsTo (fun p : ℝ × ℝ => p.1-p.2) D positiveBand := fun p hp =>
    ⟨sub_pos.mpr hp.2.2, (sub_le_self p.1 hp.2.1.le).trans (hp.1.2.le.trans ht)⟩
  have hc : MapsTo Prod.snd D positiveBand := fun _ hp =>
    ⟨hp.2.1, hp.2.2.le.trans (hp.1.2.le.trans ht)⟩
  have hG : ContinuousOn G D :=
    continuousOn_strong_apply hA (continuous_const.sub continuous_fst).continuousOn ha <|
      continuousOn_strong_apply hB (continuous_fst.sub continuous_snd).continuousOn hb <|
        (hC.1 x).comp continuous_snd.continuousOn hc
  have hF : Integrable F (μ.prod μ) := by
    obtain ⟨MA, hMA, hA'⟩ := hA.2
    obtain ⟨MB, hMB, hB'⟩ := hB.2
    obtain ⟨MC, hMC, hC'⟩ := hC.2
    refine Integrable.of_bound
      ((aestronglyMeasurable_indicator_iff hD).mpr (hG.aestronglyMeasurable hD))
      (MA * (MB * (MC * ‖x‖))) ?_
    filter_upwards with p
    by_cases hp : p ∈ D
    · change ‖D.indicator G p‖ ≤ _
      rw [indicator_of_mem hp]
      have h₁ : ‖C p.2 x‖ ≤ MC * ‖x‖ :=
        ((C p.2).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hC' _ (hc hp)) (norm_nonneg _))
      have h₂ : ‖B (p.1-p.2) (C p.2 x)‖ ≤ MB * (MC * ‖x‖) :=
        ((B (p.1-p.2)).le_opNorm _).trans <|
          (mul_le_mul_of_nonneg_right (hB' _ (hb hp)) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left h₁ hMB)
      exact ((A (t-p.1)).le_opNorm _).trans <|
        (mul_le_mul_of_nonneg_right (hA' _ (ha hp)) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left h₂ hMA)
    · change ‖D.indicator G p‖ ≤ _
      rw [indicator_of_notMem hp, norm_zero]
      positivity
  let left : ℝ → H := fun s => A (t-s) (∫ r, B (s-r) (C r x) ∂(openTimeMeasure s))
  let right : ℝ → H := fun r => ∫ v, A (t-r-v) (B v (C r x)) ∂(openTimeMeasure (t-r))
  have hleft (s : ℝ) (hs : s ∈ Ioo 0 t) : (∫ r, F (s,r) ∂μ) = left s := by
    have hslice : (fun r => F (s,r)) = (Ioo 0 s).indicator (fun r => G (s,r)) := by
      funext r
      by_cases hr : r ∈ Ioo 0 s
      · exact (indicator_of_mem (show (s,r) ∈ D from ⟨hs, hr⟩) G).trans
          (indicator_of_mem hr (fun r => G (s,r))).symm
      · exact (indicator_of_notMem (show (s,r) ∉ D from fun hp => hr hp.2) G).trans
          (indicator_of_notMem hr _).symm
    have hsub : Ioo 0 s ⊆ Ioo 0 t := fun _ hr => ⟨hr.1, hr.2.trans hs.2⟩
    rw [hslice, integral_indicator measurableSet_Ioo]
    change (∫ r, G (s,r) ∂((volume.restrict (Ioo 0 t)).restrict (Ioo 0 s))) = left s
    rw [Measure.restrict_restrict_of_subset hsub]
    exact (A (t-s)).integral_comp_comm (binary_integrable hB hC (hs.2.le.trans ht) x)
  have hright (r : ℝ) (hr : r ∈ Ioo 0 t) : (∫ s, F (s,r) ∂μ) = right r := by
    have hslice : (fun s => F (s,r)) = (Ioo r t).indicator (fun s => G (s,r)) := by
      funext s
      have hs : (s,r) ∈ D ↔ s ∈ Ioo r t := by
        constructor
        · intro h
          exact ⟨h.2.2, h.1.2⟩
        · intro h
          exact ⟨⟨hr.1.trans h.1, h.2⟩, ⟨hr.1, h.1⟩⟩
      by_cases h : s ∈ Ioo r t
      · exact (indicator_of_mem (hs.mpr h) G).trans (indicator_of_mem h (fun s => G (s,r))).symm
      · exact (indicator_of_notMem (fun hp => h (hs.mp hp)) G).trans (indicator_of_notMem h _).symm
    have hsub : Ioo r t ⊆ Ioo 0 t := fun _ hs => ⟨hr.1.trans hs.1, hs.2⟩
    rw [hslice, integral_indicator measurableSet_Ioo]
    change (∫ s, G (s,r) ∂((volume.restrict (Ioo 0 t)).restrict (Ioo r t))) = right r
    rw [Measure.restrict_restrict_of_subset hsub, integral_translate_open_interval]
    apply integral_congr_ae
    filter_upwards with v
    change A (t-(v+r)) (B ((v+r)-r) (C r x)) = A (t-r-v) (B v (C r x))
    rw [show t-(v+r) = t-r-v by ring, add_sub_cancel_right]
  have hleftAE : (fun s => ∫ r, F (s,r) ∂μ) =ᵐ[μ] left := by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    exact hleft s hs
  have hrightAE : (fun r => ∫ s, F (s,r) ∂μ) =ᵐ[μ] right := by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with r hr
    exact hright r hr
  refine ⟨binary_integrable hA hB ht x, hF.integral_prod_left.congr hleftAE,
    hF.integral_prod_right.congr hrightAE, ?_⟩
  exact (integral_congr_ae hleftAE).symm.trans
    ((integral_integral_swap (f := fun s r => F (s,r)) hF).trans (integral_congr_ae hrightAE))

run_cmd recordBoundary "BOCHNER_TRIANGLE_ASSOCIATION"


theorem right_volterra_correction_cancels_the_same_spectral_duhamel_residual :
    ∀ (H : Type u) [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H],
    let mt := fun t : ℝ => (volume : Measure ℝ).restrict (Ioo (0 : ℝ) t)
    let band := Ioc (0 : ℝ) 1
    let adm := fun (K : ℝ → H →L[ℂ] H) =>
      (∀ x : H, ContinuousOn (fun s : ℝ => K s x) band) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ band, ‖K s‖ ≤ M
    let conv := fun (A B : ℝ → H →L[ℂ] H) (t : ℝ) (x : H) =>
      ∫ s, A (t-s) (B s x) ∂(mt t)
    ∀ (U T R S : ℝ → H →L[ℂ] H), adm U → adm T → adm R → adm S →
      (∀ t ∈ band, ∀ x : H, U t x = T t x + conv T R t x) →
      (∀ t ∈ band, ∀ x : H, R t x + S t x + conv R S t x = 0) →
      ∀ t ∈ band, ∀ x : H,
        Integrable (fun s : ℝ => U (t-s) (S s x)) (mt t) ∧
        U t x + conv U S t x = T t x := by
  dsimp only
  intro H _ _ _ U T R S hU hT hR hS hDuhamel hResidual t ht x
  let μ := openTimeMeasure t
  let TR : ℝ → H := fun s => T (t-s) (R s x)
  let TS : ℝ → H := fun s => T (t-s) (S s x)
  let left : ℝ → H := fun s =>
    T (t-s) (∫ r, R (s-r) (S r x) ∂(openTimeMeasure s))
  let right : ℝ → H := fun s =>
    ∫ v, T (t-s-v) (R v (S s x)) ∂(openTimeMeasure (t-s))
  have htriangle : Integrable TR μ ∧ Integrable left μ ∧ Integrable right μ ∧
      (∫ s, left s ∂μ) = (∫ s, right s ∂μ) :=
    strongly_continuous_volterra_actions_associate_on_the_positive_time_triangle
      H T R S hT hR hS t x ht.1 ht.2
  obtain ⟨hTR, hl, hr, hassoc⟩ := htriangle
  have hTS : Integrable TS μ := binary_integrable hT hS ht.2 x
  have hUS : Integrable (fun s => U (t-s) (S s x)) μ := binary_integrable hU hS ht.2 x
  have hsum :
      (fun s => U (t-s) (S s x)) =ᵐ[μ] fun s => TS s + right s := by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    have hpos : t-s ∈ positiveBand :=
      ⟨sub_pos.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩
    exact hDuhamel (t-s) hpos (S s x)
  have hzero : (fun s => TR s + TS s + left s) =ᵐ[μ] 0 := by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    have hpos : s ∈ positiveBand := ⟨hs.1, hs.2.le.trans ht.2⟩
    have h := congrArg (T (t-s)) (hResidual s hpos x)
    simp only [map_add, map_zero] at h
    exact h
  have hcancel : (∫ s, TR s ∂μ) + (∫ s, TS s ∂μ) + (∫ s, left s ∂μ) = 0 := by
    calc
      _ = (∫ s, TR s + TS s ∂μ) + (∫ s, left s ∂μ) :=
        congrArg (· + (∫ s, left s ∂μ)) (integral_add hTR hTS).symm
      _ = ∫ s, (TR s + TS s) + left s ∂μ := (integral_add (hTR.add hTS) hl).symm
      _ = 0 := (integral_congr_ae hzero).trans (integral_zero ℝ H)
  have hUScalc : (∫ s, U (t-s) (S s x) ∂μ) = (∫ s, TS s ∂μ) + (∫ s, left s ∂μ) :=
    (integral_congr_ae hsum).trans <| (integral_add hTS hr).trans <|
      congrArg ((∫ s, TS s ∂μ) + ·) hassoc.symm
  refine ⟨hUS, ?_⟩
  change U t x + (∫ s, U (t-s) (S s x) ∂μ) = T t x
  calc
    _ = (T t x + ∫ s, TR s ∂μ) + ((∫ s, TS s ∂μ) + (∫ s, left s ∂μ)) :=
      congrArg₂ (· + ·) (hDuhamel t ht x) hUScalc
    _ = T t x + ((∫ s, TR s ∂μ) + (∫ s, TS s ∂μ) + (∫ s, left s ∂μ)) := by abel
    _ = T t x := by rw [hcancel, add_zero]

run_cmd recordBoundary "RIGHT_VOL_T_S_CANCELLATION"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4StrongActionVolterraCancellation
