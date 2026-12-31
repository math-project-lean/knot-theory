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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSmoothedCutAndItsFirstCoefficientJetHaveOneBound

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

private abbrev Op := C4 →L[ℂ] C4
private abbrev dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E4 → E) (i : Fin 4) (x : E4) := fderiv ℝ f x (S4StereographicMetric.basis i)

private theorem dx_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E4 → E} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (dx f i) :=
  (ContinuousLinearMap.apply ℝ E (S4StereographicMetric.basis i)).contDiff.comp
    (hf.fderiv_right (by simp))

private theorem dx_cut {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ρ : E4 → ℝ} {F B : E4 → V}
    (hρ : ContDiff ℝ ∞ ρ) (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B)
    (j : Fin 4) (x : E4) :
    dx (fun y => ρ y • F y + B y) j x =
      (dx ρ j x • F x + ρ x • dx F j x) + dx B j x := by
  have a := hρ.differentiable (by simp) x
  have b := hF.differentiable (by simp) x
  have c := hB.differentiable (by simp) x
  change fderiv ℝ (ρ • F + B) x (S4StereographicMetric.basis j) = _
  rw [fderiv_add (a.smul b) c, fderiv_smul a b]
  change (ρ x • dx F j x + dx ρ j x • F x) + dx B j x = _
  rw [add_comm (ρ x • dx F j x)]

private theorem dx_cut_split {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ρ : E4 → ℝ} {F B : E4 → V}
    (hρ : ContDiff ℝ ∞ ρ) (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B)
    (j k : Fin 4) :
    dx (dx (fun y => ρ y • F y + B y) j) k = fun x =>
      (dx ρ k x • dx F j x + ρ x • dx (dx F j) k x) +
        dx (fun y => dx ρ j y • F y + dx B j y) k x := by
  let R := fun y => dx ρ j y • F y + dx B j y
  have hr : ContDiff ℝ ∞ R :=
    ((dx_smooth hρ j).smul hF).add (dx_smooth hB j)
  have he : dx (fun y => ρ y • F y + B y) j =
      fun y => ρ y • dx F j y + R y := by
    funext y
    exact (dx_cut hρ hF hB j y).trans
      ((congrArg (fun z : V => z + dx B j y) (add_comm _ _)).trans (add_assoc _ _ _))
  exact (congrArg (fun t : E4 → V => dx t k) he).trans
    (funext (dx_cut hρ (dx_smooth hF j) hr k))

private theorem compact_bound {E : Type} [NormedAddCommGroup E]
    {K : Set E4} (hK : IsCompact K) {f : E4 → E} (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨D, hD⟩ := hK.bddAbove_image hf.norm.continuousOn
  exact ⟨max D 0, le_max_right _ _, fun x hx =>
    (hD ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩

private theorem compact_jet_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E4} (hK : IsCompact K) {f : E4 → E} (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ K → ‖dx f i x‖ ≤ C := by
  choose C hC hc using fun i => compact_bound hK (dx_smooth hf i).continuous
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  intro i x hx
  exact (hc i x hx).trans
    (Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ i))

private theorem uniform_cut {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set E4} {ρ : E4 → ℝ} {H B : E4 → V}
    {F : ℕ → E4 → V} {C : ℝ} (hC : 0 ≤ C) (hc : ∀ x ∈ K, ‖ρ x‖ ≤ C)
    (hlim : TendstoUniformlyOn F H atTop K) :
    TendstoUniformlyOn (fun n x => ρ x • F n x + B x)
      (fun x => ρ x • H x + B x) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε / (C + 1)
  have hd : 0 < δ := div_pos hε (by positivity)
  have hs : C * δ < ε := by
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left (lt_add_one C) hd).trans_eq
      (div_mul_cancel₀ ε (by positivity : C + 1 ≠ 0))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hd] with n hn
  intro x hx
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, ← dist_eq_norm]
  exact (mul_le_mul (hc x hx) (hn x hx).le dist_nonneg hC).trans_lt hs

-- The same finite mass controls bounded inputs and all uniform errors.
private def mass (K : Set E4) : ℝ≥0∞ :=
  (volume.restrict K) univ ^ (4 : ℝ≥0∞).toReal⁻¹

private theorem mass_finite {K : Set E4} (hK : IsCompact K) : mass K ≠ (⊤ : ℝ≥0∞) := by
  have ht : (volume.restrict K) univ ≠ (⊤ : ℝ≥0∞) := by
    rw [Measure.restrict_apply_univ]
    exact (hK.measure_lt_top (μ := volume)).ne
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ (4 : ℝ≥0∞).toReal⁻¹) ht

private theorem bounded_fourth {V : Type} [NormedAddCommGroup V]
    {K : Set E4} (hK : IsCompact K)
    {f : E4 → V} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ x ∈ K, ‖f x‖ ≤ C) :
    MemLp f 4 (volume.restrict K) ∧
      (eLpNorm f 4 (volume.restrict K)).toReal ≤ (mass K).toReal * C := by
  have hm : AEStronglyMeasurable f (volume.restrict K) := hf.aestronglyMeasurable
  have hb : ∀ᵐ x ∂volume.restrict K, ‖f x‖ ≤ C :=
    (ae_restrict_mem (μ := volume) hK.measurableSet).mono hc
  have he : eLpNorm f 4 (volume.restrict K) ≤ mass K * ENNReal.ofReal C :=
    eLpNorm_le_of_ae_bound hm hb
  have ht : mass K * ENNReal.ofReal C ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (mass_finite hK) ENNReal.ofReal_ne_top
  have hr := ENNReal.toReal_mono ht he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hr
  exact ⟨memLp_iff.mpr (he.trans_lt (lt_top_iff_ne_top.mpr ht)), hr⟩

private theorem small_factor {M ε : ℝ≥0∞} (hM : M ≠ (⊤ : ℝ≥0∞)) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ M * ENNReal.ofReal δ ≤ ε := by
  have h := ENNReal.Tendsto.const_mul (a := M)
    (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    (Or.inr hM)
  rw [ENNReal.ofReal_zero, mul_zero] at h
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.mp h ε he).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

private theorem uniform_fourth {V : Type} [NormedAddCommGroup V]
    {K : Set E4} (hK : IsCompact K)
    {H : E4 → V} {F : ℕ → E4 → V} (hH : Continuous H) (hF : ∀ n, Continuous (F n))
    (hl : TendstoUniformlyOn F H atTop K) :
    Tendsto (fun n => eLpNorm (F n - H) 4 (volume.restrict K)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ, hd, hs⟩ := small_factor (mass_finite hK) hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl δ hd] with n hn
  have hm : AEStronglyMeasurable (F n - H) (volume.restrict K) :=
    ((hF n).sub hH).aestronglyMeasurable
  have he : ∀ᵐ x ∂volume.restrict K, ‖(F n - H) x‖ ≤ δ := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact (hn x hx).le
  exact (eLpNorm_le_of_ae_bound (p := 4) hm he).trans hs

private def Piece {V : Type} [NormedAddCommGroup V]
    (K : Set E4) (C : ℝ) (X : E4 → V) (f : ℕ → E4 → V) : Prop :=
  MemLp X 4 (volume.restrict K) ∧ (eLpNorm X 4 (volume.restrict K)).toReal ≤ C ∧
  (∀ n, Continuous (f n)) ∧
  Tendsto (fun n => eLpNorm (f n - X) 4 (volume.restrict K)) atTop (𝓝 0)

private theorem Piece.plus {V : Type} [NormedAddCommGroup V]
    {K : Set E4} {C D : ℝ} {X Y : E4 → V} {f g : ℕ → E4 → V}
    (hx : Piece K C X f) (hy : Piece K D Y g) :
    Piece K (C + D) (X + Y) (fun n => f n + g n) := by
  obtain ⟨hm, hb, hc, hl⟩ := hx
  obtain ⟨hn, hd, he, ht⟩ := hy
  refine ⟨hm.add hn, ?_, fun n => (hc n).add (he n), ?_⟩
  · have ha := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hm.eLpNorm_ne_top, hn.eLpNorm_ne_top⟩)
      (eLpNorm_add_le (f := X) (g := Y) (μ := volume.restrict K) (by norm_num : 1 ≤ (4 : ℝ≥0∞)))
    rw [ENNReal.toReal_add hm.eLpNorm_ne_top hn.eLpNorm_ne_top] at ha
    exact ha.trans (add_le_add hb hd)
  · have ha := hl.add ht
    rw [zero_add] at ha
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_nhds_zero.mp ha ε hε] with n hh
    rw [add_sub_add_comm]
    exact (eLpNorm_add_le (f := f n - X) (g := g n - Y) (μ := volume.restrict K)
      (by norm_num : 1 ≤ (4 : ℝ≥0∞))).trans hh

private theorem Piece.scale {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set E4} (hK : IsCompact K)
    {C D : ℝ} {X : E4 → V} {f : ℕ → E4 → V} {a : E4 → ℝ}
    (hx : Piece K D X f) (ha : Continuous a) (hC : 0 ≤ C) (hb : ∀ x ∈ K, ‖a x‖ ≤ C) :
    Piece K (C * D) (fun x => a x • X x) (fun n x => a x • f n x) := by
  obtain ⟨hm, hd, hf, hl⟩ := hx
  have hh (Y : E4 → V) : ∀ᵐ x ∂volume.restrict K, ‖a x • Y x‖ ≤ C * ‖Y x‖ := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
  have hmeas : AEStronglyMeasurable (fun x => a x • X x) (volume.restrict K) :=
    ha.aestronglyMeasurable.smul hm.aestronglyMeasurable
  refine ⟨hm.of_le_mul hmeas (hh X), ?_, fun n => ha.smul (hf n), ?_⟩
  · have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas (hh X) 4
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.eLpNorm_ne_top) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left hd hC)
  · have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hl (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_nhds_zero.mp ht ε hε] with n hn
    have he : (fun x => a x • f n x) - (fun x => a x • X x) =
        (fun x => a x • (f n - X) x) := funext fun x => (smul_sub (a x) (f n x) (X x)).symm
    rw [he]
    have hme : AEStronglyMeasurable (fun x => a x • (f n - X) x) (volume.restrict K) :=
      ha.aestronglyMeasurable.smul ((hf n).aestronglyMeasurable.sub hm.aestronglyMeasurable)
    exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hme (hh (f n - X)) 4).trans hn

private def Output {V : Type} [NormedAddCommGroup V]
    (K : Set E4) (L : ℝ) (W : E4 → V) (u : ℕ → E4 → V) : Prop :=
  MemLp W 4 volume ∧ (eLpNorm W 4 volume).toReal ≤ L ∧
    Tendsto (fun n => eLpNorm (u n - W) 4 (volume.restrict K)) atTop (𝓝 0)

private theorem Piece.cut {V : Type} [NormedAddCommGroup V]
    {K : Set E4} (hK : IsCompact K)
    {C D : ℝ} {X : E4 → V} {f : ℕ → E4 → V} (hx : Piece K C X f) (h : C ≤ D) :
    Output K D (K.indicator X) f := by
  obtain ⟨hm, hb, _, hl⟩ := hx
  refine ⟨(memLp_indicator_iff_restrict hK.measurableSet).mpr hm, ?_, ?_⟩
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet]
    exact hb.trans h
  · apply hl.congr
    intro n
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact congrArg (fun v : V => f n x - v) (Set.indicator_of_mem hx X).symm

private def CanCombine (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Set E4) (ρ : E4 → ℝ) (E L : ℝ) : Prop :=
  ∀ (i : Fin 4) (X Y Z : E4 → V) (f g h : ℕ → E4 → V),
    Piece K E X f → Piece K E Y g → Piece K E Z h →
      Output K L (K.indicator (fun x => (dx ρ i x • X x + ρ x • Y x) + Z x))
        (fun n x => (dx ρ i x • f n x + ρ x • g n x) + h n x)

private theorem assemble (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set E4} {ρ : E4 → ℝ} (hK : IsCompact K) (hρ : ContDiff ℝ ∞ ρ)
    {a c E L : ℝ} (ha : 0 ≤ a) (ha' : ∀ x ∈ K, ‖ρ x‖ ≤ a)
    (hc : 0 ≤ c) (hc' : ∀ i x, x ∈ K → ‖dx ρ i x‖ ≤ c)
    (hl : c * E + a * E + E ≤ L) : CanCombine V K ρ E L := by
  intro i X Y Z f g h hx hy hz
  have hp := Piece.scale hK hx (dx_smooth hρ i).continuous hc (hc' i)
  have hq := Piece.scale hK hy hρ.continuous ha ha'
  exact Piece.cut hK (Piece.plus (Piece.plus hp hq) hz) hl

private theorem constant_derivative {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set E4} {B : E4 → V}
    (hK : IsCompact K) (hB : ContDiff ℝ ∞ B) {d E : ℝ} (hd : 0 ≤ d)
    (hd' : ∀ i x, x ∈ K → ‖dx B i x‖ ≤ d) (he : (mass K).toReal * d ≤ E)
    (i : Fin 4) : Piece K E (dx B i) (fun _ => dx B i) := by
  have hc := (dx_smooth hB i).continuous
  obtain ⟨hm, ht⟩ := bounded_fourth hK hc hd (hd' i)
  have hz : eLpNorm (dx B i - dx B i) 4 (volume.restrict K) = 0 := by
    rw [sub_self, eLpNorm_zero]
  exact ⟨hm, ht.trans he, fun _ => hc,
    (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr (fun _ => hz.symm)⟩

private theorem cut_costs {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set E4} {ρ : E4 → ℝ} {B : E4 → V}
    (hK : IsCompact K) (hρ : ContDiff ℝ ∞ ρ) (hB : ContDiff ℝ ∞ B)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ E L : ℝ, 0 ≤ L ∧ D ≤ E ∧ (mass K).toReal * D ≤ E ∧
      CanCombine V K ρ E L ∧ (∀ i, Piece K E (dx B i) (fun _ => dx B i)) ∧
      (∀ H : E4 → V, (∀ x ∈ K, ‖H x‖ ≤ D) → ∀ x ∈ K, ‖ρ x • H x + B x‖ ≤ L) ∧
      (∀ (F : ℕ → E4 → V) (H : E4 → V), TendstoUniformlyOn F H atTop K →
        TendstoUniformlyOn (fun n x => ρ x • F n x + B x)
          (fun x => ρ x • H x + B x) atTop K) := by
  obtain ⟨a, ha, ha'⟩ := compact_bound hK hρ.continuous
  obtain ⟨b, hb, hb'⟩ := compact_bound hK hB.continuous
  obtain ⟨c, hc, hc'⟩ := compact_jet_bound hK hρ
  obtain ⟨d, hd, hd'⟩ := compact_jet_bound hK hB
  let E := max D (max ((mass K).toReal * D) ((mass K).toReal * d))
  let L := max (a * D + b) (c * E + a * E + E)
  have hL : 0 ≤ L := (add_nonneg (mul_nonneg ha hD) hb).trans (le_max_left _ _)
  have he : (mass K).toReal * D ≤ E := (le_max_left _ _).trans (le_max_right _ _)
  have hdE : (mass K).toReal * d ≤ E := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨E, L, hL, le_max_left _ _, he,
    assemble V hK hρ ha ha' hc hc' (le_max_right (a * D + b) (c * E + a * E + E)),
    constant_derivative hK hB hd hd' hdE, ?_, ?_⟩
  · intro H hH x hx
    refine (norm_add_le (ρ x • H x) (B x)).trans ?_
    rw [norm_smul]
    exact (add_le_add (mul_le_mul (ha' x hx) (hH x hx) (norm_nonneg _) ha)
      (hb' x hx)).trans (le_max_left _ _)
  · exact fun F H hl => uniform_cut (B := B) ha ha' hl

private theorem derivative_output {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set E4} {ρ : E4 → ℝ} {B H G : E4 → V}
    {F : ℕ → E4 → V} {D E L : ℝ} (hK : IsCompact K)
    (hρ : ContDiff ℝ ∞ ρ) (hB : ContDiff ℝ ∞ B)
    (hD : 0 ≤ D) (hDE : D ≤ E) (hHE : (mass K).toReal * D ≤ E)
    (combine : CanCombine V K ρ E L) (hH : Continuous H) (hHb : ∀ x ∈ K, ‖H x‖ ≤ D)
    (hF : ∀ n, ContDiff ℝ ∞ (F n)) (hlim : TendstoUniformlyOn F H atTop K)
    (i : Fin 4) (hZ : Piece K E (dx B i) (fun _ => dx B i))
    (hG : MemLp G 4 volume) (hGb : (eLpNorm G 4 volume).toReal ≤ D)
    (hGl : Tendsto (fun n => eLpNorm (dx (F n) i - G) 4 (volume.restrict K)) atTop (𝓝 0)) :
    Output K L (K.indicator (fun x => (dx ρ i x • H x + ρ x • G x) + dx B i x))
      (fun n => dx (fun x => ρ x • F n x + B x) i) := by
  obtain ⟨hm, ht⟩ := bounded_fourth hK hH hD hHb
  have h0 : Piece K E H F :=
    ⟨hm, ht.trans hHE, fun n => (hF n).continuous,
      uniform_fourth hK hH (fun n => (hF n).continuous) hlim⟩
  have hle : (eLpNorm G 4 (volume.restrict K)).toReal ≤ (eLpNorm G 4 volume).toReal :=
    ENNReal.toReal_mono hG.eLpNorm_ne_top (eLpNorm_mono_measure G Measure.restrict_le_self)
  have h1 : Piece K E G (fun n => dx (F n) i) :=
    ⟨hG.restrict K, hle.trans (hGb.trans hDE), fun n => (dx_smooth (hF n) i).continuous, hGl⟩
  have he : (fun n => dx (fun x => ρ x • F n x + B x) i) =
      fun n x => (dx ρ i x • F n x + ρ x • dx (F n) i x) + dx B i x :=
    funext fun n => funext (dx_cut hρ (hF n) hB i)
  rw [he]
  exact combine i H G (dx B i) F (fun n => dx (F n) i) (fun _ => dx B i) h0 h1 hZ

theorem the_actual_smoothed_cut_and_its_first_coefficient_jet_have_one_bound :
    ∀ (K : Set E4) (ρ : E4 → ℝ) (B : E4 → C4 →L[ℂ] C4),
    IsCompact K → ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ B →
    ∀ D : ℝ, 0 ≤ D → ∃ L : ℝ, 0 ≤ L ∧
    (∀ (i : Fin 4) (X Y Z : E4 → C4 →L[ℂ] C4) (f g h : ℕ → E4 → C4 →L[ℂ] C4),
      MemLp X 4 (volume.restrict K) → (eLpNorm X 4 (volume.restrict K)).toReal ≤ D →
      (∀ n, Continuous (f n)) →
      Tendsto (fun n => eLpNorm (f n - X) 4 (volume.restrict K)) atTop (𝓝 0) →
      MemLp Y 4 (volume.restrict K) → (eLpNorm Y 4 (volume.restrict K)).toReal ≤ D →
      (∀ n, Continuous (g n)) →
      Tendsto (fun n => eLpNorm (g n - Y) 4 (volume.restrict K)) atTop (𝓝 0) →
      MemLp Z 4 (volume.restrict K) → (eLpNorm Z 4 (volume.restrict K)).toReal ≤ D →
      (∀ n, Continuous (h n)) →
      Tendsto (fun n => eLpNorm (h n - Z) 4 (volume.restrict K)) atTop (𝓝 0) →
      let W := K.indicator (fun x =>
        (fderiv ℝ ρ x (S4StereographicMetric.basis i) • X x + ρ x • Y x) + Z x)
      MemLp W 4 volume ∧ (eLpNorm W 4 volume).toReal ≤ L ∧
      Tendsto (fun n => eLpNorm (fun x =>
        ((fderiv ℝ ρ x (S4StereographicMetric.basis i) • f n x + ρ x • g n x) + h n x) - W x)
          4 (volume.restrict K)) atTop (𝓝 0)) ∧
    ∀ (H : E4 → C4 →L[ℂ] C4) (G : Fin 4 → E4 → C4 →L[ℂ] C4)
      (F : ℕ → E4 → C4 →L[ℂ] C4),
    Continuous H → (∀ x ∈ K, ‖H x‖ ≤ D) →
    (∀ n, ContDiff ℝ ∞ (F n)) → TendstoUniformlyOn F H atTop K →
    (∀ i, MemLp (G i) 4 volume) → (∀ i, (eLpNorm (G i) 4 volume).toReal ≤ D) →
    (∀ i, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (F n) x (S4StereographicMetric.basis i) - G i x)
      4 (volume.restrict K)) atTop (𝓝 0)) →
    let Hρ := fun x => ρ x • H x + B x
    let Gρ := fun j => K.indicator (fun x =>
      (fderiv ℝ ρ x (S4StereographicMetric.basis j) • H x + ρ x • G j x) +
        fderiv ℝ B x (S4StereographicMetric.basis j))
    let Fρ := fun n x => ρ x • F n x + B x
    Continuous Hρ ∧ (∀ x ∈ K, ‖Hρ x‖ ≤ L) ∧
    (∀ n, ContDiff ℝ ∞ (Fρ n)) ∧ TendstoUniformlyOn Fρ Hρ atTop K ∧
    (∀ i, MemLp (Gρ i) 4 volume) ∧ (∀ i, (eLpNorm (Gρ i) 4 volume).toReal ≤ L) ∧
    (∀ i, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (Fρ n) x (S4StereographicMetric.basis i) - Gρ i x)
      4 (volume.restrict K)) atTop (𝓝 0)) ∧
    (∀ n i x, fderiv ℝ (Fρ n) x (S4StereographicMetric.basis i) =
      (fderiv ℝ ρ x (S4StereographicMetric.basis i) • F n x +
        ρ x • fderiv ℝ (F n) x (S4StereographicMetric.basis i)) +
      fderiv ℝ B x (S4StereographicMetric.basis i)) ∧
    (∀ n j k x,
      fderiv ℝ (fun y => fderiv ℝ (Fρ n) y (S4StereographicMetric.basis j)) x
        (S4StereographicMetric.basis k) =
      (fderiv ℝ ρ x (S4StereographicMetric.basis k) •
          fderiv ℝ (F n) x (S4StereographicMetric.basis j) +
        ρ x • fderiv ℝ (fun y => fderiv ℝ (F n) y (S4StereographicMetric.basis j)) x
          (S4StereographicMetric.basis k)) +
      fderiv ℝ (fun y =>
        fderiv ℝ ρ y (S4StereographicMetric.basis j) • F n y +
          fderiv ℝ B y (S4StereographicMetric.basis j)) x
        (S4StereographicMetric.basis k)) ∧
    ∀ (u U : E4 → C4) (i : Fin 4),
    Function.support u ⊆ K → Function.support U ⊆ K →
    MemLp u 2 volume → MemLp U 2 volume → MemLp u 4 volume →
    firstWeakJet u U i →
    let p := fun x => Hρ x (u x)
    let P := fun x => Hρ x (U x) + Gρ i x (u x)
    Function.support p ⊆ K ∧ Function.support P ⊆ K ∧
    MemLp p 2 volume ∧ MemLp P 2 volume ∧ firstWeakJet p P i ∧
    (eLpNorm p 2 volume).toReal ≤ L * (eLpNorm u 2 volume).toReal ∧
    (eLpNorm P 2 volume).toReal ≤ L * (eLpNorm U 2 volume).toReal +
      (eLpNorm (Gρ i) 4 volume).toReal * (eLpNorm u 4 volume).toReal := by
  intro K ρ B hK hρ hB D hD
  obtain ⟨E, L, hL, hDE, hHE, combine, hZ, hbound, hunif⟩ :=
    cut_costs (V := Op) hK hρ hB hD
  refine ⟨L, hL, ?_, ?_⟩
  · intro i X Y Z f g h mx bx cx lx my by' cy ly mz bz cz lz
    exact combine i X Y Z f g h
      ⟨mx, bx.trans hDE, cx, lx⟩ ⟨my, by'.trans hDE, cy, ly⟩ ⟨mz, bz.trans hDE, cz, lz⟩
  intro H G F hH hHb hF hlim hG hGb hGl Hρ Gρ Fρ
  have hHρ : Continuous Hρ := (hρ.continuous.smul hH).add hB.continuous
  have hHρb : ∀ x ∈ K, ‖Hρ x‖ ≤ L := hbound H hHb
  have hFρ (n : ℕ) : ContDiff ℝ ∞ (Fρ n) := (hρ.smul (hF n)).add hB
  have hFρl : TendstoUniformlyOn Fρ Hρ atTop K := hunif F H hlim
  have hGρ (i : Fin 4) : MemLp (Gρ i) 4 volume ∧ (eLpNorm (Gρ i) 4 volume).toReal ≤ L ∧
      Tendsto (fun n => eLpNorm (dx (Fρ n) i - Gρ i) 4 (volume.restrict K)) atTop (𝓝 0) :=
    derivative_output (V := Op) (H := H) (F := F) (G := G i) (B := B)
      hK hρ hB hD hDE hHE combine hH hHb hF hlim i (hZ i) (hG i) (hGb i) (hGl i)
  refine ⟨hHρ, hHρb, hFρ, hFρl, fun i => (hGρ i).1, fun i => (hGρ i).2.1,
    fun i => (hGρ i).2.2, fun n i => dx_cut (V := Op) hρ (hF n) hB i,
    fun n j k => congrFun (dx_cut_split (V := Op) hρ (hF n) hB j k), ?_⟩
  intro u U i hs hS hu hU hu4 hw
  exact compact_strong_approximation_differentiates_the_weak_product
    K u U i Hρ (Gρ i) Fρ L hK hs hS hu hU hu4 hw hHρ hFρ hFρl
    (hGρ i).1 (hGρ i).2.2 hL hHρb

private theorem checkedExpected :
  ∀ (K : Set E4) (ρ : E4 → ℝ) (B : E4 → C4 →L[ℂ] C4),
    IsCompact K → ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ B →
    ∀ D : ℝ, 0 ≤ D → ∃ L : ℝ, 0 ≤ L ∧
    (∀ (i : Fin 4) (X Y Z : E4 → C4 →L[ℂ] C4) (f g h : ℕ → E4 → C4 →L[ℂ] C4),
      MemLp X 4 (volume.restrict K) → (eLpNorm X 4 (volume.restrict K)).toReal ≤ D →
      (∀ n, Continuous (f n)) →
      Tendsto (fun n => eLpNorm (f n - X) 4 (volume.restrict K)) atTop (𝓝 0) →
      MemLp Y 4 (volume.restrict K) → (eLpNorm Y 4 (volume.restrict K)).toReal ≤ D →
      (∀ n, Continuous (g n)) →
      Tendsto (fun n => eLpNorm (g n - Y) 4 (volume.restrict K)) atTop (𝓝 0) →
      MemLp Z 4 (volume.restrict K) → (eLpNorm Z 4 (volume.restrict K)).toReal ≤ D →
      (∀ n, Continuous (h n)) →
      Tendsto (fun n => eLpNorm (h n - Z) 4 (volume.restrict K)) atTop (𝓝 0) →
      let W := K.indicator (fun x =>
        (fderiv ℝ ρ x (S4StereographicMetric.basis i) • X x + ρ x • Y x) + Z x)
      MemLp W 4 volume ∧ (eLpNorm W 4 volume).toReal ≤ L ∧
      Tendsto (fun n => eLpNorm (fun x =>
        ((fderiv ℝ ρ x (S4StereographicMetric.basis i) • f n x + ρ x • g n x) + h n x) - W x)
          4 (volume.restrict K)) atTop (𝓝 0)) ∧
    ∀ (H : E4 → C4 →L[ℂ] C4) (G : Fin 4 → E4 → C4 →L[ℂ] C4)
      (F : ℕ → E4 → C4 →L[ℂ] C4),
    Continuous H → (∀ x ∈ K, ‖H x‖ ≤ D) →
    (∀ n, ContDiff ℝ ∞ (F n)) → TendstoUniformlyOn F H atTop K →
    (∀ i, MemLp (G i) 4 volume) → (∀ i, (eLpNorm (G i) 4 volume).toReal ≤ D) →
    (∀ i, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (F n) x (S4StereographicMetric.basis i) - G i x)
      4 (volume.restrict K)) atTop (𝓝 0)) →
    let Hρ := fun x => ρ x • H x + B x
    let Gρ := fun j => K.indicator (fun x =>
      (fderiv ℝ ρ x (S4StereographicMetric.basis j) • H x + ρ x • G j x) +
        fderiv ℝ B x (S4StereographicMetric.basis j))
    let Fρ := fun n x => ρ x • F n x + B x
    Continuous Hρ ∧ (∀ x ∈ K, ‖Hρ x‖ ≤ L) ∧
    (∀ n, ContDiff ℝ ∞ (Fρ n)) ∧ TendstoUniformlyOn Fρ Hρ atTop K ∧
    (∀ i, MemLp (Gρ i) 4 volume) ∧ (∀ i, (eLpNorm (Gρ i) 4 volume).toReal ≤ L) ∧
    (∀ i, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (Fρ n) x (S4StereographicMetric.basis i) - Gρ i x)
      4 (volume.restrict K)) atTop (𝓝 0)) ∧
    (∀ n i x, fderiv ℝ (Fρ n) x (S4StereographicMetric.basis i) =
      (fderiv ℝ ρ x (S4StereographicMetric.basis i) • F n x +
        ρ x • fderiv ℝ (F n) x (S4StereographicMetric.basis i)) +
      fderiv ℝ B x (S4StereographicMetric.basis i)) ∧
    (∀ n j k x,
      fderiv ℝ (fun y => fderiv ℝ (Fρ n) y (S4StereographicMetric.basis j)) x
        (S4StereographicMetric.basis k) =
      (fderiv ℝ ρ x (S4StereographicMetric.basis k) •
          fderiv ℝ (F n) x (S4StereographicMetric.basis j) +
        ρ x • fderiv ℝ (fun y => fderiv ℝ (F n) y (S4StereographicMetric.basis j)) x
          (S4StereographicMetric.basis k)) +
      fderiv ℝ (fun y =>
        fderiv ℝ ρ y (S4StereographicMetric.basis j) • F n y +
          fderiv ℝ B y (S4StereographicMetric.basis j)) x
        (S4StereographicMetric.basis k)) ∧
    ∀ (u U : E4 → C4) (i : Fin 4),
    Function.support u ⊆ K → Function.support U ⊆ K →
    MemLp u 2 volume → MemLp U 2 volume → MemLp u 4 volume →
    firstWeakJet u U i →
    let p := fun x => Hρ x (u x)
    let P := fun x => Hρ x (U x) + Gρ i x (u x)
    Function.support p ⊆ K ∧ Function.support P ⊆ K ∧
    MemLp p 2 volume ∧ MemLp P 2 volume ∧ firstWeakJet p P i ∧
    (eLpNorm p 2 volume).toReal ≤ L * (eLpNorm u 2 volume).toReal ∧
    (eLpNorm P 2 volume).toReal ≤ L * (eLpNorm U 2 volume).toReal +
      (eLpNorm (Gρ i) 4 volume).toReal * (eLpNorm u 4 volume).toReal := the_actual_smoothed_cut_and_its_first_coefficient_jet_have_one_bound

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSmoothedCutAndItsFirstCoefficientJetHaveOneBound
