import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
open private measured_limit bounded_limit measured_product_bounded_right from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open private bounded_factor_l2 bounded_factor_read bounded_factor_bound from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.OriginalGaugeTopJetAbsorbsItsActualCriticalCoefficients

variable {P X Y Z W : Type} [MeasurableSpace P] {μ : Measure P}
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z] [NormedAddCommGroup W]
  [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z] [NormedSpace ℝ W]

private theorem four_two : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  constructor
  change ((4 : NNReal) : ℝ≥0∞)⁻¹ + ((4 : NNReal) : ℝ≥0∞)⁻¹ = ((2 : NNReal) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
  norm_num

attribute [local instance] four_two

private theorem fixed_cut {w : ℕ → Lp Y 4 μ} {L : Lp Y 4 μ}
    (hw : Tendsto w atTop (𝓝 L)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (b : Lp Y 4 μ) (K : ℝ), 0 ≤ K ∧ (∀ᵐ x ∂μ, ‖b x‖ ≤ K) ∧
      ∀ᶠ n in atTop, ‖w n - b‖ < δ := by
  have hd : DenseRange ((↑) : Lp.simpleFunc Y 4 μ → Lp Y 4 μ) :=
    Lp.simpleFunc.denseRange ENNReal.ofNat_ne_top
  obtain ⟨s,hs⟩ := Metric.denseRange_iff.mp hd L δ hδ
  let b : Lp Y 4 μ := s
  let a := Lp.simpleFunc.toSimpleFunc s
  obtain ⟨K,hK⟩ := (a.finite_range.image (fun y => ‖y‖)).bddAbove
  refine ⟨b,max K 0,le_max_right _ _,?_,?_⟩
  · have ha : (a : P → Y) =ᵐ[μ] (b : P → Y) := Lp.simpleFunc.toSimpleFunc_eq_toFun s
    filter_upwards [ha] with x hx
    rw [← hx]
    exact (hK (Set.mem_image_of_mem _ (Set.mem_range_self (f := (a : P → Y)) x))).trans
      (le_max_left _ _)
  · have h₀ : Tendsto (fun n => dist (w n) b) atTop (𝓝 (dist L b)) :=
      hw.dist (tendsto_const_nhds (x := b))
    simpa only [dist_eq_norm] using h₀.eventually (gt_mem_nhds hs)

private theorem bound_whole (a : ℕ → ℝ) (M : ℝ) (h : ∀ᶠ n in atTop, a n ≤ M) :
    ∃ K : ℝ, ∀ n, a n ≤ K := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨K,hK⟩ := ((Set.finite_Iio N).image a).bddAbove
  refine ⟨max K M, fun n => ?_⟩
  rcases lt_or_ge n N with hlt | hge
  · exact (hK (Set.mem_image_of_mem a hlt)).trans (le_max_left _ _)
  · exact (hN n hge).trans (le_max_right _ _)

private def sizeLp {p : ℝ≥0∞} (v : Lp X p μ) : Lp ℝ p μ :=
  lipschitzWith_one_norm.compLp (norm_zero : ‖(0:X)‖ = 0) v

private theorem sizeRead {p : ℝ≥0∞} (v : Lp X p μ) :
    (fun x => sizeLp v x) =ᵐ[μ] fun x => ‖v x‖ :=
  lipschitzWith_one_norm.coeFn_compLp (norm_zero : ‖(0:X)‖ = 0) v

private theorem sizeBound {p : ℝ≥0∞} [Fact (1 ≤ p)] (v : Lp X p μ) :
    ‖sizeLp v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [sizeRead v] with x hx
  exact le_of_eq (by rw [hx, norm_norm])

private theorem sizeLimit {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℕ → Lp Y p μ} {L : Lp Y p μ}
    (hw : Tendsto w atTop (𝓝 L)) :
    Tendsto (fun n => sizeLp (w n)) atTop (𝓝 (sizeLp L)) :=
  ((lipschitzWith_one_norm.continuous_compLp (norm_zero : ‖(0:Y)‖ = 0)).tendsto L).comp hw

private abbrev T := ContinuousLinearMap.mul ℝ ℝ

private theorem cut_bound (u : Lp ℝ 4 μ) (v : Lp ℝ 2 μ)
    (hu : (u : P → ℝ) =ᵐ[μ] (v : P → ℝ)) (b w : Lp ℝ 4 μ)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ᵐ x ∂μ, ‖b x‖ ≤ K) :
    ‖T.holder 2 u w‖ ≤ ‖T‖ * ‖u‖ * ‖w - b‖ + ‖T.flip‖ * K * ‖v‖ := by
  let B := bounded_factor_l2 μ T.flip b (Lp.aestronglyMeasurable b) K hK hb
  have hB : T.holder 2 u b = B v := by
    apply Lp.ext
    filter_upwards [T.coeFn_holder (r := 2) u b,hu,
      bounded_factor_read μ T.flip b (Lp.aestronglyMeasurable b) K hK hb v]
      with q hq huq hr
    exact hq.trans ((congrArg (fun y => T y (b q)) huq).trans hr.symm)
  have hsplit : T.holder 2 u w = T.holder 2 u (w - b) + T.holder 2 u b := by
    rw [← T.holder_add_right, sub_add_cancel]
  rw [hsplit,hB]
  apply (norm_add_le _ _).trans
  refine add_le_add (T.norm_holder_apply_apply_le (r := 2) u (w - b)) ?_
  exact (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (bounded_factor_bound μ T.flip b (Lp.aestronglyMeasurable b) K hK hb) (norm_nonneg v))

private theorem point_bound (u : Lp ℝ 4 μ) (w : Lp ℝ 4 μ)
    (h : Lp Z 2 μ) (r : Lp W 2 μ) (D : ℝ) (hD : 0 ≤ D)
    (he : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖r x‖ + D * u x * w x) :
    ‖h‖ ≤ ‖r‖ + D * ‖T.holder 2 u w‖ := by
  let t := T.holder 2 u w
  have hp : ‖h‖ ≤ ‖sizeLp r + D • t‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_add (sizeLp r) (D • t), Lp.coeFn_smul D t,
      sizeRead r, T.coeFn_holder (r := 2) u w, he] with x ha hs hr ht hx
    change t x = u x * w x at ht
    rw [ha, Pi.add_apply, hr, hs, Pi.smul_apply, smul_eq_mul, ht, ← mul_assoc, Real.norm_eq_abs]
    exact hx.trans (le_abs_self _)
  apply hp.trans
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hD]
  exact add_le_add (sizeBound r) le_rfl

private theorem absorb_inequality {A B C D E F K R δ t : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hδ : C * D * E * δ ≤ 1 / 2)
    (h₁ : t ≤ C * (F + A)) (h₂ : A ≤ R + D * B)
    (h₃ : B ≤ E * t * δ + K * F) :
    t ≤ 2 * (C * (F + (R + D * (K * F)))) := by
  have hl : t ≤ C * (F + (R + D * (E * t * δ + K * F))) :=
    h₁.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h₂.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ hD)))) hC)
  linarith only [hl, mul_le_mul_of_nonneg_right hδ ht]

private theorem absorb (f : ℕ → P → X) (a c : ℕ → P → Y) (H : ℕ → P → Z)
    (r : ℕ → P → W) (C D R : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : measured_limit μ 2 f) (ha : measured_limit μ 4 a) (hc : measured_limit μ 4 c)
    (hf4 : ∀ n, MemLp (f n) 4 μ) (hH : ∀ n, MemLp (H n) 2 μ) (hr : ∀ n, MemLp (r n) 2 μ)
    (hR : ∀ n, (eLpNorm (r n) 2 μ).toReal ≤ R)
    (hs : ∀ n, (eLpNorm (f n) 4 μ).toReal ≤ C *
      ((eLpNorm (f n) 2 μ).toReal + (eLpNorm (H n) 2 μ).toReal))
    (hp : ∀ n, ∀ᵐ q ∂μ, ‖H n q‖ ≤ ‖r n q‖ + D * ‖f n q‖ * (‖a n q‖ + ‖c n q‖)) :
    ∃ K : ℝ, ∀ n, (eLpNorm (f n) 4 μ).toReal ≤ K := by
  obtain ⟨v,V,hv,vr⟩ := hf
  obtain ⟨u,U,hu,ur⟩ := ha
  obtain ⟨z,Z₀,hz,zr⟩ := hc
  let w n := sizeLp (u n) + sizeLp (z n)
  have hw : Tendsto w atTop (𝓝 (sizeLp U + sizeLp Z₀)) := (sizeLimit hu).add (sizeLimit hz)
  let δ := (1/2 : ℝ) / (C * D * ‖T‖ + 1)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he : C * D * ‖T‖ * δ ≤ 1/2 := by
    calc
      _ ≤ (C * D * ‖T‖ + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hd.le
      _ = _ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨b,K,hK,hb,hwK⟩ := fixed_cut hw hd
  obtain ⟨F,hF⟩ := hv.norm.bddAbove_range
  apply bound_whole _ (2 * (C * (F + (R + D * (‖T.flip‖ * K * F)))))
  filter_upwards [hwK] with n hn
  let y := (hf4 n).toLp (f n)
  let h := (hH n).toLp (H n)
  let g := (hr n).toLp (r n)
  have hy : (y : P → X) =ᵐ[μ] f n := (hf4 n).coeFn_toLp
  have hn₀ : ‖v n‖ ≤ F := hF (Set.mem_range_self n)
  have hyv : (sizeLp y : P → ℝ) =ᵐ[μ] (sizeLp (v n) : P → ℝ) := by
    filter_upwards [sizeRead y,sizeRead (v n),hy,vr n] with x h₁ h₂ h₃ h₄
    exact h₁.trans ((congrArg norm (h₃.trans h₄.symm)).trans h₂.symm)
  have hn₁ : ‖y‖ ≤ C * (F + ‖h‖) := by
    have lf : (eLpNorm (f n) 2 μ).toReal = ‖v n‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae (vr n)]
    dsimp [y,h]
    rw [Lp.norm_toLp,Lp.norm_toLp]
    exact (hs n).trans (mul_le_mul_of_nonneg_left
      (add_le_add (lf.le.trans hn₀) le_rfl) hC)
  have hn₂ : ‖h‖ ≤ R + D * ‖T.holder 2 (sizeLp y) (w n)‖ := by
    have hg : ‖g‖ ≤ R := by dsimp [g]; rw [Lp.norm_toLp]; exact hR n
    refine (point_bound (sizeLp y) (w n) h g D hD ?_).trans (add_le_add hg le_rfl)
    have hh : (h : P → Z) =ᵐ[μ] H n := (hH n).coeFn_toLp
    have hg' : (g : P → W) =ᵐ[μ] r n := (hr n).coeFn_toLp
    filter_upwards [hh,hg',hy,ur n,zr n,sizeRead y,sizeRead (u n),sizeRead (z n),
      Lp.coeFn_add (sizeLp (u n)) (sizeLp (z n)),hp n] with x hh' hg₀ hy₀ ha₀ hc₀ sy su sz sw hpx
    dsimp only [w]
    rw [hh',hg₀,sy,hy₀,sw,Pi.add_apply,su,sz,ha₀,hc₀]
    exact hpx
  have hn₃ : ‖T.holder 2 (sizeLp y) (w n)‖ ≤ ‖T‖ * ‖y‖ * δ + ‖T.flip‖ * K * F := by
    apply (cut_bound _ _ hyv b (w n) K hK hb).trans
    exact add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left (sizeBound y) (norm_nonneg T)) hn.le
        (norm_nonneg (w n - b)) (mul_nonneg (norm_nonneg T) (norm_nonneg y)))
      (mul_le_mul_of_nonneg_left ((sizeBound (v n)).trans hn₀) (mul_nonneg (norm_nonneg T.flip) hK))
  have ht := absorb_inequality hC hD (norm_nonneg y) he hn₁ hn₂ hn₃
  simpa only [y,Lp.norm_toLp] using ht

private theorem product_limit [CompleteSpace W] (B : X →L[ℝ] Y →L[ℝ] W)
    (f : ℕ → P → X) (a : ℕ → P → Y)
    (ha : measured_limit μ 4 a) (hf4 : ∀ n, MemLp (f n) 4 μ)
    (hK : ∃ K : ℝ, ∀ n, (eLpNorm (f n) 4 μ).toReal ≤ K)
    (hfixed : ∀ b : P → Y, bounded_limit μ (fun _ => b) →
      measured_limit μ 2 (fun n q => B (f n q) (b q))) :
    measured_limit μ 2 (fun n q => B (f n q) (a n q)) := by
  obtain ⟨w,L,hw,hwR⟩ := ha
  obtain ⟨K,hK⟩ := hK
  let u n := (hf4 n).toLp (f n)
  let v n := B.holder 2 (u n) (w n)
  have hu (n : ℕ) : (u n : P → X) =ᵐ[μ] f n := (hf4 n).coeFn_toLp
  have hK₀ : 0 ≤ K := ENNReal.toReal_nonneg.trans (hK 0)
  have hC : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ := ε / 4 / (‖B‖ * K + 1)
    have hd : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨b,M,hM,hb,hN⟩ := fixed_cut hw hd
    obtain ⟨s,S,hs,sr⟩ := hfixed b
      ⟨M,b,hM,Lp.aestronglyMeasurable b,fun _ => Lp.aestronglyMeasurable b,
        hb,fun _ => hb,Eventually.of_forall fun _ => tendsto_const_nhds⟩
    have he : ∀ᶠ n in atTop, dist (v n) (s n) ≤ ε/4 := by
      filter_upwards [hN] with n hn
      have hsb : B.holder 2 (u n) b = s n := by
        apply Lp.ext
        filter_upwards [B.coeFn_holder (r := 2) (u n) b, hu n, sr n] with q hq hq' hq''
        exact hq.trans ((congrArg (fun x => B x (b q)) hq').trans hq''.symm)
      have hv : v n = B.holder 2 (u n) (w n - b) + s n := by
        dsimp only [v]
        rw [← hsb,← B.holder_add_right,sub_add_cancel]
      have hkn : ‖u n‖ ≤ K := by dsimp only [u]; rw [Lp.norm_toLp]; exact hK n
      rw [dist_eq_norm,hv,add_sub_cancel_right]
      calc
        _ ≤ ‖B‖ * ‖u n‖ * ‖w n - b‖ := B.norm_holder_apply_apply_le _ _
        _ ≤ (‖B‖ * K + 1) * δ := mul_le_mul
          ((mul_le_mul_of_nonneg_left hkn (norm_nonneg B)).trans (by linarith))
          hn.le (norm_nonneg _) (by positivity)
        _ = ε / 4 := mul_div_cancel₀ _ (by positivity)
    obtain ⟨N,hN'⟩ := eventually_atTop.1 he
    obtain ⟨M',hM'⟩ := Metric.cauchySeq_iff.1 hs.cauchySeq (ε/2) (by positivity)
    refine ⟨max N M', fun n hn m hm => ?_⟩
    have a₀ := hN' n ((le_max_left _ _).trans hn)
    have b₀ := hN' m ((le_max_left _ _).trans hm)
    have c₀ := hM' n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm)
    exact (dist_triangle (v n) (s n) (v m)).trans_lt (by
      linarith only [a₀,b₀,c₀,dist_triangle (s n) (s m) (v m),dist_comm (s m) (v m)])
  obtain ⟨V,hV⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨v,V,hV,fun n => ?_⟩
  filter_upwards [B.coeFn_holder (r := 2) (u n) (w n),hu n,hwR n] with q hvq hfq haq
  exact hvq.trans (congrArg₂ (fun x y => B x y) hfq haq)

theorem the_same_top_jet_absorbs_its_actual_critical_coefficients :
  ∀ {P X Y Z W : Type} [MeasurableSpace P]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z] [NormedAddCommGroup W]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z] [NormedSpace ℝ W] [CompleteSpace W]
    (μ : Measure P),
    ∀ (f : ℕ → P → X) (a c : ℕ → P → Y) (H : ℕ → P → Z) (r : ℕ → P → W)
      (C D R : ℝ), 0 ≤ C → 0 ≤ D →
    measured_limit μ 2 f → measured_limit μ 4 a → measured_limit μ 4 c →
    (∀ n, MemLp (f n) 4 μ) → (∀ n, MemLp (H n) 2 μ) → (∀ n, MemLp (r n) 2 μ) →
    (∀ n, (eLpNorm (r n) 2 μ).toReal ≤ R) →
    (∀ n, (eLpNorm (f n) 4 μ).toReal ≤ C *
      ((eLpNorm (f n) 2 μ).toReal + (eLpNorm (H n) 2 μ).toReal)) →
    (∀ n, ∀ᵐ q ∂μ, ‖H n q‖ ≤ ‖r n q‖ + D * ‖f n q‖ * (‖a n q‖ + ‖c n q‖)) →
    (∃ K : ℝ, ∀ n, (eLpNorm (f n) 4 μ).toReal ≤ K) ∧
    (∀ B : X →L[ℝ] Y →L[ℝ] W, measured_limit μ 2 (fun n q => B (f n q) (a n q))) ∧
    (∀ B : Y →L[ℝ] X →L[ℝ] W, measured_limit μ 2 (fun n q => B (c n q) (f n q))) := by
  intro P X Y Z W _ _ _ _ _ _ _ _ _ _ μ f a c H r C D R hC hD hf ha hc hf4 hH hr hR hs hp
  have hK := absorb f a c H r C D R hC hD hf ha hc hf4 hH hr hR hs hp
  refine ⟨hK,fun B => product_limit B f a ha hf4 hK ?_,fun B => ?_⟩
  · intro b hb
    exact measured_product_bounded_right μ B hf hb
  · have h := product_limit B.flip f c hc hf4 hK
      (fun b hb => measured_product_bounded_right μ B.flip hf hb)
    simpa only [ContinuousLinearMap.flip_apply] using h

end KnotHolonomy.ProofExecution20261113.OriginalGaugeTopJetAbsorbsItsActualCriticalCoefficients
