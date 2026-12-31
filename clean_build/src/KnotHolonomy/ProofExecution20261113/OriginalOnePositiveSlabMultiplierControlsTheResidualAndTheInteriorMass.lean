import KnotHolonomy.ProofExecution20261113.OriginalTheSameSlabMultiplierAndTheDirichletMetricRowGiveOneExactIdentity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open Filter MeasureTheory Set
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace Classical
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open OriginalTheSameSlabMultiplierAndTheDirichletMetricRowGiveOneExactIdentity

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePositiveSlabMultiplierControlsTheResidualAndTheInteriorMass

universe u

private abbrev Fiber := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)

section Squares

variable {X : Type u} [MeasurableSpace X] {ν : Measure (ℝ × X)}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem integrable_sq (x : Lp E 2 ν) :
    Integrable (fun p => ‖x p‖ ^ 2) ν := by
  apply (L2.integrable_inner (𝕜 := ℝ) x x).congr
  exact Eventually.of_forall fun p => real_inner_self_eq_norm_sq (x p)

private theorem mass (x : Lp E 2 ν) :
    (∫ p, ‖x p‖ ^ 2 ∂ν) = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => (real_inner_self_eq_norm_sq (x p)).symm

private theorem integrable_weighted_sq
    (a b : ℝ) (ht : ∀ᵐ p ∂ν, p.1 ∈ Icc a b)
    (c : ℝ → ℝ) (hc : Continuous c) (x : Lp E 2 ν) :
    Integrable (fun p => c p.1 * ‖x p‖ ^ 2) ν := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    hc.continuousOn
  have hb : ∀ᵐ p ∂ν, ‖c p.1‖ ≤ C := ht.mono fun p hp => hC p.1 hp
  exact (integrable_sq x).bdd_mul (hc.measurable.comp measurable_fst).aestronglyMeasurable hb

omit [InnerProductSpace ℝ E] in
private theorem compare_weights (c d : ℝ → ℝ) (x : Lp E 2 ν)
    (ic : Integrable (fun p => c p.1 * ‖x p‖ ^ 2) ν)
    (id' : Integrable (fun p => d p.1 * ‖x p‖ ^ 2) ν)
    (hle : ∀ᵐ p ∂ν, c p.1 ≤ d p.1) :
    (∫ p, c p.1 * ‖x p‖ ^ 2 ∂ν) ≤ (∫ p, d p.1 * ‖x p‖ ^ 2 ∂ν) := by
  apply integral_mono_ae ic id'
  filter_upwards [hle] with p hp
  exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)

private theorem weighted_mass (w : ℝ → ℝ) (x : Lp E 2 ν)
    (iw : Integrable (fun p => w p.1 * ‖x p‖ ^ 2) ν)
    (hw : ∀ᵐ p ∂ν, 1 ≤ w p.1) :
    ‖x‖ ^ 2 ≤ ∫ p, w p.1 * ‖x p‖ ^ 2 ∂ν := by
  rw [← mass x]
  apply integral_mono_ae (integrable_sq x) iw
  filter_upwards [hw] with p hp
  exact le_mul_of_one_le_left (sq_nonneg _) hp

private theorem twice_integral (v g : ℝ × X → ℝ)
    (ig : Integrable g ν) (h : ∀ᵐ p ∂ν, |2 * v p| ≤ g p) :
    2 * (∫ p, v p ∂ν) ≤ ∫ p, g p ∂ν := by
  rw [← integral_const_mul]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ig
  filter_upwards [h] with p hp
  rw [Real.norm_eq_abs]
  exact hp

end Squares

section Spatial

variable {X : Type u} [MeasurableSpace X] {ν : Measure (ℝ × X)}

private theorem spatial_young (c w : ℝ) (hc : 0 ≤ c) (hcw : c ≤ 5 * w)
    (x y : Fiber) :
    |2 * (c * ⟪x, y⟫_ℝ)| ≤ c * ‖x‖ ^ 2 + 5 * (w * ‖y‖ ^ 2) := by
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hc]
  have hy : 2 * |⟪x, y⟫_ℝ| ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    nlinarith only [abs_real_inner_le_norm x y, sq_nonneg (‖x‖ - ‖y‖)]
  linarith only [mul_le_mul_of_nonneg_left hy hc,
    mul_le_mul_of_nonneg_right hcw (sq_nonneg ‖y‖)]

private theorem spatial_estimate
    (η w : ℝ → ℝ) (r f : Lp Fiber 2 ν)
    (ir : Integrable (fun p => η p.1 * ‖r p‖ ^ 2) ν)
    (iw : Integrable (fun p => w p.1 * ‖f p‖ ^ 2) ν)
    (hc : ∀ᵐ p ∂ν, 0 ≤ η p.1 ∧ η p.1 ≤ 5 * w p.1) :
    2 * (∫ p, η p.1 * ⟪r p, f p⟫_ℝ ∂ν) ≤
      (∫ p, η p.1 * ‖r p‖ ^ 2 ∂ν) + 5 * (∫ p, w p.1 * ‖f p‖ ^ 2 ∂ν) := by
  have i5 := iw.const_mul (5 : ℝ)
  rw [← integral_const_mul (5 : ℝ), ← integral_add ir i5]
  apply twice_integral _ _ (ir.add i5)
  filter_upwards [hc] with p hp
  exact spatial_young _ _ hp.1 hp.2 (r p) (f p)

-- The indicator keeps the original product measure on both sides of the comparison.
private theorem window_estimate
    (k : ℝ → ℝ) (s : ℝ) (u : Lp (Quaternion ℝ) 2 ν)
    (ik : Integrable (fun p => k p.1 * ‖u p‖ ^ 2) ν)
    (hc : ∀ᵐ p ∂ν, k p.1 ≤ 0 ∧ (|p.1 - s| ≤ 2 → 1 / 5 ≤ -k p.1)) :
    (1 / 5 : ℝ) * (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖u p‖ ^ 2 ∂ν) ≤
      -(∫ p, k p.1 * ‖u p‖ ^ 2 ∂ν) := by
  let T := {p : ℝ × X | |p.1 - s| ≤ 2}
  have hT : MeasurableSet T := by
    have hclosed : IsClosed {t : ℝ | |t - s| ≤ 2} :=
      isClosed_le (continuous_id.sub continuous_const).abs continuous_const
    exact measurable_fst hclosed.measurableSet
  have iT := (integrable_sq u).indicator hT
  rw [← integral_indicator hT, ← integral_const_mul, ← integral_neg]
  apply integral_mono_ae (iT.const_mul _) ik.neg
  filter_upwards [hc] with p hp
  change 1 / 5 * T.indicator (fun z => ‖u z‖ ^ 2) p ≤ -(k p.1 * ‖u p‖ ^ 2)
  rw [← neg_mul]
  by_cases h : p ∈ T
  · rw [indicator_of_mem h]
    exact mul_le_mul_of_nonneg_right (hp.2 h) (sq_nonneg _)
  · rw [indicator_of_notMem h, mul_zero]
    exact mul_nonneg (neg_nonneg.mpr hp.1) (sq_nonneg _)

end Spatial

section Time

variable {X : Type u} [MeasurableSpace X] {ν : Measure (ℝ × X)}

-- Scale before applying Young, so the inverse square cancels the slab length.
private theorem scaled_young (L x y : ℝ) (hL : 0 < L) :
    10 * (x * y) ≤ 5 * L ^ 2 * x ^ 2 + 5 * (L⁻¹) ^ 2 * y ^ 2 := by
  have hprod : (L * x) * (L⁻¹ * y) = x * y := by
    calc
      _ = (L * L⁻¹) * (x * y) := by ring
      _ = x * y := by rw [mul_inv_cancel₀ hL.ne', one_mul]
  linarith only [sq_nonneg (L * x - L⁻¹ * y), hprod]

private theorem time_young (L d : ℝ) (hL : 0 < L) (hd : |d| ≤ 5)
    (x : Fiber) (y : Quaternion ℝ) :
    |2 * (d * ⟪x 0, y⟫_ℝ)| ≤
      5 * L ^ 2 * ‖x‖ ^ 2 + 5 * (L⁻¹) ^ 2 * ‖y‖ ^ 2 := by
  have hxy : |⟪x 0, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x 0) (norm_nonneg y))
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (5 * (‖x‖ * ‖y‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hd hxy (abs_nonneg _) (by norm_num)) (by norm_num)
    _ = 10 * (‖x‖ * ‖y‖) := by ring
    _ ≤ _ := scaled_young L _ _ hL

private theorem time_integral (L : ℝ) (hL : 0 < L)
    (h : ℝ → ℝ) (f H₀ : Lp Fiber 2 ν) (u : Lp (Quaternion ℝ) 2 ν)
    (hh : ∀ᵐ p ∂ν, |h p.1| ≤ 5)
    (he : ∀ᵐ p ∂ν, f p 0 = H₀ p 0) :
    2 * (∫ p, h p.1 * ⟪f p 0, u p⟫_ℝ ∂ν) ≤
      5 * L ^ 2 * ‖H₀‖ ^ 2 + 5 * (L⁻¹) ^ 2 * ‖u‖ ^ 2 := by
  have iH := (integrable_sq H₀).const_mul (5 * L ^ 2)
  have iu := (integrable_sq u).const_mul (5 * (L⁻¹) ^ 2)
  rw [← mass H₀, ← mass u, ← integral_const_mul (5 * L ^ 2), ← integral_const_mul (5 * (L⁻¹) ^ 2),
    ← integral_add iH iu]
  apply twice_integral _ _ (iH.add iu)
  filter_upwards [hh, he] with p hp h0
  change |2 * (h p.1 * ⟪f p 0, u p⟫_ℝ)| ≤ _
  rw [h0]
  exact time_young L _ hL hp (H₀ p) (u p)

private theorem cancel_length (L d x y : ℝ) (hL : 0 < L)
    (hd : d ≤ L) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ d * y) :
    5 * (L⁻¹) ^ 2 * x ^ 2 ≤ 5 * y ^ 2 := by
  have h : L⁻¹ * x ≤ y := by
    rw [inv_mul_le_iff₀ hL]
    exact hxy.trans (mul_le_mul_of_nonneg_right hd hy)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by norm_num)

end Time

private theorem combine_estimates
    (wr er wf ku rf fu window loss tail : ℝ)
    (hexact : er - (1 / 2 : ℝ) * ku = rf + fu)
    (hres : wr ≤ er) (hint : window ≤ -ku)
    (hspace : 2 * rf ≤ er + 5 * wf)
    (htime : 2 * fu ≤ tail + loss) (hloss : loss ≤ 5 * wf) :
    wr + window ≤ 10 * wf + tail := by
  linarith

private theorem slab_bound
    {X : Type u} [MeasurableSpace X] {ν : Measure (ℝ × X)}
    (a b : ℝ) (hab : a < b) (ht : ∀ᵐ p ∂ν, p.1 ∈ Icc a b)
    (η h k : ℝ → ℝ) (cη : Continuous η) (ck : Continuous k)
    (s : ℝ) (w : ℝ → ℝ) (hw : ∀ t, w t = 1 + t - a)
    (hb : ∀ t ∈ Icc a b, w t ≤ η t ∧ η t ≤ 5 * w t ∧ |h t| ≤ 5 ∧
      k t ≤ 0 ∧ (|t - s| ≤ 2 → 1 / 5 ≤ -k t))
    (r f H₀ : Lp Fiber 2 ν) (u : Lp (Quaternion ℝ) 2 ν)
    (he : ∀ᵐ p ∂ν, f p 0 = H₀ p 0)
    (hu : ‖u‖ ≤ (b - a) * ‖f‖)
    (hid : (∫ p, η p.1 * ‖r p‖ ^ 2 ∂ν) -
      (1 / 2 : ℝ) * (∫ p, k p.1 * ‖u p‖ ^ 2 ∂ν) =
      (∫ p, η p.1 * ⟪r p, f p⟫_ℝ ∂ν) +
      (∫ p, h p.1 * ⟪f p 0, u p⟫_ℝ ∂ν)) :
    (∫ p, w p.1 * ‖r p‖ ^ 2 ∂ν) +
      (1 / 5 : ℝ) * (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖u p‖ ^ 2 ∂ν) ≤
    10 * (∫ p, w p.1 * ‖f p‖ ^ 2 ∂ν) + 5 * (w b) ^ 2 * ‖H₀‖ ^ 2 := by
  have cw : Continuous w := by
    rw [show w = fun t => 1 + t - a from funext hw]
    fun_prop
  have hL : 0 < w b := by rw [hw]; linarith
  have hd : b - a ≤ w b := by rw [hw]; linarith
  have h1 : ∀ᵐ p ∂ν, 1 ≤ w p.1 := by
    filter_upwards [ht] with p hp
    rw [hw]
    linarith only [hp.1]
  have ir := integrable_weighted_sq a b ht η cη r
  have iwr := integrable_weighted_sq a b ht w cw r
  have iwf := integrable_weighted_sq a b ht w cw f
  have ik := integrable_weighted_sq a b ht k ck u
  have hr := compare_weights w η r iwr ir (ht.mono fun p hp => (hb p.1 hp).1)
  have hwindow := window_estimate k s u ik
    (ht.mono fun p hp => (hb p.1 hp).2.2.2)
  have hspace := spatial_estimate η w r f ir iwf (by
    filter_upwards [ht, h1] with p hp hw1
    obtain ⟨hlo, hhi, _⟩ := hb p.1 hp
    exact ⟨zero_le_one.trans (hw1.trans hlo), hhi⟩)
  have htime := time_integral (w b) hL h f H₀ u
    (ht.mono fun p hp => (hb p.1 hp).2.2.1) he
  have hloss := cancel_length _ _ _ _ hL hd (norm_nonneg u) (norm_nonneg f) hu
  have hf := weighted_mass w f iwf h1
  exact combine_estimates _ _ _ _ _ _ _ _ _ hid hr hwindow hspace htime
    (hloss.trans (mul_le_mul_of_nonneg_left hf (by norm_num)))

theorem one_positive_slab_multiplier_controls_the_residual_and_the_interior_mass :
    ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ) (B A : ℝ × X → Matrix2),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    let ψ := fun C : Matrix2 =>
      (⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩ : Quaternion ℝ)
    let Test := fun q : W =>
      ∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          U t = q.fst (t, y) ∧
          q.snd (t, y) 0 =
            deriv U t + ψ (B (t, y)) * U t - U t * ψ (A (t, y))
    a < b → (∀ᵐ p ∂ν, B p ∈ su2 ∧ A p ∈ su2) →
    ∀ raw : Submodule ℝ W, (∀ q ∈ raw, Test q) →
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∀ S : Y →L[ℝ] V, (∀ f, ∀ q ∈ raw, ⟪f - D (S f), q.snd⟫_ℝ = 0) →
    ∀ η h k : ℝ → ℝ, (∀ t, HasDerivAt η (h t) t) →
      (∀ t, HasDerivAt h (k t) t) → Continuous k →
      (∀ q ∈ raw, ∃ q' ∈ raw, ∀ᵐ p ∂ν, ∀ i : Fin 4,
        q'.snd p i = η p.1 • q.snd p i + if i = 0 then h p.1 • q.fst p else 0) →
      let wt := fun t : ℝ => 1 + t - a
      ∀ s : ℝ, (∀ t ∈ Icc a b, wt t ≤ η t ∧ η t ≤ 5 * wt t ∧ |h t| ≤ 5 ∧
        k t ≤ 0 ∧ (|t - s| ≤ 2 → 1 / 5 ≤ -k t)) →
      ∀ (f H₀ : Y), (∀ᵐ p ∂ν, f p 0 = H₀ p 0) →
        let u := J (S f)
        let r := f - D (S f)
        (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂ν) +
          (1 / 5 : ℝ) * (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖u p‖ ^ 2 ∂ν) ≤
        10 * (∫ p, wt p.1 * ‖f p‖ ^ 2 ∂ν) + 5 * (wt b) ^ 2 * ‖H₀‖ ^ 2 := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw V J D S hS
    η h k hη hh hk hm wt s hb f H₀ he u r
  obtain ⟨_, hu, hid⟩ :=
    the_same_slab_multiplier_and_the_dirichlet_metric_row_give_one_exact_identity
      X μ a b B A hab hBA raw hraw S hS η h k hη hh hk hm f
  have ht : ∀ᵐ p ∂ν, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have cη : Continuous η := continuous_iff_continuousAt.mpr fun t => (hη t).continuousAt
  exact slab_bound a b hab ht η h k cη hk s wt (fun _ => rfl) hb r f H₀ u he hu hid

private theorem checkedExpected :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ) (B A : ℝ × X → Matrix2),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    let ψ := fun C : Matrix2 =>
      (⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩ : Quaternion ℝ)
    let Test := fun q : W =>
      ∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          U t = q.fst (t, y) ∧
          q.snd (t, y) 0 =
            deriv U t + ψ (B (t, y)) * U t - U t * ψ (A (t, y))
    a < b → (∀ᵐ p ∂ν, B p ∈ su2 ∧ A p ∈ su2) →
    ∀ raw : Submodule ℝ W, (∀ q ∈ raw, Test q) →
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∀ S : Y →L[ℝ] V, (∀ f, ∀ q ∈ raw, ⟪f - D (S f), q.snd⟫_ℝ = 0) →
    ∀ η h k : ℝ → ℝ, (∀ t, HasDerivAt η (h t) t) →
      (∀ t, HasDerivAt h (k t) t) → Continuous k →
      (∀ q ∈ raw, ∃ q' ∈ raw, ∀ᵐ p ∂ν, ∀ i : Fin 4,
        q'.snd p i = η p.1 • q.snd p i + if i = 0 then h p.1 • q.fst p else 0) →
      let wt := fun t : ℝ => 1 + t - a
      ∀ s : ℝ, (∀ t ∈ Icc a b, wt t ≤ η t ∧ η t ≤ 5 * wt t ∧ |h t| ≤ 5 ∧
        k t ≤ 0 ∧ (|t - s| ≤ 2 → 1 / 5 ≤ -k t)) →
      ∀ (f H₀ : Y), (∀ᵐ p ∂ν, f p 0 = H₀ p 0) →
        let u := J (S f)
        let r := f - D (S f)
        (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂ν) +
          (1 / 5 : ℝ) * (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖u p‖ ^ 2 ∂ν) ≤
        10 * (∫ p, wt p.1 * ‖f p‖ ^ 2 ∂ν) + 5 * (wt b) ^ 2 * ‖H₀‖ ^ 2 := one_positive_slab_multiplier_controls_the_residual_and_the_interior_mass.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePositiveSlabMultiplierControlsTheResidualAndTheInteriorMass
