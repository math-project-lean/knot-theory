import KnotHolonomy.ProofExecution20261113.OriginalTheCubicCurvatureMomentUsesTheActualFrameAtEachBasePoint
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

open scoped InnerProductSpace Classical
open KnotHolonomy.ProofExecution20261113
open OriginalTheCubicCurvatureMomentUsesTheActualFrameAtEachBasePoint
open Filter MeasureTheory Set WithLp

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCubicMomentControlsTheTerminalSliceAndTheSameSlab

universe u

private theorem moment_on_interval {a N : ℝ}
    (W F : ℝ → ℝ) (hw : Continuous W)
    (hw1 : ∀ t, a ≤ t → 1 ≤ W t)
    (hi : IntegrableOn F (Ioc a (N + 1)))
    (hn : ∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ F t) :
    IntegrableOn (fun t => W t ^ 3 * F t) (Ioc a (N + 1)) ∧
    (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ W t ^ 3 * F t) := by
  have hc : Continuous (fun t => W t ^ 3) := hw.pow 3
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (fun t => W t ^ 3) (Icc a (N + 1)) from hc.continuousOn)
  have ht : ∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), t ∈ Ioc a (N + 1) :=
    ae_restrict_mem measurableSet_Ioc
  constructor
  · refine hi.integrable.bdd_mul hc.aestronglyMeasurable (c := K) ?_
    filter_upwards [ht] with t h
    exact hK t ⟨h.1.le, h.2⟩
  · filter_upwards [ht, hn] with t h hF
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (hw1 t h.1.le)) 3) hF

-- Both comparisons take place inside the full interval. The sample band
-- need not lie inside the shorter slab ending at b.
private theorem band_weight {a b s : ℝ}
    (has : a ≤ s) (hb : b ∈ Ioc s (s + 1)) :
    let W := fun t : ℝ => 1 + t - a
    ∀ t ∈ Ioc s (s + 1), W b ^ 2 ≤ 4 * W t ^ 3 := by
  intro W t ht
  have hw : 1 ≤ W t := by
    change 1 ≤ 1 + t - a
    linarith only [has, ht.1]
  have hw0 : 0 ≤ W b := by
    change 0 ≤ 1 + b - a
    linarith only [has, hb.1]
  have hdouble : W b ≤ 2 * W t := by
    change 1 + b - a ≤ 2 * (1 + t - a)
    linarith only [has, hb.2, ht.1]
  calc
    W b ^ 2 ≤ (2 * W t) ^ 2 := pow_le_pow_left₀ hw0 hdouble 2
    _ = 4 * W t ^ 2 := by ring
    _ ≤ 4 * W t ^ 3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [pow_succ (W t) 2]
      exact le_mul_of_one_le_right (sq_nonneg _) hw

private theorem sample_band_integral {a b s N : ℝ}
    (F : ℝ → ℝ) (has : a ≤ s) (hb : b ∈ Ioc s (s + 1)) (hsN : s ≤ N)
    (hF : IntegrableOn F (Ioc a (N + 1)))
    (hn : ∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ F t) :
    let W := fun t : ℝ => 1 + t - a
    let G := fun t => W t ^ 3 * F t
    IntegrableOn G (Ioc a (N + 1)) →
    (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ G t) →
    W b ^ 2 * (∫ t in Ioc s (s + 1), F t) ≤
      4 * (∫ t in Ioc a (N + 1), G t) := by
  intro W G hGi hGn
  have hsub : Ioc s (s + 1) ⊆ Ioc a (N + 1) := by
    intro t ht
    exact ⟨has.trans_lt ht.1, ht.2.trans (by linarith only [hsN])⟩
  have hle : Ioc s (s + 1) ≤ᵐ[volume] Ioc a (N + 1) :=
    Eventually.of_forall fun _ ht => hsub ht
  have hn' : ∀ᵐ t ∂volume.restrict (Ioc s (s + 1)), 0 ≤ F t :=
    hn.filter_mono (ae_mono (Measure.restrict_mono_ae hle))
  have hleft := (hF.mono_set hsub).integrable.const_mul (W b ^ 2)
  have hright := (hGi.mono_set hsub).integrable.const_mul (4 : ℝ)
  calc
    W b ^ 2 * (∫ t in Ioc s (s + 1), F t) =
        ∫ t in Ioc s (s + 1), W b ^ 2 * F t := (integral_const_mul _ _).symm
    _ ≤ ∫ t in Ioc s (s + 1), 4 * G t := by
      refine integral_mono_ae hleft hright ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hn'] with t ht htF
      change W b ^ 2 * F t ≤ 4 * (W t ^ 3 * F t)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (band_weight has hb t ht) htF
    _ = 4 * (∫ t in Ioc s (s + 1), G t) := integral_const_mul _ _
    _ ≤ 4 * (∫ t in Ioc a (N + 1), G t) :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_set hGi hGn hle) (by norm_num)

private theorem terminal_estimate {b s N a c : ℝ}
    (T : ℝ) (F : ℝ → ℝ)
    (has : a ≤ s) (hb : b ∈ Ioc s (s + 1)) (hsN : s ≤ N)
    (hF : IntegrableOn F (Ioc a (N + 1)))
    (hn : ∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ F t)
    (hT : T ≤ (2 * c) ^ 2 * (∫ t in Ioc s (s + 1), F t)) :
    let W := fun t : ℝ => 1 + t - a
    let G := fun t => W t ^ 3 * F t
    IntegrableOn G (Ioc a (N + 1)) →
    (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ G t) →
    W b ^ 2 * T ≤ 4 * (2 * c) ^ 2 * (∫ t in Ioc a (N + 1), G t) := by
  intro W G hGi hGn
  have hband := sample_band_integral F has hb hsN hF hn hGi hGn
  calc
    W b ^ 2 * T ≤ W b ^ 2 * ((2 * c) ^ 2 * (∫ t in Ioc s (s + 1), F t)) :=
      mul_le_mul_of_nonneg_left hT (sq_nonneg _)
    _ = (2 * c) ^ 2 * (W b ^ 2 * (∫ t in Ioc s (s + 1), F t)) := mul_left_comm _ _ _
    _ ≤ (2 * c) ^ 2 * (4 * (∫ t in Ioc a (N + 1), G t)) :=
      mul_le_mul_of_nonneg_left hband (sq_nonneg _)
    _ = 4 * (2 * c) ^ 2 * (∫ t in Ioc a (N + 1), G t) := by ring

variable {Y : Type u} [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]

private theorem weighted_product_integrable {a b : ℝ}
    {E : Type} [NormedAddCommGroup E]
    (W : ℝ → ℝ) (hw : Continuous W) (C : ℝ × Y → E)
    (hc : MemLp C 2 ((volume.restrict (Icc a b)).prod μ)) :
    Integrable (fun p => W p.1 ^ 3 * ‖C p‖ ^ 2)
      ((volume.restrict (Icc a b)).prod μ) := by
  have hsq := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mp hc
  have hh : Continuous (fun t => W t ^ 3) := hw.pow 3
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (fun t => W t ^ 3) (Icc a b) from hh.continuousOn)
  have hmem : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod μ, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hm : Measurable (fun p : ℝ × Y => W p.1 ^ 3) :=
    hh.measurable.comp measurable_fst
  refine hsq.bdd_mul hm.aestronglyMeasurable (c := K) ?_
  filter_upwards [hmem] with p hp
  exact hK _ hp

-- The pointwise curvature comparison is only assumed almost everywhere
-- for the restricted time measure. Integrate the actual spatial fibers.
private theorem weighted_fibers {a b : ℝ}
    {E : Type} [NormedAddCommGroup E]
    (W F : ℝ → ℝ) (C : ℝ × Y → E)
    (hw : ∀ t, a ≤ t → 1 ≤ W t)
    (hi : Integrable (fun p => W p.1 ^ 3 * ‖C p‖ ^ 2)
      ((volume.restrict (Icc a b)).prod μ))
    (hfi : IntegrableOn (fun t => W t ^ 3 * F t) (Icc a b))
    (hbound : ∀ᵐ t ∂volume.restrict (Icc a b),
      (∫ y, ‖C (t, y)‖ ^ 2 ∂μ) ≤ 2 * F t) :
    (∫ p, W p.1 ^ 3 * ‖C p‖ ^ 2 ∂(volume.restrict (Icc a b)).prod μ) ≤
      2 * (∫ t in Icc a b, W t ^ 3 * F t) := by
  let H := fun p : ℝ × Y => W p.1 ^ 3 * ‖C p‖ ^ 2
  let G := fun t => W t ^ 3 * F t
  have hinner : IntegrableOn (fun t => ∫ y, H (t, y) ∂μ) (Icc a b) :=
    hi.integral_prod_left
  calc
    (∫ p, H p ∂(volume.restrict (Icc a b)).prod μ) =
        ∫ t in Icc a b, ∫ y, H (t, y) ∂μ := integral_prod H hi
    _ ≤ ∫ t in Icc a b, 2 * G t := by
      refine integral_mono_ae hinner.integrable (hfi.integrable.const_mul 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hbound] with t ht h
      have hw0 : 0 ≤ W t ^ 3 := pow_nonneg (zero_le_one.trans (hw t ht.1)) 3
      change (∫ y, W t ^ 3 * ‖C (t, y)‖ ^ 2 ∂μ) ≤ 2 * (W t ^ 3 * F t)
      rw [integral_const_mul, mul_left_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left h hw0
    _ = 2 * (∫ t in Icc a b, G t) := integral_const_mul _ _

private theorem slab_estimate {a b N : ℝ}
    {E : Type} [NormedAddCommGroup E]
    (W F : ℝ → ℝ) (C : ℝ × Y → E)
    (hbN : b ≤ N + 1)
    (hw : Continuous W) (hw1 : ∀ t, a ≤ t → 1 ≤ W t)
    (hc : MemLp C 2 ((volume.restrict (Icc a b)).prod μ))
    (hbound : ∀ᵐ t ∂volume.restrict (Icc a b),
      (∫ y, ‖C (t, y)‖ ^ 2 ∂μ) ≤ 2 * F t)
    (hGi : IntegrableOn (fun t => W t ^ 3 * F t) (Ioc a (N + 1)))
    (hGn : ∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ W t ^ 3 * F t) :
    (∫ p, W p.1 ^ 3 * ‖C p‖ ^ 2 ∂(volume.restrict (Icc a b)).prod μ) ≤
      2 * (∫ t in Ioc a (N + 1), W t ^ 3 * F t) := by
  have hsub : Ioc a b ≤ᵐ[volume] Ioc a (N + 1) :=
    Eventually.of_forall fun _ ht => ⟨ht.1, ht.2.trans hbN⟩
  have hclosed : Icc a b ≤ᵐ[volume] Ioc a (N + 1) := by
    have he : Ioc a b =ᵐ[volume] Icc a b := Ioc_ae_eq_Icc
    exact he.symm.le.trans hsub
  have hfi := hGi.mono_set_ae hclosed
  have hi := weighted_product_integrable (a := a) (b := b) (μ := μ) W hw C hc
  have hfib := weighted_fibers (a := a) (b := b) (μ := μ) W F C hw1 hi hfi hbound
  have hle := setIntegral_mono_set hGi hGn hclosed
  exact hfib.trans (mul_le_mul_of_nonneg_left hle (by norm_num))

theorem one_cubic_moment_controls_the_terminal_slice_and_the_same_slab :
  ∀ (Y : Type u) [MeasurableSpace Y] (μ : Measure Y) [SigmaFinite μ]
    (a b : ℝ), a < b →
    let ν := (volume.restrict (Icc a b)).prod μ
    let V := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    ∀ R C : ℝ × Y → V, AEStronglyMeasurable R ν →
    MemLp (fun x => R (b, x)) 2 μ → MemLp C 2 ν →
    (∀ᵐ x ∂μ, ∃ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 4))),
      IsOpen U ∧
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (A j) z) ∧
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (B j) z) ∧
      (∀ z ∈ U, ContDiffAt ℝ 2 w z) ∧
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
      let r := fun j y => d j w y + B j y * w y - w y * A j y
      (∀ y ∈ U, ‖w y‖ = 1) ∧
      (∀ y ∈ U, B 0 y = 0) ∧
      (∀ y ∈ U, ∀ j, d 0 (B j) y = 0) ∧
      (∀ y ∈ U, r 0 y = 0) ∧
      let F := fun (D : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) i j =>
        d i (D j) y - d j (D i) y + D i y * D j y - D j y * D i y
      let ℓ := fun t : ℝ => t • e 0
      ∀ t ∈ Icc a b, ℓ t ∈ U ∧ ∀ j : Fin 4,
        R (t, x) j = r j (ℓ t) ∧ C (t, x) j = F A (ℓ t) 0 j) →
    let W := fun t : ℝ => 1 + t - a
    ∀ (s N c : ℝ) (F : ℝ → ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c →
    IntegrableOn F (Ioc a (N + 1)) →
    (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ F t) →
    (∫ y, ‖R (b, y)‖ ^ 2 ∂μ) ≤ (2 * c) ^ 2 * (∫ t in Ioc s (s + 1), F t) →
    (∀ᵐ t ∂volume.restrict (Icc a b), (∫ y, ‖C (t, y)‖ ^ 2 ∂μ) ≤ 2 * F t) →
    let m := ∫ t in Ioc a (N + 1), (W t) ^ 3 * F t
    MemLp R 2 ν ∧ (∀ᵐ p ∂ν, R p 0 = 0) ∧
    Integrable (fun p => W p.1 * ‖R p‖ ^ 2) ν ∧
    (W b) ^ 2 * (∫ y, ‖R (b, y)‖ ^ 2 ∂μ) ≤ 4 * (2 * c) ^ 2 * m ∧
    (∫ p, W p.1 ^ 3 * ‖C p‖ ^ 2 ∂ν) ≤ 2 * m ∧
    (∫ p, W p.1 * ‖R p‖ ^ 2 ∂ν) ≤ (2 + 4 * (2 * c) ^ 2) * m := by
  intro Y _ μ _ a b hab ν V R C hmeas h₀ hC hframes W s N c F has hb hsN _hc hF hn hT hbound m
  obtain ⟨hR, hz, hI, hline⟩ :=
    the_cubic_curvature_moment_uses_the_actual_frame_at_each_base_point
      Y μ a b hab R C hmeas h₀ hC hframes
  have hw : Continuous W := (continuous_const.add continuous_id).sub continuous_const
  have hw1 : ∀ t, a ≤ t → 1 ≤ W t := by
    intro t ht
    change 1 ≤ 1 + t - a
    linarith only [ht]
  obtain ⟨hGi, hGn⟩ := moment_on_interval W F hw hw1 hF hn
  have hterminal : (W b) ^ 2 * (∫ y, ‖R (b, y)‖ ^ 2 ∂μ) ≤ 4 * (2 * c) ^ 2 * m :=
    terminal_estimate (c := c) _ F has hb hsN hF hn hT hGi hGn
  have hbN : b ≤ N + 1 := hb.2.trans (by linarith only [hsN])
  have hslab : (∫ p, W p.1 ^ 3 * ‖C p‖ ^ 2 ∂ν) ≤ 2 * m :=
    slab_estimate (a := a) (b := b) (μ := μ) W F C hbN hw hw1 hC hbound hGi hGn
  refine ⟨hR, hz, hI, hterminal, hslab, ?_⟩
  calc
    (∫ p, W p.1 * ‖R p‖ ^ 2 ∂ν) ≤
        (W b) ^ 2 * (∫ y, ‖R (b, y)‖ ^ 2 ∂μ) +
          ∫ p, W p.1 ^ 3 * ‖C p‖ ^ 2 ∂ν := hline
    _ ≤ 4 * (2 * c) ^ 2 * m + 2 * m := add_le_add hterminal hslab
    _ = (2 + 4 * (2 * c) ^ 2) * m := by ring

private theorem checkedExpected :
  ∀ (Y : Type u) [MeasurableSpace Y] (μ : Measure Y) [SigmaFinite μ]
    (a b : ℝ), a < b →
    let ν := (volume.restrict (Icc a b)).prod μ
    let V := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    ∀ R C : ℝ × Y → V, AEStronglyMeasurable R ν →
    MemLp (fun x => R (b, x)) 2 μ → MemLp C 2 ν →
    (∀ᵐ x ∂μ, ∃ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 4))),
      IsOpen U ∧
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (A j) z) ∧
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (B j) z) ∧
      (∀ z ∈ U, ContDiffAt ℝ 2 w z) ∧
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
      let r := fun j y => d j w y + B j y * w y - w y * A j y
      (∀ y ∈ U, ‖w y‖ = 1) ∧
      (∀ y ∈ U, B 0 y = 0) ∧
      (∀ y ∈ U, ∀ j, d 0 (B j) y = 0) ∧
      (∀ y ∈ U, r 0 y = 0) ∧
      let F := fun (D : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) i j =>
        d i (D j) y - d j (D i) y + D i y * D j y - D j y * D i y
      let ℓ := fun t : ℝ => t • e 0
      ∀ t ∈ Icc a b, ℓ t ∈ U ∧ ∀ j : Fin 4,
        R (t, x) j = r j (ℓ t) ∧ C (t, x) j = F A (ℓ t) 0 j) →
    let W := fun t : ℝ => 1 + t - a
    ∀ (s N c : ℝ) (F : ℝ → ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c →
    IntegrableOn F (Ioc a (N + 1)) →
    (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ F t) →
    (∫ y, ‖R (b, y)‖ ^ 2 ∂μ) ≤ (2 * c) ^ 2 * (∫ t in Ioc s (s + 1), F t) →
    (∀ᵐ t ∂volume.restrict (Icc a b), (∫ y, ‖C (t, y)‖ ^ 2 ∂μ) ≤ 2 * F t) →
    let m := ∫ t in Ioc a (N + 1), (W t) ^ 3 * F t
    MemLp R 2 ν ∧ (∀ᵐ p ∂ν, R p 0 = 0) ∧
    Integrable (fun p => W p.1 * ‖R p‖ ^ 2) ν ∧
    (W b) ^ 2 * (∫ y, ‖R (b, y)‖ ^ 2 ∂μ) ≤ 4 * (2 * c) ^ 2 * m ∧
    (∫ p, W p.1 ^ 3 * ‖C p‖ ^ 2 ∂ν) ≤ 2 * m ∧
    (∫ p, W p.1 * ‖R p‖ ^ 2 ∂ν) ≤ (2 + 4 * (2 * c) ^ 2) * m := one_cubic_moment_controls_the_terminal_slice_and_the_same_slab.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCubicMomentControlsTheTerminalSliceAndTheSameSlab
