import KnotHolonomy.ProofExecution20261113.OriginalOnePositiveSlabMultiplierControlsTheResidualAndTheInteriorMass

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
open OriginalOnePositiveSlabMultiplierControlsTheResidualAndTheInteriorMass

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLongGraphEstimateReadsTheSameSmoothRowAndItsPhysicalError

universe u

private abbrev Fiber := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)

private theorem sum_bound (x y : Fiber) (w L : ℝ) (hw : 0 ≤ w) (hL : w ≤ L ^ 2) :
    w * ‖x + y‖ ^ 2 ≤ 2 * (w * ‖x‖ ^ 2) + 2 * L ^ 2 * ‖y‖ ^ 2 := by
  have hs : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans ?_
    linarith only [sq_nonneg (‖x‖ - ‖y‖)]
  linarith only [mul_le_mul_of_nonneg_left hs hw, mul_le_mul_of_nonneg_right hL (sq_nonneg ‖y‖)]

section Rows

variable {X : Type u} [MeasurableSpace X] {ν : Measure (ℝ × X)}

private theorem square_integral (x : Lp Fiber 2 ν) :
    Integrable (fun p => ‖x p‖ ^ 2) ν ∧ (∫ p, ‖x p‖ ^ 2 ∂ν) = ‖x‖ ^ 2 := by
  have he : ∀ᵐ p ∂ν, ⟪x p, x p⟫_ℝ = ‖x p‖ ^ 2 :=
    Eventually.of_forall fun p => real_inner_self_eq_norm_sq (x p)
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) x x).congr he, ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact (integral_congr_ae he).symm

private theorem weighted_sum (a b : ℝ) (hab : a < b)
    (ht : ∀ᵐ p ∂ν, p.1 ∈ Icc a b)
    (w : ℝ → ℝ) (hw : ∀ t, w t = 1 + t - a) (R H₀ : Lp Fiber 2 ν) :
    (∫ p, w p.1 * ‖(R + H₀) p‖ ^ 2 ∂ν) ≤
      2 * (∫ p, w p.1 * ‖R p‖ ^ 2 ∂ν) + 2 * (w b) ^ 2 * ‖H₀‖ ^ 2 := by
  have cw : Continuous w := by
    rw [show w = fun t => 1 + t - a from funext hw]
    fun_prop
  have hb : 1 ≤ w b := by rw [hw]; linarith
  have hb2 : w b ≤ (w b) ^ 2 := by nlinarith only [hb]
  have hwt : ∀ᵐ p ∂ν, 0 ≤ w p.1 ∧ w p.1 ≤ w b := by
    filter_upwards [ht] with p hp
    rw [hw p.1, hw b]
    constructor <;> linarith only [hp.1, hp.2]
  have hnorm : ∀ᵐ p ∂ν, ‖w p.1‖ ≤ w b := by
    filter_upwards [hwt] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact hp.2
  have iR : Integrable (fun p => w p.1 * ‖R p‖ ^ 2) ν :=
    (square_integral R).1.bdd_mul (cw.measurable.comp measurable_fst).aestronglyMeasurable hnorm
  obtain ⟨iH, eH⟩ := square_integral H₀
  have iR' := iR.const_mul (2 : ℝ)
  have iH' := iH.const_mul (2 * (w b) ^ 2)
  rw [← eH, ← integral_const_mul (2 : ℝ), ← integral_const_mul (2 * (w b) ^ 2),
    ← integral_add iR' iH']
  refine integral_mono_of_nonneg ?_ (iR'.add iH') ?_
  · filter_upwards [hwt] with p hp
    exact mul_nonneg hp.1 (sq_nonneg _)
  · filter_upwards [hwt, Lp.coeFn_add R H₀] with p hp he
    change w p.1 * ‖(R + H₀) p‖ ^ 2 ≤ _
    rw [he]
    exact sum_bound (R p) (H₀ p) _ _ hp.1 (hp.2.trans hb2)

private theorem first_slot (R H₀ : Lp Fiber 2 ν)
    (hR : ∀ᵐ p ∂ν, R p 0 = 0) :
    ∀ᵐ p ∂ν, (R + H₀) p 0 = H₀ p 0 := by
  filter_upwards [hR, Lp.coeFn_add R H₀] with p hp he
  change (R + H₀) p = R p + H₀ p at he
  rw [he, PiLp.add_apply, hp, zero_add]

end Rows

private theorem final_constants (x y z L t : ℝ)
    (h : x ≤ 10 * y + 5 * L ^ 2 * t) (hy : y ≤ 2 * z + 2 * L ^ 2 * t) :
    x ≤ 20 * z + 25 * L ^ 2 * t := by
  linarith

theorem one_long_graph_estimate_reads_the_same_smooth_row_and_its_physical_error :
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
      ∀ (R H₀ : Y), (∀ᵐ p ∂ν, R p 0 = 0) →
        let f := R + H₀
        let u := J (S f)
        let r := f - D (S f)
        (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂ν) +
          (1 / 5 : ℝ) * (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖u p‖ ^ 2 ∂ν) ≤
        20 * (∫ p, wt p.1 * ‖R p‖ ^ 2 ∂ν) + 25 * (wt b) ^ 2 * ‖H₀‖ ^ 2 := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw V J D S hS
    η h k hη hh hk hm wt s hb R H₀ hR f u r
  have he := first_slot R H₀ hR
  have hmain := one_positive_slab_multiplier_controls_the_residual_and_the_interior_mass
    X μ a b B A hab hBA raw hraw S hS η h k hη hh hk hm s hb f H₀ he
  have ht : ∀ᵐ p ∂ν, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hy := weighted_sum a b hab ht wt (fun _ => rfl) R H₀
  exact final_constants _ _ _ _ _ hmain hy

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
      ∀ (R H₀ : Y), (∀ᵐ p ∂ν, R p 0 = 0) →
        let f := R + H₀
        let u := J (S f)
        let r := f - D (S f)
        (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂ν) +
          (1 / 5 : ℝ) * (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖u p‖ ^ 2 ∂ν) ≤
        20 * (∫ p, wt p.1 * ‖R p‖ ^ 2 ∂ν) + 25 * (wt b) ^ 2 * ‖H₀‖ ^ 2 := one_long_graph_estimate_reads_the_same_smooth_row_and_its_physical_error.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneLongGraphEstimateReadsTheSameSmoothRowAndItsPhysicalError
