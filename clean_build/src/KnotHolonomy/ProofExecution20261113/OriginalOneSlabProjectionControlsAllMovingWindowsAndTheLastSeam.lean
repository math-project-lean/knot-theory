import KnotHolonomy.ProofExecution20261113.OriginalOneLongGraphEstimateReadsTheSameSmoothRowAndItsPhysicalError
import KnotHolonomy.ProofExecution20261113.OriginalTheLastSixTimeUnitsOfTheActualCorrectionCostNoExtraPowerOfLength
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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
open OriginalOneLongGraphEstimateReadsTheSameSmoothRowAndItsPhysicalError
open OriginalTheLastSixTimeUnitsOfTheActualCorrectionCostNoExtraPowerOfLength

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSlabProjectionControlsAllMovingWindowsAndTheLastSeam

universe u

private def slope (s t : ℝ) := 3 - Real.arctan (t - s)

private def bend (s t : ℝ) := -(1 / (1 + (t - s) ^ 2))

private def weight (a s t : ℝ) := 1 + ∫ u in a..t, slope s u

private theorem slope_deriv (s t : ℝ) :
    HasDerivAt (slope s) (bend s t) t := by
  have hd : HasDerivAt (fun x : ℝ => x - s) 1 t :=
    (hasDerivAt_id' t).sub_const s
  have ha := hd.arctan.const_sub 3
  rw [mul_one] at ha
  exact ha

private theorem slope_continuous (s : ℝ) : Continuous (slope s) :=
  continuous_iff_continuousAt.mpr fun t => (slope_deriv s t).continuousAt

private theorem bend_continuous (s : ℝ) : Continuous (bend s) := by
  have hd : Continuous (fun t : ℝ => 1 + (t - s) ^ 2) :=
    continuous_const.add ((continuous_id.sub continuous_const).pow 2)
  exact (continuous_const.div hd (fun t => by positivity)).neg

private theorem weight_deriv (a s t : ℝ) :
    HasDerivAt (weight a s) (slope s t) t := by
  have hc := slope_continuous s
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact hd.const_add 1

private theorem slope_range (s t : ℝ) :
    1 ≤ slope s t ∧ slope s t ≤ 5 := by
  unfold slope
  constructor
  · linarith only [Real.arctan_lt_pi_div_two (t - s), Real.pi_lt_four]
  · linarith only [Real.neg_pi_div_two_lt_arctan (t - s), Real.pi_lt_four]

private theorem bend_on_window (s t : ℝ) (ht : |t - s| ≤ 2) :
    1 / 5 ≤ -bend s t := by
  rw [bend, neg_neg]
  have hsq : (t - s) ^ 2 ≤ 2 ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  exact one_div_le_one_div_of_le (by positivity) (by linarith only [hsq])

private theorem weight_range (a s t : ℝ) (ht : a ≤ t) :
    1 + t - a ≤ weight a s t ∧ weight a s t ≤ 5 * (1 + t - a) := by
  have hi : IntervalIntegrable (slope s) volume a t :=
    (slope_continuous s).intervalIntegrable a t
  have hl : (∫ _ in a..t, (1 : ℝ)) ≤ ∫ u in a..t, slope s u :=
    intervalIntegral.integral_mono_on ht intervalIntegrable_const hi
      fun u _ => (slope_range s u).1
  have hu : (∫ u in a..t, slope s u) ≤ ∫ _ in a..t, (5 : ℝ) :=
    intervalIntegral.integral_mono_on ht hi intervalIntegrable_const
      fun u _ => (slope_range s u).2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hl hu
  unfold weight
  constructor
  · linarith only [hl]
  · linarith only [hu]

private theorem multiplier_bounds (a b s : ℝ) :
    ∀ t ∈ Icc a b, 1 + t - a ≤ weight a s t ∧
      weight a s t ≤ 5 * (1 + t - a) ∧ |slope s t| ≤ 5 ∧
      bend s t ≤ 0 ∧ (|t - s| ≤ 2 → 1 / 5 ≤ -bend s t) := by
  intro t ht
  obtain ⟨hl, hu⟩ := weight_range a s t ht.1
  obtain ⟨h₁, h₅⟩ := slope_range s t
  refine ⟨hl, hu, ?_, ?_, bend_on_window s t⟩
  · rwa [abs_of_nonneg (le_trans zero_le_one h₁)]
  · unfold bend
    exact neg_nonpos.mpr (by positivity)

private abbrev Row := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)

section Slab

variable {X : Type u} [MeasurableSpace X] {ν : Measure (ℝ × X)} {a b : ℝ}

private theorem row_mass (z : Lp Row 2 ν) :
    (∫ p, ‖z p‖ ^ 2 ∂ν) = ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => (real_inner_self_eq_norm_sq (z p)).symm

private theorem row_integrable (z : Lp Row 2 ν) :
    Integrable (fun p => ‖z p‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp z).aestronglyMeasurable).mp (Lp.memLp z)

private theorem row_moment_integrable (hs : ∀ᵐ p ∂ν, p.1 ∈ Icc a b)
    (z : Lp Row 2 ν) :
    Integrable (fun p => (1 + p.1 - a) * ‖z p‖ ^ 2) ν := by
  have hc : Continuous (fun t : ℝ => 1 + t - a) :=
    (continuous_const.add continuous_id).sub continuous_const
  refine (row_integrable z).bdd_mul
    (hc.measurable.comp measurable_fst).aestronglyMeasurable (c := 1 + b - a) ?_
  filter_upwards [hs] with p hp
  change ‖1 + p.1 - a‖ ≤ 1 + b - a
  have hw : 0 ≤ 1 + p.1 - a := by linarith only [hp.1]
  rw [Real.norm_eq_abs, abs_of_nonneg hw]
  linarith only [hp.2]

private theorem row_moment_nonneg (hs : ∀ᵐ p ∂ν, p.1 ∈ Icc a b)
    (z : Lp Row 2 ν) :
    0 ≤ ∫ p, (1 + p.1 - a) * ‖z p‖ ^ 2 ∂ν := by
  apply integral_nonneg_of_ae
  filter_upwards [hs] with p hp
  exact mul_nonneg (by linarith only [hp.1]) (sq_nonneg _)

private theorem error_moment (hs : ∀ᵐ p ∂ν, p.1 ∈ Icc a b)
    (z : Lp Row 2 ν) :
    (∫ p, (1 + p.1 - a) * ‖z p‖ ^ 2 ∂ν) ≤ (1 + b - a) ^ 2 * ‖z‖ ^ 2 := by
  rw [← row_mass z, ← integral_const_mul]
  apply integral_mono_ae (row_moment_integrable hs z)
    ((row_integrable z).const_mul _)
  filter_upwards [hs] with p hp
  have h₁ : 1 ≤ 1 + b - a := by linarith only [hp.1, hp.2]
  have h₂ : 1 + p.1 - a ≤ 1 + b - a := by linarith only [hp.2]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact h₂.trans (by nlinarith only [h₁])

private theorem add_square (x y : Row) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  calc
    _ ≤ (‖x‖ + ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ _ := by nlinarith only [sq_nonneg (‖x‖ - ‖y‖)]

private theorem input_moment (hs : ∀ᵐ p ∂ν, p.1 ∈ Icc a b)
    (R H₀ : Lp Row 2 ν) :
    (∫ p, (1 + p.1 - a) * ‖(R + H₀) p‖ ^ 2 ∂ν) ≤
      2 * ((∫ p, (1 + p.1 - a) * ‖R p‖ ^ 2 ∂ν) + (1 + b - a) ^ 2 * ‖H₀‖ ^ 2) := by
  have hR := row_moment_integrable hs R
  have hH := row_moment_integrable hs H₀
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (error_moment hs H₀)) (by norm_num : (0 : ℝ) ≤ 2))
  rw [← integral_add hR hH, ← integral_const_mul]
  apply integral_mono_ae (row_moment_integrable hs (R + H₀)) ((hR.add hH).const_mul 2)
  filter_upwards [hs, Lp.coeFn_add R H₀] with p hp he
  have hw : 0 ≤ 1 + p.1 - a := by linarith only [hp.1]
  change (1 + p.1 - a) * ‖(R + H₀) p‖ ^ 2 ≤
    2 * ((1 + p.1 - a) * ‖R p‖ ^ 2 + (1 + p.1 - a) * ‖H₀ p‖ ^ 2)
  change (R + H₀) p = R p + H₀ p at he
  rw [he]
  calc
    _ ≤ (1 + p.1 - a) * (2 * (‖R p‖ ^ 2 + ‖H₀ p‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_square _ _) hw
    _ = _ := by ring

private theorem correction_mass (g u : Lp (Quaternion ℝ) 2 ν) (s : ℝ) :
    (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖(g - u) p - g p‖ ^ 2 ∂ν) =
       ∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖u p‖ ^ 2 ∂ν := by
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [Lp.coeFn_sub g u] with p hp
  change (g - u) p = g p - u p at hp
  have he : (g - u) p - g p = -u p := by rw [hp]; abel
  rw [he, norm_neg]

private theorem separate_moments (g u : Lp (Quaternion ℝ) 2 ν)
    (r : Lp Row 2 ν) (hs : ∀ᵐ p ∂ν, p.1 ∈ Icc a b) (E : ℝ)
    (h : ∀ s : ℝ, (∫ p, (1 + p.1 - a) * ‖r p‖ ^ 2 ∂ν) +
      (1 / 5 : ℝ) * (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖u p‖ ^ 2 ∂ν) ≤
        25 * E) :
    (∫ p, (1 + p.1 - a) * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E ∧
    ∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖(g - u) p - g p‖ ^ 2 ∂ν) ≤
      125 * E := by
  constructor
  · refine le_trans (le_add_of_nonneg_right ?_) (h a)
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  · intro s
    rw [correction_mass g u s]
    have hr := row_moment_nonneg hs r
    linarith only [h s, hr]

end Slab

private theorem combined_cost (x L y : ℝ) (hx : 0 ≤ x) :
    20 * x + 25 * L ^ 2 * y ≤ 25 * (x + L ^ 2 * y) := by
  linarith only [hx]

private theorem seam_cost (E x y : ℝ) (hx : x ≤ 2 * E) (hy : y ≤ 25 * E) :
    8 * Real.exp 6 * (x + y) ≤ 216 * Real.exp 6 * E := by
  calc
    _ ≤ 8 * Real.exp 6 * (2 * E + 25 * E) :=
      mul_le_mul_of_nonneg_left (add_le_add hx hy)
        (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    _ = _ := by ring

theorem one_slab_projection_controls_all_moving_windows_and_the_last_seam :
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
    (∀ η h : ℝ → ℝ, (∀ t, HasDerivAt η (h t) t) → Continuous h →
      ∀ q ∈ raw, ∃ q' ∈ raw, ∀ᵐ p ∂ν, ∀ i : Fin 4,
        q'.snd p i = η p.1 • q.snd p i + if i = 0 then h p.1 • q.fst p else 0) →
    ∀ (g : H) (R H₀ : Y), (∀ᵐ p ∂ν, R p 0 = 0) →
      let f := R + H₀
      let r := f - D (S f)
      let w := g - J (S f)
      let wt := fun t : ℝ => 1 + t - a
      let E := (∫ p, wt p.1 * ‖R p‖ ^ 2 ∂ν) + (wt b) ^ 2 * ‖H₀‖ ^ 2
      (∫ p, wt p.1 * ‖f p‖ ^ 2 ∂ν) ≤ 2 * E ∧
      (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E ∧
      (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
        125 * E) ∧
      wt b * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
        216 * Real.exp 6 * E := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw V J D S hS hm
    g R H₀ hR f r w wt E
  have ht : ∀ᵐ p ∂ν, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hf : (∫ p, wt p.1 * ‖f p‖ ^ 2 ∂ν) ≤ 2 * E :=
    input_moment ht R H₀
  let u := J (S f)
  have hcost : 20 * (∫ p, wt p.1 * ‖R p‖ ^ 2 ∂ν) +
      25 * (wt b) ^ 2 * ‖H₀‖ ^ 2 ≤ 25 * E :=
    combined_cost _ (wt b) (‖H₀‖ ^ 2) (row_moment_nonneg ht R)
  have hboth (s : ℝ) :
      (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂ν) +
        (1 / 5 : ℝ) * (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖u p‖ ^ 2 ∂ν) ≤
        25 * E := by
    have hstab := hm (weight a s) (slope s) (weight_deriv a s) (slope_continuous s)
    have hslab := one_long_graph_estimate_reads_the_same_smooth_row_and_its_physical_error
      X μ a b B A hab hBA raw hraw S hS
      (weight a s) (slope s) (bend s) (weight_deriv a s) (slope_deriv s)
      (bend_continuous s) hstab s (multiplier_bounds a b s) R H₀ hR
    exact le_trans hslab hcost
  obtain ⟨hr, hwin⟩ := separate_moments g u r ht E hboth
  refine ⟨hf, hr, hwin, ?_⟩
  let q : W := (S f).val
  have hq : q ∈ raw.topologicalClosure := (S f).property
  have hv : q.snd = f - r := by
    change D (S f) = f - (f - D (S f))
    exact (sub_sub_cancel f (D (S f))).symm
  have hw : w = g - q.fst := rfl
  have hlast := the_last_six_time_units_of_the_actual_correction_cost_no_extra_power_of_length
    X μ a b B A hab hBA raw hraw q hq f r g w hv hw
  exact le_trans hlast (seam_cost E _ _ hf hr)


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
    (∀ η h : ℝ → ℝ, (∀ t, HasDerivAt η (h t) t) → Continuous h →
      ∀ q ∈ raw, ∃ q' ∈ raw, ∀ᵐ p ∂ν, ∀ i : Fin 4,
        q'.snd p i = η p.1 • q.snd p i + if i = 0 then h p.1 • q.fst p else 0) →
    ∀ (g : H) (R H₀ : Y), (∀ᵐ p ∂ν, R p 0 = 0) →
      let f := R + H₀
      let r := f - D (S f)
      let w := g - J (S f)
      let wt := fun t : ℝ => 1 + t - a
      let E := (∫ p, wt p.1 * ‖R p‖ ^ 2 ∂ν) + (wt b) ^ 2 * ‖H₀‖ ^ 2
      (∫ p, wt p.1 * ‖f p‖ ^ 2 ∂ν) ≤ 2 * E ∧
      (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E ∧
      (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
        125 * E) ∧
      wt b * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
        216 * Real.exp 6 * E := one_slab_projection_controls_all_moving_windows_and_the_last_seam.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSlabProjectionControlsAllMovingWindowsAndTheLastSeam
