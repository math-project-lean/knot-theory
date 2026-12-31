import KnotHolonomy.ProofExecution20261113.OriginalTheSameClosedSlabGraphHasOneTerminalExponentialMoment
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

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
open OriginalTheSameClosedSlabGraphHasOneTerminalExponentialMoment

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLastSixTimeUnitsOfTheActualCorrectionCostNoExtraPowerOfLength

universe u

private abbrev Q := Quaternion ℝ
private abbrev Form := PiLp 2 (fun _ : Fin 4 => Q)

variable {X : Type u} [MeasurableSpace X] {ν : Measure (ℝ × X)} {a b : ℝ}

private theorem first_moment (hs : ∀ᵐ p ∂ν, p.1 ∈ Icc a b)
    (f : Lp Form 2 ν) :
    Integrable (fun p => (1 + p.1 - a) * ‖f p‖ ^ 2) ν := by
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
  have hc : Continuous (fun t : ℝ => 1 + t - a) :=
    (continuous_const.add continuous_id).sub continuous_const
  refine hi.bdd_mul (hc.measurable.comp measurable_fst).aestronglyMeasurable
    (c := 1 + b - a) ?_
  filter_upwards [hs] with p hp
  have hw : 0 ≤ 1 + p.1 - a := by linarith only [hp.1]
  change ‖1 + p.1 - a‖ ≤ 1 + b - a
  rw [Real.norm_eq_abs, abs_of_nonneg hw]
  linarith only [hp.2]

private theorem difference_square (x y : Form) :
    ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  calc
    _ ≤ (‖x‖ + ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    _ ≤ _ := by nlinarith only [sq_nonneg (‖x‖ - ‖y‖)]

private theorem difference_moment (hs : ∀ᵐ p ∂ν, p.1 ∈ Icc a b)
    (v f r : Lp Form 2 ν) (he : v = f - r)
    (hv : Integrable (fun p => (1 + p.1 - a) * ‖v p‖ ^ 2) ν) :
    (∫ p, (1 + p.1 - a) * ‖v p‖ ^ 2 ∂ν) ≤
      2 * ((∫ p, (1 + p.1 - a) * ‖f p‖ ^ 2 ∂ν) +
        (∫ p, (1 + p.1 - a) * ‖r p‖ ^ 2 ∂ν)) := by
  have hf := first_moment hs f
  have hr := first_moment hs r
  have heq : ⇑v =ᵐ[ν] fun p => f p - r p := by
    rw [he]
    exact Lp.coeFn_sub f r
  rw [← integral_add hf hr, ← integral_const_mul]
  refine integral_mono_ae hv ((hf.add hr).const_mul 2) ?_
  filter_upwards [hs, heq] with p hp h
  have hw : 0 ≤ 1 + p.1 - a := by linarith only [hp.1]
  calc
    (1 + p.1 - a) * ‖v p‖ ^ 2 =
        (1 + p.1 - a) * ‖f p - r p‖ ^ 2 := by rw [h]
    _ ≤ (1 + p.1 - a) * (2 * (‖f p‖ ^ 2 + ‖r p‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (difference_square _ _) hw
    _ = 2 * ((1 + p.1 - a) * ‖f p‖ ^ 2 + (1 + p.1 - a) * ‖r p‖ ^ 2) := by ring

private theorem correction_on_set (s : Set (ℝ × X))
    (u g w : Lp Q 2 ν) (hw : w = g - u) :
    (∫ p in s, ‖w p - g p‖ ^ 2 ∂ν) = ∫ p in s, ‖u p‖ ^ 2 ∂ν := by
  have heq : ⇑w =ᵐ[ν] fun p => g p - u p := by
    rw [hw]
    exact Lp.coeFn_sub g u
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [heq] with p hp
  have h : w p - g p = -u p := by rw [hp]; abel
  rw [h, norm_neg]

theorem the_last_six_time_units_of_the_actual_correction_cost_no_extra_power_of_length :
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
    ∀ q : W, q ∈ raw.topologicalClosure →
      ∀ (f r : Y) (g w : H), q.snd = f - r → w = g - q.fst →
        let Wt := fun t : ℝ => 1 + t - a
        Wt b * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
          8 * Real.exp 6 * ((∫ p, Wt p.1 * ‖f p‖ ^ 2 ∂ν) +
            (∫ p, Wt p.1 * ‖r p‖ ^ 2 ∂ν)) := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw q hq f r g w hv hw Wt
  obtain ⟨hi, _, ht⟩ := the_same_closed_slab_graph_has_one_terminal_exponential_moment
    X μ a b B A hab hBA raw hraw q hq
  have hs : ∀ᵐ p ∂ν, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hd := difference_moment hs q.snd f r hv hi
  rw [correction_on_set _ q.fst g w hw]
  refine (ht 6 (by norm_num)).trans ?_
  calc
    _ ≤ 4 * Real.exp 6 * (2 * ((∫ p, Wt p.1 * ‖f p‖ ^ 2 ∂ν) +
        (∫ p, Wt p.1 * ‖r p‖ ^ 2 ∂ν))) :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    _ = _ := by ring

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
    ∀ q : W, q ∈ raw.topologicalClosure →
      ∀ (f r : Y) (g w : H), q.snd = f - r → w = g - q.fst →
        let Wt := fun t : ℝ => 1 + t - a
        Wt b * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
          8 * Real.exp 6 * ((∫ p, Wt p.1 * ‖f p‖ ^ 2 ∂ν) +
            (∫ p, Wt p.1 * ‖r p‖ ^ 2 ∂ν)) := the_last_six_time_units_of_the_actual_correction_cost_no_extra_power_of_length.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheLastSixTimeUnitsOfTheActualCorrectionCostNoExtraPowerOfLength
