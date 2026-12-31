import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalL1LimitsGiveStrongSlicesAboveTheCore

universe u

theorem one_end_of_the_original_lone_limit_has_actual_integrable_slices_and_strong_convergence :
  ∀ {P : Type u} [MeasurableSpace P] (μ : Measure P)
    {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (D : Set P) (pt : ℝ → Y → P),
    let v := (volume : Measure ℝ).restrict (Ioi 1)
    (∀ f : P → ℝ, Integrable f μ →
      Integrable (fun p : ℝ × Y => f (pt p.1 p.2)) (v.prod ν) ∧
      (∫ q in D, f q ∂μ) = ∫ p : ℝ × Y, f (pt p.1 p.2) ∂(v.prod ν)) →
    ∀ (A : ℕ → P → ℝ) (L : P → ℝ),
    (∀ n, Integrable (A n) μ) → Integrable L μ →
    Tendsto (fun n => ∫ q, |A n q - L q| ∂μ) atTop (𝓝 0) →
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ t : ℝ, 1 < t →
        Integrable (fun y => L (pt t y)) ν ∧
        (∀ n, Integrable (fun y => A n (pt t y)) ν) ∧
        Tendsto (fun n => ∫ y, |A (k n) (pt t y) - L (pt t y)| ∂ν) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ y, A (k n) (pt t y) ∂ν) atTop
          (𝓝 (∫ y, L (pt t y) ∂ν)) := by
  intro P _ μ Y _ ν _ D pt v hpush A L hA hL hlim
  let diff : ℕ → P → ℝ := fun n q => |A n q - L q|
  have hd (n : ℕ) : Integrable (diff n) μ := ((hA n).sub hL).abs
  let err : ℕ → ℝ → ℝ := fun n t => ∫ y, diff n (pt t y) ∂ν
  have hi (n : ℕ) : Integrable (err n) v :=
    (hpush (diff n) (hd n)).1.integral_prod_left
  have hp (n : ℕ) (t : ℝ) : 0 ≤ err n t := integral_nonneg fun y => abs_nonneg _
  have hbound (n : ℕ) : (∫ t, err n t ∂v) ≤ ∫ q, |A n q - L q| ∂μ := by
    obtain ⟨hprod, he⟩ := hpush (diff n) (hd n)
    rw [integral_prod _ hprod] at he
    exact he.symm.trans_le (setIntegral_le_integral (hd n) (Eventually.of_forall fun q => abs_nonneg _))
  have hzero : Tendsto (fun n => ∫ t, err n t ∂v) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => integral_nonneg (hp n)) hbound
  have hnorm : Tendsto (fun n => eLpNorm (err n - (0 : ℝ → ℝ)) 1 v) atTop (𝓝 0) := by
    have ho := ENNReal.tendsto_ofReal hzero
    rw [ENNReal.ofReal_zero] at ho
    refine ho.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [sub_zero, eLpNorm_one_eq_lintegral_enorm (hi n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hp n _)]
  have hm : TendstoInMeasure v err atTop (0 : ℝ → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hnorm
  obtain ⟨k, hk, hs⟩ := hm.exists_seq_tendsto_ae
  have hLs : ∀ᵐ t ∂v, Integrable (fun y => L (pt t y)) ν :=
    (hpush L hL).1.prod_right_ae
  have hAs : ∀ᵐ t ∂v, ∀ n, Integrable (fun y => A n (pt t y)) ν :=
    ae_all_iff.mpr fun n => (hpush (A n) (hA n)).1.prod_right_ae
  refine ⟨k, hk, (ae_restrict_iff' measurableSet_Ioi).mp ?_⟩
  filter_upwards [hLs, hAs, hs] with t htL htA hst
  have herr : Tendsto (fun n => err (k n) t) atTop (𝓝 0) := hst
  refine ⟨htL, htA, herr, ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr
    (fun n => norm_nonneg _) ?_
  intro n
  dsimp only
  rw [← integral_sub (htA (k n)) htL]
  simpa only [err, diff, Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := ν) (fun y => A (k n) (pt t y) - L (pt t y)))

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalL1LimitsGiveStrongSlicesAboveTheCore
