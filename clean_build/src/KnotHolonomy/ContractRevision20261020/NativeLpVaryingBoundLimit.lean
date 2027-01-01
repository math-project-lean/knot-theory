import KnotHolonomy.ContractRevision20261020.NativeOriginalGlobalL4Admission
import Mathlib.Analysis.Complex.OperatorNorm

/-! Quantitative Fatou passage for a varying convergent bound, and the
literal real-part contraction on the same complex Lp functions. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal
namespace KnotHolonomy.ContractRevision20261020.NativeLpVaryingBoundLimit

theorem nativeLp_bound_of_tendstoInMeasure
    {X A : Type*} [MeasurableSpace X] [NormedAddCommGroup A]
    (μ : Measure X) (p : ℝ≥0∞) (f : ℕ → X → A) (g : X → A)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hconv : TendstoInMeasure μ f atTop g)
    (B : ℕ → ℝ≥0∞) (L : ℝ≥0∞) (hB : Tendsto B atTop (𝓝 L))
    (hbound : ∀ n, eLpNorm (f n) p μ ≤ B n) : eLpNorm g p μ ≤ L := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro C hC
  have hCevent : ∀ᶠ n in atTop, B n < C := (tendsto_order.mp hB).2 C hC
  apply eLpNorm_le_of_tendstoInMeasure _ hconv hf
  filter_upwards [hCevent] with n hn
  exact (hbound n).trans hn.le

theorem nativeRealPart_eLpNorm_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    (f : X → ℂ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x => (f x).re) p μ ≤ eLpNorm f p μ := by
  apply eLpNorm_mono_ae (Complex.reCLM.continuous.comp_aestronglyMeasurable hf)
  exact Eventually.of_forall (fun x => by
    simpa only [Real.norm_eq_abs, Complex.reCLM_apply] using Complex.abs_re_le_norm (f x))

theorem nativeRealPart_restrict_L2_tendsto_zero
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (V : Set X)
    (f : ℕ → X → ℂ) (g : X → ℂ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ)
    (hconv : Tendsto (fun n => eLpNorm (f n-g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => (f n x).re-(g x).re) 2 (μ.restrict V))
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
    (fun _ => bot_le)
  intro n
  change eLpNorm (fun x => ((f n-g) x).re) 2 (μ.restrict V) ≤ _
  exact (nativeRealPart_eLpNorm_le (μ.restrict V) 2 (f n-g) ((hf n).sub hg).restrict).trans
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

end KnotHolonomy.ContractRevision20261020.NativeLpVaryingBoundLimit
