import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
The same four actual L2 coefficient sequences admit one common subsequence.
Passing the native squared estimate to that subsequence only uses finite
pointwise coefficients: neither a new background regularity hypothesis nor a
uniform bound on the moving metric frames is needed for graph closability.
-/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {α B D U V : Type*} [MeasurableSpace α]
  [NormedAddCommGroup B] [NormedAddCommGroup D]
  [NormedAddCommGroup U] [NormedAddCommGroup V]

/-- A single a.e. subsequence carries all four limits and the same native
pointwise inequality. The coefficient functions A,R remain exactly fixed. -/
theorem nativeGraph_squared_bound_zero_of_L2_limits
    (μ : Measure α) (b : ℕ → α → B) (d : ℕ → α → D)
    (u : ℕ → α → U) (v : ℕ → α → V) (uLim : α → U) (vLim : α → V)
    (A R : α → ℝ)
    (hb : Tendsto (fun n => eLpNorm (b n - 0) 2 μ) atTop (𝓝 0))
    (hd : Tendsto (fun n => eLpNorm (d n - 0) 2 μ) atTop (𝓝 0))
    (hu : Tendsto (fun n => eLpNorm (u n - uLim) 2 μ) atTop (𝓝 0))
    (hv : Tendsto (fun n => eLpNorm (v n - vLim) 2 μ) atTop (𝓝 0))
    (hbound : ∀ n, ∀ᵐ x ∂μ,
      ‖u n x‖^2 + ‖v n x‖^2 ≤
        24 * ‖d n x‖^2 + 96 * (A x)^2 * ‖b n x‖^2 +
          24 * R x * ‖b n x‖^2) :
    ∀ᵐ x ∂μ, uLim x = 0 ∧ vLim x = 0 := by
  have hbM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hb
  have hdM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hd
  have huM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hu
  have hvM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hv
  obtain ⟨nb,hnb,hbp⟩ := hbM.exists_seq_tendsto_ae
  obtain ⟨nd,hnd,hdp⟩ := (hdM.comp hnb.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨nu,hnu,hup⟩ :=
    (huM.comp (hnb.tendsto_atTop.comp hnd.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨nv,hnv,hvp⟩ :=
    (hvM.comp (hnb.tendsto_atTop.comp
      (hnd.tendsto_atTop.comp hnu.tendsto_atTop))).exists_seq_tendsto_ae
  have hboundAll : ∀ᵐ x ∂μ, ∀ n,
      ‖u n x‖^2 + ‖v n x‖^2 ≤
        24 * ‖d n x‖^2 + 96 * (A x)^2 * ‖b n x‖^2 +
          24 * R x * ‖b n x‖^2 := ae_all_iff.mpr hbound
  filter_upwards [hbp,hdp,hup,hvp,hboundAll] with x hbx hdx hux hvx hx
  let s : ℕ → ℕ := fun n => nb (nd (nu (nv n)))
  have hbs : Tendsto (fun n => b (s n) x) atTop (𝓝 0) :=
    hbx.comp (hnd.tendsto_atTop.comp (hnu.tendsto_atTop.comp hnv.tendsto_atTop))
  have hds : Tendsto (fun n => d (s n) x) atTop (𝓝 0) :=
    hdx.comp (hnu.tendsto_atTop.comp hnv.tendsto_atTop)
  have hus : Tendsto (fun n => u (s n) x) atTop (𝓝 (uLim x)) :=
    hux.comp hnv.tendsto_atTop
  have hvs : Tendsto (fun n => v (s n) x) atTop (𝓝 (vLim x)) := hvx
  have hl : Tendsto (fun n => ‖u (s n) x‖^2 + ‖v (s n) x‖^2)
      atTop (𝓝 (‖uLim x‖^2 + ‖vLim x‖^2)) :=
    (hus.norm.pow 2).add (hvs.norm.pow 2)
  have hr : Tendsto (fun n =>
      24 * ‖d (s n) x‖^2 + 96 * (A x)^2 * ‖b (s n) x‖^2 +
        24 * R x * ‖b (s n) x‖^2) atTop (𝓝 0) := by
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using
      (((hds.norm.pow 2).const_mul 24).add
        ((hbs.norm.pow 2).const_mul (96 * (A x)^2))).add
          ((hbs.norm.pow 2).const_mul (24 * R x))
  have hzero : ‖uLim x‖^2 + ‖vLim x‖^2 ≤ 0 :=
    le_of_tendsto_of_tendsto hl hr (Eventually.of_forall (fun n => hx (s n)))
  have hu0 : ‖uLim x‖ = 0 := by
    nlinarith [norm_nonneg (uLim x), sq_nonneg ‖vLim x‖]
  have hv0 : ‖vLim x‖ = 0 := by
    nlinarith [norm_nonneg (vLim x), sq_nonneg ‖uLim x‖]
  exact ⟨norm_eq_zero.mp hu0,norm_eq_zero.mp hv0⟩

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
