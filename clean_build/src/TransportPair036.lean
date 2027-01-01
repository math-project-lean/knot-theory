import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace Knot036.Tail

open Set Function Filter Topology MeasureTheory
open scoped Topology

/-- A time-dependent density of common compact support has constant
integral if its time derivative has integral zero in the interior. -/
theorem transport_pair {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (f g : ℝ → X → ℝ) (K : Set X) (hk : IsCompact K) (t : ℝ) (ht : 0 ≤ t)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 t ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry g) (Ioo 0 t ×ˢ univ))
    (hf0 : ∀ s ∈ Icc 0 t, ∀ x, x ∉ K → f s x = 0)
    (hd : ∀ s ∈ Ioo 0 t, ∀ x, HasDerivAt (fun r => f r x) (g s x) s)
    (hz : ∀ s ∈ Ioo 0 t, (∫ x, g s x ∂μ) = 0)
    (u : ℝ) (hu : u ∈ Icc 0 t) : (∫ x, f u x ∂μ) = ∫ x, f 0 x ∂μ := by
  let I (s : ℝ) : ℝ := ∫ x in K, f s x ∂μ
  have hFcut (s : ℝ) (hs : s ∈ Icc 0 t) : I s = ∫ x, f s x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hf0 s hs)
  have hIcont : ContinuousOn I (Icc 0 t) :=
    (continuousOn_integral_of_compact_support (μ := μ) hk hf (fun s x hs hx => hf0 s hs x hx)).congr
      (fun s hs => hFcut s hs)
  have hfs (s : ℝ) (hs : s ∈ Icc 0 t) : Continuous (f s) :=
    hf.comp_continuous (continuous_const.prodMk continuous_id :
      Continuous (fun x : X => (s, x))) (fun x => ⟨hs, mem_univ x⟩)
  have hgs (s : ℝ) (hs : s ∈ Ioo 0 t) : Continuous (g s) :=
    hg.comp_continuous (continuous_const.prodMk continuous_id :
      Continuous (fun x : X => (s, x))) (fun x => ⟨hs, mem_univ x⟩)
  have hg0 (s : ℝ) (hs : s ∈ Ioo 0 t) (x : X) (hx : x ∉ K) : g s x = 0 := by
    have heq : (fun y => f y x) =ᶠ[𝓝 s] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
      exact hf0 y ⟨hy.1.le, hy.2.le⟩ x hx
    exact (hd s hs x).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq)
  have hIdiff (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt I 0 s := by
    let J := Icc (s / 2) ((s + t) / 2)
    have hs0 : 0 < s := hs.1
    have hst : s < t := hs.2
    have hJn : J ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
    have hJsub : J ⊆ Ioo 0 t := by
      intro y hy
      change s / 2 ≤ y ∧ y ≤ (s + t) / 2 at hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hJk : IsCompact J := isCompact_Icc
    have hGJC : ContinuousOn (Function.uncurry g) (J ×ˢ K) :=
      hg.mono fun p hp => ⟨hJsub hp.1, mem_univ p.2⟩
    obtain ⟨C, hC⟩ := (hJk.prod hk).exists_bound_of_continuousOn hGJC
    have hBound : ∀ᵐ x ∂(μ.restrict K), ∀ y ∈ J, ‖g y x‖ ≤ C := by
      filter_upwards [ae_restrict_mem (μ := μ) hk.measurableSet] with x hx
      intro y hy
      exact hC (y, x) ⟨hy, hx⟩
    have hFmeas : ∀ᶠ y in 𝓝 s, AEStronglyMeasurable (f y) (μ.restrict K) := by
      filter_upwards [hJn] with y hy
      have hy' := hJsub hy
      exact (hfs y ⟨hy'.1.le, hy'.2.le⟩).measurable.aestronglyMeasurable
    have hFint : Integrable (f s) (μ.restrict K) :=
      (hfs s ⟨hs0.le, hst.le⟩).continuousOn.integrableOn_compact hk
    have hGmeas : AEStronglyMeasurable (g s) (μ.restrict K) :=
      (hgs s hs).measurable.aestronglyMeasurable
    letI : IsFiniteMeasure (μ.restrict K) :=
      isFiniteMeasure_restrict.mpr (hk.measure_lt_top (μ := μ)).ne
    have hCint : Integrable (fun _ : X => C) (μ.restrict K) := integrable_const C
    have hDeriv : HasDerivAt I (∫ x in K, g s x ∂μ) s :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
        hJn hFmeas hFint hGmeas hBound hCint
        (Filter.Eventually.of_forall fun x y hy => hd y (hJsub hy) x)).2
    have hGzero : (∫ x in K, g s x ∂μ) = 0 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (hg0 s hs)).trans (hz s hs)
    simpa only [hGzero] using hDeriv
  by_cases hu0 : u = 0
  · rw [hu0]
  have huPos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  have hShort : ContinuousOn I (Icc 0 u) :=
    hIcont.mono (Icc_subset_Icc le_rfl hu.2)
  obtain ⟨c, hc, hSlope⟩ := exists_hasDerivAt_eq_slope I (fun _ => (0 : ℝ)) huPos hShort
    (fun x hx => hIdiff x ⟨hx.1, hx.2.trans_le hu.2⟩)
  have hIeq : I u = I 0 := by
    have hdiff := (eq_div_iff (sub_ne_zero.mpr hu0)).mp hSlope
    change (0 : ℝ) * (u - 0) = I u - I 0 at hdiff
    linarith
  exact (hFcut u hu).symm.trans (hIeq.trans (hFcut 0 ⟨le_rfl, ht⟩))

#print axioms transport_pair

end Knot036.Tail
