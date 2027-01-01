import Mathlib.Analysis.Calculus.ParametricIntegral
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2200000
open MeasureTheory Set Filter Topology
namespace Knot036.Tail

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (r m : X → ℝ)
    (hr : Measurable r) (hm : AEStronglyMeasurable m μ)
    (hl : ∀ R, IntegrableOn m {p | r p ≤ R} μ)

def window (f : ℝ → ℝ) (s : ℝ) := ∫ p, f (r p - s) * m p ∂μ

include hr hm hl in
theorem window_dom (f : ℝ → ℝ) (hf : Continuous f) (hk : HasCompactSupport f) (s : ℝ) :
    (∀ y : ℝ, AEStronglyMeasurable (fun p => f (r p - y) * m p) μ) ∧
    ∃ b : X → ℝ, Integrable b μ ∧ ∀ p y, y < s + 1 → ‖f (r p - y) * m p‖ ≤ b p := by
  refine ⟨fun y => (hf.measurable.comp (hr.sub measurable_const)).aestronglyMeasurable.mul hm,?_⟩
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hf
  obtain ⟨R,hR⟩ := hk.isCompact.bddAbove
  let U := {p | r p ≤ R + (s+1)}
  have hU : MeasurableSet U := measurableSet_le hr measurable_const
  let b := fun p => C * ‖U.indicator m p‖
  refine ⟨b,((hl _).integrable_indicator hU).norm.const_mul C,?_⟩
  intro p y hy
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  by_cases h : p ∈ U
  · dsimp [b]
    rw [indicator_of_mem h, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
  have hz : f (r p - y) = 0 := by
    by_contra hn
    have he := hR (subset_tsupport f (show r p - y ∈ Function.support f from hn))
    apply h
    change r p ≤ _
    linarith only [he,hy]
  rw [hz,zero_mul,norm_zero]
  exact mul_nonneg hc (norm_nonneg _)

include hr hm hl in
theorem window_int (f : ℝ → ℝ) (hf : Continuous f) (hk : HasCompactSupport f) (s : ℝ) :
    Integrable (fun p => f (r p - s) * m p) μ := by
  obtain ⟨h,b,hb,hb'⟩ := window_dom μ r m hr hm hl f hf hk s
  exact hb.mono' (h s) (Eventually.of_forall fun p => hb' p s (lt_add_one _))

include hr hm hl in
theorem window_deriv (f g : ℝ → ℝ) (hf : Continuous f) (hk : HasCompactSupport f)
    (hg : Continuous g) (hgk : HasCompactSupport g) (h : ∀ z, HasDerivAt f (-g z) z)
    (s : ℝ) :
    HasDerivAt (window μ r m f) (window μ r m g s) s := by
  obtain ⟨hM,b,hb,hb'⟩ := window_dom μ r m hr hm hl g hg hgk s
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y p => f (r p-y) * m p) (F' := fun y p => g (r p-y) * m p)
    (Iio_mem_nhds (lt_add_one s)) (Eventually.of_forall (window_dom μ r m hr hm hl f hf hk s).1)
    (window_int μ r m hr hm hl f hf hk s) (hM s) (Eventually.of_forall hb') hb ?_).2
  refine Eventually.of_forall fun p y _ => ?_
  have hh : HasDerivAt (fun z => f (r p-z)) (g (r p-y)) y := by
    simpa only [Function.comp_def,neg_mul_neg,mul_one] using
      (h (r p-y)).comp y ((hasDerivAt_id' y).const_sub (r p))
  exact hh.mul_const (m p)

#print axioms window
#print axioms window_dom
#print axioms window_int
#print axioms window_deriv
end Knot036.Tail
end
