import WindowDerivative036
import TiltDiff036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1700000
open MeasureTheory Set Filter Topology
namespace Knot036.Tail

theorem window_convex {X : Type*} [MeasurableSpace X] (μ : Measure X) (r m : X → ℝ)
    (hr : Measurable r) (hm : AEStronglyMeasurable m μ)
    (hl : ∀ R, IntegrableOn m {p | r p ≤ R} μ)
    (f g h : ℝ → ℝ) (hc : Continuous h)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) (hh : HasCompactSupport h)
    (h₁ : ∀ z, HasDerivAt f (-g z) z) (h₂ : ∀ z, HasDerivAt g (-h z) z)
    (c : ℝ)
    (hs : ∀ s, 0 ≤ s → 0 ≤ ∫ p, (h (r p-s) - 2*c*g (r p-s) + c^2*f (r p-s))*m p ∂μ) :
    ConvexOn ℝ (Ici 0) (fun s => Real.exp (-c*s)*window μ r m f s) := by
  have hf' : Continuous f := continuous_iff_continuousAt.mpr fun z => (h₁ z).continuousAt
  have hg' : Continuous g := continuous_iff_continuousAt.mpr fun z => (h₂ z).continuousAt
  refine tilt_convex _ (window μ r m g) (window μ r m h)
    (window_deriv μ r m hr hm hl f g hf' hf hg' hg h₁)
    (window_deriv μ r m hr hm hl g h hg' hg hc hh h₂) c ?_
  intro s hs'
  have hi := hs s hs'
  have hi₀ := window_int μ r m hr hm hl f hf' hf s
  have hi₁ := window_int μ r m hr hm hl g hg' hg s
  have hi₂ := window_int μ r m hr hm hl h hc hh s
  simp_rw [add_mul,sub_mul,mul_assoc (2*c),mul_assoc (c^2)] at hi
  rw [integral_add (show Integrable (fun p => h (r p-s)*m p - 2*c*(g (r p-s)*m p)) μ from hi₂.sub (hi₁.const_mul (2*c))) (hi₀.const_mul (c^2)),
    integral_sub hi₂ (hi₁.const_mul (2*c)),integral_const_mul,integral_const_mul] at hi
  exact hi

#print axioms window_convex
end Knot036.Tail
end
