import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11TransverseDerivative
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Parameter differentiation within a closed native chart once a uniform
remainder estimate on the fixed time slab has been proved. -/
theorem within_integral_of_uniform_remainder {S : Set X} {x : X}
    (f : X → ℝ → E) (L : ℝ → X →L[ℝ] E)
    (hL : ContinuousOn L (Icc (0:ℝ) 1))
    (hf : ∀ y ∈ S, ContinuousOn (f y) (Icc (0:ℝ) 1)) (hx : x ∈ S)
    (hrem : ∀ c > (0:ℝ), ∀ᶠ y in nhdsWithin x S,
      ∀ t ∈ Icc (0:ℝ) 1, ‖f y t - f x t - L t (y-x)‖ ≤ c * ‖y-x‖) :
    HasFDerivWithinAt (fun y => ∫ t in (0:ℝ)..1, f y t)
      (∫ t in (0:ℝ)..1, L t) S x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hrem c hc, self_mem_nhdsWithin] with y hy hys
  have hu : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le (by norm_num)
  have hL' : IntervalIntegrable L volume 0 1 := (hu.symm ▸ hL).intervalIntegrable
  have hf' (p : X) (hp : p ∈ S) : IntervalIntegrable (f p) volume 0 1 :=
    (hu.symm ▸ (hf p hp)).intervalIntegrable
  let ev := ContinuousLinearMap.apply ℝ E (y-x)
  have hE : IntervalIntegrable (fun t => L t (y-x)) volume 0 1 :=
    (hu.symm ▸ (ev.continuous.comp_continuousOn hL)).intervalIntegrable
  change ‖(∫ t in (0:ℝ)..1, f y t) - (∫ t in (0:ℝ)..1, f x t)
      - ev (∫ t in (0:ℝ)..1, L t)‖ ≤ c * ‖y-x‖
  rw [← ev.intervalIntegral_comp_comm hL', ← intervalIntegral.integral_sub (hf' y hys) (hf' x hx)]
  change ‖(∫ t in (0:ℝ)..1, (f y t - f x t)) -
      (∫ t in (0:ℝ)..1, L t (y-x))‖ ≤ c * ‖y-x‖
  rw [← intervalIntegral.integral_sub ((hf' y hys).sub (hf' x hx)) hE]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun t => f y t - f x t - L t (y-x)) (C := c * ‖y-x‖)
    (by
      intro t ht
      rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
      exact hy t ⟨ht.1.le,ht.2⟩)
  simpa only [sub_zero,abs_one,mul_one] using h

#print axioms within_integral_of_uniform_remainder
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
