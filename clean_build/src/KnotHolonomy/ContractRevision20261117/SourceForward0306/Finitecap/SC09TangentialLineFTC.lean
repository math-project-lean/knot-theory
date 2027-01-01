import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.IF03
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09

/-- A tangential line stays inside its original halfspace slice. Its two
endpoints are outside the compact support, so both oriented terms vanish. -/
theorem tangent_line_ftc (f g : ℝ → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hf : ContinuousOn f (Icc (-R) R))
    (hg : ∀ t ∈ Ioo (-R) R, HasDerivAt f (g t) t)
    (hi : IntervalIntegrable g volume (-R) R) (hgi : Integrable g volume)
    (hlo : f (-R) = 0) (hhi : f R = 0)
    (hs : ∀ t, t ∉ Ioc (-R) R → g t = 0) :
    (∫ t, g t) = 0 := by
  have hI : (-R) ≤ R := by linarith
  have hz : (∫ t in (Ioc (-R) R)ᶜ, g t ∂volume) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun t ht => hs t ht)
  rw [← integral_add_compl measurableSet_Ioc hgi,
    hz,add_zero, ← intervalIntegral.integral_of_le hI]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hI hf hg hi,hhi,hlo,sub_self]

#print axioms tangent_line_ftc
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
