import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E08RealRange
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeFiniteFourier
open NativeEuclideanL2

theorem coefficient_conjugate_coordinates (r : ℕ) (z : ComplexCoefficient r)
    (j : Fin r) :
    ((2 : ℝ) • coefficientComplexify r (coefficientRealPart r z) - z) j =
      star (z j) := by
  change (2 : ℝ) • (((z j).re : ℝ) : ℂ) - z j = star (z j)
  apply Complex.ext <;> simp <;> ring

/-- The algebraically constructed involution is literally coordinatewise
complex conjugation almost everywhere; no involution property is assumed. -/
theorem coefficientConjugateL2_ae (d r : ℕ)
    (z : Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d))) :
    ∀ᵐ x ∂volume, ∀ j : Fin r, coefficientConjugateL2 d r z x j = star (z x j) := by
  have hj := (coefficientComplexify r).toContinuousLinearMap.coeFn_compLpL
    (realPartL2 d r z)
  have hp := (coefficientRealPart r).coeFn_compLpL z
  have hs := Lp.coeFn_smul (2 : ℝ) (complexifyL2 d r (realPartL2 d r z))
  have hd := Lp.coeFn_sub ((2 : ℝ) • complexifyL2 d r (realPartL2 d r z)) z
  filter_upwards [hj, hp, hs, hd] with x hjx hpx hsx hdx
  intro j
  rw [coefficientConjugateL2_apply]
  change (((2 : ℝ) • complexifyL2 d r (realPartL2 d r z) - z) x) j = _
  rw [hdx]
  change (((2 : ℝ) • complexifyL2 d r (realPartL2 d r z)) x) j - z x j = _
  rw [hsx]
  change (2 : ℝ) • (complexifyL2 d r (realPartL2 d r z) x j) - z x j = _
  change complexifyL2 d r (realPartL2 d r z) x =
    coefficientComplexify r (realPartL2 d r z x) at hjx
  change realPartL2 d r z x = coefficientRealPart r (z x) at hpx
  rw [hjx, hpx]
  exact coefficient_conjugate_coordinates r (z x) j

end NativeFiniteFourier
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.coefficient_conjugate_coordinates
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.coefficientConjugateL2_ae
