import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E08Spectrum
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeFiniteFourier
open NativeEuclideanL2

/-- The actual real Fourier spectrum is fixed by coefficient conjugation
followed by literal base reflection. It is not all complex L2. -/
def realSpectrum (d r : ℕ) :
    Submodule ℝ (Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d))) where
  carrier := {z | coefficientConjugateL2 d r (reflectionL2 d r z) = z}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; simp only [Set.mem_setOf_eq] at *; simp [hx, hy]
  smul_mem' := by intro c x hx; simp only [Set.mem_setOf_eq] at *; simp [hx]

theorem realCoefficientFourier_mem_spectrum (d r : ℕ) (u : ChartL2 d r) :
    realCoefficientFourier d r u ∈ realSpectrum d r := by
  change coefficientConjugateL2 d r
    (reflectionL2 d r (finiteComplexFourier d r (complexifyL2 d r u))) =
      finiteComplexFourier d r (complexifyL2 d r u)
  rw [← fourier_conjugate_reflection_L2, coefficientConjugateL2_complexify]

theorem realCoefficientFourier_rightInverse (d r : ℕ)
    (z : Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d)))
    (hz : z ∈ realSpectrum d r) :
    realCoefficientFourier d r (realCoefficientFourierInverse d r z) = z := by
  have hk : coefficientConjugateL2 d r ((finiteComplexFourier d r).symm z) =
      (finiteComplexFourier d r).symm z := by
    apply (finiteComplexFourier d r).injective
    rw [fourier_conjugate_reflection_L2,
      (finiteComplexFourier d r).apply_symm_apply]
    exact hz
  have hj : complexifyL2 d r (realPartL2 d r ((finiteComplexFourier d r).symm z)) =
      (finiteComplexFourier d r).symm z := by
    rcases (mem_realCoefficientRange_iff d r _).mpr hk with ⟨u, hu⟩
    rw [← hu, realPartL2_complexify]
  change finiteComplexFourier d r
    (complexifyL2 d r (realPartL2 d r ((finiteComplexFourier d r).symm z))) = z
  rw [hj, (finiteComplexFourier d r).apply_symm_apply]

theorem realCoefficientFourier_range_iff (d r : ℕ)
    (z : Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d))) :
    (∃ u : ChartL2 d r, realCoefficientFourier d r u = z) ↔
      z ∈ realSpectrum d r := by
  constructor
  · rintro ⟨u, rfl⟩
    exact realCoefficientFourier_mem_spectrum d r u
  · intro hz
    exact ⟨realCoefficientFourierInverse d r z,
      realCoefficientFourier_rightInverse d r z hz⟩

/-- Actual finite-real Fourier/Plancherel equivalence onto the proved
conjugate-reflection spectrum, with the original real norm. -/
def realSpectrumFourier (d r : ℕ) : ChartL2 d r ≃ₗᵢ[ℝ] realSpectrum d r where
  toFun u := ⟨realCoefficientFourier d r u, realCoefficientFourier_mem_spectrum d r u⟩
  invFun z := realCoefficientFourierInverse d r z.val
  left_inv := realCoefficientFourier_leftInverse d r
  right_inv := by
    intro z
    apply Subtype.ext
    exact realCoefficientFourier_rightInverse d r z.val z.property
  map_add' := by
    intro u v
    apply Subtype.ext
    exact (realCoefficientFourier d r).map_add u v
  map_smul' := by
    intro c u
    apply Subtype.ext
    exact (realCoefficientFourier d r).map_smul c u
  norm_map' := realCoefficientFourier_norm d r

end NativeFiniteFourier
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.realCoefficientFourier_rightInverse
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.realCoefficientFourier_range_iff
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.realSpectrumFourier
