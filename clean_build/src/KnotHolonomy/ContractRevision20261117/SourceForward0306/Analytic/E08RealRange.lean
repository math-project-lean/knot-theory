import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E08
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeFiniteFourier
open NativeEuclideanL2

/-- Actual real coefficient conjugation on L2, constructed from the already
verified coefficient inclusion and real-part map. No range premise. -/
def coefficientConjugateL2 (d r : ℕ) :
    Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d)) →L[ℝ]
      Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d)) :=
  (2 : ℝ) • ((complexifyL2 d r).comp (realPartL2 d r)) -
    ContinuousLinearMap.id ℝ _

theorem coefficientConjugateL2_apply (d r : ℕ)
    (z : Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d))) :
    coefficientConjugateL2 d r z = (2 : ℝ) • complexifyL2 d r (realPartL2 d r z) - z := rfl

theorem coefficientConjugateL2_complexify (d r : ℕ) (u : ChartL2 d r) :
    coefficientConjugateL2 d r (complexifyL2 d r u) = complexifyL2 d r u := by
  rw [coefficientConjugateL2_apply, realPartL2_complexify]
  module

theorem coefficientConjugateL2_involutive (d r : ℕ)
    (z : Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d))) :
    coefficientConjugateL2 d r (coefficientConjugateL2 d r z) = z := by
  simp only [coefficientConjugateL2_apply, map_sub, map_smul,
    realPartL2_complexify]
  module

theorem mem_realCoefficientRange_iff (d r : ℕ)
    (z : Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d))) :
    (∃ u : ChartL2 d r, complexifyL2 d r u = z) ↔
      coefficientConjugateL2 d r z = z := by
  constructor
  · rintro ⟨u, rfl⟩
    exact coefficientConjugateL2_complexify d r u
  · intro h
    refine ⟨realPartL2 d r z, ?_⟩
    rw [coefficientConjugateL2_apply] at h
    have hh : (2 : ℝ) • (complexifyL2 d r (realPartL2 d r z) - z) = 0 := by
      calc
        _ = (2 : ℝ) • complexifyL2 d r (realPartL2 d r z) - z - z := by module
        _ = 0 := by rw [h]; simp
    have he : complexifyL2 d r (realPartL2 d r z) - z = 0 :=
      (smul_eq_zero.mp hh).resolve_left (by norm_num)
    exact sub_eq_zero.mp he

/-- Parseval in the original real Hilbert structure, with no dimension or
factor-two change. The complex ambient space is restricted to real scalars. -/
theorem realCoefficientFourier_inner (d r : ℕ) (u v : ChartL2 d r) :
    inner ℝ (realCoefficientFourier d r u) (realCoefficientFourier d r v) =
      inner ℝ u v :=
  (realCoefficientFourier d r).inner_map_map u v

end NativeFiniteFourier
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.coefficientConjugateL2_involutive
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.mem_realCoefficientRange_iff
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.realCoefficientFourier_inner
