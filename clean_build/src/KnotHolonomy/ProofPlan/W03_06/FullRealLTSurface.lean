import KnotHolonomy.ProofContracts20261013.ClassicalSpectral
import KnotHolonomy.ProofPlan.W03_06.FullRealLTAlgebra

/-!
The original actual surface LT inertia on the entire real interval above
birth, including the upper endpoint.  The only mathematical input is the
original 03.02 actual Gauss four-entry proposition.  The source definition
of the Gauss map, Fin.rev basis, positive push-off, spectral unit, Hermitian
matrix, and eigenvalue count is unchanged.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofPlan.W03_06.FullRealLTAlgebra

/-- Pointwise form of the exact full-real surface goal.  There is no
rationality or strict-upper premise. -/
theorem actualSurfaceLTSignature_eq_neg_two_full_real
    (hGauss : ActualGaussFourGoal)
    (m : ℕ) (hm : 0 < m) (hm2 : 2 ≤ m)
    (x : ParameterInterval m)
    (hx : birthFrequency (m : ℝ) < (x : ℝ)) :
    actualSurfaceLTSignature m hm (spectralUnit (x : ℝ)) = -2 := by
  obtain ⟨h00, h01, h10, h11⟩ := hGauss m hm hm2
  unfold actualSurfaceLTSignature
  apply four_entry_inertia_at_real_frequency (m : ℝ) (x : ℝ)
    (by exact_mod_cast hm2) (by simpa [birthFrequency] using hx) x.property.2
    (actualSurfaceLTMatrix m hm (spectralUnit (x : ℝ)))
    (actualSurfaceLTMatrix_isHermitian m hm (spectralUnit (x : ℝ)))
  · simp only [actualSurfaceLTMatrix, h00, Int.cast_neg, Int.cast_natCast,
      spectralUnit, Complex.ofReal_natCast]
    ring
  · simp [actualSurfaceLTMatrix, h01, h10, spectralUnit]
  · simp [actualSurfaceLTMatrix, h10, h01, spectralUnit]
  · simp only [actualSurfaceLTMatrix, h11, Int.cast_neg, Int.cast_natCast,
      spectralUnit, Complex.ofReal_natCast]
    ring

end KnotHolonomy.ProofContracts20261013.Classical
