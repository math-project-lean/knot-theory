import KnotHolonomy.ContractRevision20261109.SourceCliffordTrace

/-! Algebra used by the original PH03 → HP28 consumer.  These identities
alone are not a construction of the physical global colour curvature. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open scoped Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044ColourAlgebra
open KnotHolonomy.ContractRevision20261109.SourceCliffordTrace

/-- The required normalization of the half colour-root curvature scalar. -/
def cFormScalar (Omega : ℂ) : ℂ := Complex.I * Omega / (2 * (Real.pi : ℂ))

/-- The actual virtual root-character curvature receives the Chern factor
once.  The right side is the original HP28 b coefficient. -/
theorem normalized_virtual_curvature_character (q : ℕ) (theta : ℝ) (Omega : ℂ) :
    (Complex.I / (2 * (Real.pi : ℂ))) * virtualCurvatureCharacter q theta Omega =
      4 * Complex.I * (Real.sin ((q : ℝ) * theta) : ℂ) * cFormScalar Omega := by
  rw [virtualCurvatureCharacter_eq]
  unfold cFormScalar
  ring

/-- Literal degree-four numerator algebra from a = 2(cos(q theta)-1)
and b = 4 i sin(q theta) c_form. The geometric arguments remain arbitrary;
this lemma neither assumes nor proves an analytic heat-limit statement. -/
theorem degree_four_numerator (theta : ℝ) (q : ℕ) (x y c : ℂ) :
    (-(2 * ((Real.cos ((q : ℝ) * theta) : ℂ) - 1)) / 2) *
        (x + y * ((Real.sin (theta / 2) : ℂ)^2)⁻¹) +
      Complex.I * (4 * Complex.I * (Real.sin ((q : ℝ) * theta) : ℂ) * c) *
        ((Real.cos (theta / 2) : ℂ) / (Real.sin (theta / 2) : ℂ)) =
    (1 - (Real.cos ((q : ℝ) * theta) : ℂ)) *
        (x + y * ((Real.sin (theta / 2) : ℂ)^2)⁻¹) -
      4 * (Real.sin ((q : ℝ) * theta) : ℂ) *
        ((Real.cos (theta / 2) : ℂ) / (Real.sin (theta / 2) : ℂ)) * c := by
  ring_nf
  simp only [Complex.I_sq]
  ring

#print axioms normalized_virtual_curvature_character
#print axioms degree_four_numerator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044ColourAlgebra
