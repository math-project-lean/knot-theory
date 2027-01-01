import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Basic.Real.Basic

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Only the algebraic cokernel direction for the proposed lower-order
auxiliary realization.  No Sobolev adjoint, inverse, density, closed-range
or regularity assertion is manufactured here.  At the actual caller the
range-lifting premise must be proved for the SAME genuine operators and
their original zero-jet maps; it is not a new final-contract assumption.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Function

namespace KnotHolonomy.ContractRevision20261030.CokernelFromLowerRange

variable {X Y X0 Y0 : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup X0] [Module ℝ X0] [AddCommGroup Y0] [Module ℝ Y0]

/-- Only preimages of the lower range are needed.  A global equality of
maximal domains, or regularity of every lower-domain element, is stronger
than this particular cokernel argument requires. -/
theorem finiteDimensional_cokernel_of_lower_range
    (D : X →ₗ[ℝ] Y) (D0 : X0 →ₗ[ℝ] Y0) (J : Y →ₗ[ℝ] Y0)
    (hforward : D.range ≤ D0.range.comap J)
    (hlift : D0.range.comap J ≤ D.range)
    (hfinite : FiniteDimensional ℝ (Y0 ⧸ D0.range)) :
    FiniteDimensional ℝ (Y ⧸ D.range) := by
  letI := hfinite
  let L : (Y ⧸ D.range) →ₗ[ℝ] (Y0 ⧸ D0.range) :=
    D.range.mapQ D0.range J hforward
  have hker : L.ker = ⊥ := by
    change (D.range.mapQ D0.range J hforward).ker = ⊥
    rw [Submodule.ker_mapQ, le_antisymm hlift hforward, Submodule.mkQ_map_self]
  exact FiniteDimensional.of_injective L (LinearMap.ker_eq_bot.mp hker)

/-- The forward inclusion is simply the actual commuting diagram.  The
only analytical premise left here is existence of a high-order solution
for a high-order target already solvable in the lower auxiliary space. -/
theorem finiteDimensional_cokernel_of_commuting_lower_range
    (D : X →ₗ[ℝ] Y) (D0 : X0 →ₗ[ℝ] Y0)
    (I : X →ₗ[ℝ] X0) (J : Y →ₗ[ℝ] Y0)
    (hcommute : ∀ x, J (D x) = D0 (I x))
    (hlift : ∀ y, J y ∈ D0.range → y ∈ D.range)
    (hfinite : FiniteDimensional ℝ (Y0 ⧸ D0.range)) :
    FiniteDimensional ℝ (Y ⧸ D.range) := by
  apply finiteDimensional_cokernel_of_lower_range D D0 J ?_ hlift hfinite
  rintro y ⟨x, rfl⟩
  exact ⟨I x, (hcommute x).symm⟩

#print axioms finiteDimensional_cokernel_of_lower_range
#print axioms finiteDimensional_cokernel_of_commuting_lower_range
end KnotHolonomy.ContractRevision20261030.CokernelFromLowerRange
end
