import P032TE05ChainQuotient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalCohomologyReceiver
import Mathlib.Algebra.Module.ULift

/-! Identification with the original TE04 cocycle/coboundary quotient and
the original lifted rational coefficient. No replacement cohomology or
geometric assumption is used at the receiver boundary. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open QuotientDuality
open TE04.CohomologyReceiver
open KnotHolonomy.Geometry.SurfaceHomology

/-- The genuine cochain quotient in every degree, with the original
coefficient. At zero the incoming coboundary is the zero differential. -/
abbrev originalCohomology (C : RationalChains) (n : ℕ) :=
  chainCohomologyQuotient C n rationalCoefficient

/-- This is a definitional identification with the fixed TE04 receiver. -/
def originalTwoQuotientEquiv (C : RationalChains) :
    OriginalCohomologyTwo C ≃ₗ[ℚ] originalCohomology C 2 :=
  LinearEquiv.refl ℚ _

def originalCoefficientEquiv : rationalCoefficient ≃ₗ[ℚ] ℚ :=
  ULift.moduleEquiv

theorem originalCoefficientEquiv_up (q : ℚ) :
    originalCoefficientEquiv (ULift.up q) = q := rfl

def originalDualCoefficientEquiv (V : Type) [AddCommGroup V] [Module ℚ V] :
    (V →ₗ[ℚ] rationalCoefficient) ≃ₗ[ℚ] Module.Dual ℚ V :=
  LinearEquiv.arrowCongr (LinearEquiv.refl ℚ V) originalCoefficientEquiv

/-- Universal coefficients for the actual original coefficient, derived
uniformly in every degree. -/
def originalUCT (C : RationalChains) (n : ℕ) :
    originalCohomology C n ≃ₗ[ℚ] (C.homology n →ₗ[ℚ] rationalCoefficient) :=
  chainActualUCT C n rationalCoefficient

def originalProjectionDual (C : RationalChains) (n : ℕ) :
    originalCohomology C n ≃ₗ[ℚ]
      (LinearMap.range (chainHomologyPart C n) →ₗ[ℚ] rationalCoefficient) := by
  cases n with
  | zero =>
      exact cohomologyEquivProjectionDual (E := rationalCoefficient)
        (chainProjectionContraction C 0) (chainDifferential_squared C 0)
  | succ n =>
      exact cohomologyEquivProjectionDual (E := rationalCoefficient)
        (chainProjectionContraction C (n+1)) (chainDifferential_squared C (n+1))

def originalProjectionRationalDual (C : RationalChains) (n : ℕ) :
    originalCohomology C n ≃ₗ[ℚ]
      Module.Dual ℚ (LinearMap.range (chainHomologyPart C n)) :=
  (originalProjectionDual C n).trans (originalDualCoefficientEquiv _)

/-- The fixed degree-two TE04 quotient is the dual of actual homology. -/
def originalTwoUCT (C : RationalChains) :
    OriginalCohomologyTwo C ≃ₗ[ℚ] (C.homology 2 →ₗ[ℚ] rationalCoefficient) :=
  (originalTwoQuotientEquiv C).trans (originalUCT C 2)

def originalTwoProjectionDual (C : RationalChains) :
    OriginalCohomologyTwo C ≃ₗ[ℚ]
      (LinearMap.range (chainHomologyPart C 2) →ₗ[ℚ] rationalCoefficient) :=
  (originalTwoQuotientEquiv C).trans (originalProjectionDual C 2)

def originalTwoProjectionRationalDual (C : RationalChains) :
    OriginalCohomologyTwo C ≃ₗ[ℚ]
      Module.Dual ℚ (LinearMap.range (chainHomologyPart C 2)) :=
  (originalTwoQuotientEquiv C).trans (originalProjectionRationalDual C 2)

/-- On a genuine original cocycle the equivalence is restriction to the
constructed homology representatives, preserving the original coefficient. -/
theorem originalTwoProjectionDual_mk (C : RationalChains)
    (a : OriginalCycleTwo.{0} C) (z : LinearMap.range (chainHomologyPart C 2)) :
    originalTwoProjectionDual C (Submodule.Quotient.mk a) z = a.val z.val := rfl

theorem originalTwoProjectionRationalDual_mk (C : RationalChains)
    (a : OriginalCycleTwo.{0} C) (z : LinearMap.range (chainHomologyPart C 2)) :
    originalTwoProjectionRationalDual C (Submodule.Quotient.mk a) z =
      (a.val z.val).down := rfl

#print axioms originalTwoQuotientEquiv
#print axioms originalUCT
#print axioms originalTwoUCT
#print axioms originalTwoProjectionDual
#print axioms originalTwoProjectionRationalDual

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
