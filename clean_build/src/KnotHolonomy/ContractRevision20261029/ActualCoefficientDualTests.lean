import KnotHolonomy.ContractRevision20261029.ActualNormalDualRowTests
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The original coefficientBasis is an arbitrary finite basis. These
fixed Riesz-dual test vectors extract its literal coordinates under the
original physical inner product; no orthonormality is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff InnerProductSpace BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualCoefficientDualTests
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint

def actualCoefficientDual (out : Fin ASDDomains.coefficientDimension) : AdjointModel :=
  (InnerProductSpace.toDual ℝ AdjointModel).symm
    (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap

theorem actualCoefficientDual_pairing
    (out : Fin ASDDomains.coefficientDimension) (w : AdjointModel) :
    inner ℝ w (actualCoefficientDual out) = ASDDomains.coefficientBasis.repr w out := by
  rw [real_inner_comm,actualCoefficientDual,InnerProductSpace.toDual_symm_apply]
  rfl

theorem actualCoefficientDual_basis_pairing
    (i out : Fin ASDDomains.coefficientDimension) :
    inner ℝ (ASDDomains.coefficientBasis i) (actualCoefficientDual out) =
      if i=out then 1 else 0 := by
  rw [actualCoefficientDual_pairing,Module.Basis.repr_self]
  simp [Finsupp.single_apply,eq_comm]

theorem actualCoefficientDual_smul_pairing
    (out : Fin ASDDomains.coefficientDimension) (w : AdjointModel) (c : ℝ) :
    inner ℝ w (c • actualCoefficientDual out) =
      ASDDomains.coefficientBasis.repr w out*c := by
  rw [real_inner_smul_right,actualCoefficientDual_pairing,mul_comm]

def actualScalarCoefficientTest {n : ℕ}
    (out : Fin ASDDomains.coefficientDimension) (psi : Model n → ℝ) (z : Model n) : AdjointModel :=
  psi z • actualCoefficientDual out

theorem actualScalarCoefficientTest_contDiff {n : ℕ}
    (out : Fin ASDDomains.coefficientDimension) (psi : Model n → ℝ)
    (hpsi : ContDiff ℝ ∞ psi) : ContDiff ℝ ∞ (actualScalarCoefficientTest out psi) :=
  hpsi.smul contDiff_const

theorem actualScalarCoefficientTest_support {n : ℕ}
    (out : Fin ASDDomains.coefficientDimension) (psi : Model n → ℝ) :
    tsupport (actualScalarCoefficientTest out psi) ⊆ tsupport psi := by
  apply closure_mono
  intro z hz
  contrapose! hz
  simp only [mem_support,not_ne_iff,actualScalarCoefficientTest] at *
  rw [hz,zero_smul]

theorem actualScalarCoefficientTest_compact {n : ℕ}
    (out : Fin ASDDomains.coefficientDimension) (psi : Model n → ℝ)
    (hpsi : HasCompactSupport psi) : HasCompactSupport (actualScalarCoefficientTest out psi) :=
  hpsi.of_isClosed_subset isClosed_closure (actualScalarCoefficientTest_support out psi)

#print axioms actualCoefficientDual_pairing
#print axioms actualCoefficientDual_basis_pairing
#print axioms actualScalarCoefficientTest_compact
end KnotHolonomy.ContractRevision20261029.ActualCoefficientDualTests
end
