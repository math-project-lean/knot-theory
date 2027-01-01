import KnotHolonomy.ContractRevision20261114.ActualStandardComplexTopSlot074

/-!
SOURCE-FIRST / UNBUILT. Complex coordinate top coefficients are inserted
into the EXISTING normed Alt4_C carrier by multiplying the same actual
standardComplexVolume. Every ordered4tuple reads det(v)•c exactly.
This is an actual constructor/readback, not a new form carrier or a
claim that arbitrary Alt4 has already been represented by c.

Together with a genuine positive g-frame and the separate Gram identity,
this is the top-slot factor needed in scalar-density cancellation.
Basis.det-to-Matrix coordinate adapter/all-slot native comparison and
actual chartMetricDensity Gram readback remain separate; no guessed
Supplier body is invoked. No1/n/full-axis ordinaryvolume/L2/PD claim.
ChildLean/import/guard/probe/PC/network/download/transfer0.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ContractRevision20261114.ActualComplexTopCoefficient074
open KnotHolonomy.Dots.SharedGeometry
open NormedCompactTopTraceOne074 ActualStandardComplexTopSlot074

/-- An element of the same continuous alternating4-form space. -/
def coefficientTopForm (c : ℂ) : E4 [⋀^Fin 4]→L[ℝ] ℂ :=
  c • standardComplexVolume

/-- Complex coefficient and real oriented basis determinant multiply
without an extra trace, realification or density normalization factor. -/
theorem coefficientTopForm_apply (c : ℂ) (v : Fin 4 → E4) :
    coefficientTopForm c v =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det v • c := by
  change c • standardComplexVolume v = _
  rw [standardComplexVolume_apply_tuple]
  change c * (((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det v : ℂ) * 1) =
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det v : ℂ) * c
  simp only [mul_one, one_mul, mul_comm]

end KnotHolonomy.ContractRevision20261114.ActualComplexTopCoefficient074
