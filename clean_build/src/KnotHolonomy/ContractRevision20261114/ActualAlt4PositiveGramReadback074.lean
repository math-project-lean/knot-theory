import KnotHolonomy.ContractRevision20261114.ActualComplexAlt4Reconstruction074
import KnotHolonomy.ContractRevision20261114.PositiveGramDensityCancellation074

/-!
SOURCE-FIRST / UNBUILT. EVERY actual Alt4_C on a positive orthonormal
frame has its top value cancelled by sqrt(detG). The change matrix is
NOT free data: it is the literal basis.toMatrix v of that SAME tuple.
The exact primary Basis.det_apply bridges the determinant readback.

Positive det/change Gram equation are properties to be DERIVED by the
actual g-frame producer (finite Gram-Schmidt ordinary proof recorded),
not added original SOURCE assumptions. Actual chartMetricDensity Gram
identification and native all-slot transport still remain separate.
No arbitrary form reconstruction premise: the preceding source derives
it using vector-codomain basis-ext/permutation signs. No1/n/factor2,
no ordinary full-axis volume/Raw replacement/physicalL2/PD claim.
ChildLean/import/guard/probe/PC/network/download/transfer0.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ContractRevision20261114.ActualAlt4PositiveGramReadback074
open KnotHolonomy.Dots.SharedGeometry
open ActualComplexAlt4Reconstruction074 PositiveGramDensityCancellation074

/-- Basis determinant and matrix determinant are linked by the actual
public defining equation, not by a separately assumed coefficient law. -/
theorem arbitraryAlt4_positiveGram_density_cancel
    (τ : E4 [⋀^Fin 4]→L[ℝ] ℂ) (v : Fin 4 → E4)
    (G : Matrix (Fin 4) (Fin 4) ℝ) (hG : 0 < G.det)
    (hA : 0 < ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix v).det)
    (horth : ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix v).transpose *
      G * ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix v) = 1) :
    Real.sqrt G.det • τ v =
      τ (fun i : Fin 4 => EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  let e : OrthonormalBasis (Fin 4) ℝ E4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let A : Matrix (Fin 4) (Fin 4) ℝ := e.toBasis.toMatrix v
  have hcancel : A.det * Real.sqrt G.det = 1 :=
    positiveGram_density_cancel G A hG hA horth
  have hdet : e.toBasis.det v = A.det := e.toBasis.det_apply v
  rw [arbitraryAlt4_apply_determinant]
  change Real.sqrt G.det • (e.toBasis.det v • τ (fun i => e i)) = τ (fun i => e i)
  rw [hdet, smul_smul, mul_comm, hcancel, one_smul]

end KnotHolonomy.ContractRevision20261114.ActualAlt4PositiveGramReadback074
