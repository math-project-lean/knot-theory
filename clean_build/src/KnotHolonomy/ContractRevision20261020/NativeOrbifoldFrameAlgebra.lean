import KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Fixed finite-dimensional algebra used to prove regularity of the
actual orbifold frame. The projection recovers the literal original
skew-traceless endomorphism from its own matrix entries. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeOrbifoldFrameAlgebra
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Analysis.SU2AngularConnection

abbrev standardModelBasis := EuclideanSpace.basisFun (Fin 2) ℂ

/-- An actual complex linear endomorphism, with the given two columns. -/
def matrixFromColumnsLinear : (Fin 2 → SU2Model) →ₗ[ℂ] EndModel where
  toFun c := ∑ j : Fin 2, (EuclideanSpace.proj j).smulRight (c j)
  map_add' c d := by
    apply ContinuousLinearMap.ext
    intro v
    simp [ContinuousLinearMap.sum_apply, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' a c := by
    apply ContinuousLinearMap.ext
    intro v
    change (∑ j : Fin 2, (v j) • (a • c j)) = a • (∑ j : Fin 2, (v j) • c j)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm (v j) a (c j)

def matrixFromColumns : (Fin 2 → SU2Model) →L[ℂ] EndModel :=
  matrixFromColumnsLinear.toContinuousLinearMap

theorem matrixFromColumns_apply (c : Fin 2 → SU2Model) (v : SU2Model) :
    matrixFromColumns c v = ∑ j : Fin 2, (v j) • c j := rfl

theorem matrixFromColumns_basis : matrixFromColumns standardModelBasis = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [matrixFromColumns_apply]
  exact standardModelBasis.toBasis.sum_repr v

theorem matrixFromColumns_mul (A : EndModel) (c : Fin 2 → SU2Model) :
    A * matrixFromColumns c = matrixFromColumns (fun j => A (c j)) := by
  apply ContinuousLinearMap.ext
  intro v
  change A (matrixFromColumns c v) = matrixFromColumns (fun j => A (c j)) v
  simp only [matrixFromColumns_apply, map_sum, map_smul]

def endEntry (i j : Fin 2) : EndModel →L[ℝ] ℂ :=
  ((EuclideanSpace.proj i).restrictScalars ℝ).comp
    ((ContinuousLinearMap.apply ℂ SU2Model (standardModelBasis j)).restrictScalars ℝ)

theorem endEntry_apply (i j : Fin 2) (A : EndModel) :
    endEntry i j A = A (standardModelBasis j) i := rfl

/-- The fixed real linear recovery of the native su(2) coordinates.
On arbitrary endomorphisms this is a projection; on actual adjoint fibers
the next theorem proves it is exactly the identity. -/
def modelEndRetraction : EndModel →L[ℝ] AdjointModel :=
  nativeHilbertIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ).symm.toContinuousLinearMap).comp
      ((Complex.imCLM.comp (endEntry 0 0)).prod (endEntry 0 1)))

theorem modelEndRetraction_toEnd (A : AdjointModel) :
    modelEndRetraction (AdjointFiber.toEnd SU2Model A) = A := by
  apply nativeHilbertEquiv.injective
  change nativeHilbertEquiv (nativeHilbertEquiv.symm
    (WithLp.toLp 2 ((modelMatrix A 0 0).im, modelMatrix A 0 1))) = nativeHilbertEquiv A
  rw [LinearEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · have h := congrArg (fun M => (M (0 : Fin 2) (0 : Fin 2)).im)
      (toMatrix_nativeHilbertEquiv A)
    simpa [SU2HilbertTrace.toMatrix_apply, coordinateMatrix] using h.symm
  · have h := congrArg (fun M => M (0 : Fin 2) (1 : Fin 2))
      (toMatrix_nativeHilbertEquiv A)
    simpa [SU2HilbertTrace.toMatrix_apply, coordinateMatrix] using h.symm

theorem modelEndRetraction_mul_inverse (A : AdjointModel) (U V : EndModel)
    (hUV : AdjointFiber.toEnd SU2Model A * U = V) (hU : IsUnit U) :
    modelEndRetraction (V * Ring.inverse U) = A := by
  rw [← hUV, mul_assoc, Ring.mul_inverse_cancel U hU, mul_one]
  exact modelEndRetraction_toEnd A

#print axioms modelEndRetraction_toEnd
#print axioms modelEndRetraction_mul_inverse

end KnotHolonomy.ContractRevision20261020.NativeOrbifoldFrameAlgebra
