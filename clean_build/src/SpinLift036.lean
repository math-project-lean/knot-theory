import PlaneEntries
import SpinAlgebra

noncomputable section

open scoped BigOperators Matrix Kronecker

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

private def planeSlot (s t : Fin 4) : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  (EuclideanSpace.proj s).comp (ContinuousLinearMap.apply ℝ Plane (unit t))

private theorem planeSlot_apply (s t : Fin 4) (M : Plane →L[ℝ] Plane) :
    planeSlot s t M = planeMatrix M s t := rfl

def spinLift : (Plane →L[ℝ] Plane) →L[ℝ] FlatOp :=
  ∑ s : Fin 4, ∑ t : Fin 4, (planeSlot s t).smulRight ((injectCol s).comp (readCol t))

theorem readCol_spinLift (M : Plane →L[ℝ] Plane) (v : Fibre) (s : Fin 4) :
    readCol s (spinLift M v) = ∑ t : Fin 4, planeMatrix M s t • readCol t v := by
  simp only [spinLift, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul,
    planeSlot_apply, readCol_inject]
  rw [Fintype.sum_eq_single s]
  · simp
  · intro i hi
    simp [Ne.symm hi]

theorem fibreMatrix_spinLift (M : Plane →L[ℝ] Plane) :
    fibreMatrix (spinLift M) = planeMatrix M ⊗ₖ (1 : Hue) := by
  apply Matrix.ext
  rintro ⟨s, a⟩ ⟨t, b⟩
  rw [fibreMatrix_block, Matrix.kronecker_apply]
  change (readCol s (spinLift M (injectCol t (EuclideanSpace.single b (1 : ℝ))))) a =
    planeMatrix M s t * (1 : Hue) a b
  rw [readCol_spinLift]
  simp only [readCol_inject]
  rw [Fintype.sum_eq_single t]
  · simp [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply, Matrix.one_apply]
  · intro k hk
    simp [hk]

theorem spinLift_adjoint (M : Plane →L[ℝ] Plane) : (spinLift M).adjoint = spinLift M.adjoint := by
  apply fibreMatrix_injective
  simp only [fibreMatrix_adjoint, fibreMatrix_spinLift, planeMatrix_adjoint]
  apply Matrix.ext
  rintro ⟨s, a⟩ ⟨t, b⟩
  simp only [Matrix.transpose_apply, Matrix.kronecker_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst b
    rfl
  · simp [h, Ne.symm h]

theorem spinLift_one : spinLift (1 : Plane →L[ℝ] Plane) = (1 : FlatOp) := by
  apply fibreMatrix_injective
  rw [fibreMatrix_spinLift, planeMatrix_one, Matrix.one_kronecker_one, fibreMatrix_one]

theorem spinLift_mul (M N : Plane →L[ℝ] Plane) : spinLift (M * N) = spinLift M * spinLift N := by
  apply fibreMatrix_injective
  simp only [fibreMatrix_spinLift, fibreMatrix_mul, planeMatrix_mul, ← Matrix.mul_kronecker_mul,
    one_mul]

theorem spinLift_isSpin (M : Plane →L[ℝ] Plane) : IsSpin (spinLift M) :=
  ⟨planeMatrix M, fibreMatrix_spinLift M⟩

def asdSpin (k : Fin 4) : Plane →L[ℝ] Plane :=
  (Matrix.toEuclideanLin (P046.SymbolMatrix.asd (Pi.single k (1 : ℝ)))).toContinuousLinearMap

theorem planeMatrix_asdSpin (k : Fin 4) :
    planeMatrix (asdSpin k) = P046.SymbolMatrix.asd (Pi.single k (1 : ℝ)) := by
  let P : Spin := P046.SymbolMatrix.asd (Pi.single k (1 : ℝ))
  ext i j
  change (P *ᵥ (unit j).ofLp) i = P i j
  have hUnit : (unit j).ofLp = Pi.single j (1 : ℝ) := by
    funext a
    change EuclideanSpace.single j (1 : ℝ) a = (Pi.single j 1 : Fin 4 → ℝ) a
    rw [EuclideanSpace.single_apply, Pi.single_apply]
  rw [hUnit, Matrix.mulVec_single]
  simp [Matrix.col]

theorem spinLift_asdSpin (k : Fin 4) :
    spinLift (asdSpin k) = P046.SymbolMatrix.asdEuclidean (Pi.single k (1 : ℝ)) := by
  apply fibreMatrix_injective
  rw [fibreMatrix_spinLift, planeMatrix_asdSpin, fibreMatrix_asd]

theorem spinLift_asdSpin_adjoint (k : Fin 4) :
    spinLift (asdSpin k).adjoint = (P046.SymbolMatrix.asdEuclidean (Pi.single k (1 : ℝ))).adjoint := by
  rw [← spinLift_adjoint, spinLift_asdSpin]

#print axioms spinLift
#print axioms readCol_spinLift
#print axioms fibreMatrix_spinLift
#print axioms spinLift_adjoint
#print axioms spinLift_one
#print axioms spinLift_mul
#print axioms spinLift_isSpin
#print axioms asdSpin
#print axioms planeMatrix_asdSpin
#print axioms spinLift_asdSpin
#print axioms spinLift_asdSpin_adjoint

end Knot036.Chart
