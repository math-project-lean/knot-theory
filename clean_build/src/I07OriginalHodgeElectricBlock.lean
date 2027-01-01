import I07OriginalFullCoverHodge

/-! The original Hodge star is transverse to the fixed magnetic coordinate
subspace.  Its electric/magnetic block is the signed density times the
adjugate of a positive principal inverse-metric block. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalHodgeElectricBlock
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverHodge NativeNormalCoverSignedDensity

def electricIndex (i : Fin 3) : Fin 6 := Fin.castAdd 3 i
def magneticIndex (i : Fin 3) : Fin 6 := Fin.natAdd 3 i

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)

def spatialInverse (z : Model 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  (nativeNormalCoverGram S s z)⁻¹.submatrix Fin.succ Fin.succ

def electricMagneticBlock (z : Model 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  (nativeActualNormalHodgeMatrix S s z).submatrix electricIndex magneticIndex

theorem spatialInverse_posDef (z : Model 4) :
    (spatialInverse S s z).PosDef :=
  (nativeNormalCoverGram_posDef S s z).inv.submatrix (Fin.succ_injective 3)

theorem electricMagneticBlock_eq_adjugate (z : Model 4) :
    electricMagneticBlock S s z =
      actualNormalCoverSignedDensity S s z • (spatialInverse S s z).adjugate := by
  ext i j
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;>
    simp [electricMagneticBlock, spatialInverse, electricIndex, magneticIndex,
      nativeActualNormalHodgeMatrix, actualNormalCoverHodgeCoefficient,
      nativeNormalCoverGram, Matrix.submatrix, pairFirst, pairSecond,
      complementaryPair] <;> ring_nf <;> simp

theorem electricMagneticBlock_det_ne_zero (z : Model 4) :
    (electricMagneticBlock S s z).det ≠ 0 := by
  rw [electricMagneticBlock_eq_adjugate, Matrix.det_smul, Matrix.det_adjugate]
  exact mul_ne_zero (pow_ne_zero _ (actualNormalCoverSignedDensity_ne_zero S s z))
    (pow_ne_zero _ (spatialInverse_posDef S s z).det_pos.ne')

theorem electricMagneticBlock_isUnit (z : Model 4) :
    IsUnit (electricMagneticBlock S s z) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (electricMagneticBlock_det_ne_zero S s z))

theorem electricMagneticBlock_inv_mul (z : Model 4) :
    (electricMagneticBlock S s z)⁻¹ * electricMagneticBlock S s z = 1 :=
  Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (electricMagneticBlock_det_ne_zero S s z))

theorem electricMagneticBlock_mul_inv (z : Model 4) :
    electricMagneticBlock S s z * (electricMagneticBlock S s z)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (electricMagneticBlock_det_ne_zero S s z))

section Action
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

theorem block_action_inverse (z : Model 4) (v : Fin 3 → W) :
    nativeCoefficientMatrixAction (electricMagneticBlock S s z)⁻¹
      (nativeCoefficientMatrixAction (electricMagneticBlock S s z) v) = v := by
  rw [← nativeCoefficientMatrixAction_mul, electricMagneticBlock_inv_mul,
    nativeCoefficientMatrixAction_one]

theorem block_inverse_action (z : Model 4) (v : Fin 3 → W) :
    nativeCoefficientMatrixAction (electricMagneticBlock S s z)
      (nativeCoefficientMatrixAction (electricMagneticBlock S s z)⁻¹ v) = v := by
  rw [← nativeCoefficientMatrixAction_mul, electricMagneticBlock_mul_inv,
    nativeCoefficientMatrixAction_one]

theorem block_action_injective (z : Model 4) :
    Function.Injective (nativeCoefficientMatrixAction
      (electricMagneticBlock S s z) (W := W)) := by
  intro v w h
  have he := congrArg (nativeCoefficientMatrixAction (electricMagneticBlock S s z)⁻¹) h
  simpa only [block_action_inverse] using he

end Action
end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalHodgeElectricBlock
