import P040DG06NormalBoxHomotopy
import P040DG03NormalPointDerivative
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The actual normal-first four-plus-four coordinate change has positive
orientation. Its sixteen exchanges and triangular shear have determinant +1. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
open Set Function Filter CategoryTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
open PD04 DG07 P040DG06

def normalFirstPairLinear : (V 4 × V 4) ≃L[ℝ] (V 4 × V 4) where
  toFun z := (z.2,z.2+z.1)
  invFun z := (z.2-z.1,z.1)
  left_inv := by intro z; ext <;> simp
  right_inv := by intro z; ext <;> simp
  map_add' := by intro z w; ext <;> simp <;> abel
  map_smul' := by intro a z; ext <;> simp [smul_add]
  continuous_toFun := continuous_snd.prodMk (continuous_snd.add continuous_fst)
  continuous_invFun := (continuous_snd.sub continuous_fst).prodMk continuous_fst

theorem normalFirstPairLinear_det : normalFirstPairLinear.toContinuousLinearMap.det = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hm : LinearMap.toMatrix (b.prod b) (b.prod b) normalFirstPairLinear.toLinearEquiv.toLinearMap =
      Matrix.fromBlocks (0 : Matrix (Fin 4) (Fin 4) ℝ) 1 1 1 := by
    ext (i|i) (j|j) <;> simp [LinearMap.toMatrix,normalFirstPairLinear,Finsupp.single_apply,Matrix.one_apply,eq_comm]
  change LinearMap.det normalFirstPairLinear.toLinearEquiv.toLinearMap = 1
  rw [←LinearMap.det_toMatrix (b.prod b),hm,Matrix.det_fromBlocks_one₂₂]
  norm_num [Matrix.det_neg]

def normalFirstEightLinear : V 8 ≃L[ℝ] V 8 :=
  originalPositiveProductCoordinates.symm.trans
    (normalFirstPairLinear.trans originalPositiveProductCoordinates)

theorem normalFirstEightLinear_det : normalFirstEightLinear.toContinuousLinearMap.det = 1 := by
  have h := LinearMap.det_conj normalFirstPairLinear.toLinearEquiv.toLinearMap
    originalPositiveProductCoordinates.toLinearEquiv
  exact h.trans normalFirstPairLinear_det

def normalBoxDerivative (r : ℝ) : V 8 →L[ℝ] V 8 :=
  r • normalFirstEightLinear.toContinuousLinearMap

theorem normalBoxDerivative_det_pos (r : ℝ) (hr : 0 < r) :
    0 < (normalBoxDerivative r).det := by
  change 0 < LinearMap.det (r • normalFirstEightLinear.toLinearEquiv.toLinearMap)
  rw [LinearMap.det_smul,show LinearMap.det normalFirstEightLinear.toLinearEquiv.toLinearMap = 1 from normalFirstEightLinear_det,mul_one]
  exact pow_pos hr _

def normalBoxLinear (r : ℝ) (hr : 0 < r) : V 8 ≃L[ℝ] V 8 :=
  (normalBoxDerivative r).toContinuousLinearEquivOfDetNeZero (ne_of_gt (normalBoxDerivative_det_pos r hr))

theorem normalBoxLinear_coe (r : ℝ) (hr : 0 < r) :
    (normalBoxLinear r hr).toContinuousLinearMap = normalBoxDerivative r :=
  ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _

theorem normalFirstEightLinear_read (v : V 8) :
    normalFirstEightLinear v = originalPositiveProductCoordinates
      (blockProj44 true v,blockProj44 true v + blockProj44 false v) := rfl

theorem normalBoxLinear_read (r : ℝ) (hr : 0 < r) (v : V 8) :
    normalBoxLinear r hr v = originalPositiveProductCoordinates
      (r • blockProj44 true v,r • blockProj44 true v + r • blockProj44 false v) := by
  change (normalBoxLinear r hr).toContinuousLinearMap v = _
  rw [normalBoxLinear_coe]
  change r • normalFirstEightLinear v = _
  rw [normalFirstEightLinear_read,←map_smul]
  congr 1
  exact Prod.ext rfl (smul_add _ _ _)

#print axioms normalFirstPairLinear_det
#print axioms normalFirstEightLinear_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
