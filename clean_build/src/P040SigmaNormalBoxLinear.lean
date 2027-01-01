import P040SigmaNormalBoxHomotopy
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The actual normal-first two-plus-two coordinate change has positive
orientation. Its four exchanges and triangular shear have determinant +1. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
open PD04 DG07

def positiveProductCoordinates : (V 2 × V 2) ≃L[ℝ] V 4 where
  toFun z := WithLp.toLp 2 ![z.1 0,z.1 1,z.2 0,z.2 1]
  invFun v := (blockProj false v,blockProj true v)
  left_inv := by
    intro z
    apply Prod.ext <;> apply WithLp.ofLp_injective 2 <;> funext i <;> fin_cases i <;> rfl
  right_inv := by
    intro v
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> rfl
  map_add' := by
    intro z w
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> rfl
  map_smul' := by
    intro a z
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := (blockProj false).continuous.prodMk (blockProj true).continuous

lemma clamped2_eventually_id : (clamped2 : V 2 → V 2) =ᶠ[𝓝 (0:V 2)] id := by
  have h : ∀ᶠ v : V 2 in 𝓝 0, ∀ i : Fin 2, v i ∈ Ioo (-1:ℝ) 1 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).continuousAt.eventually
      (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [h] with v hv
  apply WithLp.ofLp_injective 2
  funext i
  change max (-1:ℝ) (min 1 (v i)) = v i
  rw [min_eq_right (le_of_lt (hv i).2),max_eq_right (le_of_lt (hv i).1)]

def normalFirstPairLinear : (V 2 × V 2) ≃L[ℝ] (V 2 × V 2) where
  toFun z := (z.2,z.2+z.1)
  invFun z := (z.2-z.1,z.1)
  left_inv := by intro z; ext <;> simp
  right_inv := by intro z; ext <;> simp
  map_add' := by intro z w; ext <;> simp <;> abel
  map_smul' := by intro a z; ext <;> simp [smul_add]
  continuous_toFun := continuous_snd.prodMk (continuous_snd.add continuous_fst)
  continuous_invFun := (continuous_snd.sub continuous_fst).prodMk continuous_fst

theorem normalFirstPairLinear_det : normalFirstPairLinear.toContinuousLinearMap.det = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hm : LinearMap.toMatrix (b.prod b) (b.prod b) normalFirstPairLinear.toLinearEquiv.toLinearMap =
      Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 := by
    ext (i|i) (j|j) <;> simp [LinearMap.toMatrix,normalFirstPairLinear,Finsupp.single_apply,Matrix.one_apply,eq_comm]
  change LinearMap.det normalFirstPairLinear.toLinearEquiv.toLinearMap = 1
  rw [←LinearMap.det_toMatrix (b.prod b),hm,Matrix.det_fromBlocks_one₂₂]
  norm_num [Matrix.det_neg]

def normalFirstFourLinear : V 4 ≃L[ℝ] V 4 :=
  positiveProductCoordinates.symm.trans
    (normalFirstPairLinear.trans positiveProductCoordinates)

theorem normalFirstFourLinear_det : normalFirstFourLinear.toContinuousLinearMap.det = 1 := by
  have h := LinearMap.det_conj normalFirstPairLinear.toLinearEquiv.toLinearMap
    positiveProductCoordinates.toLinearEquiv
  exact h.trans normalFirstPairLinear_det

def normalBoxDerivative (r : ℝ) : V 4 →L[ℝ] V 4 :=
  r • normalFirstFourLinear.toContinuousLinearMap

theorem normalBoxDerivative_det_pos (r : ℝ) (hr : 0 < r) :
    0 < (normalBoxDerivative r).det := by
  change 0 < LinearMap.det (r • normalFirstFourLinear.toLinearEquiv.toLinearMap)
  rw [LinearMap.det_smul,show LinearMap.det normalFirstFourLinear.toLinearEquiv.toLinearMap = 1 from normalFirstFourLinear_det,mul_one]
  exact pow_pos hr _

def normalBoxLinear (r : ℝ) (hr : 0 < r) : V 4 ≃L[ℝ] V 4 :=
  (normalBoxDerivative r).toContinuousLinearEquivOfDetNeZero (ne_of_gt (normalBoxDerivative_det_pos r hr))

theorem normalBoxLinear_coe (r : ℝ) (hr : 0 < r) :
    (normalBoxLinear r hr).toContinuousLinearMap = normalBoxDerivative r :=
  ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _

theorem normalFirstFourLinear_read (v : V 4) :
    normalFirstFourLinear v = positiveProductCoordinates
      (blockProj true v,blockProj true v + blockProj false v) := rfl

theorem normalBoxLinear_read (r : ℝ) (hr : 0 < r) (v : V 4) :
    normalBoxLinear r hr v = positiveProductCoordinates
      (r • blockProj true v,r • blockProj true v + r • blockProj false v) := by
  change (normalBoxLinear r hr).toContinuousLinearMap v = _
  rw [normalBoxLinear_coe]
  change r • normalFirstFourLinear v = _
  rw [normalFirstFourLinear_read,←map_smul]
  congr 1
  exact Prod.ext rfl (smul_add _ _ _)

#print axioms normalFirstPairLinear_det
#print axioms normalFirstFourLinear_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
