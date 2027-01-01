import AxisBlocks036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1280000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


theorem splitting_columns {F : Type*} [AddCommGroup F] [Module ℝ F]
    (split : (Axis2 × F) ≃ₗ[ℝ] Plane) (T : Axis2 ≃ₗ[ℝ] Axis2)
    (N : Axis2 ≃ₗ[ℝ] F) :
    let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let D := (((e.map T).prod (e.map N)).map split).reindex finSumFinEquiv
    ∃ L : TangentMat, (∀ v, L (axisBase v) = split (T v,0)) ∧
      (∀ v, L (axisNorm v) = split (0,N v)) ∧ (fun i => L (unit i)) = ⇑D := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let D := (((e.map T).prod (e.map N)).map split).reindex finSumFinEquiv
  let U := T.toLinearMap.comp planeFirst.toLinearMap
  let V := N.toLinearMap.comp planeLast.toLinearMap
  let L : TangentMat := (split.toLinearMap.comp (U.prod V)).toContinuousLinearMap
  have hL (z : Plane) : L z = split (T (planeFirst z), N (planeLast z)) := rfl
  have hA (v) : L (axisBase v) = split (T v,0) := by
    rw [hL,planeFirst_left,planeLast_base,map_zero]
  have hN (v) : L (axisNorm v) = split (0,N v) := by
    rw [hL,planeFirst_norm,planeLast_right,map_zero]
  refine ⟨L,hA,hN,?_⟩
  funext i
  refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i
  · intro j
    change L (unit (Fin.castAdd 2 j)) = D (Fin.castAdd 2 j)
    rw [← inclAxis_unit j,inclAxis_apply,hA]
    simp only [D, Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
      Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
      LinearMap.inl_apply, e, OrthonormalBasis.coe_toBasis]
  · intro j
    change L (unit (Fin.natAdd 2 j)) = D (Fin.natAdd 2 j)
    rw [← inclNorm_unit j]
    change L (axisNorm (e j)) = _
    rw [hN]
    simp only [D, Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd,
      Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
      LinearMap.inr_apply]
#print axioms splitting_columns
end Knot036.Chart
end
