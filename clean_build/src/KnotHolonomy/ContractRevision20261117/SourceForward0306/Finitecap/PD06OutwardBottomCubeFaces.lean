import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalFourCubePrimitive
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04PreservedOrderedBlocks
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04
def lowerPerm (σ : permN 3) := blockPerm 3 1 (σ,1)
theorem lowerPerm_tangent (σ : permN 3) (i : Fin 3) :
    (lowerPerm σ).symm i.castSucc = (σ.symm i).castSucc := by
  apply (lowerPerm σ).injective;rw [Equiv.apply_symm_apply]
  change axesJoin 3 1 (Sum.inl i) = blockPerm 3 1 (σ,1) (axesJoin 3 1 (Sum.inl (σ.symm i)))
  simp [blockPerm,Equiv.permCongr_apply]
theorem lowerPerm_last (σ : permN 3) : lowerPerm σ 3 = 3 := by
  change blockPerm 3 1 (σ,1) (axesJoin 3 1 (Sum.inr 0)) = axesJoin 3 1 (Sum.inr 0)
  simp [blockPerm,Equiv.permCongr_apply]
theorem lowerPerm_sign (σ : permN 3) : (Equiv.Perm.sign (lowerPerm σ) : ℤ) = (Equiv.Perm.sign σ : ℤ) := by
  calc
    _ = (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign (1 : permN 1) : ℤ) := blockPerm_sign 3 1 (σ,1)
    _ = _ := by simp
theorem lowerFace_tangent_vertex (σ : permN 3) (i : Fin 3) (j : Fin 4) :
    cubeVertex 4 (lowerPerm σ) ((4:Fin 5).succAbove j) i.castSucc = cubeVertex 3 σ j i := by
  change (if _ then (1:ℝ) else -1) = (if _ then 1 else -1)
  rw [lowerPerm_tangent]
  fin_cases j <;> rfl
theorem lowerFace_time (σ : permN 3) (t : StdSimplex ℝ (Fin 4)) :
    (integralSingularSimplexEquiv 3 _ (fourFace (lowerPerm σ) 4)) t 3 = -1 := by
  have h := four_endpoint_coordinate (lowerPerm σ) true t
  simpa [lowerPerm_last] using h
def bottomTerm (π : permN 4) : Chain 3 (V 4) :=
  if π 3 = 3 then (Equiv.Perm.sign π : ℤ) • integralSimplexChain 3 (fourFace π 4) else 0
theorem bottom_face_sum : ∑ π, bottomTerm π =
    ∑ σ : permN 3, (Equiv.Perm.sign σ : ℤ) • integralSimplexChain 3 (fourFace (lowerPerm σ) 4) := by
  rw [sum_preserved_blocks 3 1 bottomTerm]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl;intro σ _
    have only : (Finset.univ : Finset (permN 1)) = {1} := by ext j;simp [Subsingleton.elim j 1]
    rw [only,Finset.sum_singleton]
    change bottomTerm (lowerPerm σ) = _
    simp [bottomTerm,lowerPerm_last,lowerPerm_sign]
  · intro π hm
    obtain ⟨i,hi⟩ := hm
    have neq : π 3 ≠ 3 := by
      intro eq
      have ff : π.symm (Fin.castAdd 1 i) = 3 := Fin.ext (by have hlt := (π.symm (Fin.castAdd 1 i)).isLt; change (π.symm (Fin.castAdd 1 i)).val = 3;omega)
      have gg := congrArg π ff
      rw [Equiv.apply_symm_apply,eq] at gg
      have val := congrArg Fin.val gg
      change i.val = 3 at val
      omega
    simp [bottomTerm,neq]
#print axioms bottom_face_sum
#print axioms lowerFace_time
#print axioms lowerFace_tangent_vertex
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
