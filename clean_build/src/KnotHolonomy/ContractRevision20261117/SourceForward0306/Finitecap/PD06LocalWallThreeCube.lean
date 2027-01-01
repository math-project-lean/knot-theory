import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OriginalCubeWallLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04
def lowerEmbed : C(V 3,wall) := ⟨fun y => ⟨WithLp.toLp 2 ![y 0,y 1,y 2,-1],3,Or.inl rfl⟩,by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi;intro i;fin_cases i <;> fun_prop
  ⟩
theorem lowerEmbed_face (σ : permN 3) :
    integralSingularSimplexMap 3 lowerEmbed ((integralSingularSimplexEquiv 3 _).symm (threeOriginal σ)) = wallFace (lowerPerm σ) true := by
  apply (integralSingularSimplexEquiv 3 _).injective
  apply ContinuousMap.ext;intro t;apply Subtype.ext;ext i
  have h := congrArg (fun g => (integralSingularSimplexEquiv 3 _ g) t) (bottomFace_threeSimplex σ)
  have v (j : Fin 3) := congrArg (fun y : V 3 => y j) h
  fin_cases i
  · exact (v 0).symm
  · exact (v 1).symm
  · exact (v 2).symm
  · exact (lowerFace_time σ t).symm
def wallProj := ((integralRelativeChainSequence ({boundaryPoint}ᶜ)).g.f 3).hom
theorem omit_other (π : permN 4) (b : Bool) (h : b = false ∨ π 3 ≠ 3) :
    wallProj (integralSimplexChain 3 (wallFace π b)) = 0 := by
  let A : Set wall := {boundaryPoint}ᶜ
  let s := (integralSingularSimplexEquiv 3 _ (wallFace π b))
  let v : integralSingularSimplex 3 A := (integralSingularSimplexEquiv 3 _).symm
    ⟨fun t => ⟨s t,otherWallFaces_avoid π b h t⟩,by fun_prop⟩
  have vv : integralSingularSimplexMap 3 (singularSubspaceInclusion A) v = wallFace π b := by
    apply (integralSingularSimplexEquiv 3 _).injective;ext t;rfl
  rw [←vv,←integralSimplexChain_map]
  exact ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f 3) (integralRelativeChainSequence A).zero) _
theorem localWall_is_originalBottomChain : wallProj orientedWallChain =
    wallProj (((integralSingularChainMap lowerEmbed).f 3).hom (cubeChain 3 threeOriginal)) := by
  have z : wallProj (wallFaceSum false) = 0 := by
    unfold wallFaceSum;rw [map_sum];apply Finset.sum_eq_zero;intro π _
    rw [map_zsmul,omit_other π false (Or.inl rfl)];exact zsmul_zero _
  rw [orientedWallChain,map_add,z,zero_add]
  unfold wallFaceSum cubeChain
  simp only [map_sum,map_zsmul,integralSimplexChain_map,lowerEmbed_face]
  let F := fun π : permN 4 => (Equiv.Perm.sign π : ℤ) • wallProj (integralSimplexChain 3 (wallFace π true))
  change (∑ π,F π) = _
  rw [sum_preserved_blocks 3 1 F]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl;intro σ _
    have only : (Finset.univ : Finset (permN 1)) = {1} := by ext j;simp [Subsingleton.elim j 1]
    rw [only,Finset.sum_singleton]
    change (Equiv.Perm.sign (lowerPerm σ) : ℤ) • _ = _
    rw [lowerPerm_sign];rfl
  · rintro π ⟨i,hi⟩
    have neq : π 3 ≠ 3 := by
      intro eq
      have ff : π.symm (Fin.castAdd 1 i) = 3 := Fin.ext (by have hh := (π.symm (Fin.castAdd 1 i)).isLt;change (π.symm (Fin.castAdd 1 i)).val = 3;omega)
      have gg := congrArg π ff
      rw [Equiv.apply_symm_apply,eq] at gg
      have val := congrArg Fin.val gg
      change i.val = 3 at val
      omega
    unfold F;rw [omit_other π true (Or.inr neq)];exact zsmul_zero _
#print axioms localWall_is_originalBottomChain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
