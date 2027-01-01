import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06BottomPushesToOriginalThreeCube
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04
def wall : Set (V 4) := {x | ∃ i : Fin 4,x i = -1 ∨ x i = 1}
def bottomCenter : V 4 := WithLp.toLp 2 ![0,0,0,-1]
def boundaryPoint : wall := ⟨bottomCenter,3,Or.inl rfl⟩
def wallFace (π : permN 4) (b : Bool) : integralSingularSimplex 3 wall :=
  (integralSingularSimplexEquiv 3 _).symm ⟨fun t => ⟨(integralSingularSimplexEquiv 3 _ (fourFace π (if b then 4 else 0))) t,by
    have h := four_endpoint_coordinate π b t
    cases b
    · exact ⟨π 0,Or.inr h⟩
    · exact ⟨π 3,Or.inl h⟩⟩,by fun_prop⟩
theorem inc_wallFace (π : permN 4) (b : Bool) : integralSingularSimplexMap 3 (singularSubspaceInclusion wall) (wallFace π b) =
    fourFace π (if b then 4 else 0) := by
  apply (integralSingularSimplexEquiv 3 _).injective;ext t; rfl
def wallFaceSum (b : Bool) : Chain 3 wall := ∑ π : permN 4,(Equiv.Perm.sign π : ℤ) • integralSimplexChain 3 (wallFace π b)
theorem inc_wallFaceSum (b : Bool) :
    ((integralSingularChainMap (singularSubspaceInclusion wall)).f 3).hom (wallFaceSum b) = fourFaceSum (if b then 4 else 0) := by
  unfold wallFaceSum fourFaceSum
  simp only [map_sum,map_zsmul,integralSimplexChain_map,inc_wallFace]
def orientedWallChain : Chain 3 wall := wallFaceSum false + wallFaceSum true
theorem orientedWallChain_literal : ((integralSingularChainMap (singularSubspaceInclusion wall)).f 3).hom orientedWallChain =
    ((integralSingularChains (V 4)).d 4 3).hom (cubeChain 4 fourOriginal) := by
  rw [orientedWallChain,map_add,inc_wallFaceSum,inc_wallFaceSum,fourCube_chain_boundary];rfl
theorem otherWallFaces_avoid (π : permN 4) (b : Bool) (other : b = false ∨ π 3 ≠ 3) (t : StdSimplex ℝ (Fin 4)) :
    (integralSingularSimplexEquiv 3 _ (wallFace π b)) t ≠ boundaryPoint := by
  intro h
  have eq := congrArg (fun p : wall => p.val (π (if b then 3 else 0))) h
  change (integralSingularSimplexEquiv 3 _ (fourFace π (if b then 4 else 0))) t (π (if b then 3 else 0)) = bottomCenter (π (if b then 3 else 0)) at eq
  rw [four_endpoint_coordinate] at eq
  cases b
  · change (1:ℝ) = bottomCenter (π 0) at eq
    generalize π 0 = i at eq
    fin_cases i <;> norm_num [bottomCenter] at eq
  · obtain hh|hh := other
    · cases hh
    · change (-1:ℝ) = bottomCenter (π 3) at eq
      generalize π 3 = i at eq hh
      fin_cases i <;> norm_num [bottomCenter] at *
#print axioms orientedWallChain_literal
#print axioms otherWallFaces_avoid
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
