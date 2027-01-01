import KnotHolonomy.ContractRevision20261109.SourceCubeRaySingular001

/-! Actual affine-coordinate values of the unchanged spatial cube faces.
These values supply the next hemisphere supports without a support input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Module
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261109.SourceSpatialCubeFaceGeometry001
open KnotHolonomy.Dots.SharedGeometry
open DifferentialGeometry.Topology
open SourceCubeFacetCombinatorics001 SourceCubeFacetSingular001 SourceCubeRayCombinatorics001

theorem affineCoordinate_constant {n:ℕ} (v:Fin (n+1)→E4) (i:Fin 4) (a:ℝ)
    (hv:∀k,v k i=a) (t:Convexity.StdSimplex ℝ (Fin (n+1))) :
    affineSimplexMap v t i=a := by
  change (EuclideanSpace.proj i) (∑k,t.weights k • v k)=a
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  change (∑k,t.weights k * v k i)=a
  simp only [hv]
  rw [←Finset.sum_mul,t.total_of_fintype,one_mul]

theorem spatialCubeRealVertex_coordinate (π:Equiv.Perm (Fin 3)) (k:Fin 4) (i:Fin 3) :
    cubeBitsRealVertex (spatialCubePermutationBits π k) i.succ=
      if (π.symm i).val<k.val then (1:ℝ) else -1 := by
  have he:(∃j:Fin 3,j.val<k.val ∧ π j=i) ↔ (π.symm i).val<k.val := by
    constructor
    · rintro ⟨j,hj,rfl⟩
      simpa only [Equiv.symm_apply_apply] using hj
    · intro hi
      exact ⟨π.symm i,hi,π.apply_symm_apply i⟩
  have hb:spatialCubePermutationBits π k i.succ=
      decide (∃j:Fin 3,j.val<k.val ∧ π j=i) := by
    fin_cases i <;> rfl
  change (if spatialCubePermutationBits π k i.succ then (1:ℝ) else -1)=_
  rw [hb]
  simp only [he,decide_eq_true_eq]

theorem spatialFirstFace_coordinate (π:Equiv.Perm (Fin 3))
    (t:Convexity.StdSimplex ℝ (Fin 3)) :
    affineSimplexMap (cubeBitsRealVertex ∘
      (spatialCubePermutationBits π ∘ (0:Fin 4).succAbove)) t (π 0).succ=1 := by
  apply affineCoordinate_constant
  intro k
  simp only [Function.comp_apply,spatialCubeRealVertex_coordinate,
    Equiv.symm_apply_apply,Fin.succAbove_zero,Fin.val_succ,Fin.val_zero]
  exact if_pos (by omega)

theorem spatialLastFace_coordinate (π:Equiv.Perm (Fin 3))
    (t:Convexity.StdSimplex ℝ (Fin 3)) :
    affineSimplexMap (cubeBitsRealVertex ∘
      (spatialCubePermutationBits π ∘ (3:Fin 4).succAbove)) t (π 2).succ= -1 := by
  apply affineCoordinate_constant
  intro k
  simp only [Function.comp_apply,spatialCubeRealVertex_coordinate,
    Equiv.symm_apply_apply,show (3:Fin 4)=Fin.last 3 from rfl,
    Fin.succAbove_last,Fin.val_castSucc]
  exact if_neg (by omega)

theorem planeSquareTriangleB_second (t:Convexity.StdSimplex ℝ (Fin 3)) :
    affineSimplexMap (cubeBitsRealVertex ∘ planeSquareTriangleB) t 1= -1 := by
  apply affineCoordinate_constant
  intro k
  fin_cases k <;> rfl

theorem planeSquareTriangleA_second (t:Convexity.StdSimplex ℝ (Fin 3)) :
    affineSimplexMap (cubeBitsRealVertex ∘ planeSquareTriangleA) t 1= -1 := by
  apply affineCoordinate_constant
  intro k
  fin_cases k <;> rfl

#print axioms spatialFirstFace_coordinate
#print axioms spatialLastFace_coordinate
end KnotHolonomy.ContractRevision20261109.SourceSpatialCubeFaceGeometry001
