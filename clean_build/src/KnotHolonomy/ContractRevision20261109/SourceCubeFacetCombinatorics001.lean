import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-! Exact combinatorics of the original signed four-cube triangulation.
The first two coordinate boundary facets have boundary minus the ordered
product of the two square boundaries. This is a finite free-chain identity;
its application to actual singular simplices is a separate next step. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceCubeFacetCombinatorics001

abbrev CubeVertexBits := Fin 4 → Bool
abbrev CubeSimplexBits (n:ℕ) := Fin (n+1) → CubeVertexBits
abbrev CubeChainBits (n:ℕ) := CubeSimplexBits n →₀ ℤ

def cubePermutationBits (π:Equiv.Perm (Fin 4)) : CubeSimplexBits 4 :=
  fun k i=>decide (∃ j:Fin 4,j.val<k.val ∧ π j=i)

def triangleSingle (s:CubeSimplexBits 2) : CubeChainBits 2 := Finsupp.single s 1

theorem triangleSingle_literal (s:CubeSimplexBits 2) : triangleSingle s=
    Finsupp.single ![![s 0 0,s 0 1,s 0 2,s 0 3],
      ![s 1 0,s 1 1,s 1 2,s 1 3],![s 2 0,s 2 1,s 2 2,s 2 3]] 1 := by
  congr 1
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

def cubeFaceBoundaryBits (s:CubeSimplexBits 3) : CubeChainBits 2 :=
  ∑ i:Fin 4,(-1:ℤ)^i.val • triangleSingle (s ∘ i.succAbove)

def cubeBoundaryBits : CubeChainBits 3 →ₗ[ℤ] CubeChainBits 2 :=
  Finsupp.linearCombination ℤ cubeFaceBoundaryBits

def cubeFirstGroupBits : CubeChainBits 3 :=
  ∑ π:Equiv.Perm (Fin 4), ((Equiv.Perm.sign π:ℤˣ):ℤ) •
    ((if (π 0).val<2 then Finsupp.single (cubePermutationBits π ∘ (0:Fin 5).succAbove) 1 else 0)+
     (if (π 3).val<2 then Finsupp.single (cubePermutationBits π ∘ (4:Fin 5).succAbove) 1 else 0))

def squareEdgeBits (i:Fin 4) (t:Fin 2) : Fin 2→Bool :=
  ![![decide (t=1),false],![true,decide (t=1)],
    ![decide (t=1),true],![false,decide (t=1)]] i

def squareEdgeSign (i:Fin 4) : ℤ := ![1,1,-1,-1] i

def pairSquareVertex (a b:Fin 2→Bool) : CubeVertexBits := ![a 0,a 1,b 0,b 1]

def squareProductTriangleB (i j:Fin 4) : CubeSimplexBits 2 :=
  ![pairSquareVertex (squareEdgeBits i 0) (squareEdgeBits j 0),
    pairSquareVertex (squareEdgeBits i 1) (squareEdgeBits j 0),
    pairSquareVertex (squareEdgeBits i 1) (squareEdgeBits j 1)]

def squareProductTriangleA (i j:Fin 4) : CubeSimplexBits 2 :=
  ![pairSquareVertex (squareEdgeBits i 0) (squareEdgeBits j 0),
    pairSquareVertex (squareEdgeBits i 0) (squareEdgeBits j 1),
    pairSquareVertex (squareEdgeBits i 1) (squareEdgeBits j 1)]

def squareBoundaryProductBits : CubeChainBits 2 :=
  ∑ i:Fin 4,∑ j:Fin 4,(squareEdgeSign i*squareEdgeSign j) •
    (triangleSingle (squareProductTriangleB i j)-triangleSingle (squareProductTriangleA i j))

theorem sum_perm_succ {M:Type*} [AddCommMonoid M] {n:ℕ}
    (f:Equiv.Perm (Fin (n+1))→M) :
    (∑ π,f π)=∑ i:Fin (n+1),∑ σ:Equiv.Perm (Fin n),f (Equiv.Perm.decomposeFin.symm (i,σ)) := by
  calc
    _ = ∑ p:Fin (n+1) × Equiv.Perm (Fin n),f (Equiv.Perm.decomposeFin.symm p) :=
      Fintype.sum_equiv Equiv.Perm.decomposeFin _ _ (fun π=>by simp)
    _ = _ := Fintype.sum_prod_type _

theorem sum_perm_one {M:Type*} [AddCommMonoid M] (f:Equiv.Perm (Fin 1)→M) :
    (∑ π,f π)=f 1 := by
  simp

theorem decompose_four_table (p:Fin 4) (e:Equiv.Perm (Fin 3)) :
    (Equiv.Perm.decomposeFin.symm (p,e) : Fin 4→Fin 4)=
      ![p,Equiv.swap 0 p (e 0).succ,Equiv.swap 0 p (e 1).succ,
        Equiv.swap 0 p (e 2).succ] := by
  funext i
  fin_cases i
  · exact Equiv.Perm.decomposeFin_symm_apply_zero p e
  · exact Equiv.Perm.decomposeFin_symm_apply_succ e p 0
  · exact Equiv.Perm.decomposeFin_symm_apply_succ e p 1
  · exact Equiv.Perm.decomposeFin_symm_apply_succ e p 2

theorem decompose_three_table (p:Fin 3) (e:Equiv.Perm (Fin 2)) :
    (Equiv.Perm.decomposeFin.symm (p,e) : Fin 3→Fin 3)=
      ![p,Equiv.swap 0 p (e 0).succ,Equiv.swap 0 p (e 1).succ] := by
  funext i
  fin_cases i
  · exact Equiv.Perm.decomposeFin_symm_apply_zero p e
  · exact Equiv.Perm.decomposeFin_symm_apply_succ e p 0
  · exact Equiv.Perm.decomposeFin_symm_apply_succ e p 1

theorem decompose_two_table (p:Fin 2) (e:Equiv.Perm (Fin 1)) :
    (Equiv.Perm.decomposeFin.symm (p,e) : Fin 2→Fin 2)=
      ![p,Equiv.swap 0 p (e 0).succ] := by
  funext i
  fin_cases i
  · exact Equiv.Perm.decomposeFin_symm_apply_zero p e
  · exact Equiv.Perm.decomposeFin_symm_apply_succ e p 0

def cubeFirstGroupBitsAt (p:Fin 4) : CubeChainBits 3 :=
  ∑ e:Equiv.Perm (Fin 3),
    let π:=Equiv.Perm.decomposeFin.symm (p,e)
    ((Equiv.Perm.sign π:ℤˣ):ℤ) •
      ((if (π 0).val<2 then Finsupp.single (cubePermutationBits π ∘ (0:Fin 5).succAbove) 1 else 0)+
       (if (π 3).val<2 then Finsupp.single (cubePermutationBits π ∘ (4:Fin 5).succAbove) 1 else 0))

theorem cubeFirstGroupBits_reindex : cubeFirstGroupBits=∑ p:Fin 4,cubeFirstGroupBitsAt p := by
  classical
  unfold cubeFirstGroupBits cubeFirstGroupBitsAt
  exact sum_perm_succ _

def cubeBoundaryGroupLiteral0 : CubeChainBits 2 :=
  (Finsupp.single ![![false,false,false,false],![true,false,false,false],![true,false,false,true]] 1) +
  -(Finsupp.single ![![false,false,false,false],![true,false,false,false],![true,false,true,false]] 1) +
  (Finsupp.single ![![false,false,false,false],![true,false,false,true],![true,false,true,true]] 1) +
  -(Finsupp.single ![![false,false,false,false],![true,false,true,false],![true,false,true,true]] 1) +
  -(Finsupp.single ![![true,false,false,false],![true,false,false,true],![true,true,false,true]] 1) +
  (Finsupp.single ![![true,false,false,false],![true,false,true,false],![true,true,true,false]] 1) +
  (Finsupp.single ![![true,false,false,false],![true,true,false,false],![true,true,false,true]] 1) +
  -(Finsupp.single ![![true,false,false,false],![true,true,false,false],![true,true,true,false]] 1) +
  -(Finsupp.single ![![true,false,false,true],![true,false,true,true],![true,true,true,true]] 1) +
  (Finsupp.single ![![true,false,false,true],![true,true,false,true],![true,true,true,true]] 1) +
  (Finsupp.single ![![true,false,true,false],![true,false,true,true],![true,true,true,true]] 1) +
  -(Finsupp.single ![![true,false,true,false],![true,true,true,false],![true,true,true,true]] 1) +
  -(Finsupp.single ![![true,true,false,false],![true,true,false,true],![true,true,true,true]] 1) +
  (Finsupp.single ![![true,true,false,false],![true,true,true,false],![true,true,true,true]] 1)

theorem cubeFirstGroup_boundary_0 :
    cubeBoundaryBits (cubeFirstGroupBitsAt 0)=cubeBoundaryGroupLiteral0 := by
  classical
  simp only [cubeFirstGroupBitsAt,sum_perm_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [cubeBoundaryGroupLiteral0,cubeBoundaryBits,Finsupp.linearCombination_single,
    cubeFaceBoundaryBits,Fin.sum_univ_succ,triangleSingle_literal,cubePermutationBits,
    Equiv.Perm.decomposeFin.symm_sign,decompose_four_table,decompose_three_table,decompose_two_table,
    Equiv.Perm.decomposeFin_symm_apply_zero,Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_apply_def,Fin.exists_fin_succ,Function.comp_def,Fin.succAbove]
  <;> abel

def cubeBoundaryGroupLiteral1 : CubeChainBits 2 :=
  -(Finsupp.single ![![false,false,false,false],![false,true,false,false],![false,true,false,true]] 1) +
  (Finsupp.single ![![false,false,false,false],![false,true,false,false],![false,true,true,false]] 1) +
  -(Finsupp.single ![![false,false,false,false],![false,true,false,true],![false,true,true,true]] 1) +
  (Finsupp.single ![![false,false,false,false],![false,true,true,false],![false,true,true,true]] 1) +
  (Finsupp.single ![![false,true,false,false],![false,true,false,true],![true,true,false,true]] 1) +
  -(Finsupp.single ![![false,true,false,false],![false,true,true,false],![true,true,true,false]] 1) +
  -(Finsupp.single ![![false,true,false,false],![true,true,false,false],![true,true,false,true]] 1) +
  (Finsupp.single ![![false,true,false,false],![true,true,false,false],![true,true,true,false]] 1) +
  (Finsupp.single ![![false,true,false,true],![false,true,true,true],![true,true,true,true]] 1) +
  -(Finsupp.single ![![false,true,false,true],![true,true,false,true],![true,true,true,true]] 1) +
  -(Finsupp.single ![![false,true,true,false],![false,true,true,true],![true,true,true,true]] 1) +
  (Finsupp.single ![![false,true,true,false],![true,true,true,false],![true,true,true,true]] 1) +
  (Finsupp.single ![![true,true,false,false],![true,true,false,true],![true,true,true,true]] 1) +
  -(Finsupp.single ![![true,true,false,false],![true,true,true,false],![true,true,true,true]] 1)

theorem cubeFirstGroup_boundary_1 :
    cubeBoundaryBits (cubeFirstGroupBitsAt 1)=cubeBoundaryGroupLiteral1 := by
  classical
  simp only [cubeFirstGroupBitsAt,sum_perm_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [cubeBoundaryGroupLiteral1,cubeBoundaryBits,Finsupp.linearCombination_single,
    cubeFaceBoundaryBits,Fin.sum_univ_succ,triangleSingle_literal,cubePermutationBits,
    Equiv.Perm.decomposeFin.symm_sign,decompose_four_table,decompose_three_table,decompose_two_table,
    Equiv.Perm.decomposeFin_symm_apply_zero,Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_apply_def,Fin.exists_fin_succ,Function.comp_def,Fin.succAbove]
  <;> abel

def cubeBoundaryGroupLiteral2 : CubeChainBits 2 :=
  -(Finsupp.single ![![false,false,false,false],![false,false,true,false],![false,true,true,false]] 1) +
  (Finsupp.single ![![false,false,false,false],![false,false,true,false],![true,false,true,false]] 1) +
  (Finsupp.single ![![false,false,false,false],![false,false,true,true],![false,true,true,true]] 1) +
  -(Finsupp.single ![![false,false,false,false],![false,false,true,true],![true,false,true,true]] 1) +
  -(Finsupp.single ![![false,false,false,false],![false,true,true,false],![false,true,true,true]] 1) +
  (Finsupp.single ![![false,false,false,false],![true,false,true,false],![true,false,true,true]] 1) +
  -(Finsupp.single ![![false,false,true,false],![false,false,true,true],![false,true,true,true]] 1) +
  (Finsupp.single ![![false,false,true,false],![false,false,true,true],![true,false,true,true]] 1) +
  (Finsupp.single ![![false,false,true,false],![false,true,true,false],![false,true,true,true]] 1) +
  -(Finsupp.single ![![false,false,true,false],![true,false,true,false],![true,false,true,true]] 1)

theorem cubeFirstGroup_boundary_2 :
    cubeBoundaryBits (cubeFirstGroupBitsAt 2)=cubeBoundaryGroupLiteral2 := by
  classical
  simp only [cubeFirstGroupBitsAt,sum_perm_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [cubeBoundaryGroupLiteral2,cubeBoundaryBits,Finsupp.linearCombination_single,
    cubeFaceBoundaryBits,Fin.sum_univ_succ,triangleSingle_literal,cubePermutationBits,
    Equiv.Perm.decomposeFin.symm_sign,decompose_four_table,decompose_three_table,decompose_two_table,
    Equiv.Perm.decomposeFin_symm_apply_zero,Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_apply_def,Fin.exists_fin_succ,Function.comp_def,Fin.succAbove]
  <;> abel

def cubeBoundaryGroupLiteral3 : CubeChainBits 2 :=
  (Finsupp.single ![![false,false,false,false],![false,false,false,true],![false,true,false,true]] 1) +
  -(Finsupp.single ![![false,false,false,false],![false,false,false,true],![true,false,false,true]] 1) +
  -(Finsupp.single ![![false,false,false,false],![false,false,true,true],![false,true,true,true]] 1) +
  (Finsupp.single ![![false,false,false,false],![false,false,true,true],![true,false,true,true]] 1) +
  (Finsupp.single ![![false,false,false,false],![false,true,false,true],![false,true,true,true]] 1) +
  -(Finsupp.single ![![false,false,false,false],![true,false,false,true],![true,false,true,true]] 1) +
  (Finsupp.single ![![false,false,false,true],![false,false,true,true],![false,true,true,true]] 1) +
  -(Finsupp.single ![![false,false,false,true],![false,false,true,true],![true,false,true,true]] 1) +
  -(Finsupp.single ![![false,false,false,true],![false,true,false,true],![false,true,true,true]] 1) +
  (Finsupp.single ![![false,false,false,true],![true,false,false,true],![true,false,true,true]] 1)

theorem cubeFirstGroup_boundary_3 :
    cubeBoundaryBits (cubeFirstGroupBitsAt 3)=cubeBoundaryGroupLiteral3 := by
  classical
  simp only [cubeFirstGroupBitsAt,sum_perm_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [cubeBoundaryGroupLiteral3,cubeBoundaryBits,Finsupp.linearCombination_single,
    cubeFaceBoundaryBits,Fin.sum_univ_succ,triangleSingle_literal,cubePermutationBits,
    Equiv.Perm.decomposeFin.symm_sign,decompose_four_table,decompose_three_table,decompose_two_table,
    Equiv.Perm.decomposeFin_symm_apply_zero,Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_apply_def,Fin.exists_fin_succ,Function.comp_def,Fin.succAbove]
  <;> abel

theorem cubeFirstGroup_boundary :
    cubeBoundaryBits cubeFirstGroupBits= -squareBoundaryProductBits := by
  classical
  rw [cubeFirstGroupBits_reindex,map_sum,Fin.sum_univ_four,
    cubeFirstGroup_boundary_0,cubeFirstGroup_boundary_1,
    cubeFirstGroup_boundary_2,cubeFirstGroup_boundary_3]
  norm_num [cubeBoundaryGroupLiteral0,cubeBoundaryGroupLiteral1,
    cubeBoundaryGroupLiteral2,cubeBoundaryGroupLiteral3,squareBoundaryProductBits,
    Fin.sum_univ_succ,triangleSingle_literal,squareProductTriangleB,squareProductTriangleA,
    pairSquareVertex,squareEdgeBits,squareEdgeSign]
  <;> abel

#print axioms cubeFirstGroup_boundary
end KnotHolonomy.ContractRevision20261109.SourceCubeFacetCombinatorics001
