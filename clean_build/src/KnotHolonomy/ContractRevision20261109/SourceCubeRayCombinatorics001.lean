import KnotHolonomy.ContractRevision20261109.SourceCubeFacetCombinatorics001

/-! Literal free-chain calculations for the SAME ordered four-cube.
The negative first-coordinate face is minus the ordered three-cube.
Its boundary is split at the next coordinate; the negative face there
is minus the ordered square. All signs precede any homology map. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceCubeRayCombinatorics001
open SourceCubeFacetCombinatorics001

theorem tetrahedronSingle_literal (s:CubeSimplexBits 3) :
    Finsupp.single s (1:ℤ)=Finsupp.single
      ![![s 0 0,s 0 1,s 0 2,s 0 3],![s 1 0,s 1 1,s 1 2,s 1 3],
        ![s 2 0,s 2 1,s 2 2,s 2 3],![s 3 0,s 3 1,s 3 2,s 3 3]] 1 := by
  congr 1
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem edgeSingle_literal (s:CubeSimplexBits 1) :
    Finsupp.single s (1:ℤ)=Finsupp.single
      ![![s 0 0,s 0 1,s 0 2,s 0 3],![s 1 0,s 1 1,s 1 2,s 1 3]] 1 := by
  congr 1
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

def negativeFirstCubeFacetBits : CubeChainBits 3 :=
  ∑ π:Equiv.Perm (Fin 4),((Equiv.Perm.sign π:ℤˣ):ℤ) •
    (if π 3=0 then Finsupp.single (cubePermutationBits π ∘ (4:Fin 5).succAbove) 1 else 0)

def spatialCubePermutationBits (π:Equiv.Perm (Fin 3)) : CubeSimplexBits 3 :=
  fun k=>![false,decide (∃j:Fin 3,j.val<k.val ∧ π j=0),
    decide (∃j:Fin 3,j.val<k.val ∧ π j=1),decide (∃j:Fin 3,j.val<k.val ∧ π j=2)]

def spatialCubeBits : CubeChainBits 3 :=
  ∑ π:Equiv.Perm (Fin 3),((Equiv.Perm.sign π:ℤˣ):ℤ) •
    Finsupp.single (spatialCubePermutationBits π) 1

theorem negativeFirstCubeFacetBits_spatial :
    negativeFirstCubeFacetBits= -spatialCubeBits := by
  classical
  simp only [negativeFirstCubeFacetBits,spatialCubeBits,sum_perm_succ,
    Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [tetrahedronSingle_literal,cubePermutationBits,spatialCubePermutationBits,
    Equiv.Perm.decomposeFin.symm_sign,decompose_four_table,decompose_three_table,decompose_two_table,
    Equiv.Perm.decomposeFin_symm_apply_zero,Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_apply_def,Fin.exists_fin_succ,Function.comp_def,Fin.succAbove]
  <;> abel

def spatialNorthFaceBits : CubeChainBits 2 :=
  ∑ π:Equiv.Perm (Fin 3),((Equiv.Perm.sign π:ℤˣ):ℤ) •
    (triangleSingle (spatialCubePermutationBits π ∘ (0:Fin 4).succAbove)-
      (if π 2≠0 then triangleSingle
        (spatialCubePermutationBits π ∘ (3:Fin 4).succAbove) else 0))

def spatialSouthFaceBits : CubeChainBits 2 :=
  ∑ π:Equiv.Perm (Fin 3),-((Equiv.Perm.sign π:ℤˣ):ℤ) •
    (if π 2=0 then triangleSingle
      (spatialCubePermutationBits π ∘ (3:Fin 4).succAbove) else 0)

def planeSquareTriangleB : CubeSimplexBits 2 :=
  ![![false,false,false,false],![false,false,true,false],![false,false,true,true]]
def planeSquareTriangleA : CubeSimplexBits 2 :=
  ![![false,false,false,false],![false,false,false,true],![false,false,true,true]]
def planeSquareBits : CubeChainBits 2 :=
  triangleSingle planeSquareTriangleB-triangleSingle planeSquareTriangleA

theorem spatialSouthFaceBits_square : spatialSouthFaceBits= -planeSquareBits := by
  classical
  simp only [spatialSouthFaceBits,sum_perm_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [planeSquareBits,planeSquareTriangleB,planeSquareTriangleA,triangleSingle_literal,
    spatialCubePermutationBits,Equiv.Perm.decomposeFin.symm_sign,decompose_three_table,decompose_two_table,
    Equiv.Perm.decomposeFin_symm_apply_zero,Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_apply_def,Fin.exists_fin_succ,Function.comp_def,Fin.succAbove]
  <;> abel

theorem spatialCubeBits_boundary :
    cubeBoundaryBits spatialCubeBits=spatialNorthFaceBits+spatialSouthFaceBits := by
  classical
  simp only [spatialCubeBits,spatialNorthFaceBits,spatialSouthFaceBits,sum_perm_succ,
    Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [cubeBoundaryBits,Finsupp.linearCombination_single,cubeFaceBoundaryBits,
    Fin.sum_univ_succ,triangleSingle_literal,spatialCubePermutationBits,
    Equiv.Perm.decomposeFin.symm_sign,decompose_three_table,decompose_two_table,
    Equiv.Perm.decomposeFin_symm_apply_zero,Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_apply_def,Fin.exists_fin_succ,Function.comp_def,Fin.succAbove]
  <;> abel

def triangleBoundaryBits (s:CubeSimplexBits 2) : CubeChainBits 1 :=
  ∑ i:Fin 3,(-1:ℤ)^i.val • Finsupp.single (s ∘ i.succAbove) 1
def boundaryTwoBits : CubeChainBits 2 →ₗ[ℤ] CubeChainBits 1 :=
  Finsupp.linearCombination ℤ triangleBoundaryBits
def planeSquareEdgeBits (i:Fin 4) : CubeSimplexBits 1 :=
  fun t=>![false,false,squareEdgeBits i t 0,squareEdgeBits i t 1]
def planeSquareBoundaryBits : CubeChainBits 1 :=
  ∑ i:Fin 4,squareEdgeSign i • Finsupp.single (planeSquareEdgeBits i) 1

theorem planeSquareBits_boundary :
    boundaryTwoBits planeSquareBits=planeSquareBoundaryBits := by
  classical
  norm_num [planeSquareBits,triangleSingle,boundaryTwoBits,Finsupp.linearCombination_single,
    triangleBoundaryBits,planeSquareTriangleB,planeSquareTriangleA,planeSquareBoundaryBits,
    planeSquareEdgeBits,squareEdgeBits,squareEdgeSign,Fin.sum_univ_succ,edgeSingle_literal,
    Function.comp_def,Fin.succAbove]
  <;> abel

#print axioms negativeFirstCubeFacetBits_spatial
#print axioms spatialCubeBits_boundary
#print axioms spatialSouthFaceBits_square
#print axioms planeSquareBits_boundary
end KnotHolonomy.ContractRevision20261109.SourceCubeRayCombinatorics001
