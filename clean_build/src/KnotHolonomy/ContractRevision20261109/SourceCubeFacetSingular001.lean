import KnotHolonomy.ContractRevision20261109.SourceCubeFacetCombinatorics001
import KnotHolonomy.ContractRevision20261109.SourceOriginalCubeFourClass001

/-! Apply the exact finite cube-facet identity to the actual original
integral singular chains in E4. The real vertices are precisely the old
cubeVertex 4, in their unchanged order. No homology generator, radial
torus class, local degree or intersection value is selected here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261109.SourceCubeFacetSingular001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open SourceCubeFacetCombinatorics001

def cubeBitsRealVertex (v:CubeVertexBits) : E4 :=
  WithLp.toLp 2 (fun i=>if v i then (1:ℝ) else -1)

theorem cubeBitsRealVertex_original (π:Equiv.Perm (Fin 4)) :
    cubeBitsRealVertex ∘ cubePermutationBits π=cubeVertex 4 π := by
  funext k
  ext i
  have he : (∃ j:Fin 4,j.val<k.val ∧ π j=i) ↔ (π.symm i).val<k.val := by
    constructor
    · rintro ⟨j,hj,rfl⟩
      simpa only [Equiv.symm_apply_apply] using hj
    · intro hi
      exact ⟨π.symm i,hi,π.apply_symm_apply i⟩
  change (if decide (∃ j:Fin 4,j.val<k.val ∧ π j=i) then (1:ℝ) else -1)=
    (if (π.symm i).val<k.val then (1:ℝ) else -1)
  simp only [he,decide_eq_true_eq]

def cubeBitsEvaluation (n:ℕ) : CubeChainBits n →ₗ[ℤ] Chain n E4 :=
  Finsupp.linearCombination ℤ (fun s=>
    integralSimplexChain n (affineSingularSimplex n (cubeBitsRealVertex ∘ s)))

theorem cubeBitsEvaluation_single (n:ℕ) (s:CubeSimplexBits n) :
    cubeBitsEvaluation n (Finsupp.single s 1)=
      integralSimplexChain n (affineSingularSimplex n (cubeBitsRealVertex ∘ s)) := by
  simp [cubeBitsEvaluation]

theorem cubeBitsEvaluation_boundary (c:CubeChainBits 3) :
    (integralSingularChains E4).d 3 2 (cubeBitsEvaluation 3 c)=
      cubeBitsEvaluation 2 (cubeBoundaryBits c) := by
  have he : ((integralSingularChains E4).d 3 2).hom.comp (cubeBitsEvaluation 3)=
      (cubeBitsEvaluation 2).comp cubeBoundaryBits := by
    apply Finsupp.lhom_ext
    intro s a
    simp only [LinearMap.comp_apply,cubeBitsEvaluation,cubeBoundaryBits,
      Finsupp.linearCombination_single,Int.cast_smul_eq_zsmul,map_zsmul,map_sum,integralSimplexChain_boundary,
      affineSingularSimplex_face,cubeFaceBoundaryBits,triangleSingle,one_smul,Function.comp_def]
    have hsm := Int.cast_smul_eq_zsmul ℤ a
      (integralSimplexChain 3 (affineSingularSimplex 3 (fun x=>cubeBitsRealVertex (s x))))
    simp only [Int.cast_id] at hsm
    rw [hsm,map_zsmul,integralSimplexChain_boundary]
    simp only [affineSingularSimplex_face,Function.comp_def]
  exact congrArg (fun f:CubeChainBits 3 →ₗ[ℤ] Chain 2 E4=>f c) he

def originalCubeFirstFacetGroup : Chain 3 E4 :=
  ∑ π:Equiv.Perm (Fin 4),((Equiv.Perm.sign π:ℤˣ):ℤ) •
    ((if (π 0).val<2 then integralSimplexChain 3
      (affineSingularSimplex 3 (cubeVertex 4 π ∘ (0:Fin 5).succAbove)) else 0)+
     (if (π 3).val<2 then integralSimplexChain 3
      (affineSingularSimplex 3 (cubeVertex 4 π ∘ (4:Fin 5).succAbove)) else 0))

theorem cubeBitsEvaluation_firstGroup :
    cubeBitsEvaluation 3 cubeFirstGroupBits=originalCubeFirstFacetGroup := by
  classical
  simp only [cubeFirstGroupBits,originalCubeFirstFacetGroup,map_sum,map_zsmul,map_add]
  apply Finset.sum_congr rfl
  intro π _
  congr 1
  by_cases h0:(π 0).val<2 <;> by_cases h3:(π 3).val<2 <;>
    simp [h0,h3,map_zero,cubeBitsEvaluation_single,
      ←Function.comp_assoc,cubeBitsRealVertex_original]

def originalSquareProductChain : Chain 2 E4 :=
  ∑ i:Fin 4,∑ j:Fin 4,(squareEdgeSign i*squareEdgeSign j) •
    (integralSimplexChain 2 (affineSingularSimplex 2
      (cubeBitsRealVertex ∘ squareProductTriangleB i j))-
     integralSimplexChain 2 (affineSingularSimplex 2
      (cubeBitsRealVertex ∘ squareProductTriangleA i j)))

theorem cubeBitsEvaluation_squareProduct :
    cubeBitsEvaluation 2 squareBoundaryProductBits=originalSquareProductChain := by
  classical
  simp [squareBoundaryProductBits,originalSquareProductChain,triangleSingle,
    cubeBitsEvaluation_single,Int.cast_smul_eq_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact Int.cast_smul_eq_zsmul ℤ (squareEdgeSign i*squareEdgeSign j) _

theorem originalCubeFirstFacetGroup_boundary :
    (integralSingularChains E4).d 3 2 originalCubeFirstFacetGroup=
      -originalSquareProductChain := by
  rw [←cubeBitsEvaluation_firstGroup,cubeBitsEvaluation_boundary,
    cubeFirstGroup_boundary,map_neg,cubeBitsEvaluation_squareProduct]

#print axioms cubeBitsRealVertex_original
#print axioms originalCubeFirstFacetGroup_boundary
end KnotHolonomy.ContractRevision20261109.SourceCubeFacetSingular001
