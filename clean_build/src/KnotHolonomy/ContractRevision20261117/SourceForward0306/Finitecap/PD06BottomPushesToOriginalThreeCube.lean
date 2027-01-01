import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OutwardBottomCubeFaces
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04
def tangentialProjection : C(V 4,V 3) := ⟨fun y => WithLp.toLp 2 (fun i => y i.castSucc),by fun_prop⟩
def threeOriginal (σ : permN 3) := vertexMap (cubeVertex 3 σ)
theorem bottomFace_threeSimplex (σ : permN 3) :
    integralSingularSimplexMap 3 tangentialProjection (fourFace (lowerPerm σ) 4) =
      (integralSingularSimplexEquiv 3 _).symm (threeOriginal σ) := by
  apply (integralSingularSimplexEquiv 3 _).injective
  apply ContinuousMap.ext;intro t;ext i
  change ((integralSingularSimplexEquiv 3 _ (fourFace (lowerPerm σ) 4)) t) i.castSucc = threeOriginal σ t i
  rw [fourFace_value]
  change (EuclideanSpace.proj (𝕜:=ℝ) i.castSucc) (∑ j : Fin 4,t.weights j • cubeVertex 4 (lowerPerm σ) ((4:Fin 5).succAbove j)) =
    (EuclideanSpace.proj (𝕜:=ℝ) i) (∑ j : Fin 4,t.weights j • cubeVertex 3 σ j)
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl;intro j _
  exact congrArg (fun v : ℝ => t.weights j • v) (lowerFace_tangent_vertex σ i j)
theorem bottomPush_is_originalThreeCube :
    ((integralSingularChainMap tangentialProjection).f 3).hom (∑ π,bottomTerm π) = cubeChain 3 threeOriginal := by
  rw [bottom_face_sum,map_sum]
  unfold cubeChain
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_zsmul,integralSimplexChain_map,bottomFace_threeSimplex]
#print axioms bottomPush_is_originalThreeCube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
