import KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
import KnotHolonomy.Geometry.FiniteMultigraphHomology

/-!
# Actual integral homology of the original finite graph

The source is the actual finite endpoint quotient. Its fundamental group is
mapped by the existing actual spanning-tree equivalence, and the new genuine
integer Hurewicz equivalence identifies its actual `ULift ℤ` singular homology.
The original positive non-tree-edge loops give the integral basis.
-/
noncomputable section
open Set Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
namespace KnotHolonomy.Handoff20261011.IntegralHurewiczGraph
open KnotHolonomy.Topology
open FiniteMultigraphRealization FiniteMultigraphTreeCover FiniteMultigraphPi1
open KnotHolonomy.Geometry.FiniteMultigraphHomology
open IntegralSingularLoopClass IntegralHurewiczBackward IntegralHurewiczEquiv
attribute [local instance] Classical.propDecidable
variable {V E : Type u} (src dst : E → V)
  [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (T : SpanningTree src dst) (r : V)

/-- Actual integer coordinates from the original graph group and its literal abelianization. -/
def graphAbelianCoordinatesZ :
    GraphAbelianModule src dst r ≃ₗ[ℤ] (NonTreeEdge src dst T → ℤ) :=
  (graphAbelianEquivFree src dst T r).trans
    (FiniteFreeHomologyAlgebra.integerCoordinates (NonTreeEdge src dst T))

@[simp] theorem graphAbelianCoordinatesZ_generator (e : NonTreeEdge src dst T) :
    graphAbelianCoordinatesZ src dst T r
      (Additive.ofMul (Abelianization.of (generatorClass src dst T r e))) =
      Pi.single e (1 : ℤ) := by
  change FiniteFreeHomologyAlgebra.integerCoordinates (NonTreeEdge src dst T)
    (graphAbelianEquivFree src dst T r
      (Additive.ofMul (Abelianization.of (generatorClass src dst T r e)))) = _
  rw [graphAbelianEquivFree_generator]
  exact FiniteFreeHomologyAlgebra.integerCoordinates_generator _ e

/-- Actual integral singular H₁ coordinates on the same finite endpoint quotient. -/
def graphH1CoordinatesZ :
    H1Z (Realization src dst) ≃ₗ[ℤ] (NonTreeEdge src dst T → ℤ) := by
  letI : PathConnectedSpace (Realization src dst) := treeGraph_pathConnectedSpace src dst T
  exact (degreeOneHurewiczZ (vertexMap src dst r)).symm.trans
    (graphAbelianCoordinatesZ src dst T r)

@[simp] theorem graphH1CoordinatesZ_loop (e : NonTreeEdge src dst T) :
    graphH1CoordinatesZ src dst T r (loopClassZ (generatorLoop src dst T r e)) =
      Pi.single e (1 : ℤ) := by
  let : PathConnectedSpace (Realization src dst) := treeGraph_pathConnectedSpace src dst T
  have hn := degreeOneHurewiczZ_loop (vertexMap src dst r) (generatorLoop src dst T r e)
  change degreeOneHurewiczZ (vertexMap src dst r)
    (Additive.ofMul (Abelianization.of (generatorClass src dst T r e))) =
      loopClassZ (generatorLoop src dst T r e) at hn
  rw [← hn]
  change graphAbelianCoordinatesZ src dst T r
    ((degreeOneHurewiczZ (vertexMap src dst r)).symm
      (degreeOneHurewiczZ (vertexMap src dst r)
        (Additive.ofMul (Abelianization.of (generatorClass src dst T r e))))) = _
  rw [LinearEquiv.symm_apply_apply, graphAbelianCoordinatesZ_generator]

@[simp] theorem graphH1CoordinatesZ_smul_loop (n : ℤ) (e : NonTreeEdge src dst T) :
    graphH1CoordinatesZ src dst T r (n • loopClassZ (generatorLoop src dst T r e)) =
      Pi.single e n := by
  rw [map_zsmul, graphH1CoordinatesZ_loop]
  ext j
  by_cases h : j = e
  · subst j; simp
  · simp [h]

@[simp] theorem graphH1CoordinatesZ_symm_single (n : ℤ) (e : NonTreeEdge src dst T) :
    (graphH1CoordinatesZ src dst T r).symm (Pi.single e n) =
      n • loopClassZ (generatorLoop src dst T r e) := by
  apply (graphH1CoordinatesZ src dst T r).injective
  rw [LinearEquiv.apply_symm_apply, graphH1CoordinatesZ_smul_loop]

/-- The genuine singular loop classes form an integral basis, with the original edge indices. -/
def graphIntegralLoopBasis :
    Module.Basis (NonTreeEdge src dst T) ℤ (H1Z (Realization src dst)) :=
  (Pi.basisFun ℤ (NonTreeEdge src dst T)).map (graphH1CoordinatesZ src dst T r).symm

@[simp] theorem graphIntegralLoopBasis_apply (e : NonTreeEdge src dst T) :
    graphIntegralLoopBasis src dst T r e = loopClassZ (generatorLoop src dst T r e) := by
  rw [graphIntegralLoopBasis, Module.Basis.map_apply, Pi.basisFun_apply,
    graphH1CoordinatesZ_symm_single, one_smul]

end KnotHolonomy.Handoff20261011.IntegralHurewiczGraph
