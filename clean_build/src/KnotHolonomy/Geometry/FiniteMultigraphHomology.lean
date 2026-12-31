import KnotHolonomy.Topology.FiniteMultigraphPi1
import KnotHolonomy.Topology.FiniteFreeHomologyAlgebra
import KnotHolonomy.Topology.RationalHurewiczEquiv
import Mathlib.LinearAlgebra.StdBasis

/-! Actual rational H1 of the SAME finite endpoint quotient. Its coefficient
module is unchanged SurfaceHomology.rationalCoefficient (ULift Q). Original
positive edge paths are transported through the proved actual Hurewicz and
graph pi1 equivalences. No homology/basis/loop-value certificate is an input. -/

noncomputable section
open Set Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace KnotHolonomy.Geometry.FiniteMultigraphHomology
open SurfaceHomology
open KnotHolonomy.Topology
open FiniteMultigraphRealization FiniteMultigraphTreeCover FiniteMultigraphPi1

attribute [local instance] Classical.propDecidable
universe u
variable {V E : Type u} (src dst : E → V)
  [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (T : SpanningTree src dst) (r : V)

include T in
theorem treeGraph_pathConnectedSpace : PathConnectedSpace (Realization src dst) :=
  pathConnectedSpace_of_connected src dst (SimpleGraph.Connected.mono T.tree_le T.isTree.connected)

abbrev GraphAbelianModule := Additive (Abelianization (FundamentalGroup (Realization src dst) (vertexMap src dst r)))
abbrev GraphLoopTensor := ℚ ⊗[ℤ] GraphAbelianModule src dst r

def graphAbelianEquivFree :
    GraphAbelianModule src dst r ≃ₗ[ℤ] FiniteFreeHomologyAlgebra.FreeAbelianModule (NonTreeEdge src dst T) :=
  (graphPi1EquivFree src dst T r).abelianizationCongr.toAdditive.toIntLinearEquiv

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem graphAbelianEquivFree_generator (e : NonTreeEdge src dst T) :
    graphAbelianEquivFree src dst T r (Additive.ofMul (Abelianization.of (generatorClass src dst T r e))) =
      FiniteFreeHomologyAlgebra.abelianGenerator e := by
  change Additive.ofMul (Abelianization.of (graphPi1EquivFree src dst T r (generatorClass src dst T r e))) = _
  rw [graphPi1EquivFree_generator]
  rfl

def graphLoopTensorEquivOriginal :
    GraphLoopTensor src dst r ≃ₗ[ℚ] (NonTreeEdge src dst T → ℚ) :=
  ((graphAbelianEquivFree src dst T r).baseChange ℤ ℚ).trans
    (FiniteFreeHomologyAlgebra.finiteFreeTensorEquiv (NonTreeEdge src dst T))

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem graphLoopTensorEquivOriginal_generator (q : ℚ) (e : NonTreeEdge src dst T) :
    graphLoopTensorEquivOriginal src dst T r
      (q ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (generatorClass src dst T r e))) = Pi.single e q := by
  change FiniteFreeHomologyAlgebra.finiteFreeTensorEquiv (NonTreeEdge src dst T)
    (q ⊗ₜ[ℤ] graphAbelianEquivFree src dst T r (Additive.ofMul (Abelianization.of (generatorClass src dst T r e)))) = _
  rw [graphAbelianEquivFree_generator]
  exact FiniteFreeHomologyAlgebra.finiteFreeTensorEquiv_abelianGenerator _ q e

def graphH1EquivOriginal : H1Q (Realization src dst) ≃ₗ[ℚ] (NonTreeEdge src dst T → ℚ) := by
  let : PathConnectedSpace (Realization src dst) := treeGraph_pathConnectedSpace src dst T
  exact (RationalHurewicz.degreeOneHurewiczQ (vertexMap src dst r)).symm.trans
    (graphLoopTensorEquivOriginal src dst T r)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem graphH1EquivOriginal_loop (q : ℚ) (e : NonTreeEdge src dst T) :
    graphH1EquivOriginal src dst T r (q • SingularLoopClass.loopClass (generatorLoop src dst T r e)) =
      Pi.single e q := by
  let : PathConnectedSpace (Realization src dst) := treeGraph_pathConnectedSpace src dst T
  have hn := RationalHurewicz.degreeOneHurewiczQ_loop (vertexMap src dst r) q (generatorLoop src dst T r e)
  change RationalHurewicz.degreeOneHurewiczQ (vertexMap src dst r)
    (q ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (generatorClass src dst T r e))) =
      q • SingularLoopClass.loopClass (generatorLoop src dst T r e) at hn
  rw [← hn]
  change graphLoopTensorEquivOriginal src dst T r
    ((RationalHurewicz.degreeOneHurewiczQ (vertexMap src dst r)).symm
      ((RationalHurewicz.degreeOneHurewiczQ (vertexMap src dst r))
        (q ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (generatorClass src dst T r e))))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact graphLoopTensorEquivOriginal_generator src dst T r q e

def treeH1EquivCoordinates :
    H1Q (Realization src dst) ≃ₗ[ℚ] (Fin (cycleRank (V := V) (E := E)) → ℚ) :=
  (graphH1EquivOriginal src dst T r).trans
    (FiniteFreeHomologyAlgebra.coordinateReindex ℚ (nonTreeEquivFin src dst T))

@[simp] theorem treeH1EquivCoordinates_original_loop (q : ℚ) (e : NonTreeEdge src dst T) :
    treeH1EquivCoordinates src dst T r (q • SingularLoopClass.loopClass (generatorLoop src dst T r e)) =
      Pi.single (nonTreeEquivFin src dst T e) q := by
  change FiniteFreeHomologyAlgebra.coordinateReindex ℚ (nonTreeEquivFin src dst T)
    (graphH1EquivOriginal src dst T r (q • SingularLoopClass.loopClass (generatorLoop src dst T r e))) = _
  rw [graphH1EquivOriginal_loop, FiniteFreeHomologyAlgebra.coordinateReindex_single]

def treeIndexedGeneratorLoop (i : Fin (cycleRank (V := V) (E := E))) :
    Path (vertexMap src dst r) (vertexMap src dst r) :=
  generatorLoop src dst T r ((nonTreeEquivFin src dst T).symm i)

@[simp] theorem treeH1EquivCoordinates_loop (q : ℚ) (i : Fin (cycleRank (V := V) (E := E))) :
    treeH1EquivCoordinates src dst T r (q • SingularLoopClass.loopClass (treeIndexedGeneratorLoop src dst T r i)) =
      Pi.single i q := by
  simpa only [treeIndexedGeneratorLoop, Equiv.apply_symm_apply] using
    treeH1EquivCoordinates_original_loop src dst T r q ((nonTreeEquivFin src dst T).symm i)

@[simp] theorem treeH1EquivCoordinates_symm_single (q : ℚ) (i : Fin (cycleRank (V := V) (E := E))) :
    (treeH1EquivCoordinates src dst T r).symm (Pi.single i q) =
      q • SingularLoopClass.loopClass (treeIndexedGeneratorLoop src dst T r i) := by
  apply (treeH1EquivCoordinates src dst T r).injective
  rw [LinearEquiv.apply_symm_apply, treeH1EquivCoordinates_loop]

theorem treeH1EquivCoordinates_left_inverse (x : H1Q (Realization src dst)) :
    (treeH1EquivCoordinates src dst T r).symm (treeH1EquivCoordinates src dst T r x) = x :=
  (treeH1EquivCoordinates src dst T r).symm_apply_apply x

theorem treeH1EquivCoordinates_right_inverse (x : Fin (cycleRank (V := V) (E := E)) → ℚ) :
    treeH1EquivCoordinates src dst T r ((treeH1EquivCoordinates src dst T r).symm x) = x :=
  (treeH1EquivCoordinates src dst T r).apply_symm_apply x

def treeGeneratedLoopHomologyBasis :
    Module.Basis (Fin (cycleRank (V := V) (E := E))) ℚ (H1Q (Realization src dst)) :=
  (Pi.basisFun ℚ (Fin (cycleRank (V := V) (E := E)))).map (treeH1EquivCoordinates src dst T r).symm

@[simp] theorem treeGeneratedLoopHomologyBasis_apply (i : Fin (cycleRank (V := V) (E := E))) :
    treeGeneratedLoopHomologyBasis src dst T r i =
      SingularLoopClass.loopClass (treeIndexedGeneratorLoop src dst T r i) := by
  simp [treeGeneratedLoopHomologyBasis, treeH1EquivCoordinates_symm_single]

@[simp] theorem treeGeneratedLoopHomologyBasis_repr (x : H1Q (Realization src dst))
    (i : Fin (cycleRank (V := V) (E := E))) :
    (treeGeneratedLoopHomologyBasis src dst T r).repr x i = treeH1EquivCoordinates src dst T r x i := by
  simp [treeGeneratedLoopHomologyBasis]

include T r in
theorem treeH1_finiteDimensional : FiniteDimensional ℚ (H1Q (Realization src dst)) :=
  (treeH1EquivCoordinates src dst T r).symm.finiteDimensional

include T r in
theorem treeH1_finrank : Module.finrank ℚ (H1Q (Realization src dst)) = cycleRank (V := V) (E := E) := by
  rw [(treeH1EquivCoordinates src dst T r).finrank_eq]
  simp

include T r in
theorem treeH1_subsingleton_of_rank_zero (hz : cycleRank (V := V) (E := E) = 0) :
    Subsingleton (H1Q (Realization src dst)) := by
  have h := treeH1EquivCoordinates src dst T r
  rw [hz] at h
  exact h.injective.subsingleton

include T r in
theorem treeH1_eq_zero_of_rank_zero (hz : cycleRank (V := V) (E := E) = 0) (x : H1Q (Realization src dst)) :
    x = 0 := by
  let := treeH1_subsingleton_of_rank_zero src dst T r hz
  exact Subsingleton.elim _ _

include T r in
theorem tree_loopClass_zero_of_rank_zero (hz : cycleRank (V := V) (E := E) = 0)
    (γ : Path (vertexMap src dst r) (vertexMap src dst r)) : SingularLoopClass.loopClass γ = 0 :=
  treeH1_eq_zero_of_rank_zero src dst T r hz _

section Connected
variable (h : (underlying src dst).Connected)

def graphH1EquivCoordinates :
    H1Q (Realization src dst) ≃ₗ[ℚ] (Fin (cycleRank (V := V) (E := E)) → ℚ) :=
  treeH1EquivCoordinates src dst (spanningTreeOfConnected src dst h) r

def indexedGeneratorLoop (i : Fin (cycleRank (V := V) (E := E))) :
    Path (vertexMap src dst r) (vertexMap src dst r) :=
  treeIndexedGeneratorLoop src dst (spanningTreeOfConnected src dst h) r i

@[simp] theorem graphH1EquivCoordinates_loop (q : ℚ) (i : Fin (cycleRank (V := V) (E := E))) :
    graphH1EquivCoordinates src dst r h (q • SingularLoopClass.loopClass (indexedGeneratorLoop src dst r h i)) =
      Pi.single i q :=
  treeH1EquivCoordinates_loop src dst _ r q i

@[simp] theorem graphH1EquivCoordinates_original_loop (q : ℚ)
    (e : NonTreeEdge src dst (spanningTreeOfConnected src dst h)) :
    graphH1EquivCoordinates src dst r h
      (q • SingularLoopClass.loopClass (generatorLoop src dst (spanningTreeOfConnected src dst h) r e)) =
        Pi.single (nonTreeEquivFin src dst (spanningTreeOfConnected src dst h) e) q :=
  treeH1EquivCoordinates_original_loop src dst _ r q e

theorem graphH1EquivCoordinates_left_inverse (x : H1Q (Realization src dst)) :
    (graphH1EquivCoordinates src dst r h).symm (graphH1EquivCoordinates src dst r h x) = x :=
  (graphH1EquivCoordinates src dst r h).symm_apply_apply x

theorem graphH1EquivCoordinates_right_inverse (x : Fin (cycleRank (V := V) (E := E)) → ℚ) :
    graphH1EquivCoordinates src dst r h ((graphH1EquivCoordinates src dst r h).symm x) = x :=
  (graphH1EquivCoordinates src dst r h).apply_symm_apply x

@[simp] theorem graphH1EquivCoordinates_symm_single (q : ℚ) (i : Fin (cycleRank (V := V) (E := E))) :
    (graphH1EquivCoordinates src dst r h).symm (Pi.single i q) =
      q • SingularLoopClass.loopClass (indexedGeneratorLoop src dst r h i) :=
  treeH1EquivCoordinates_symm_single src dst _ r q i

def generatedLoopHomologyBasis :
    Module.Basis (Fin (cycleRank (V := V) (E := E))) ℚ (H1Q (Realization src dst)) :=
  treeGeneratedLoopHomologyBasis src dst (spanningTreeOfConnected src dst h) r

@[simp] theorem generatedLoopHomologyBasis_apply (i : Fin (cycleRank (V := V) (E := E))) :
    generatedLoopHomologyBasis src dst r h i =
      SingularLoopClass.loopClass (indexedGeneratorLoop src dst r h i) :=
  treeGeneratedLoopHomologyBasis_apply src dst _ r i

@[simp] theorem generatedLoopHomologyBasis_repr (x : H1Q (Realization src dst))
    (i : Fin (cycleRank (V := V) (E := E))) :
    (generatedLoopHomologyBasis src dst r h).repr x i = graphH1EquivCoordinates src dst r h x i :=
  treeGeneratedLoopHomologyBasis_repr src dst _ r x i

include r h in
theorem graphH1_finiteDimensional : FiniteDimensional ℚ (H1Q (Realization src dst)) :=
  treeH1_finiteDimensional src dst (spanningTreeOfConnected src dst h) r

include r h in
theorem graphH1_finrank : Module.finrank ℚ (H1Q (Realization src dst)) = Fintype.card E + 1 - Fintype.card V :=
  treeH1_finrank src dst (spanningTreeOfConnected src dst h) r

include r h in
theorem graphH1_subsingleton_of_rank_zero (hz : cycleRank (V := V) (E := E) = 0) :
    Subsingleton (H1Q (Realization src dst)) :=
  treeH1_subsingleton_of_rank_zero src dst (spanningTreeOfConnected src dst h) r hz

include r h in
theorem graphH1_eq_zero_of_rank_zero (hz : cycleRank (V := V) (E := E) = 0) (x : H1Q (Realization src dst)) :
    x = 0 :=
  treeH1_eq_zero_of_rank_zero src dst (spanningTreeOfConnected src dst h) r hz x

include r h in
theorem graph_loopClass_zero_of_rank_zero (hz : cycleRank (V := V) (E := E) = 0)
    (γ : Path (vertexMap src dst r) (vertexMap src dst r)) : SingularLoopClass.loopClass γ = 0 :=
  tree_loopClass_zero_of_rank_zero src dst (spanningTreeOfConnected src dst h) r hz γ
end Connected

/-- Empty vertices give no actual root/connected graph; no artificial basepoint is introduced. -/
theorem empty_vertices_not_connected [IsEmpty V] : ¬ (underlying src dst).Connected := by
  intro h
  obtain ⟨v⟩ := h.nonempty
  exact isEmptyElim v

end KnotHolonomy.Geometry.FiniteMultigraphHomology
