import KnotHolonomy.FullContracts20261013.ExceptionalPairing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology Opposite
open scoped Simplicial Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalOrderedFaces
open DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing

variable (X : Type) [TopologicalSpace X]
private abbrev SX := TopCat.toSSet.obj (TopCat.of X)

theorem source_front_face (σ : integralSingularSimplex 4 X) :
    faceTwoOfFour false σ = (SX X).map
      (SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5)).op σ := by
  apply (integralSingularSimplexEquiv 2 X).injective
  apply ContinuousMap.ext
  intro t
  unfold faceTwoOfFour
  rw [Equiv.apply_symm_apply]
  change (integralSingularSimplexEquiv 4 X σ)
      (Convexity.StdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin 5)) t) = _
  rw [op_comp, Functor.map_comp]
  change _ = (integralSingularSimplexEquiv 4 X σ)
    (Convexity.StdSimplex.map (4 : Fin 5).succAbove
      (Convexity.StdSimplex.map (3 : Fin 4).succAbove t))
  congr 1
  simp only [← Convexity.StdSimplex.map_comp]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem source_back_face (σ : integralSingularSimplex 4 X) :
    faceTwoOfFour true σ = (SX X).map
      (SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5)).op σ := by
  apply (integralSingularSimplexEquiv 2 X).injective
  apply ContinuousMap.ext
  intro t
  unfold faceTwoOfFour
  rw [Equiv.apply_symm_apply]
  change (integralSingularSimplexEquiv 4 X σ)
      (Convexity.StdSimplex.map (fun i : Fin 3 => (⟨i.val + 2, by omega⟩ : Fin 5)) t) = _
  rw [op_comp, Functor.map_comp]
  change _ = (integralSingularSimplexEquiv 4 X σ)
    (Convexity.StdSimplex.map (0 : Fin 5).succAbove
      (Convexity.StdSimplex.map (0 : Fin 4).succAbove t))
  congr 1
  simp only [← Convexity.StdSimplex.map_comp]
  congr 1

#print axioms source_front_face
#print axioms source_back_face
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalOrderedFaces
