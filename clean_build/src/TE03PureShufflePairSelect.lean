import TE03PureShuffleStaircase

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Convexity
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- A face evaluation is precomposition by the actual cosimplicial
topological simplex map. Restricted Yoneda precomposes on the lifted
simplex, and the coordinate equivalence evaluates on its lifted point. -/
theorem selectedSimplex_coordinates_apply (X : TopCat.{0}) {r n : ℕ}
    (a : originalSimplex X n) (f : ⦋r⦌ ⟶ ⦋n⦌)
    (x : StdSimplex ℝ (Fin (r + 1))) :
    (TopCat.toSSetObjEquiv X (Opposite.op ⦋r⦌) (selectedSimplex X a f)) x =
      (TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌) a)
        ((SimplexCategory.toTop.{0}.map f (ULift.up x)).down) :=
  rfl

/-- Precomposing an actual paired singular simplex with a literal
ordinal map agrees with pairing the two actual precompositions. -/
theorem pairOriginalSimplex_select (X Y : TopCat.{0}) {r n : ℕ}
    (a : originalSimplex X n) (b : originalSimplex Y n) (f : ⦋r⦌ ⟶ ⦋n⦌) :
    selectedSimplex (actualProduct X Y) (pairOriginalSimplex X Y a b) f =
      pairOriginalSimplex X Y (selectedSimplex X a f) (selectedSimplex Y b f) := by
  apply (TopCat.toSSetObjEquiv (actualProduct X Y) (Opposite.op ⦋r⦌)).injective
  apply ContinuousMap.ext
  intro x
  let y : StdSimplex ℝ (Fin (n + 1)) :=
    (SimplexCategory.toTop.{0}.map f (ULift.up x)).down
  have hX := selectedSimplex_coordinates_apply X a f x
  have hY := selectedSimplex_coordinates_apply Y b f x
  calc
    _ = (TopCat.toSSetObjEquiv (actualProduct X Y) (Opposite.op ⦋n⦌)
        (pairOriginalSimplex X Y a b)) y :=
      selectedSimplex_coordinates_apply (actualProduct X Y)
        (pairOriginalSimplex X Y a b) f x
    _ = ((TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌) a) y,
         (TopCat.toSSetObjEquiv Y (Opposite.op ⦋n⦌) b) y) :=
      congrArg (fun g : ContinuousMap (StdSimplex ℝ (Fin (n + 1))) (actualProduct X Y) =>
        g y) (pairOriginalSimplex_coordinates X Y a b)
    _ = ((TopCat.toSSetObjEquiv X (Opposite.op ⦋r⦌) (selectedSimplex X a f)) x,
         (TopCat.toSSetObjEquiv Y (Opposite.op ⦋r⦌) (selectedSimplex Y b f)) x) :=
      congrArg₂ Prod.mk hX.symm hY.symm
    _ = _ :=
      (congrArg (fun g : ContinuousMap (StdSimplex ℝ (Fin (r + 1))) (actualProduct X Y) =>
        g x) (pairOriginalSimplex_coordinates X Y
          (selectedSimplex X a f) (selectedSimplex Y b f))).symm

/-- A face of the genuine staircase term is obtained by composing the
two literal ordinal selectors with the same face map. -/
theorem shuffleSimplex_select (X Y : TopCat.{0}) {p q r : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y q) (w : ShuffleWord p q)
    (f : ⦋r⦌ ⟶ ⦋p + q⦌) :
    selectedSimplex (actualProduct X Y) (shuffleSimplex X Y a b w) f =
      pairOriginalSimplex X Y (selectedSimplex X a (f ≫ shuffleLeft w))
        (selectedSimplex Y b (f ≫ shuffleRight w)) := by
  simp only [shuffleSimplex, pairOriginalSimplex_select, selectedSimplex_comp]

#print axioms pairOriginalSimplex_select
#print axioms shuffleSimplex_select
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
