import TE03PureShuffleUnlikeFaceIndex
import TE03PureShuffleAdjacentDeltaPair
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- The same actual omitted interior vertex, in the input degree of
the ordinary differential rather than the untransported shuffle degree. -/
def shuffleUnlikeOmittedVertexInGrade {p q k : ℕ} (e : p + q = k + 1)
    (u : ShuffleUnlikeFaceIndex p q) : Fin (k + 2) :=
  Fin.cast (congrArg (fun n : ℕ => n + 1) e) (shuffleUnlikeFaceOmittedVertex u)

theorem shuffleUnlikeOmittedVertexInGrade_exact {p q k : ℕ} (e : p + q = k + 1)
    (u : ShuffleUnlikeFaceIndex p q) :
    shuffleUnlikeOmittedVertexInGrade e u =
      adjacentShuffleOmittedVertex e (shuffleUnlikeLeft u.val.2) := by
  apply Fin.ext
  change (shuffleUnlikeFaceOmittedVertex u).val = u.val.2.val + 1
  exact shuffleUnlikeFaceOmittedVertex_val u

theorem shuffleUnlikeOmittedVertexInGrade_swap {p q k : ℕ} (e : p + q = k + 1)
    (u : ShuffleUnlikeFaceIndex p q) :
    shuffleUnlikeOmittedVertexInGrade e (shuffleUnlikeFaceSwap u) =
      shuffleUnlikeOmittedVertexInGrade e u := by
  unfold shuffleUnlikeOmittedVertexInGrade
  rw [shuffleUnlikeFaceSwap_omittedVertex]

/-- Exactly the signed face term of the ordinary shuffle boundary, at
an unlike adjacent pair label. The outer and inner integer signs retain
the order and values of the literal face expansion. -/
def shuffleUnlikeFaceTerm (X Y : TopCat.{0}) {p q k : ℕ} (e : p + q = k + 1)
    (a : originalSimplex X p) (b : originalSimplex Y q)
    (u : ShuffleUnlikeFaceIndex p q) :
    (chainComplexQ (actualProduct X Y)).X k :=
  shuffleSign u.val.1 •
    (((-1 : ℤ) ^ (shuffleUnlikeOmittedVertexInGrade e u).val) •
      originalUnit (actualProduct X Y)
        (selectedSimplex (actualProduct X Y) (shuffleSimplexInGrade X Y e a b u.val.1)
          (SimplexCategory.δ (shuffleUnlikeOmittedVertexInGrade e u))))

theorem shuffleUnlikeFaceTerm_pair_cancel (X Y : TopCat.{0}) {p q k : ℕ}
    (e : p + q = k + 1) (a : originalSimplex X p) (b : originalSimplex Y q)
    (u : ShuffleUnlikeFaceIndex p q) :
    shuffleUnlikeFaceTerm X Y e a b (shuffleUnlikeFaceSwap u) +
      shuffleUnlikeFaceTerm X Y e a b u = 0 := by
  unfold shuffleUnlikeFaceTerm
  rw [shuffleUnlikeOmittedVertexInGrade_swap e u, shuffleUnlikeOmittedVertexInGrade_exact e u]
  exact adjacentShuffle_delta_terms_cancel X Y e a b
    (shuffleUnlikeLeft u.val.2) (shuffleUnlikeRight u.val.2) u.val.1
    (shuffleUnlike_adjacent (n := p + q) u.val.2) u.property

/-- Sum over the actual finite unlike-index subtype only.

The labels pair into disjoint two-element orbits under swapping their
unlike adjacent steps, since that operation is an involution and changes
the word. The omitted vertex of the label keeps its numeric value under
both the swap and the grade cast. Its value equals that of the omitted
vertex used by the already established literal delta-pair cancellation, so
each two-element orbit has zero total contribution with the same ordinary
integer face sign on both terms. This also covers the empty index type. -/
theorem shuffleUnlikeFaceSum_zero (X Y : TopCat.{0}) {p q k : ℕ}
    (e : p + q = k + 1) (a : originalSimplex X p) (b : originalSimplex Y q) :
    (∑ u : ShuffleUnlikeFaceIndex p q, shuffleUnlikeFaceTerm X Y e a b u) = 0 := by
  classical
  refine Finset.sum_involution (s := Finset.univ) (f := shuffleUnlikeFaceTerm X Y e a b)
    (fun u _ => shuffleUnlikeFaceSwap u) ?_ ?_ ?_ ?_
  · intro u _
    rw [add_comm]
    exact shuffleUnlikeFaceTerm_pair_cancel X Y e a b u
  · intro u _ _
    exact shuffleUnlikeFaceSwap_ne u
  · intro u _
    exact Finset.mem_univ (shuffleUnlikeFaceSwap u)
  · intro u _
    exact shuffleUnlikeFaceSwap_involutive u

#print axioms shuffleUnlikeFaceTerm_pair_cancel
#print axioms shuffleUnlikeFaceSum_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
