import SC22DeckGeometry

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFullDiskTransition
open KnotHolonomy.ContractRevision20261114.SourceCapFilledPositiveDeckHomeomorphism074

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def positiveSingularMap : SC20Actual.filledSingular x d n ⟶
    SC20Actual.filledSingular x d n :=
  TopCat.toSSet.map (TopCat.ofHom ⟨capFilledPositiveDeck x d n,
    capFilledPositiveDeck_continuous x d n hn⟩)

theorem positiveSingularMap_apply (m : SimplexCategoryᵒᵖ)
    (s : (SC20Actual.filledSingular x d n).obj m)
    (w : StdSimplex ℝ (Fin (m.unop.len + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) m
      ((positiveSingularMap x d n hn).app m s) w =
    capFilledPositiveDeck x d n
      (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) m s w) := rfl

#print axioms positiveSingularMap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
