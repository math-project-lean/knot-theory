import SC22DeckAdmissible

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Manifold Convexity Filter
open scoped Topology ContDiff Manifold Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFullDiskTransition
open KnotHolonomy.ContractRevision20261114.SourceCapFilledPositiveDeckHomeomorphism074
open DifferentialGeometry.Topology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The same positive deck as a map of the original topological boundary pair. -/
def positiveTopPairMap : SC20Actual.filledBoundaryPair x d n hn ⟶
    SC20Actual.filledBoundaryPair x d n hn :=
  TopPair.ofHom
    (TopCat.ofHom ⟨capFilledPositiveDeck x d n,capFilledPositiveDeck_continuous x d n hn⟩)
    (TopCat.ofHom ⟨positiveBoundary x d n hn,positiveBoundary_continuous x d n hn⟩)
    (by ext p; rfl)

def positiveSingularPairMap :
    TopPair.toSSetPair.obj (SC20Actual.filledBoundaryPair x d n hn) ⟶
    TopPair.toSSetPair.obj (SC20Actual.filledBoundaryPair x d n hn) :=
  TopPair.toSSetPair.map (positiveTopPairMap x d n hn)

@[simp] theorem positiveSingularPairMap_right :
    (positiveSingularPairMap x d n hn).right = positiveSingularMap x d n hn := rfl

/-- Literal restriction of the actual pair map to SC20's original admissible
subcomplex and preimage boundary subcomplex. -/
def positiveSmoothPairMap : SC20Actual.filledSmoothBoundaryPair x d n hn ⟶
    SC20Actual.filledSmoothBoundaryPair x d n hn :=
  SSetPair.restrictMap (positiveSingularPairMap x d n hn)
    (by
      intro m s hs
      exact positiveDeck_hasSmoothNeighborhood x d n hn m s hs)

@[simp] theorem positiveSmoothPairMap_right :
    (positiveSmoothPairMap x d n hn).right = positiveSmoothMap x d n hn := by
  ext m s
  rfl

theorem positiveSmoothPairMap_inclusion :
    positiveSmoothPairMap x d n hn ≫ SC20Actual.filledSmoothBoundaryInclusion x d n hn =
      SC20Actual.filledSmoothBoundaryInclusion x d n hn ≫ positiveSingularPairMap x d n hn :=
  SSetPair.restrictMap_comp_restrictι _ _

theorem positiveSmoothMap_inclusion :
    positiveSmoothMap x d n hn ≫ (SC20Actual.filledSmoothSingular x d n hn).ι =
      (SC20Actual.filledSmoothSingular x d n hn).ι ≫ positiveSingularMap x d n hn := rfl

#print axioms positiveTopPairMap
#print axioms positiveSmoothPairMap
#print axioms positiveSmoothPairMap_right
#print axioms positiveSmoothPairMap_inclusion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
