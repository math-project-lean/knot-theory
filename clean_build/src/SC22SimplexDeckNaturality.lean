import SC22SimplexDeckLocal
import SC22DeckAdmissible

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Manifold
open scoped ContDiff Manifold Simplicial Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace
open SC22Deck

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- Naturality for the literal original positive deck on every original
admissible simplex. Admissibility of its composite is proved internally. -/
theorem simplexIntegral_positiveDeck (k : ℕ)
    (s : (SC20Actual.filledSingular x d n).obj (Opposite.op ⦋k⦌))
    (hs : letI := capFilledChartedSpace x d n hn
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) s)
    (omega : SC01.OmegaF x d n hn k) :
    simplexIntegral x d n hn k s hs (positiveFilledPullback x d n hn k omega) =
      simplexIntegral x d n hn k
        ((positiveSingularMap x d n hn).app (Opposite.op ⦋k⦌) s)
        (positiveDeck_hasSmoothNeighborhood x d n hn (Opposite.op ⦋k⦌) s hs) omega := by
  apply simplexIntegral_positiveDeck_of_pointwise x d n hn k s
    ((positiveSingularMap x d n hn).app (Opposite.op ⦋k⦌) s) hs
    (positiveDeck_hasSmoothNeighborhood x d n hn (Opposite.op ⦋k⦌) s hs)
  intro y hy
  exact positiveSingularMap_apply x d n hn (Opposite.op ⦋k⦌) s
    (affineSimplexPoint k y hy)

/-- The same equality on the actual original smooth singular subcomplex,
with its canonical positive-deck simplicial endomorphism. -/
theorem simplexIntegral_positiveSmoothMap (k : ℕ)
    (s : (SC20Actual.filledSmoothSingular x d n hn : SSet).obj (Opposite.op ⦋k⦌))
    (omega : SC01.OmegaF x d n hn k) :
    simplexIntegral x d n hn k s.val s.property (positiveFilledPullback x d n hn k omega) =
      simplexIntegral x d n hn k
        (((positiveSmoothMap x d n hn).app (Opposite.op ⦋k⦌) s).val)
        (((positiveSmoothMap x d n hn).app (Opposite.op ⦋k⦌) s).property) omega := by
  exact simplexIntegral_positiveDeck x d n hn k s.val s.property omega

#print axioms simplexIntegral_positiveDeck
#print axioms simplexIntegral_positiveSmoothMap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
