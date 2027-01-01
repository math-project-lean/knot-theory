import SC22AbsoluteIntegration
import SC22SimplexDeckNaturality

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
open SC20Actual SC22R1 SC22Deck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- Naturality of the actual complex-valued cochain on the original rational
smooth chains under the same filled positive deck. -/
theorem absoluteIntegration_positiveDeck (k : ℕ)
    (omega : SC01.OmegaF x d n hn k) :
    absoluteIntegration x d n hn k (positiveFilledPullback x d n hn k omega) =
      cochainPullback (positiveSmoothMap x d n hn) k
        (absoluteIntegration x d n hn k omega) := by
  rw [absoluteIntegration, absoluteIntegration, cochainOfValues_natural]
  apply cochainOfValues_congr
  intro s
  exact simplexIntegral_positiveSmoothMap x d n hn k s omega

#print axioms absoluteIntegration_positiveDeck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
