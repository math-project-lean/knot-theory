import Retained809RegularXreg
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
universe u
/-- Internal chart-level data. Actual 949 constructors, not a new SOURCE premise,
must supply every field for the original incoming, outgoing and retained maps. -/
structure Native949ChartData (M:Type u) [TopologicalSpace M] where
 domain:Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
 domain_open:IsOpen domain
 projection:(KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)→M
 projection_continuous:ContinuousOn projection domain
 projection_open:∀U:Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4),IsOpen U→U⊆domain→IsOpen (projection '' U)
 order:ℕ
 order_pos:0<order
 deck:ZMod order→(KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)→(KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
 deck_mem:∀g x,x∈domain→deck g x∈domain
 deck_zero:∀x,x∈domain→deck 0 x=x
 deck_add:∀g h x,x∈domain→deck (g+h) x=deck g (deck h x)
 deck_projection:∀g x,x∈domain→projection (deck g x)=projection x
 projection_fibres:∀x y,x∈domain→y∈domain→(projection x=projection y ↔∃g,deck g x=y)
 deck_smooth:∀g,ContDiffOn ℝ ∞ (deck g) domain
 deckDerivative:ZMod order→(KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)→(KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)≃L[ℝ](KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
 deckDerivative_eq:∀g x,x∈domain→(deckDerivative g x).toContinuousLinearMap=fderivWithin ℝ (deck g) domain x

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
