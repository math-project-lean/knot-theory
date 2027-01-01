import KnotHolonomy.ContractRevision20261109.SourceActualCapSlitSheets
import KnotHolonomy.ContractRevision20261109.SourceGraphHigherHomology

/-! All positive homology groups of the actual whole slit preimage vanish.
The n distinct actual sheets are retained; no connected-copy substitution
or branched-cap conclusion is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapSlitHomology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapSlitContraction
open SourceActualCapSlitTopology SourceActualCapCyclicCover SourceActualCapSlitSheets
open SourceGraphHigherHomology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capCoverSlitDiscreteEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv (capCoverSlitSet x d n) (CapSlitCoverFiber x d n) := by
  letI := sourceCapSlit_contractible x d
  exact (capSlitSheetsHomeomorph x d n).symm.toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible _ _)

theorem capCoverSlitHomology_isZero
    {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]
    (R : C) (n j : ℕ) (hj : j≠0) :
    IsZero (homology R (capCoverSlitSet x d n) j) := by
  letI : DiscreteTopology (CapSlitCoverFiber x d n) :=
    (capCyclicCoverProjection_isCovering x d n _).discreteTopology_fiber
  exact homology_isZero_of_equiv_discrete R (capCoverSlitDiscreteEquiv x d n) j hj

#print axioms capCoverSlitDiscreteEquiv
#print axioms capCoverSlitHomology_isZero
end KnotHolonomy.ContractRevision20261109.SourceActualCapSlitHomology
