import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24ConnectedCover
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
open KnotHolonomy.Family KnotComplement
open TauCeti
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem actualBoundaryCover_localHomeomorph (n : ℕ) :
    IsLocalHomeomorph (actualBoundaryCoverProjection x d n) :=
  (capCyclicCoverProjection_isCovering x d n).isLocalHomeomorph.pullback_snd
    (sourceCapBoundaryInclusion x d).continuous

def actualBoundaryBasedProjectedPath (n : ℕ) (a : ActualBoundaryCover x d n) :
    Path (actualBoundaryBase x d) (actualBoundaryCoverProjection x d n a) :=
  (actualBoundaryBasedPath x d n a).map (actualBoundaryCoverProjection x d n).continuous

def actualBoundaryBasedCapPath (n : ℕ) (a : ActualBoundaryCover x d n) :
    Path (capCyclicCoverBasepoint x d n) (actualBoundaryCoverCap x d n a) :=
  (actualBoundaryBasedPath x d n a).map (actualBoundaryCoverCap x d n).continuous

theorem actualBoundaryBasedPath_original_projection (n : ℕ) (a : ActualBoundaryCover x d n)
    (t : unitInterval) :
    capCyclicCoverProjection x d n (actualBoundaryBasedCapPath x d n a t)=
      sourceCapBoundaryInclusion x d (actualBoundaryBasedProjectedPath x d n a t) :=
  actualBoundaryCover_readback x d n (actualBoundaryBasedPath x d n a t)

/-- The actual loop comparing two actual based paths is already covered by
GG22's geometric integer theorem; no transport identity is a premise. -/
theorem actualBasedPath_comparison_multiple (n : ℕ) (a : ActualBoundaryCover x d n)
    (gamma : Path (actualBoundaryCoverBasepoint x d n) a) :
    ∃ k : ℤ, projectedBoundaryLinking x d n (actualBoundaryCoverBasepoint x d n)
      (gamma.trans (actualBoundaryBasedPath x d n a).symm)=(n:ℤ)*k :=
  projectedBoundaryLinking_multiple x d n _ _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualBoundaryBasedPath_original_projection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualBasedPath_comparison_multiple
