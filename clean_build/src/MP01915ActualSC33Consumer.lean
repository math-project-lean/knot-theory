import MP01915AllFieldsConsumer
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01915
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier
open CurrentCoefficients SC20Actual MP01Physical MP01Port MP01Port.SheetSum MP02
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
/-- Replaces only the expansion field by the actual canonical MP01 reader. -/
def candidateFromCanonical : MP02.Renew710Candidate.PhysicalCandidate x d p :=
  { MP02.Renew710Candidate.physicalCandidate x d p with
    named_expansion := physical_projector_expansion x d p }
/-- Actual subsequent SC33 eigenspace proof consumes that canonical-derived field. -/
theorem canonical_actual_eigenspace_onto (hp : 0 < p) (eta : ℂ)
    (root : eta ^ (p+1) = 1)
    (z : currentH2CObject (CapFilledCarrier x d (p+1)))
    (he : positiveDeckHom x d p z = eta • z) :
    actualCapEigenClass x d p eta (actualEigenPreimage x d p eta z) = z :=
  MP02.Renew710Candidate.candidate_eigenspace_onto x d p
    (candidateFromCanonical x d p) hp eta root z he
#print axioms canonical_actual_eigenspace_onto
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01915
