import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.MP02
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open scoped BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02918
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open CurrentCoefficients SC20Actual MP01Physical MP01Port MP01Port.SheetSum MP02
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
/-- Every substantive deck/projector field is supplied by the literal MP02Data,
not by separately reselecting the old physical candidate. -/
def originalPacket (D : MP02Data) : MP02.Renew710Candidate.PhysicalCandidate x d p where
  deck := positiveDeckHom x d p
  projector := fun eta => physicalFourierAverage x d p eta
  preimageProjector := fun eta => preimageFourierAverage x d p eta
  deck_actual := fun _ => rfl
  projector_actual := fun _ => rfl
  preimage_actual := fun _ => rfl
  zero := (D.originalDeck x d p).1
  nonlast := (D.originalDeck x d p).2.1
  last := (D.originalDeck x d p).2.2
  preimage_commutes := (D.originalProjectors x d p).1
  named_expansion := (D.originalProjectors x d p).2.1

theorem actual_projector_onto (hp : 0<p) (eta : ℂ) (root : eta^(p+1)=1)
    (z : currentH2CObject (CapFilledCarrier x d (p+1))) :
    actualCapEigenClass x d p eta (actualEigenPreimage x d p eta z) =
      physicalFourierAverage x d p eta z :=
  MP02.Renew710Candidate.candidate_projector_onto x d p
    (originalPacket x d p MP02.actual) hp eta root z

theorem actual_eigenspace_onto (hp : 0<p) (eta : ℂ) (root : eta^(p+1)=1)
    (z : currentH2CObject (CapFilledCarrier x d (p+1)))
    (he : positiveDeckHom x d p z = eta • z) :
    actualCapEigenClass x d p eta (actualEigenPreimage x d p eta z) = z :=
  MP02.Renew710Candidate.candidate_eigenspace_onto x d p
    (originalPacket x d p MP02.actual) hp eta root z he
/-- p>0 is derived for any nontrivial root; nonprimitive and order-two roots remain. -/
theorem nontrivial_actual_eigenspace_onto (eta : ℂ) (root : eta^(p+1)=1)
    (hne : eta≠1) (z : currentH2CObject (CapFilledCarrier x d (p+1)))
    (he : positiveDeckHom x d p z = eta • z) :
    actualCapEigenClass x d p eta (actualEigenPreimage x d p eta z) = z := by
  have hp : 0<p := by
    by_contra h
    have e : p=0 := by omega
    subst p
    simp only [Nat.zero_add, pow_one] at root
    exact hne root
  exact actual_eigenspace_onto x d p hp eta root z he

theorem degree_one : originalDeckBinding x d 0 ∧ originalProjectorBinding x d 0 :=
  ⟨MP02.actual.originalDeck x d 0, MP02.actual.originalProjectors x d 0⟩
/-- All positive degrees are covered by successor indexing, no exclusion. -/
theorem every_positive_degree (n : ℕ) (hn : 0<n) :
    ∃ p, n=p+1 ∧ originalDeckBinding x d p ∧ originalProjectorBinding x d p := by
  cases n with
  | zero => omega
  | succ p => exact ⟨p,rfl,MP02.actual.originalDeck x d p,MP02.actual.originalProjectors x d p⟩
#print axioms nontrivial_actual_eigenspace_onto
#print axioms every_positive_degree
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02918
