import MP02PhysicalCandidate
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02.Renew710Candidate
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open CurrentCoefficients SC20Actual MP01Physical MP01Port MP01Port.SheetSum
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "H" => currentH2CObject (CapFilledCarrier x d N)



/-- Subsequent SC33-style proof actually consumes candidate expansion and operator fields. -/
theorem candidate_projector_onto (c : PhysicalCandidate x d p)
    (hp : 0<p) (eta : ℂ) (root : eta^N=1) (z : H) :
    actualCapEigenClass x d p eta (actualEigenPreimage x d p eta z) = c.projector eta z := by
  have exp := c.named_expansion eta z
  rw [Fin.sum_univ_succ] at exp
  have zero (i : Fin 2) : (actualComplexAdjacentCoordinates x d p z).val (0:Fin N) i=0 :=
    congrFun (actualComplexAdjacentCoordinates x d p z).property i
  simp only [zero,zero_smul,Finset.sum_const_zero,zero_add] at exp
  rw [exp]
  change actualEigenLinear x d p eta (actualEigenPreimage x d p eta z) = _
  simp only [actualEigenPreimage,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [c.projector_actual]
  dsimp only
  rw [actual_named_fourier_class x d p hp j i eta root,smul_smul]
  rfl

theorem candidate_eigenspace_onto (c : PhysicalCandidate x d p)
    (hp : 0<p) (eta : ℂ) (root : eta^N=1) (z : H)
    (he : c.deck z = eta • z) :
    actualCapEigenClass x d p eta (actualEigenPreimage x d p eta z) = z := by
  rw [candidate_projector_onto x d p c hp eta root,c.projector_actual]
  have ne : eta≠0 := by intro h; simp [h] at root
  rw [c.deck_actual] at he
  exact physicalFourierAverage_fixes_eigen x d p eta ne z he

theorem generated_candidate_actual_caller (hp : 0<p) (eta : ℂ) (root : eta^N=1)
    (z : H) (he : positiveDeckHom x d p z = eta • z) :
    actualCapEigenClass x d p eta (actualEigenPreimage x d p eta z) = z :=
  candidate_eigenspace_onto x d p (physicalCandidate x d p) hp eta root z he

end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02.Renew710Candidate
