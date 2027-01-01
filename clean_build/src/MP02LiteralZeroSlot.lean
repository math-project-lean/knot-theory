import MP02SC33OriginalSphereConsumer
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02.AcceptanceConsumer
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier
open CurrentCoefficients MP01Physical
theorem actual_zero_slot_deck (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (p : ℕ) (i : Fin 2) :
    (complexH 2).map (TopCat.ofHom (capFilledPositiveDeckMap x d (p+1) (Nat.zero_lt_succ p)))
      (currentFilledComplexMembrane x d (p+1) (Nat.zero_lt_succ p) ⟨0,Nat.zero_lt_succ p⟩ i) = 0 := by
  rw [currentFilledComplexMembrane_zero,map_zero]
#print axioms actual_zero_slot_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02.AcceptanceConsumer
