import MP02LiteralZeroSlot
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
open CategoryTheory
open scoped BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02.Renew710Candidate
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open CurrentCoefficients SC20Actual MP01Physical MP01Port MP01Port.SheetSum
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "H" => currentH2CObject (CapFilledCarrier x d N)


local notation "hn" => Nat.zero_lt_succ p
local notation "Q" => complexify.obj ((rationalH 2).obj (TopCat.of (CapFilledCarrier x d N)))
local notation "C" => filledH2CoefficientExtension x d N
local notation "M" => currentFilledComplexMembrane x d N hn

/-- Storage record only; the physical specialization below fixes every operation and law. -/
structure CandidatePacket (A B : Type*) (D : A → A) (P : ℂ → A → A) (PQ : ℂ → B → B)
    (Z L W : (A → A) → Prop) (Comm : (ℂ → A → A) → (ℂ → B → B) → Prop)
    (E : (ℂ → A → A) → Prop) where
  deck : A → A
  projector : ℂ → A → A
  preimageProjector : ℂ → B → B
  deck_actual : ∀ z, deck z = D z
  projector_actual : ∀ eta, projector eta = P eta
  preimage_actual : ∀ eta, preimageProjector eta = PQ eta
  zero : Z deck
  nonlast : L deck
  last : W deck
  preimage_commutes : Comm projector preimageProjector
  named_expansion : E projector

/-- Newly generated physical specialization, NOT the canonical MP02Data. -/
abbrev PhysicalCandidate := CandidatePacket H Q
  (fun z => positiveDeckHom x d p z)
  (fun eta z => physicalFourierAverage x d p eta z)
  (fun eta z => preimageFourierAverage x d p eta z)
  (fun deck => ∀ i, deck (M ⟨0,hn⟩ i) = 0)
  (fun deck => ∀ j : Fin N, 0<j.val → j.val+1<N → ∀ i, deck (M j i) = M (j+1) i)
  (fun deck => 0<p → ∀ i, deck (M (Fin.last p) i) = -∑ j : Fin p, M j.succ i)
  (fun projector preimageProjector => ∀ eta z, (C).inv (projector eta z) = preimageProjector eta ((C).inv z))
  (fun projector => ∀ eta z, projector eta z =
    ∑ j : Fin N, ∑ i : Fin 2, (actualComplexAdjacentCoordinates x d p z).val j i • projector eta (M j i))

 def physicalCandidate : PhysicalCandidate x d p where
  deck := fun z => positiveDeckHom x d p z
  projector := fun eta z => physicalFourierAverage x d p eta z
  preimageProjector := fun eta z => preimageFourierAverage x d p eta z
  deck_actual := fun _ => rfl
  projector_actual := fun _ => rfl
  preimage_actual := fun _ => rfl
  zero := AcceptanceConsumer.actual_zero_slot_deck x d p
  nonlast := actual_adjacent_deck_nonlast x d p
  last := actual_adjacent_deck_last x d p
  preimage_commutes := actual_preimage_fourier_commutes x d p
  named_expansion := actual_projected_named_expansion x d p

end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02.Renew710Candidate
