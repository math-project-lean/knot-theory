import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.MP01
import MP01915ActualSC33Consumer
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open scoped BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open CurrentCoefficients SC20Actual MP01Physical MP01Port MP01Port.SheetSum
namespace MP02
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "M" => currentFilledComplexMembrane x d N (Nat.zero_lt_succ p)
local notation "H" => currentH2CObject (CapFilledCarrier x d N)
local notation "C" => filledH2CoefficientExtension x d N
/-- Literal positive geometric deck on original membrane classes, including slot zero. -/
def originalDeckBinding : Prop :=
  (∀ i, positiveDeckHom x d p (M ⟨0,Nat.zero_lt_succ p⟩ i) = 0) ∧
  (∀ j : Fin N, 0<j.val → j.val+1<N → ∀ i,
    positiveDeckHom x d p (M j i) = M (j+1) i) ∧
  (0<p → ∀ i, positiveDeckHom x d p (M (Fin.last p) i) = -∑ j : Fin p, M j.succ i)
/-- Both actual coefficient carriers; the projector is the original positive-deck
finite sum with weights eta inverse-power and exactly one 1/n. -/
def originalProjectorBinding : Prop :=
  (∀ (eta : ℂ) (z : H), (C).inv (physicalFourierAverage x d p eta z) =
    preimageFourierAverage x d p eta ((C).inv z)) ∧
  (∀ (eta : ℂ) (z : H), physicalFourierAverage x d p eta z =
    ∑ j : Fin N, ∑ i : Fin 2, (actualComplexAdjacentCoordinates x d p z).val j i •
      physicalFourierAverage x d p eta (M j i)) ∧
  (∀ (eta : ℂ) (z : H), preimageFourierAverage x d p eta ((C).inv z) =
    ∑ j : Fin N, ∑ i : Fin 2, (actualComplexAdjacentCoordinates x d p z).val j i •
      preimageFourierAverage x d p eta ((C).inv (M j i)))
end MP02
/-- C0306-293. All fields refer to the same original filled cap and physical maps.
Index p covers every positive degree n=p+1, including n=1. -/
structure MP02Data : Prop where
  originalDeck : ∀ x d p, MP02.originalDeckBinding x d p
  originalProjectors : ∀ x d p, MP02.originalProjectorBinding x d p
namespace MP02
/-- No desired theorem, primitive-character or new geometric hypothesis is input. -/
theorem actual : MP02Data := by
  constructor
  · intro x d p
    exact ⟨AcceptanceConsumer.actual_zero_slot_deck x d p,
      actual_adjacent_deck_nonlast x d p, actual_adjacent_deck_last x d p⟩
  · intro x d p
    refine ⟨actual_preimage_fourier_commutes x d p,
      MP01915.physical_projector_expansion x d p, ?_⟩
    intro eta z
    rw [←actual_preimage_fourier_commutes, MP01915.physical_projector_expansion]
    simp only [map_sum, map_smul, actual_preimage_fourier_commutes]
#print axioms actual
end MP02
end KnotHolonomy.ContractRevision20261117.SourceForward0306
