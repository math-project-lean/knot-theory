import MP02PhysicalNamedClassShift
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open CurrentCoefficients SC20Actual MP01Physical DG08 DG08.NativeCut
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "hn" => Nat.zero_lt_succ p
theorem previous_succ_nonlast (j : Fin N) (h : j.val+1<N) :
    currentPreviousSheet N (j+1) = j := by
  have hp : 1<N := by omega
  have h1 : (1:Fin N).val=1 := Nat.mod_eq_of_lt hp
  apply Fin.ext
  simp only [currentPreviousSheet,Fin.val_add,h1]
  rw [Nat.mod_eq_of_lt h]
  omega
theorem previous_positive_succ (j : Fin N) (h : 0<j.val) :
    currentPreviousSheet N j + 1 = j := by
  have hp : 1<N := by omega
  have h1 : (1:Fin N).val=1 := Nat.mod_eq_of_lt hp
  apply Fin.ext
  simp only [currentPreviousSheet,Fin.val_add,h1]
  have hj := j.isLt
  rw [Nat.mod_eq_of_lt (show j.val-1+1<N by omega)]
  omega

theorem actual_adjacent_deck_nonlast (j : Fin N) (hj : 0<j.val) (h : j.val+1<N) (i : Fin 2) :
    (complexH 2).map (TopCat.ofHom (capFilledPositiveDeckMap x d N hn))
      (currentFilledComplexMembrane x d N hn j i) =
      currentFilledComplexMembrane x d N hn (j+1) i := by
  rw [positiveDeck_named_complex,previous_positive_succ p j hj]
  change (filledH2CoefficientExtension x d N).hom ((1:ℂ) ⊗ₜ[ℚ]
    sheetClassInFilled x d p (originalInteriorCircle x d i) j (j+1)) =
    (filledH2CoefficientExtension x d N).hom ((1:ℂ) ⊗ₜ[ℚ]
      sheetClassInFilled x d p (originalInteriorCircle x d i) (currentPreviousSheet N (j+1)) (j+1))
  rw [previous_succ_nonlast p j h]

#print axioms actual_adjacent_deck_nonlast
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
