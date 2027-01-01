import MP02PhysicalFourierEigenReadback
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open CurrentCoefficients SC20Actual MP01Physical MP01Port MP01Port.SheetSum
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "H" => currentH2CObject (CapFilledCarrier x d N)
local notation "D" => positiveDeckHom x d p
local notation "b" => fun (j : Fin N) (i : Fin 2) => currentFilledComplexMembrane x d N (Nat.zero_lt_succ p) j i

theorem actual_first_membrane_orbit (hp : 0<p) (i : Fin 2) (r : ℕ) (hr : r<p) :
    (D^r) (b ⟨1,by omega⟩ i) = b ⟨r+1,by omega⟩ i := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',Module.End.mul_apply,ih (by omega)]
    have e := actual_adjacent_deck_nonlast x d p ⟨r+1,by omega⟩ (by simp) (by simp;omega) i
    have he : (⟨r+1,by omega⟩ : Fin N)+1 = ⟨r+1+1,by omega⟩ := by
      apply Fin.ext
      rw [Fin.val_add]
      have h1 : (1:Fin N).val=1 := by change 1%N=1;exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      change (r+1+1) % (p+1) = r+1+1
      rw [Nat.mod_eq_of_lt (by omega)]
    exact e.trans (congrArg (fun j : Fin N=>b j i) he)

theorem actual_first_membrane_last_orbit (hp : 0<p) (i : Fin 2) :
    (D^p) (b ⟨1,by omega⟩ i) = -∑ j : Fin p,b j.succ i := by
  have h := actual_first_membrane_orbit x d p hp i (p-1) (by omega)
  have hj : (⟨p-1+1,by omega⟩ : Fin N) = Fin.last p := by apply Fin.ext; simp;omega
  rw [hj] at h
  have power : D^p = D * D^(p-1) := by
    exact (congrArg (fun k : ℕ=>D^k) (show p=(p-1)+1 by omega)).trans (pow_succ' _ _)
  rw [power,Module.End.mul_apply,h]
  exact actual_adjacent_deck_last x d p hp i

#print axioms actual_first_membrane_orbit
#print axioms actual_first_membrane_last_orbit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
