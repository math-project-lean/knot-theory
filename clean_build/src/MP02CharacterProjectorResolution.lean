import MP02CharacterProjectorDisjoint
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceFiniteFourier
open CurrentCoefficients MP01Physical
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "H" => currentH2CObject (CapFilledCarrier x d N)
local notation "D" => positiveDeckHom x d p

theorem original_root_character_sum (r : ℕ) (hr : r<N) :
    (∑ k ∈ Finset.range N, ((deckRoot N ^ k)⁻¹ ^ r)) =
      if r=0 then (N:ℂ) else 0 := by
  have h := sum_character_pair (n:=N) (r:=0) (s:=r)
    (deckRoot_isPrimitiveRoot (Nat.zero_lt_succ p)) (Nat.zero_lt_succ p) (Nat.zero_lt_succ p) hr
  simpa only [pow_zero,one_mul,inv_pow,eq_comm,Nat.cast_add,Nat.cast_one] using h

theorem actual_character_projectors_sum_apply (z : H) :
    (∑ k ∈ Finset.range N, physicalFourierAverage x d p (deckRoot N ^ k) z) = z := by
  simp only [physicalFourierAverage,LinearMap.smul_apply,LinearMap.sum_apply]
  rw [←Finset.smul_sum,Finset.sum_comm]
  have hs : (∑ r ∈ Finset.range N, ∑ k ∈ Finset.range N,
      ((deckRoot N ^ k)⁻¹ ^ r) • ((D^r) z)) =
      ∑ r ∈ Finset.range N, (if r=0 then (N:ℂ) else 0) • ((D^r) z) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [←Finset.sum_smul,original_root_character_sum p r (Finset.mem_range.mp hr)]
  rw [hs]
  simp only [ite_smul,zero_smul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range,Nat.zero_lt_succ,ite_true,pow_zero,Module.End.one_apply,smul_smul]
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_succ p).ne'
  rw [inv_mul_cancel₀ hn,one_smul]

theorem actual_character_projectors_sum :
    (∑ k ∈ Finset.range N, physicalFourierAverage x d p (deckRoot N ^ k)) =
      (1 : Module.End ℂ H) := by
  ext z
  simpa only [LinearMap.sum_apply,Module.End.one_apply] using actual_character_projectors_sum_apply x d p z

#print axioms original_root_character_sum
#print axioms actual_character_projectors_sum_apply
#print axioms actual_character_projectors_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
