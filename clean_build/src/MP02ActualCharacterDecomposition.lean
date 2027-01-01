import MP02CharacterProjectorResolution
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

theorem original_root_power_character (k : ℕ) : (deckRoot N ^ k)^N = 1 := by
  rw [←pow_mul,Nat.mul_comm,pow_mul,(deckRoot_isPrimitiveRoot (Nat.zero_lt_succ p)).pow_eq_one,one_pow]

/-- Explicit full-space eigen decomposition, not metric orthogonality. -/
theorem actual_full_character_decomposition (z : H) :
    (∑ k ∈ Finset.range N, physicalFourierAverage x d p (deckRoot N ^ k) z) = z ∧
    ∀ k ∈ Finset.range N,
      D (physicalFourierAverage x d p (deckRoot N ^ k) z) =
        (deckRoot N ^ k) • physicalFourierAverage x d p (deckRoot N ^ k) z := by
  refine ⟨actual_character_projectors_sum_apply x d p z,?_⟩
  intro k _
  exact actual_fourier_range_eigen x d p _ (original_root_power_character p k) z

#print axioms original_root_power_character
#print axioms actual_full_character_decomposition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
