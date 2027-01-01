import MP02ActualFourierProjector
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier
open CurrentCoefficients MP01Physical
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "H" => currentH2CObject (CapFilledCarrier x d N)
local notation "D" => positiveDeckHom x d p

theorem actual_fourier_commutes_deck (eta : ℂ) (z : H) :
    D (physicalFourierAverage x d p eta z) =
      physicalFourierAverage x d p eta (D z) := by
  have hpow (r : ℕ) : D ((D^r) z) = (D^r) (D z) := by
    rw [←Module.End.mul_apply,←pow_succ',pow_succ,Module.End.mul_apply]
  simp only [physicalFourierAverage,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,hpow]

theorem actual_distinct_projectors_zero (eta theta : ℂ)
    (he : eta^N=1) (ht : theta^N=1) (hne : eta≠theta) :
    (physicalFourierAverage x d p eta).comp (physicalFourierAverage x d p theta) = 0 := by
  ext z
  let w := physicalFourierAverage x d p eta (physicalFourierAverage x d p theta z)
  have h1 : D w = eta • w := actual_fourier_range_eigen x d p eta he _
  have h2 : D w = theta • w := by
    dsimp only [w]
    rw [actual_fourier_commutes_deck,actual_fourier_range_eigen x d p theta ht,map_smul]
  have h : (eta-theta) • w = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr (h1.symm.trans h2)
  exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
#print axioms actual_fourier_commutes_deck
#print axioms actual_distinct_projectors_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
