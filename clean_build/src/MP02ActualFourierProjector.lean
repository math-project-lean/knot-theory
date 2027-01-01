import MP02ActualHomologyPeriod
import MP02PhysicalFourierEigenReadback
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

theorem actual_fourier_range_eigen (eta : ℂ) (root : eta^N=1) (z : H) :
    D (physicalFourierAverage x d p eta z) = eta • physicalFourierAverage x d p eta z := by
  have ne : eta ≠ 0 := by
    intro h
    rw [h,zero_pow (Nat.zero_lt_succ p).ne'] at root
    exact zero_ne_one root
  let u : ℕ → H := fun r => eta⁻¹^r • ((D^r) z)
  have hu (r : ℕ) : D (u r) = eta • u (r+1) := by
    dsimp only [u]
    simp only [map_smul,pow_succ',Module.End.mul_apply,smul_smul]
    congr 1
    rw [←mul_assoc,mul_inv_cancel₀ ne,one_mul]
  have hb : u N = u 0 := by
    simp only [u,actual_homology_period,pow_zero,Module.End.one_apply,one_smul]
    rw [inv_pow,root,inv_one,one_smul]
  have hs : (∑ r ∈ Finset.range N,u (r+1)) = ∑ r ∈ Finset.range N,u r := by
    have h := Finset.sum_range_succ' u N
    rw [Finset.sum_range_succ,hb] at h
    exact add_right_cancel h.symm
  simp only [physicalFourierAverage,LinearMap.smul_apply,LinearMap.sum_apply]
  change D ((N:ℂ)⁻¹ • ∑ r ∈ Finset.range N,u r) =
    eta • ((N:ℂ)⁻¹ • ∑ r ∈ Finset.range N,u r)
  rw [map_smul,map_sum]
  simp_rw [hu]
  rw [←Finset.smul_sum,hs]
  exact smul_comm _ _ _

theorem actual_fourier_idempotent (eta : ℂ) (root : eta^N=1) :
    (physicalFourierAverage x d p eta).comp (physicalFourierAverage x d p eta) =
      physicalFourierAverage x d p eta := by
  have ne : eta ≠ 0 := by
    intro h
    rw [h,zero_pow (Nat.zero_lt_succ p).ne'] at root
    exact zero_ne_one root
  ext z
  exact physicalFourierAverage_fixes_eigen x d p eta ne _ (actual_fourier_range_eigen x d p eta root z)

theorem actual_fourier_range_exact (eta : ℂ) (root : eta^N=1) :
    LinearMap.range (physicalFourierAverage x d p eta) =
      LinearMap.ker (D - eta • LinearMap.id) := by
  have ne : eta ≠ 0 := by
    intro h
    rw [h,zero_pow (Nat.zero_lt_succ p).ne'] at root
    exact zero_ne_one root
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    change D (physicalFourierAverage x d p eta w) - eta • physicalFourierAverage x d p eta w = 0
    exact sub_eq_zero.mpr (actual_fourier_range_eigen x d p eta root w)
  · intro hz
    change D z - eta • z = 0 at hz
    exact ⟨z,physicalFourierAverage_fixes_eigen x d p eta ne z (sub_eq_zero.mp hz)⟩

#print axioms actual_fourier_range_eigen
#print axioms actual_fourier_idempotent
#print axioms actual_fourier_range_exact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
