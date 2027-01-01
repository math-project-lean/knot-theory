import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualAbsoluteRationalKernel
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08PushFullSeifertFillIntoTrim
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceActualSeifertCap
open KnotHolonomy.Handoff20261011.IntegralHurewiczPhysicalBasis
open PD06
variable (x : TargetSpectralPoint)
local notation "F" => (sourceCapSurface x).core.carrier
local notation "HZ" => (integralSingularChains F).homology 1

/-- The integer basis is read on the literal SAME physical cap and native
integral singular chain carrier, not transferred from rational rank. -/
def ct08_actual_Seifert_integral_basis : Module.Basis (Fin 2) ℤ HZ :=
  native_targetCarrierIntegralBasis x.m (lt_of_lt_of_le (by decide : 0 < (2:ℕ)) x.hm)

theorem ct08_actual_Seifert_integral_H1_no_torsion
    (v : HZ) (m : ℕ) (hm : 0 < m) (hv : m • v = 0) : v = 0 := by
  let B := ct08_actual_Seifert_integral_basis x
  apply B.repr.injective
  rw [map_zero]
  ext j
  have h := congrArg (fun a => B.repr a j) hv
  have hz : (m : ℤ) • (B.repr v j) = 0 := by
    rw [map_nsmul,map_zero,Finsupp.coe_nsmul,Finsupp.zero_apply] at h
    exact (Nat.cast_smul_eq_nsmul ℤ m (B.repr v j)).trans h
  have nz : (m:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  exact (smul_eq_zero.mp hz).resolve_left nz

/-- Exact injection of original integral H1 into original rational H1 on
this actual Seifert filler carrier. -/
theorem ct08_actual_Seifert_integral_to_rational_H1_injective :
    Function.Injective (ct08ActualAbsoluteZQ (X:=F) 1).hom :=
  ct08_actual_absolute_ZQ_injective_of_no_torsion 1 (ct08_actual_Seifert_integral_H1_no_torsion x)

#print axioms ct08_actual_Seifert_integral_basis
#print axioms ct08_actual_Seifert_integral_H1_no_torsion
#print axioms ct08_actual_Seifert_integral_to_rational_H1_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
