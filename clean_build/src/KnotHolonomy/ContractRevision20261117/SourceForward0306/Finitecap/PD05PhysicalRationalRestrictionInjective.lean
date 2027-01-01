import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PositiveSupportGluingStep
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04ActualRelativeHomologyLocalization
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG01 DG01.RationalCap PD04
variable {X : Type} [TopologicalSpace X] {K L : Set X} (n : ℕ) (h : L ⊆ K)
def integralSupportRestriction : integralRelativeHomology n Kᶜ →ₗ[ℤ] integralRelativeHomology n Lᶜ :=
  integralRelativeHomologyMap n (ContinuousMap.id X) (fun _ hx hh => hx (h hh))
local notation "f" => integralSupportRestriction n h
local notation "g" => supportRestriction n h
local notation "qK" => (integerToRationalRelativeH Kᶜ n).hom
local notation "qL" => (integerToRationalRelativeH Lᶜ n).hom

theorem physicalRestriction_QZ (x : integralRelativeHomology n Kᶜ) :
    g (qK x) = qL (f x) :=
  actual_integral_pair_map_readback (ContinuousMap.id X) (show MapsTo (ContinuousMap.id X) Kᶜ Lᶜ
    from fun _ hx hh => hx (h hh)) n x

/-- Clear denominators on the actual integral→rational pair map. Integral
restriction injectivity transfers to the physical rational restriction;
no assumption of an unrelated rational chart normalization. -/
theorem physicalRestriction_Q_injective_of_Z (hinj : Injective f) : Injective g := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro y hy
  have gy := LinearMap.mem_ker.mp hy
  obtain ⟨m,hm,x,hx⟩ := (actual_relative_integer_to_rational Kᶜ n).1 y
  have hz : qL (f x) = 0 := by
    calc
      qL (f x) = g (qK x) := (physicalRestriction_QZ n h x).symm
      _ = g (m • y) := congrArg (g) hx.symm
      _ = m • g y := map_nsmul (g) _ _
      _ = 0 := by rw [gy,nsmul_zero]
  obtain ⟨l,hl,hT⟩ := (actual_relative_integer_to_rational Lᶜ n).2 (f x) hz
  have hX : l • x = 0 := hinj ((map_nsmul (f) l x).trans (hT.trans (map_zero (f)).symm))
  have hY : l • (m • y) = 0 := by
    calc
      l • (m • y) = l • qK x := congrArg (fun t : supportH n K => l • t) hx
      _ = qK (l • x) := (map_nsmul (qK) l x).symm
      _ = 0 := (congrArg (qK) hX).trans (map_zero (qK))
  have clearPositive (j : ℕ) (hj : 0 < j) (v : supportH n K)
      (hv : j • v = 0) : v = 0 := by
    rw [←Nat.cast_smul_eq_nsmul ℚ] at hv
    exact (smul_eq_zero.mp hv).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hj))
  have e : y = 0 := clearPositive m hm y (clearPositive l hl (m • y) hY)
  simpa using e

#print axioms physicalRestriction_QZ
#print axioms physicalRestriction_Q_injective_of_Z
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
