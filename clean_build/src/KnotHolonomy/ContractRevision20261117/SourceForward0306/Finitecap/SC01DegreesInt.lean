import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01FiniteDegree
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261114 ActualCapComplexLinearDifferential030
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- When an integer degree is needed, the negative-degree carrier is the
canonical zero complex vector space; nonnegative degrees are the retained carrier. -/
def OrdinaryIntegerCarrier (k : ℤ) : Type :=
  if k < 0 then (Fin 0 → ℂ) else ↥(capComplexSmoothSubmodule x d n hn k.toNat)

theorem ordinaryInteger_negative (k : ℤ) (h : k < 0) :
    OrdinaryIntegerCarrier x d n hn k = (Fin 0 → ℂ) := by simp [OrdinaryIntegerCarrier, h]

theorem ordinaryInteger_nat (k : ℕ) :
    OrdinaryIntegerCarrier x d n hn (k : ℤ) = ↥(capComplexSmoothSubmodule x d n hn k) := by
  simp [OrdinaryIntegerCarrier]

theorem ordinaryInteger_outside (k : ℤ) (h : k < 0 ∨ 4 < k) :
    Subsingleton (OrdinaryIntegerCarrier x d n hn k) := by
  rcases h with h | h
  · rw [ordinaryInteger_negative x d n hn k h]
    infer_instance
  · have hk : 0 ≤ k := le_trans (by decide : (0 : ℤ) ≤ 4) (le_of_lt h)
    have h' : 4 < k.toNat := by omega
    rw [OrdinaryIntegerCarrier, if_neg (not_lt_of_ge hk)]
    exact ⟨fun a b => (ordinaryOutOfRange x d n hn _ h' a).trans
      (ordinaryOutOfRange x d n hn _ h' b).symm⟩

#print axioms ordinaryInteger_outside
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
