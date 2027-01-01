import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01FilledInteriorRestriction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01ActualRelative
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "VF" => (fun k : ℕ => (OmegaF x d n hn k : Type))
local notation "VO" => (fun k : ℕ => (OmegaO x d n hn k : Type))
local instance filledResGroups : ∀ k, AddCommGroup (VF k) := fun k => (OmegaF x d n hn k).addCommGroup
local instance filledResMods : ∀ k, Module ℂ (VF k) := fun k => (OmegaF x d n hn k).module
local instance ordinaryResGroups : ∀ k, AddCommGroup (VO k) := fun k => (OmegaO x d n hn k).addCommGroup
local instance ordinaryResMods : ∀ k, Module ℂ (VO k) := fun k => (OmegaO x d n hn k).module

abbrev HOrd (k : ℕ) := Cohomology (V := VO) (dOrdinary x d n hn) (ordinary_D_squared x d n hn) k

def filledRestrictionH (k : ℕ) :=
  inducedCohomologyMap (V := VF) (W := VO) (dFilled x d n hn) (dOrdinary x d n hn)
    (dFilled_sq x d n hn) (ordinary_D_squared x d n hn) (filledInteriorRestriction x d n hn)
    (filledInteriorRestriction_chain x d n hn) k

theorem filledRestrictionH_on_mk (k : ℕ) (c : Cycles (V := VF) (dFilled x d n hn) k) :
    filledRestrictionH x d n hn k ((Boundaries (V := VF) _ (dFilled_sq x d n hn) k).mkQ c) =
      (Boundaries (V := VO) _ (ordinary_D_squared x d n hn) k).mkQ
        (cycleMap (V := VF) (W := VO) _ _ (filledInteriorRestriction x d n hn)
          (filledInteriorRestriction_chain x d n hn) k c) := rfl

#print axioms filledRestrictionH_on_mk
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
