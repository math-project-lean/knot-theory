import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01ActualCompactPrefix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC03
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "Vc" => (fun j : ℕ => (OmegaC x d n hn j : Type))
local notation "Vo" => (fun j : ℕ => (OmegaO x d n hn j : Type))

local instance compactGroups : ∀ j, AddCommGroup (Vc j) := fun j => by
  letI : AddCommGroup (Vo j) := (OmegaO x d n hn j).addCommGroup
  exact (OmegaC x d n hn j).addCommGroup
local instance compactModules : ∀ j, Module ℂ (Vc j) := fun j =>
  (OmegaC x d n hn j).module
local instance ordinaryGroups : ∀ j, AddCommGroup (Vo j) := fun j =>
  (OmegaO x d n hn j).addCommGroup
local instance ordinaryModules : ∀ j, Module ℂ (Vo j) := fun j =>
  (OmegaO x d n hn j).module

abbrev Hc (k : ℕ) :=
  Cohomology (V := Vc) (dCompact x d n hn) (dCompact_sq x d n hn) k

def compactForgetH (k : ℕ) : Hc x d n hn k →ₗ[ℂ] Ho x d n hn k :=
  inducedCohomologyMap (V := Vc) (W := Vo) (dCompact x d n hn) (dOrdinary x d n hn)
    (dCompact_sq x d n hn) (ordinary_D_squared x d n hn)
    (fun j => (OmegaC x d n hn j).subtype) (compactInclusion_chain x d n hn) k

theorem compactForgetH_actual_cycle (k : ℕ) (a : Cycles (V := Vc) (dCompact x d n hn) k) :
    compactForgetH x d n hn k ((Boundaries (V := Vc) _ (dCompact_sq x d n hn) k).mkQ a) =
      (Boundaries (V := Vo) _ (ordinary_D_squared x d n hn) k).mkQ
        (cycleMap (V := Vc) (W := Vo) _ _ (fun j => (OmegaC x d n hn j).subtype)
          (compactInclusion_chain x d n hn) k a) := rfl

#print axioms compactForgetH_actual_cycle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
