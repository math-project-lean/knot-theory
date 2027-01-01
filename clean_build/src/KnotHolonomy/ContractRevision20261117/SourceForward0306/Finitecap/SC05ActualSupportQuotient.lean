import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01ActualCompactQuotient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC05
open SC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "O" => OmegaO x d n hn
local notation "WC" => OmegaC x d n hn
local notation "D" => dOrdinary x d n hn
local notation "C" => dCompact x d n hn
local notation "Vo" => (fun j : ℕ => (O j : Type))
local instance ordG : ∀ j, AddCommGroup (Vo j) := fun j => (O j).addCommGroup
local instance ordM : ∀ j, Module ℂ (Vo j) := fun j => (O j).module
abbrev R (k : ℕ) := (↥(O k)) ⧸ WC k
def piR (k : ℕ) : O k →ₗ[ℂ] R x d n hn k := (WC k).mkQ
theorem projection_exact (k : ℕ) : LinearMap.ker (piR x d n hn k) = WC k := Submodule.ker_mkQ _
theorem projection_surj (k : ℕ) : Function.Surjective (piR x d n hn k) := Submodule.mkQ_surjective _
def dR (k : ℕ) : R x d n hn k →ₗ[ℂ] R x d n hn (k+1) :=
  Submodule.mapQ (WC k) (WC (k+1)) (D k) (fun a ha => (C k ⟨a,ha⟩).property)
theorem projection_chain (k : ℕ) : (dR x d n hn k).comp (piR x d n hn k) =
    (piR x d n hn (k+1)).comp (D k) := rfl
theorem dR_sq (k : ℕ) : (dR x d n hn (k+1)).comp (dR x d n hn k) = 0 := by
  apply LinearMap.ext
  intro a
  obtain ⟨b,rfl⟩ := projection_surj x d n hn k a
  change piR x d n hn (k+2) (D (k+1) (D k b)) = 0
  have hd : D (k+1) (D k b) = 0 := LinearMap.congr_fun (ordinary_D_squared x d n hn k) b
  rw [hd,map_zero]
abbrev HR (k : ℕ) := Cohomology (V:=R x d n hn) (dR x d n hn) (dR_sq x d n hn) k
def projectH (k : ℕ) : Ho x d n hn k →ₗ[ℂ] HR x d n hn k :=
  inducedCohomologyMap (V:=fun j => ↥(O j)) (W :=R x d n hn) D (dR x d n hn)
    (ordinary_D_squared x d n hn) (dR_sq x d n hn) (piR x d n hn) (projection_chain x d n hn) k
/-- Actual quotient cycles are precisely ordinary forms with compact derivative. -/
theorem cycle_of_rep_iff (k : ℕ) (a : O k) :
    dR x d n hn k (piR x d n hn k a) = 0 ↔ D k a ∈ WC (k+1) := by
  change D k a ∈ LinearMap.ker (piR x d n hn (k+1)) ↔ _
  rw [projection_exact]
#print axioms dR_sq
#print axioms projectH
#print axioms cycle_of_rep_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC05
