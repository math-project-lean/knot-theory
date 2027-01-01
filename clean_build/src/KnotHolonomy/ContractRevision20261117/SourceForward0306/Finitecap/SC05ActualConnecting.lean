import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC05ActualDerivativeLifts

set_option maxHeartbeats 8000000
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
local notation "J" => piR x d n hn
local notation "DR" => dR x d n hn
local notation "Vc" => (fun j : ℕ => (WC j : Type))
local notation "Vo" => (fun j : ℕ => (O j : Type))
local instance SC05ActualConnectingoGrp : ∀ j, AddCommGroup (Vo j) := fun j => (O j).addCommGroup
local instance SC05ActualConnectingoMod : ∀ j, Module ℂ (Vo j) := fun j => (O j).module
local instance SC05ActualConnectingcGrp : ∀ j, AddCommGroup (Vc j) := fun j => by
  letI : AddCommGroup (Vo j) := (O j).addCommGroup
  exact (WC j).addCommGroup
local instance SC05ActualConnectingcMod : ∀ j, Module ℂ (Vc j) := fun j => (WC j).module
def differentialLift (k : ℕ) (b : O k) : eligible x d n hn (k+1) :=
  ⟨D k b,by
    change D (k+1) (D k b) ∈ WC (k+2)
    have hd : D (k+1) (D k b) = 0 := LinearMap.congr_fun (ordinary_D_squared x d n hn k) b
    rw [hd]; exact (WC (k+2)).zero_mem⟩
theorem liftClass_ordinary_exact (k : ℕ) (b : O k) :
    liftClass x d n hn (k+1) (differentialLift x d n hn k b) = 0 := by
  have hz : liftClosedDerivative x d n hn (k+1) (differentialLift x d n hn k b) = 0 :=
    Subtype.ext (Subtype.ext (LinearMap.congr_fun (ordinary_D_squared x d n hn k) b))
  change (Boundaries (V:=Vc) C (dCompact_sq x d n hn) (k+2)).mkQ _ = 0
  rw [hz,map_zero]
theorem delta_kills_boundaries (k : ℕ) :
    Boundaries (V:=R x d n hn) DR (dR_sq x d n hn) k ≤ LinearMap.ker (deltaOnCycles x d n hn k) := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    rintro t ⟨q,rfl⟩
    obtain ⟨b,rfl⟩ := projection_surj x d n hn k q
    change deltaOnCycles x d n hn (k+1) (liftedCycle x d n hn (k+1) (differentialLift x d n hn k b)) = 0
    rw [delta_lift,liftClass_ordinary_exact]
def delta (k : ℕ) : HR x d n hn k →ₗ[ℂ] Hc x d n hn (k+1) :=
  (Boundaries (V:=R x d n hn) DR (dR_sq x d n hn) k).liftQ _ (delta_kills_boundaries x d n hn k)
theorem delta_actual_representative (k : ℕ) (a : eligible x d n hn k) :
    delta x d n hn k ((Boundaries (V:=R x d n hn) DR (dR_sq x d n hn) k).mkQ (liftedCycle x d n hn k a)) =
      liftClass x d n hn k a := delta_lift x d n hn k a
#print axioms delta_kills_boundaries
#print axioms delta_actual_representative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC05
