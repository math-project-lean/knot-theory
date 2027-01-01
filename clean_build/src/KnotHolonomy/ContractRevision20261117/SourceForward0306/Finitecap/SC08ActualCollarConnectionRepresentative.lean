import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualCollarLiftData
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualRelativeBoundaryConnecting
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC05 SC06 GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Vb" => (fun j : ℕ => (OmegaB x d n hn j : Type))
local notation "Vo" => (fun j : ℕ => (OmegaO x d n hn j : Type))
local instance sc08ArcBG : ∀ j, AddCommGroup (Vb j) := SC01.boundaryGroups x d n hn
local instance sc08ArcBM : ∀ j, Module ℂ (Vb j) := SC01.boundaryMods x d n hn
local instance sc08ArcOG : ∀ j, AddCommGroup (Vo j) := SC01.ordinaryGroups x d n hn
local instance sc08ArcOM : ∀ j, Module ℂ (Vo j) := SC01.ordinaryModules x d n hn
local instance sc08ArcHRG : ∀ j, AddCommGroup (R x d n hn j) := fun _ => inferInstance
local instance sc08ArcHRM : ∀ j, Module ℂ (R x d n hn j) := fun _ => inferInstance
local notation "db" => (dBoundary x d n hn)
local notation "hb" => (dBoundary_sq x d n hn)
local notation "Cb" => (Cycles (V:=Vb) db)
local notation "Bb" => (Boundaries (V:=Vb) db hb)
local notation "Br" => (Boundaries (V:=R x d n hn) (dR x d n hn) (dR_sq x d n hn))
variable (A : ActualNativeCollarData x d n hn) {r : ℝ} (hr : r ≤ A.time) (hp : 0 < r)

def actualBoundaryEligible (k : ℕ) (a : Cb k) :
    eligible x d n hn k :=
  plainFilledEligible x d n hn k (actualWindowLift x d n hn A hr hp k a.val)
    (actualWindowLift_D_supported x d n hn A hr hp k a.val a.property)

theorem actualBoundary_connecting_rep (k : ℕ) (a : Cb k) :
    (zeroExtendH x d n hn (k+1))
      (delta x d n hn k ((Br k).mkQ (liftedCycle x d n hn k (actualBoundaryEligible x d n hn A hr hp k a)))) =
      actualRelativeBoundaryConnecting x d n hn k ((Bb k).mkQ a) := by
  let L := actualWindowLift x d n hn A hr hp k a.val
  let hd := actualWindowLift_D_supported x d n hn A hr hp k a.val a.property
  let hT := actualWindowLift_trace x d n hn A hr hp k a.val
  exact (SC05_delta_filledLift_through_Z x d n hn k L hd).trans
    ((supported_derivativeClass_agrees x d n hn k L
      ((congrArg (db k) hT).trans a.property) hd).symm.trans
        (actualRelativeBoundaryConnecting_readback x d n hn k a L hT).symm)

#print axioms actualBoundary_connecting_rep
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
