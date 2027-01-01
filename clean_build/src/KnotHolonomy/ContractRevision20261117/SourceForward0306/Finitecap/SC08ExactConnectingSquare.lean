import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06BoundaryGermCohomology
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualCollarConnectionRepresentative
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
local notation "Vr" => (fun j : ℕ => (Erel x d n hn j : Type))
local notation "Vc" => (fun j : ℕ => (OmegaC x d n hn j : Type))
local instance sc08ESBG : ∀ j, AddCommGroup (Vb j) := SC01.boundaryGroups x d n hn
local instance sc08ESBM : ∀ j, Module ℂ (Vb j) := SC01.boundaryMods x d n hn
local instance sc08ESOG : ∀ j, AddCommGroup (Vo j) := SC01.ordinaryGroups x d n hn
local instance sc08ESOM : ∀ j, Module ℂ (Vo j) := SC01.ordinaryModules x d n hn
local instance sc08ESCG : ∀ j, AddCommGroup (Vc j) := SC01.compactGroups x d n hn
local instance sc08ESCM : ∀ j, Module ℂ (Vc j) := SC01.compactModules x d n hn
local instance sc08ESRG : ∀ j, AddCommGroup (Vr j) := SC01.relativeGroups x d n hn
local instance sc08ESRM : ∀ j, Module ℂ (Vr j) := SC01.relativeMods x d n hn
local instance sc08ESHRG : ∀ j, AddCommGroup (R x d n hn j) := fun _ => inferInstance
local instance sc08ESHRM : ∀ j, Module ℂ (R x d n hn j) := fun _ => inferInstance
local notation "db" => (dBoundary x d n hn)
local notation "hb" => (dBoundary_sq x d n hn)
local notation "Bb" => (Boundaries (V:=Vb) db hb)
local notation "Br" => (Boundaries (V:=R x d n hn) (dR x d n hn) (dR_sq x d n hn))

theorem SC08_exact_connecting_on_original_collar
    (A : ActualNativeCollarData x d n hn) {r : ℝ} (hr : r ≤ A.time) (hp : 0 < r) (k : ℕ) :
    (zeroExtendH x d n hn (k+1)).comp
      ((delta x d n hn k).comp (boundaryGermH x d n hn A hr hp k)) =
      actualRelativeBoundaryConnecting x d n hn k := by
  apply LinearMap.ext
  intro b
  refine Submodule.Quotient.induction_on (Bb k) b ?_
  intro c
  let a := liftedCycle x d n hn k (actualBoundaryEligible x d n hn A hr hp k c)
  have hG := boundaryGermH_of_quotient_lift x d n hn A hr hp k c a rfl
  have h := congrArg (fun g : HR x d n hn k =>
    zeroExtendH x d n hn (k+1) (delta x d n hn k g)) hG
  exact h.trans (actualBoundary_connecting_rep x d n hn A hr hp k c)

def originalCompactBoundaryConnecting (k : ℕ) : HB x d n hn k →ₗ[ℂ] Hc x d n hn (k+1) := by
  let A := actualNativeCollarData x d n hn
  exact (delta x d n hn k).comp (boundaryGermH x d n hn A (r := A.time/2)
    (by linarith [A.time_pos]) (half_pos A.time_pos) k)

theorem actualSC08_exact_connecting (k : ℕ) :
    (zeroExtendH x d n hn (k+1)).comp (originalCompactBoundaryConnecting x d n hn k) =
      actualRelativeBoundaryConnecting x d n hn k := by
  let A := actualNativeCollarData x d n hn
  exact SC08_exact_connecting_on_original_collar x d n hn A (r := A.time/2)
    (by linarith [A.time_pos]) (half_pos A.time_pos) k

#print axioms SC08_exact_connecting_on_original_collar
#print axioms actualSC08_exact_connecting
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
