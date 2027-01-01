import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08RelativeConnectingDescent
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06OriginalFilledExtension
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC06 GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Vb" => (fun j : ℕ => (OmegaB x d n hn j : Type))
local notation "Vf" => (fun j : ℕ => (OmegaF x d n hn j : Type))
local instance sc08ARBG : ∀ j, AddCommGroup (Vb j) := SC01.boundaryGroups x d n hn
local instance sc08ARBM : ∀ j, Module ℂ (Vb j) := SC01.boundaryMods x d n hn
local instance sc08ARFG : ∀ j, AddCommGroup (Vf j) := SC01.filledGroups x d n hn
local instance sc08ARFM : ∀ j, Module ℂ (Vf j) := SC01.filledMods x d n hn
local notation "Vr" => (fun j : ℕ => (Erel x d n hn j : Type))
local instance sc08ARRG : ∀ j, AddCommGroup (Vr j) := SC01.relativeGroups x d n hn
local instance sc08ARRM : ∀ j, Module ℂ (Vr j) := SC01.relativeMods x d n hn
local notation "T" => (tangentialTrace x d n hn)
local notation "db" => (dBoundary x d n hn)
local notation "hb" => (dBoundary_sq x d n hn)
local notation "Cb" => (Cycles (V:=Vb) db)
local notation "Bb" => (Boundaries (V:=Vb) db hb)

theorem someActualFilledBoundarySection :
    ∃ L : ∀ k, OmegaB x d n hn k →ₗ[ℂ] OmegaF x d n hn k,
      ∀ (k : ℕ) (a : OmegaB x d n hn k), T k (L k a) = a := by
  let A := actualNativeCollarData x d n hn
  obtain ⟨L,hL⟩ := originalFilledSection_exists x d n hn A
    (r:=A.time/2) (by linarith [A.time_pos]) (half_pos A.time_pos)
  exact ⟨L,fun k a => LinearMap.congr_fun (hL k) a⟩

def actualFilledBoundarySection : ∀ k, OmegaB x d n hn k →ₗ[ℂ] OmegaF x d n hn k :=
  Classical.choose (someActualFilledBoundarySection x d n hn)

theorem actualFilledBoundarySection_exact (k : ℕ) (β : OmegaB x d n hn k) :
    T k (actualFilledBoundarySection x d n hn k β) = β :=
  Classical.choose_spec (someActualFilledBoundarySection x d n hn) k β

def actualRelativeBoundaryConnecting (k : ℕ) : HB x d n hn k →ₗ[ℂ] HRel x d n hn (k+1) :=
  relativeConnectingFromLift x d n hn (actualFilledBoundarySection x d n hn)
    (actualFilledBoundarySection_exact x d n hn) k

/-- An arbitrary actual filled lift of this same closed trace yields the
same relative class, including the genuine lift used by the compact arm. -/
theorem actualRelativeBoundaryConnecting_readback (k : ℕ) (β : Cb k) (a : OmegaF x d n hn k)
    (h : T k a = β.val) :
    actualRelativeBoundaryConnecting x d n hn k ((Bb k).mkQ β) =
    relativeDerivativeClass x d n hn k a ((congrArg (db k) h).trans β.property) := by
  let L := actualFilledBoundarySection x d n hn
  let hL := actualFilledBoundarySection_exact x d n hn
  exact (relativeConnectingFromLift_mk x d n hn L hL k β).trans
    (relativeDerivativeClass_independent x d n hn k (L k β.val) a
      (lift_has_closed_trace x d n hn L hL k β) ((congrArg (db k) h).trans β.property)
      ((hL k β.val).trans h.symm))

#print axioms actualRelativeBoundaryConnecting
#print axioms actualRelativeBoundaryConnecting_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
