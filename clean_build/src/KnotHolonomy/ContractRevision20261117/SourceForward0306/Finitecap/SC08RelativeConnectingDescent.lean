import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08FilledDerivativeIndependent
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08AbstractTraceConnecting
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 230000
set_option synthInstance.maxHeartbeats 35000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Vr" => (fun j : ℕ => (Erel x d n hn j : Type))
local notation "Vb" => (fun j : ℕ => (OmegaB x d n hn j : Type))
local notation "Vf" => (fun j : ℕ => (OmegaF x d n hn j : Type))
local instance sc08RelConnRG : ∀ j, AddCommGroup (Vr j) := SC01.relativeGroups x d n hn
local instance sc08RelConnRM : ∀ j, Module ℂ (Vr j) := SC01.relativeMods x d n hn
local instance sc08RelConnBG : ∀ j, AddCommGroup (Vb j) := SC01.boundaryGroups x d n hn
local instance sc08RelConnBM : ∀ j, Module ℂ (Vb j) := SC01.boundaryMods x d n hn
local instance sc08RelConnFG : ∀ j, AddCommGroup (Vf j) := SC01.filledGroups x d n hn
local instance sc08RelConnFM : ∀ j, Module ℂ (Vf j) := SC01.filledMods x d n hn
local notation "df" => (dFilled x d n hn)
local notation "db" => (dBoundary x d n hn)
local notation "dr" => (dRel x d n hn)
local notation "hb" => (dBoundary_sq x d n hn)
local notation "hr" => (dRel_sq x d n hn)
local notation "T" => (tangentialTrace x d n hn)
local notation "Cb" => (Cycles (V:=Vb) db)
local notation "Bb" => (Boundaries (V:=Vb) db hb)
local notation "Br" => (Boundaries (V:=Vr) dr hr)
variable (L : ∀ k, OmegaB x d n hn k →ₗ[ℂ] OmegaF x d n hn k)
variable (hL : ∀ (k : ℕ) (a : OmegaB x d n hn k), tangentialTrace x d n hn k (L k a) = a)
include hL

theorem lift_has_closed_trace (k : ℕ) (a : Cb k) : db k (T k (L k a.val)) = 0 :=
  (congrArg (db k) (hL k a.val)).trans a.property

def relativeConnectingFromLift (k : ℕ) :=
  traceConnecting (V:=Vf) (W:=Vb) df db (dFilled_sq x d n hn) hb T
    (trace_chain x d n hn) L hL k

theorem relativeConnectingFromLift_mk (k : ℕ) (a : Cb k) :
    relativeConnectingFromLift x d n hn L hL k ((Bb k).mkQ a) =
      relativeDerivativeClass x d n hn k (L k a.val) (lift_has_closed_trace x d n hn L hL k a) :=
  traceConnecting_mk (V:=Vf) (W:=Vb) df db (dFilled_sq x d n hn) hb T
    (trace_chain x d n hn) L hL k a

#print axioms relativeConnectingFromLift_mk
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
