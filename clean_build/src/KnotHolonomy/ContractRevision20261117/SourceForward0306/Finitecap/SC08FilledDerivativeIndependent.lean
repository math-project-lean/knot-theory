import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08SC05OfSupportedFilledLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 180000
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Vr" => (fun j : ℕ => (Erel x d n hn j : Type))
local instance sc08IndRG : ∀ j, AddCommGroup (Vr j) := SC01.relativeGroups x d n hn
local instance sc08IndRM : ∀ j, Module ℂ (Vr j) := SC01.relativeMods x d n hn
local notation "Vf" => (fun j : ℕ => (OmegaF x d n hn j : Type))
local instance sc08IndFG : ∀ j, AddCommGroup (Vf j) := SC01.filledGroups x d n hn
local instance sc08IndFM : ∀ j, Module ℂ (Vf j) := SC01.filledMods x d n hn
local notation "df" => (dFilled x d n hn)
local notation "dr" => (dRel x d n hn)
local notation "hr" => (dRel_sq x d n hn)

def relativeDerivativeCycle (k : ℕ) (a : OmegaF x d n hn k)
    (h : dBoundary x d n hn k (tangentialTrace x d n hn k a) = 0) : Cycles (V:=Vr) dr (k+1) :=
  ⟨derivativeRelativeLift x d n hn k a h,Subtype.ext (LinearMap.congr_fun (dFilled_sq x d n hn k) a)⟩

def relativeDerivativeClass (k : ℕ) (a : OmegaF x d n hn k)
    (h : dBoundary x d n hn k (tangentialTrace x d n hn k a) = 0) : HRel x d n hn (k+1) :=
  (Boundaries (V:=Vr) dr hr (k+1)).mkQ (relativeDerivativeCycle x d n hn k a h)

theorem relativeDerivativeClass_independent (k : ℕ) (a b : OmegaF x d n hn k)
    (ha : dBoundary x d n hn k (tangentialTrace x d n hn k a) = 0)
    (hb : dBoundary x d n hn k (tangentialTrace x d n hn k b) = 0)
    (h : tangentialTrace x d n hn k a = tangentialTrace x d n hn k b) :
    relativeDerivativeClass x d n hn k a ha = relativeDerivativeClass x d n hn k b hb := by
  letI : AddCommGroup (Cycles (V:=Vr) dr (k+1)) := (Cycles (V:=Vr) dr (k+1)).addCommGroup
  unfold relativeDerivativeClass
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  let t : Erel x d n hn k := ⟨a-b,by
    change tangentialTrace x d n hn k (a-b) = 0
    rw [map_sub,h,sub_self]⟩
  refine ⟨t,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact map_sub (df k) a b

theorem supported_derivativeClass_agrees (k : ℕ) (a : OmegaF x d n hn k)
    (h : dBoundary x d n hn k (tangentialTrace x d n hn k a) = 0)
    (hs : supportedInside x d n hn (k+1) (df k a)) :
    relativeDerivativeClass x d n hn k a h = filledRelativeDerivativeClass x d n hn k a hs := rfl

#print axioms relativeDerivativeClass_independent
#print axioms supported_derivativeClass_agrees
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
