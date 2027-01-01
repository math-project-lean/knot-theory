import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualChainPackage
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC07
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "Vc" => (fun k : ℕ => (OmegaC x d n hn k : Type))
local instance sc08RFcG : ∀ k, AddCommGroup (Vc k) := SC01.compactGroups x d n hn
local instance sc08RFcM : ∀ k, Module ℂ (Vc k) := SC01.compactModules x d n hn
local notation "Vr" => (fun k : ℕ => (Erel x d n hn k : Type))
local instance sc08RFrG : ∀ k, AddCommGroup (Vr k) := SC01.relativeGroups x d n hn
local instance sc08RFrM : ∀ k, Module ℂ (Vr k) := SC01.relativeMods x d n hn
local notation "Vo" => (fun k : ℕ => (OmegaO x d n hn k : Type))
local instance sc08RFoG : ∀ k, AddCommGroup (Vo k) := SC01.ordinaryGroups x d n hn
local instance sc08RFoM : ∀ k, Module ℂ (Vo k) := SC01.ordinaryModules x d n hn
local notation "Vf" => (fun k : ℕ => (OmegaF x d n hn k : Type))
local instance sc08RFfG : ∀ k, AddCommGroup (Vf k) := SC01.filledGroups x d n hn
local instance sc08RFfM : ∀ k, Module ℂ (Vf k) := SC01.filledMods x d n hn

/-- Literal SC01 compact forget is the same original ordinary class obtained by
SC07 restriction of the filled forget of the relative class. -/
theorem regularizeH_forget_square_inverse (k : ℕ) (a : HRel x d n hn k) :
    compactForgetH x d n hn k (regularizeH x d n hn k a) =
      ((sc07Data x d n hn).equivalence k) (forgetRelative x d n hn k a) := by
  have hx := LinearMap.congr_fun (zeroExtendH_forget_square x d n hn k) (regularizeH x d n hn k a)
  have hs := zeroExtendH_regularizeH x d n hn k a
  exact hx.symm.trans (congrArg (fun b : HRel x d n hn k =>
    ((sc07Data x d n hn).equivalence k) (forgetRelative x d n hn k b)) hs)

#print axioms regularizeH_forget_square_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
