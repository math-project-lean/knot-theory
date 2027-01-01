import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC07 SC08
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "A" => ((actualSC08Data x d n hn).chain)
local notation "ZR" => (dRel x d n hn)
local notation "Vr" => (fun j : ℕ => (Erel x d n hn j : Type))
local instance sc10FromSC08RG : ∀ j, AddCommGroup (Vr j) := SC01.relativeGroups x d n hn
local instance sc10FromSC08RM : ∀ j, Module ℂ (Vr j) := SC01.relativeMods x d n hn

/-- Closed relative input differs from the actual zero-extended compact
regularization by d of the actual relative prism. This is the primitive
used by SC10's Stokes cancellation, before any analytic pairing. -/
theorem closed_input_compact_regularization (k : ℕ) (a : Erel x d n hn (k+1))
    (h : ZR (k+1) a = 0) :
    ∃ p : Erel x d n hn k, p = (A).relative_homotopy.lower k a ∧
      ((A).Z (k+1) ((A).r (k+1) a)).val - a.val = (ZR k p).val := by
  let K := (A).relative_homotopy
  have H := LinearMap.congr_fun (K.degreeSucc k) a
  change (A).Z (k+1) ((A).r (k+1) a) - a =
    ZR k (K.lower k a) + K.lower (k+1) (ZR (k+1) a) at H
  rw [h,map_zero,add_zero] at H
  exact ⟨K.lower k a,rfl,congrArg Subtype.val H⟩

#print axioms closed_input_compact_regularization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
