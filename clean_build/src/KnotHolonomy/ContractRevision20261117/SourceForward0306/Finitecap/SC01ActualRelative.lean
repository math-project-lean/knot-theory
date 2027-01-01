import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01ActualTangential
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "VF" => (fun k : ℕ => (OmegaF x d n hn k : Type))
local notation "VB" => (fun k : ℕ => (OmegaB x d n hn k : Type))
local notation "DF" => dFilled x d n hn
local notation "DB" => dBoundary x d n hn
local notation "tR" => tangentialTrace x d n hn

local instance filledGroups : ∀ k, AddCommGroup (VF k) := fun k => (OmegaF x d n hn k).addCommGroup
local instance filledMods : ∀ k, Module ℂ (VF k) := fun k => (OmegaF x d n hn k).module
local instance boundaryGroups : ∀ k, AddCommGroup (VB k) := fun k => (OmegaB x d n hn k).addCommGroup
local instance boundaryMods : ∀ k, Module ℂ (VB k) := fun k => (OmegaB x d n hn k).module

abbrev Erel (k : ℕ) := Relative (V := VF) (W := VB) tR k
abbrev dRel (k : ℕ) := relativeD (V := VF) (W := VB) DF DB tR (trace_chain x d n hn) k

theorem dRel_underlying (k : ℕ) (a : Erel x d n hn k) :
    (dRel x d n hn k a).val = DF k a.val := rfl

theorem dRel_sq (k : ℕ) :
    (dRel x d n hn (k+1)).comp (dRel x d n hn k) = 0 :=
  relativeD_square (V := VF) (W := VB) DF DB tR (trace_chain x d n hn) (dFilled_sq x d n hn) k

local notation "VR" => (fun k : ℕ => (Erel x d n hn k : Type))
local instance relativeGroups : ∀ k, AddCommGroup (VR k) := fun k => (Erel x d n hn k).addCommGroup
local instance relativeMods : ∀ k, Module ℂ (VR k) := fun k => (Erel x d n hn k).module

abbrev HF (k : ℕ) := Cohomology (V := VF) DF (dFilled_sq x d n hn) k
abbrev HB (k : ℕ) := Cohomology (V := VB) DB (dBoundary_sq x d n hn) k
abbrev HRel (k : ℕ) := Cohomology (V := VR) (dRel x d n hn) (dRel_sq x d n hn) k

def forgetRelative (k : ℕ) : HRel x d n hn k →ₗ[ℂ] HF x d n hn k :=
  relativeForgetH (V := VF) (W := VB) DF DB tR (trace_chain x d n hn) (dFilled_sq x d n hn) k

def traceCohomology (k : ℕ) : HF x d n hn k →ₗ[ℂ] HB x d n hn k :=
  inducedCohomologyMap (V := VF) (W := VB) DF DB (dFilled_sq x d n hn) (dBoundary_sq x d n hn)
    tR (trace_chain x d n hn) k

theorem forgetRelative_mk (k : ℕ) (a : Cycles (V := VR) (dRel x d n hn) k) :
    forgetRelative x d n hn k
      ((Boundaries (V := VR) _ (dRel_sq x d n hn) k).mkQ a) =
    (Boundaries (V := VF) _ (dFilled_sq x d n hn) k).mkQ
      (cycleMap (V := VR) (W := VF) _ _ (fun j => (Erel x d n hn j).subtype)
        (relativeInclusion_cochain (V := VF) (W := VB) DF DB tR (trace_chain x d n hn)) k a) := rfl

#print axioms dRel_underlying
#print axioms forgetRelative_mk
#print axioms traceCohomology
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
