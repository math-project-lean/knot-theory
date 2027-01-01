import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualZeroExtension
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualRegularization
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 180000
open Function 
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC07
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Vr" => (fun j : ℕ => (Erel x d n hn j : Type))
local notation "Vc" => (fun j : ℕ => (OmegaC x d n hn j : Type))
local notation "Vf" => (fun j : ℕ => (OmegaF x d n hn j : Type))
local notation "Vo" => (fun j : ℕ => (OmegaO x d n hn j : Type))
local instance sc08ClsRG : ∀ j, AddCommGroup (Vr j) := SC01.relativeGroups x d n hn
local instance sc08ClsRM : ∀ j, Module ℂ (Vr j) := SC01.relativeMods x d n hn
local instance sc08ClsCG : ∀ j, AddCommGroup (Vc j) := SC01.compactGroups x d n hn
local instance sc08ClsCM : ∀ j, Module ℂ (Vc j) := SC01.compactModules x d n hn
local instance sc08ClsFG : ∀ j, AddCommGroup (Vf j) := SC01.filledGroups x d n hn
local instance sc08ClsFM : ∀ j, Module ℂ (Vf j) := SC01.filledMods x d n hn
local instance sc08ClsOG : ∀ j, AddCommGroup (Vo j) := SC01.ordinaryGroups x d n hn
local instance sc08ClsOM : ∀ j, Module ℂ (Vo j) := SC01.ordinaryModules x d n hn
local notation "dc" => (dCompact x d n hn)
local notation "dr" => (dRel x d n hn)
local notation "df" => (dFilled x d n hn)
local notation "do_" => (dOrdinary x d n hn)
local notation "hc" => (dCompact_sq x d n hn)
local notation "hr" => (dRel_sq x d n hn)
local notation "hf" => (dFilled_sq x d n hn)
local notation "ho" => (ordinary_D_squared x d n hn)

def zeroExtendH (k : ℕ) : Hc x d n hn k →ₗ[ℂ] HRel x d n hn k :=
  inducedCohomologyMap (V := Vc) (W := Vr) dc dr hc hr
    (zeroExtendRelative x d n hn) (zeroExtendRelative_chain x d n hn) k

def regularizeH (k : ℕ) : HRel x d n hn k →ₗ[ℂ] Hc x d n hn k :=
  inducedCohomologyMap (V := Vr) (W := Vc) dr dc hr hc
    (regularizeCompact x d n hn) (regularizeCompact_chain x d n hn) k

theorem zeroExtendH_forget_square (k : ℕ) :
    ((sc07Data x d n hn).equivalence k).toLinearMap.comp
      ((forgetRelative x d n hn k).comp (zeroExtendH x d n hn k)) =
    compactForgetH x d n hn k := by
  rw [(sc07Data x d n hn).forward_exact k]
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on (Boundaries (V:=Vc) dc hc k) z ?_
  intro a
  apply congrArg ((Boundaries (V:=Vo) do_ ho k).mkQ)
  apply Subtype.ext
  exact zeroExtend_restrict_ordinary x d n hn k a.val

#print axioms zeroExtendH
#print axioms regularizeH
#print axioms zeroExtendH_forget_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
