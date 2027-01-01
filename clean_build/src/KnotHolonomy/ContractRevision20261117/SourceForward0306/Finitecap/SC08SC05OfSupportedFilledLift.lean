import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08SC05ConnectingRepresentative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ZeroExtensionCohomology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC05 SC07
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Vr" => (fun j : ℕ => (Erel x d n hn j : Type))
local notation "Vc" => (fun j : ℕ => (OmegaC x d n hn j : Type))
local instance sc08SuppConnRG : ∀ j, AddCommGroup (Vr j) := SC01.relativeGroups x d n hn
local instance sc08SuppConnRM : ∀ j, Module ℂ (Vr j) := SC01.relativeMods x d n hn
local instance sc08SuppConnCG : ∀ j, AddCommGroup (Vc j) := SC01.compactGroups x d n hn
local instance sc08SuppConnCM : ∀ j, Module ℂ (Vc j) := SC01.compactModules x d n hn
local notation "Vo" => (fun j : ℕ => (OmegaO x d n hn j : Type))
local instance sc08SuppConnOG : ∀ j, AddCommGroup (Vo j) := SC01.ordinaryGroups x d n hn
local instance sc08SuppConnOM : ∀ j, Module ℂ (Vo j) := SC01.ordinaryModules x d n hn
local instance sc08SuppConnHRG : ∀ j, AddCommGroup (R x d n hn j) := fun _ => inferInstance
local instance sc08SuppConnHRM : ∀ j, Module ℂ (R x d n hn j) := fun _ => inferInstance
local notation "df" => (dFilled x d n hn)
local notation "dc" => (dCompact x d n hn)
local notation "dr" => (dRel x d n hn)
local notation "hc" => (dCompact_sq x d n hn)
local notation "hr" => (dRel_sq x d n hn)

def plainFilledEligible (k : ℕ) (a : OmegaF x d n hn k)
    (h : supportedInside x d n hn (k+1) (df k a)) : eligible x d n hn k :=
  ⟨filledInteriorRestriction x d n hn k a, by
    have he := LinearMap.congr_fun (filledInteriorRestriction_chain x d n hn k) a
    change dOrdinary x d n hn k (filledInteriorRestriction x d n hn k a) =
      filledInteriorRestriction x d n hn (k+1) (df k a) at he
    change dOrdinary x d n hn k (filledInteriorRestriction x d n hn k a) ∈ OmegaC x d n hn (k+1)
    exact he.symm ▸ restrict_supported_compact x d n hn (k+1) (df k a) h⟩

def filledRelativeDerivativeClass (k : ℕ) (a : OmegaF x d n hn k)
    (h : supportedInside x d n hn (k+1) (df k a)) : HRel x d n hn (k+1) :=
  (Boundaries (V := Vr) dr hr (k+1)).mkQ
    ⟨supportedToRelative x d n hn (k+1) ⟨df k a,h⟩,
      Subtype.ext (LinearMap.congr_fun (dFilled_sq x d n hn k) a)⟩

theorem SC05_delta_filledLift_through_Z (k : ℕ) (a : OmegaF x d n hn k)
    (h : supportedInside x d n hn (k+1) (df k a)) :
    zeroExtendH x d n hn (k+1)
      (delta x d n hn k ((Boundaries (V:=R x d n hn) (dR x d n hn) (dR_sq x d n hn) k).mkQ
        (liftedCycle x d n hn k (plainFilledEligible x d n hn k a h)))) =
      filledRelativeDerivativeClass x d n hn k a h := by
  rw [delta_actual_representative]
  apply congrArg ((Boundaries (V := Vr) dr hr (k+1)).mkQ)
  apply Subtype.ext
  let t : filledCompact x d n hn (k+1) := ⟨df k a,h⟩
  let v := plainFilledEligible x d n hn k a h
  have he : liftDerivative x d n hn k v = restrictSupported x d n hn (k+1) t := by
    apply Subtype.ext
    exact LinearMap.congr_fun (filledInteriorRestriction_chain x d n hn k) a
  have hz := congrArg (zeroExtendRelative x d n hn (k+1)) he
  exact hz.trans (congrArg (supportedToRelative x d n hn (k+1))
    (zeroExtend_restrictSupported x d n hn (k+1) t))

#print axioms plainFilledEligible
#print axioms filledRelativeDerivativeClass
#print axioms SC05_delta_filledLift_through_Z
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
