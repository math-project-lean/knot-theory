import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08BothChainHomotopies
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ZeroExtensionCohomology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC07
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Vr" => (fun j : ℕ => (Erel x d n hn j : Type))
local notation "Vc" => (fun j : ℕ => (OmegaC x d n hn j : Type))
local instance sc08EqRG : ∀ j, AddCommGroup (Vr j) := SC01.relativeGroups x d n hn
local instance sc08EqRM : ∀ j, Module ℂ (Vr j) := SC01.relativeMods x d n hn
local instance sc08EqCG : ∀ j, AddCommGroup (Vc j) := SC01.compactGroups x d n hn
local instance sc08EqCM : ∀ j, Module ℂ (Vc j) := SC01.compactModules x d n hn
local notation "dc" => (dCompact x d n hn)
local notation "dr" => (dRel x d n hn)
local notation "hc" => (dCompact_sq x d n hn)
local notation "hr" => (dRel_sq x d n hn)

def actualCompactRelativeEquivalence (k : ℕ) : Hc x d n hn k ≃ₗ[ℂ] HRel x d n hn k :=
  quotientEquiv (V := Vc) (W := Vr) dc dr hc hr
    (zeroExtendRelative x d n hn) (regularizeCompact x d n hn)
    (zeroExtendRelative_chain x d n hn) (regularizeCompact_chain x d n hn)
    (actualRZPrism x d n hn) (actualZrPrism x d n hn) k

theorem actualCompactRelativeEquivalence_forward (k : ℕ) :
    (actualCompactRelativeEquivalence x d n hn k).toLinearMap = zeroExtendH x d n hn k := rfl

theorem actualCompactRelativeEquivalence_inverse (k : ℕ) :
    (actualCompactRelativeEquivalence x d n hn k).symm.toLinearMap = regularizeH x d n hn k := rfl

theorem regularizeH_zeroExtendH (k : ℕ) (a : Hc x d n hn k) :
    regularizeH x d n hn k (zeroExtendH x d n hn k a) = a :=
  (actualCompactRelativeEquivalence x d n hn k).symm_apply_apply a

theorem zeroExtendH_regularizeH (k : ℕ) (a : HRel x d n hn k) :
    zeroExtendH x d n hn k (regularizeH x d n hn k a) = a :=
  (actualCompactRelativeEquivalence x d n hn k).apply_symm_apply a

#print axioms actualCompactRelativeEquivalence
#print axioms actualCompactRelativeEquivalence_forward
#print axioms actualCompactRelativeEquivalence_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
