import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualGlobalBoundaryStokes
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualCompactTraceComparison
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel
open SC09 SC01 SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "AF" => OmegaF x d n hn 4
local notation "AB" => OmegaB x d n hn 3
local notation "AC" => actualCompactNativeTopForms x d n hn

abbrev SC09FilledTraceMap : Type := AF →ₗ[ℂ] ℂ
abbrev SC09BoundaryTraceMap : Type := AB →ₗ[ℂ] ℂ

def SC09StokesLaw (TF : SC09FilledTraceMap x d n hn) (TB : SC09BoundaryTraceMap x d n hn) : Prop :=
  ∀ β : OmegaF x d n hn 3, TF (dFilled x d n hn 3 β) = TB (tangentialTrace x d n hn 3 β)

def SC09SupportedTraceLaw (TF : SC09FilledTraceMap x d n hn) : Prop :=
  ∀ (A : AF) (a : AC), filledInteriorRestriction x d n hn 4 A = a.val →
    ∀ K : Set Fc, IsCompact K → K ⊆ (capInteriorOpen x d n hn : Set Fc) →
      (∀ y ∉ K, A.val y = 0) → TF A = (actualSC02 x d n hn).Tplus a

def SC09TraceCertificate : Prop :=
  SC09StokesLaw x d n hn (actualTF x d n hn) (actualTB x d n hn) ∧
    SC09SupportedTraceLaw x d n hn (actualTF x d n hn)

set_option backward.isDefEq.respectTransparency true in
structure SC09Data (certificate : Prop := SC09TraceCertificate x d n hn) : Type where
  verified : certificate

namespace SC09Data
variable {x d n hn}

def TF (_ : SC09Data x d n hn) : SC09FilledTraceMap x d n hn := actualTF x d n hn
def TB (_ : SC09Data x d n hn) : SC09BoundaryTraceMap x d n hn := actualTB x d n hn

theorem TF_exact (H : SC09Data x d n hn) : SC09Data.TF H = actualTF x d n hn := rfl
theorem TB_exact (H : SC09Data x d n hn) : SC09Data.TB H = actualTB x d n hn := rfl

theorem stokes (H : SC09Data x d n hn) : SC09StokesLaw x d n hn (SC09Data.TF H) (SC09Data.TB H) :=
  (show SC09TraceCertificate x d n hn from H.verified).1

theorem supportedTrace (H : SC09Data x d n hn) : SC09SupportedTraceLaw x d n hn (SC09Data.TF H) :=
  (show SC09TraceCertificate x d n hn from H.verified).2
end SC09Data

def actualSC09 : SC09Data x d n hn :=
  ⟨⟨actualGlobalBoundaryStokes x d n hn,actualTF_eq_Tplus_of_supported_extension x d n hn⟩⟩

#print axioms SC09Data.stokes
#print axioms SC09Data.supportedTrace
#print axioms actualSC09
end KnotHolonomy.ContractRevision20261117.SourceForward0306
