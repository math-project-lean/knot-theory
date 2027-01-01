import P029GlobalComparison
import P029OrdinaryMaps

universe uRaw36

/-! Global original de Rham equivalences, obtained from the actual proved
representative/primitive witnesses. The forward maps are exactly the fixed
SC22 integration maps followed by the original AD06 inverse. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029DeRham
open SC01 SC20Actual P022Homological
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀q, AddCommGroup (OmegaF x d n hn q) := filledGroups x d n hn
local instance : ∀q, Module ℂ (OmegaF x d n hn q) := filledMods x d n hn
local instance : ∀q, AddCommGroup (Erel x d n hn q) := relativeGroups x d n hn
local instance : ∀q, Module ℂ (Erel x d n hn q) := relativeMods x d n hn

/-- Quotient-level absolute equivalence for the actual admissible integral. -/
def absoluteAdmissible (q : ℕ) :
    HF x d n hn q ≃ₗ[ℂ] P029Global.AbsoluteCohomology x d n hn q :=
  P029Bridge.inducedEquiv (dFilled x d n hn) (P029Global.absoluteDifferential x d n hn)
    (dFilled_sq x d n hn) (P029Global.absoluteDifferential_sq x d n hn)
    (P029Global.absoluteIntegralLinear x d n hn) (P029Global.absolute_chain x d n hn)
    (P029Global.absolute_comparison x d n hn raw) q

/-- Quotient-level relative equivalence on exactly the original trace kernel. -/
def relativeAdmissible (q : ℕ) :
    HRel x d n hn q ≃ₗ[ℂ] P029Global.RelativeCohomology x d n hn q :=
  P029Bridge.inducedEquiv (dRel x d n hn) (P029Global.relativeDifferential x d n hn)
    (dRel_sq x d n hn) (P029Global.relativeDifferential_sq x d n hn)
    (P029Global.relativeIntegralLinear x d n hn) (P029Global.relative_chain x d n hn)
    (P029Global.relative_comparison x d n hn raw) q

/-- Global absolute de Rham comparison with the unchanged ordinary complex. -/
def absolute (q : ℕ) : HF x d n hn q ≃ₗ[ℂ]
    (coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn)).homology q :=
  (absoluteAdmissible x d n hn raw q).trans
    ((P029Ordinary.absoluteAdmissibleEquiv x d n hn q).trans
      (AD06.absoluteComplexCohomologyIso x d n hn raw q).symm.toLinearEquiv)

/-- Global relative de Rham comparison with the same original boundary pair. -/
def relative (q : ℕ) : HRel x d n hn q ≃ₗ[ℂ]
    (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn)).homology q :=
  (relativeAdmissible x d n hn raw q).trans
    ((P029Ordinary.relativeAdmissibleEquiv x d n hn q).trans
      (AD06.relativeComplexCohomologyIso x d n hn raw q).symm.toLinearEquiv)

theorem absolute_toLinearMap (q : ℕ) :
    (absolute x d n hn raw q).toLinearMap = P029Ordinary.absoluteH x d n hn raw q := by
  apply LinearMap.ext
  intro a
  rfl

theorem relative_toLinearMap (q : ℕ) :
    (relative x d n hn raw q).toLinearMap = P029Ordinary.relativeH x d n hn raw q := by
  apply LinearMap.ext
  intro a
  rfl

@[simp] theorem absolute_apply (q : ℕ) (a : HF x d n hn q) :
    absolute x d n hn raw q a = P029Ordinary.absoluteH x d n hn raw q a := rfl

@[simp] theorem relative_apply (q : ℕ) (a : HRel x d n hn q) :
    relative x d n hn raw q a = P029Ordinary.relativeH x d n hn raw q a := rfl

theorem absolute_inverse_left (q : ℕ) (a : HF x d n hn q) :
    (absolute x d n hn raw q).symm (P029Ordinary.absoluteH x d n hn raw q a) = a :=
  (absolute x d n hn raw q).symm_apply_apply a

theorem relative_inverse_left (q : ℕ) (a : HRel x d n hn q) :
    (relative x d n hn raw q).symm (P029Ordinary.relativeH x d n hn raw q a) = a :=
  (relative x d n hn raw q).symm_apply_apply a

theorem absolute_inverse_right (q : ℕ)
    (b : (coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn)).homology q) :
    P029Ordinary.absoluteH x d n hn raw q ((absolute x d n hn raw q).symm b) = b :=
  (absolute x d n hn raw q).apply_symm_apply b

theorem relative_inverse_right (q : ℕ)
    (b : (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn)).homology q) :
    P029Ordinary.relativeH x d n hn raw q ((relative x d n hn raw q).symm b) = b :=
  (relative x d n hn raw q).apply_symm_apply b

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029DeRham
