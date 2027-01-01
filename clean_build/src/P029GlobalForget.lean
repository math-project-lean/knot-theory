import P029GlobalMaps

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16384
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Compatibility
open SC01 SC20Actual P022Homological P029Global
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance : ∀q,AddCommGroup (OmegaF x d n hn q) := filledGroups x d n hn
local instance : ∀q,Module ℂ (OmegaF x d n hn q) := filledMods x d n hn
local instance : ∀q,AddCommGroup (Erel x d n hn q) := relativeGroups x d n hn
local instance : ∀q,Module ℂ (Erel x d n hn q) := relativeMods x d n hn

/-- Forgetting the relative cochain is precomposition with the very same
native quotient of the actual smooth boundary pair. -/
def relativeForgetCochain (q : ℕ) :
    ((AD06.relativeAdmissible x d n hn).X q ⟶ complexCoeff) →ₗ[ℂ]
      ((AD06.absoluteAdmissible x d n hn).X q ⟶ complexCoeff) :=
  coefficientPrecompose ℂ complexCoeff
    (((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f q)

theorem relativeForgetCochain_chain (q : ℕ) :
    (absoluteDifferential x d n hn q).comp (relativeForgetCochain x d n hn q) =
      (relativeForgetCochain x d n hn (q+1)).comp (relativeDifferential x d n hn q) := by
  apply LinearMap.ext
  intro a
  apply ModuleCat.hom_ext
  ext z
  have h := ConcreteCategory.congr_hom
    (((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).comm (q+1) q) z
  exact congrArg a.hom h.symm

theorem relativeIntegration_forget (q : ℕ) (a : Erel x d n hn q) :
    relativeForgetCochain x d n hn q (relativeIntegralLinear x d n hn q a) =
      absoluteIntegralLinear x d n hn q a.val :=
  SC22.relativeIntegration_forget x d n hn q a

def relativeForgetH (q : ℕ) : RelativeCohomology x d n hn q →ₗ[ℂ] AbsoluteCohomology x d n hn q :=
  inducedCohomologyMap (relativeDifferential x d n hn) (absoluteDifferential x d n hn)
    (relativeDifferential_sq x d n hn) (absoluteDifferential_sq x d n hn)
    (relativeForgetCochain x d n hn) (relativeForgetCochain_chain x d n hn) q

/-- The actual source forget map commutes with the actual SC22 integration
on the fixed SC01 quotient, before the AD06 ordinary comparison is applied. -/
theorem relativeIntegrationH_forget (q : ℕ) (a : HRel x d n hn q) :
    relativeForgetH x d n hn q (relativeIntegrationH x d n hn q a) =
      absoluteIntegrationH x d n hn q (forgetRelative x d n hn q a) := by
  refine Quotient.inductionOn' a ?_
  intro z
  change (Boundaries (absoluteDifferential x d n hn) (absoluteDifferential_sq x d n hn) q).mkQ
      ⟨relativeForgetCochain x d n hn q (relativeIntegralLinear x d n hn q z.val),_⟩ =
    (Boundaries (absoluteDifferential x d n hn) (absoluteDifferential_sq x d n hn) q).mkQ
      ⟨absoluteIntegralLinear x d n hn q z.val.val,_⟩
  congr 1
  exact Subtype.ext (relativeIntegration_forget x d n hn q z.val)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Compatibility
