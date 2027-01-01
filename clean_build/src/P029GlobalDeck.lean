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

/-- The unchanged geometric positive deck map acts contravariantly on
actual admissible absolute chains with the original rational coefficients. -/
def absolutePositiveCochain (q : ℕ) :
    Module.End ℂ ((AD06.absoluteAdmissible x d n hn).X q ⟶ complexCoeff) :=
  coefficientPrecompose ℂ complexCoeff
    ((SSet.chainComplexMap (SC22Deck.positiveSmoothMap x d n hn) rationalCoeff).f q)

def relativePositiveCochain (q : ℕ) :
    Module.End ℂ ((AD06.relativeAdmissible x d n hn).X q ⟶ complexCoeff) :=
  coefficientPrecompose ℂ complexCoeff ((SC22.positiveRelativeChainMap x d n hn).f q)

theorem absolutePositiveCochain_chain (q : ℕ) :
    (absoluteDifferential x d n hn q).comp (absolutePositiveCochain x d n hn q) =
      (absolutePositiveCochain x d n hn (q+1)).comp (absoluteDifferential x d n hn q) := by
  apply LinearMap.ext
  intro a
  apply ModuleCat.hom_ext
  ext z
  have h := ConcreteCategory.congr_hom
    ((SSet.chainComplexMap (SC22Deck.positiveSmoothMap x d n hn) rationalCoeff).comm (q+1) q) z
  exact congrArg a.hom h.symm

theorem relativePositiveCochain_chain (q : ℕ) :
    (relativeDifferential x d n hn q).comp (relativePositiveCochain x d n hn q) =
      (relativePositiveCochain x d n hn (q+1)).comp (relativeDifferential x d n hn q) := by
  apply LinearMap.ext
  intro a
  apply ModuleCat.hom_ext
  ext z
  have h := ConcreteCategory.congr_hom ((SC22.positiveRelativeChainMap x d n hn).comm (q+1) q) z
  exact congrArg a.hom h.symm

theorem relativePositiveForm_chain (q : ℕ) :
    (dRel x d n hn q).comp (SC22Deck.positiveRelativePullback x d n hn q) =
      (SC22Deck.positiveRelativePullback x d n hn (q+1)).comp (dRel x d n hn q) :=
  LinearMap.ext (SC22Deck.positiveRelativePullback_d x d n hn q)

def absolutePositiveH (q : ℕ) : Module.End ℂ (AbsoluteCohomology x d n hn q) :=
  inducedCohomologyMap (absoluteDifferential x d n hn) (absoluteDifferential x d n hn)
    (absoluteDifferential_sq x d n hn) (absoluteDifferential_sq x d n hn)
    (absolutePositiveCochain x d n hn) (absolutePositiveCochain_chain x d n hn) q

def relativePositiveH (q : ℕ) : Module.End ℂ (RelativeCohomology x d n hn q) :=
  inducedCohomologyMap (relativeDifferential x d n hn) (relativeDifferential x d n hn)
    (relativeDifferential_sq x d n hn) (relativeDifferential_sq x d n hn)
    (relativePositiveCochain x d n hn) (relativePositiveCochain_chain x d n hn) q

def absolutePositiveFormH (q : ℕ) : Module.End ℂ (HF x d n hn q) :=
  inducedCohomologyMap (dFilled x d n hn) (dFilled x d n hn)
    (dFilled_sq x d n hn) (dFilled_sq x d n hn)
    (SC22Deck.positiveFilledPullback x d n hn) (SC22Deck.positiveFilledPullback_d x d n hn) q

def relativePositiveFormH (q : ℕ) : Module.End ℂ (HRel x d n hn q) :=
  inducedCohomologyMap (dRel x d n hn) (dRel x d n hn)
    (dRel_sq x d n hn) (dRel_sq x d n hn)
    (SC22Deck.positiveRelativePullback x d n hn) (relativePositiveForm_chain x d n hn) q

theorem absoluteIntegrationH_positive (q : ℕ) (a : HF x d n hn q) :
    absoluteIntegrationH x d n hn q (absolutePositiveFormH x d n hn q a) =
      absolutePositiveH x d n hn q (absoluteIntegrationH x d n hn q a) := by
  refine Quotient.inductionOn' a ?_
  intro z
  change (Boundaries (absoluteDifferential x d n hn) (absoluteDifferential_sq x d n hn) q).mkQ
      ⟨absoluteIntegralLinear x d n hn q (SC22Deck.positiveFilledPullback x d n hn q z.val),_⟩ =
    (Boundaries (absoluteDifferential x d n hn) (absoluteDifferential_sq x d n hn) q).mkQ
      ⟨absolutePositiveCochain x d n hn q (absoluteIntegralLinear x d n hn q z.val),_⟩
  congr 1
  exact Subtype.ext (SC22.absoluteIntegration_positiveDeck x d n hn q z.val)

theorem relativeIntegrationH_positive (q : ℕ) (a : HRel x d n hn q) :
    relativeIntegrationH x d n hn q (relativePositiveFormH x d n hn q a) =
      relativePositiveH x d n hn q (relativeIntegrationH x d n hn q a) := by
  refine Quotient.inductionOn' a ?_
  intro z
  change (Boundaries (relativeDifferential x d n hn) (relativeDifferential_sq x d n hn) q).mkQ
      ⟨relativeIntegralLinear x d n hn q (SC22Deck.positiveRelativePullback x d n hn q z.val),_⟩ =
    (Boundaries (relativeDifferential x d n hn) (relativeDifferential_sq x d n hn) q).mkQ
      ⟨relativePositiveCochain x d n hn q (relativeIntegralLinear x d n hn q z.val),_⟩
  congr 1
  exact Subtype.ext (SC22.relativeIntegration_positiveDeck x d n hn q z.val)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Compatibility
