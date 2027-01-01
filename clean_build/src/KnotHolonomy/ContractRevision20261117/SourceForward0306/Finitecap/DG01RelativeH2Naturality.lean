import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01RelativeCochainRestriction

/-!
Naturality of relative-to-absolute forgetting, now on the actual degree-two
cohomology objects. This is not the assertion of an inverse to restriction.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

abbrev capH2 := TopCat.singularCohomology coeff ℚ values (capTop x d n) 2
abbrev doubleH2 := TopCat.singularCohomology coeff ℚ values (doubleTop x d n hn) 2

def forgetCapH2 : capRelativeH2 x d n hn ⟶ capH2 x d n :=
  TopPair.singularCohomologyπ (actualCapPair x d n hn) coeff ℚ values 2

def forgetDoubleH2 : doubleRelativeH2 x d n hn ⟶ doubleH2 x d n hn :=
  TopPair.singularCohomologyπ (actualDoublePair x d n hn) coeff ℚ values 2

def restrictionH2 : doubleH2 x d n hn ⟶ capH2 x d n :=
  TopCat.singularCohomologyMap (firstCopyTop x d n hn) 2

theorem relative_H2_forgetting_square :
    restrictionRelativeH2 x d n hn ≫ forgetCapH2 x d n hn =
      forgetDoubleH2 x d n hn ≫ restrictionH2 x d n hn := by
  exact (TopPair.singularCohomologyπ_naturality (actualFirstCopyPair x d n hn) 2).symm

#print axioms relative_H2_forgetting_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
