import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01RationalExtensionPairing
noncomputable section
set_option autoImplicit false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
/-- Observational form of first-copy cap comparison: for an arbitrary absolute
double four-class and two relative cap classes (rational and complex-valued), the mixed
pairing agrees after extension. No injectivity of absolute H2 enters. -/
theorem actual_excised_mixed_evaluation (a : (dualQ (actualCapPair x d n hn)).homology 2)
    (b : capRelativeH2 x d n hn) (Z : (awQChains (doubleTop x d n hn)).homology 4) :
    kroneckerH2 (awQChains (doubleTop x d n hn)) ((capExtensionH2 x d n hn).hom b)
      (Absolute.capH24 (doubleTop x d n hn) ((extendRationalH2 x d n hn).hom a) Z) =
    kroneckerH2 (awQChains (capTop x d n)) ((forgetCapH2 x d n hn).hom b)
      (capH24 (actualCapPair x d n hn) a ((exciseH4 x d n hn).hom Z)) := by
  let B := (capExtensionH2 x d n hn).hom b
  let z := capH24 (actualCapPair x d n hn) a ((exciseH4 x d n hn).hom Z)
  have H := actualKronecker_natural (firstCopyChain x d n hn) B z
  have h1 := congrArg (kroneckerH2 (awQChains (doubleTop x d n hn)) B)
    (original_extended_abs_cap x d n hn a Z)
  have h := ConcreteCategory.congr_hom (capExtensionH2_restrict x d n hn) b
  change (restrictionH2 x d n hn).hom ((capExtensionH2 x d n hn).hom b) = (forgetCapH2 x d n hn).hom b at h
  exact h1.trans (H.trans (congrArg (fun β => kroneckerH2 (awQChains (capTop x d n)) β z) h))
#print axioms actual_excised_mixed_evaluation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
