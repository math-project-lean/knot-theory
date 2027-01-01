import P029SC28FundamentalDeck

/-! The SC25 fundamental class is the original physical class already used
by PD11, PD12 and P029. No second class or normalization is chosen here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 CurrentCoefficients P029SC28.ComplexCap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The original rational relative fundamental class, unchanged. -/
abbrev rationalFundamental := PD11.originalRelativeFundamentalClass x d n hn

/-- The exact original physical complex relative fundamental class. -/
def fundamentalClass : (relC (actualCapPair x d n hn)).homology 4 :=
  P029SC28.Actual.originalFundamental x d n hn

theorem fundamentalClass_original :
    fundamentalClass x d n hn = P029SC28.Actual.originalFundamental x d n hn := rfl

/-- Scalar extension has coefficient one and preserves the original class. -/
theorem fundamentalClass_scalar :
    fundamentalClass x d n hn =
      (PD12.originalRelativeHomologyIso x d n hn 4).hom.hom
        ((1 : ℂ) ⊗ₜ[ℚ] rationalFundamental x d n hn) :=
  P029SC28.Actual.originalFundamental_scalar x d n hn

/-- PD06's original positive cap/double family is consumed directly. -/
theorem originalPositiveFamily : PD06.PhysicalCapAndDouble x d n hn :=
  (PD06.actual.{0}).capAndClosedDouble x d n hn

/-- The positive deck fixes the original rational class in relative homology. -/
theorem rationalFundamental_deck :
    (P029SC28.DoubleDeck.capH x d n hn 4).hom (rationalFundamental x d n hn) =
      rationalFundamental x d n hn :=
  P029SC28.DoubleDeck.originalRelativeFundamental_deck_fixed x d n hn

/-- The same statement after the exact original scalar extension. -/
theorem fundamentalClass_deck :
    (HomologicalComplex.homologyMap (P029SC28.complexPositiveChain x d n hn) 4).hom
      (fundamentalClass x d n hn) = fundamentalClass x d n hn :=
  P029SC28.originalComplexFundamental_deck_fixed x d n hn

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
