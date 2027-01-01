import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01P028Completion
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12PhysicalPairing
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12KroneckerReadback

/-! The original DG01 pairing square, with the physical PD12 pairing and
the literal first-copy extension. No injectivity of first-copy homology
is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem original_extension_pairing
    (A B : (dualQ (actualCapPair x d n hn)).homology 2) :
    kroneckerH2 (awQChains (doubleTop x d n hn))
      ((PD12.originalDoubleAbsoluteValue x d n hn).hom
        ((extendRationalH2 x d n hn).hom B))
      (Absolute.capH24 (doubleTop x d n hn)
        ((extendRationalH2 x d n hn).hom A)
        (PD11.originalDoubleFundamentalClass x d n hn)) =
      (PD12.originalPhysicalCupPairing x d n hn A B : ℂ) := by
  rw [DG01P028.original_extension_physical_duality, actualKronecker_natural]
  have he := ConcreteCategory.congr_hom
    (DG01P028.original_coefficient_extension_restriction x d n hn) B
  change (restrictionH2 x d n hn).hom
      ((PD12.originalDoubleAbsoluteValue x d n hn).hom
        ((extendRationalH2 x d n hn).hom B)) =
    (forgetCapH2 x d n hn).hom ((PD12.originalCapRelativeValue x d n hn).hom B) at he
  change kroneckerH2 (awQChains (capTop x d n))
    ((restrictionH2 x d n hn).hom
      ((PD12.originalDoubleAbsoluteValue x d n hn).hom
        ((extendRationalH2 x d n hn).hom B)))
    (PD11.originalPhysicalDuality x d n hn A) = _
  rw [he]
  have hf := ConcreteCategory.congr_hom
    (PD12.originalValueHomologyMap_natural (forgetChain (actualCapPair x d n hn)) 2) B
  change (PD12.originalValueHomologyMap (awQChains (capTop x d n)) 2).hom
      ((HomologicalComplex.homologyMap (forgetQ (actualCapPair x d n hn)) 2).hom B) =
    (forgetCapH2 x d n hn).hom ((PD12.originalCapRelativeValue x d n hn).hom B) at hf
  rw [← hf, PD12.originalKronecker_rationalUCT]
  rfl

/-- The rational identity is retained before the literal coefficient cast. -/
theorem original_extension_pairing_rational
    (A B : (dualQ (actualCapPair x d n hn)).homology 2) :
    PD09.rationalUCT (awQChains (doubleTop x d n hn)) 2
      ((extendRationalH2 x d n hn).hom B)
      (Absolute.capH24 (doubleTop x d n hn)
        ((extendRationalH2 x d n hn).hom A)
        (PD11.originalDoubleFundamentalClass x d n hn)) =
      PD12.originalPhysicalCupPairing x d n hn A B := by
  apply (Rat.cast_injective (α := ℂ))
  rw [← PD12.originalKronecker_rationalUCT]
  exact original_extension_pairing x d n hn A B

/-- The same physical pairing after taking the actual PD11 cap preimages
of two original membrane homology classes. -/
theorem original_membrane_cap_inverse_pairing
    (U V : (awQChains (capTop x d n)).homology 2) :
    kroneckerH2 (awQChains (doubleTop x d n hn))
      ((PD12.originalDoubleAbsoluteValue x d n hn).hom
        ((extendRationalH2 x d n hn).hom ((PD11.originalPhysicalDuality x d n hn).symm V)))
      ((HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom U) =
      (PD12.originalPhysicalCupPairing x d n hn
        ((PD11.originalPhysicalDuality x d n hn).symm U)
        ((PD11.originalPhysicalDuality x d n hn).symm V) : ℂ) := by
  have h := original_extension_pairing x d n hn
    ((PD11.originalPhysicalDuality x d n hn).symm U)
    ((PD11.originalPhysicalDuality x d n hn).symm V)
  rw [DG01P028.original_extension_physical_duality, LinearEquiv.apply_symm_apply] at h
  exact h

#print axioms original_extension_pairing
#print axioms original_extension_pairing_rational
#print axioms original_membrane_cap_inverse_pairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG01
