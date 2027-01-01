import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01P028ActualReceiver
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11ForgetSupport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12ValueNaturality

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01P028
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap PD07Reentry1056

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- Coefficients commute with the literal original first-copy extension
and its restriction, so the singular rational and complex-valued receivers
refer to the same original i, e, and j. -/
theorem original_coefficient_extension_restriction :
    extendRationalH2 x d n hn ≫ PD12.originalDoubleAbsoluteValue x d n hn ≫
        restrictionH2 x d n hn =
      PD12.originalCapRelativeValue x d n hn ≫ forgetCapH2 x d n hn := by
  rw [← Category.assoc,PD12.originalExtensionValueSquare,Category.assoc,
    capExtensionH2_restrict]

abbrev originalInteriorValue :=
  PD12.originalValueHomologyMap (awQChains (TopCat.of (PD11.OriginalInterior x d n hn))) 2

/-- Actual complex-valued first-copy restriction of J, read through the
NEW rational singular collar/forget square and the literal coefficient map. -/
theorem original_value_collar_forget
    (z : compactSupportCohomology (TopCat.of (PD11.OriginalInterior x d n hn)) coeff 2) :
    (TopCat.singularCohomologyMap (R := coeff) (k := ℚ) (M := values)
      (TopCat.ofHom (PD11.originalInteriorInclusion x d n hn)) 2).hom
      ((forgetCapH2 x d n hn).hom
        ((PD12.originalCapRelativeValue x d n hn).hom
          (PD11.originalCollarExcision x d n hn 2 z))) =
      (originalInteriorValue x d n hn).hom (PD11.originalCompactForget x d n hn 2 z) := by
  let A := PD11.originalCollarExcision x d n hn 2 z
  have hf := PD12.originalValueHomologyMap_natural (forgetChain (actualCapPair x d n hn)) 2
  have hi := PD12.originalValueHomologyMap_natural
    (qPush (TopCat.ofHom (PD11.originalInteriorInclusion x d n hn))) 2
  have hforget := ConcreteCategory.congr_hom hf A
  have hinclusion := ConcreteCategory.congr_hom hi
    (((actualCapPair x d n hn).singularCohomologyπ coeff ℚ coeff 2).hom A)
  change (PD12.originalValueHomologyMap (awQChains (capTop x d n)) 2).hom
      (((actualCapPair x d n hn).singularCohomologyπ coeff ℚ coeff 2).hom A) =
    (forgetCapH2 x d n hn).hom ((PD12.originalCapRelativeValue x d n hn).hom A) at hforget
  change (originalInteriorValue x d n hn).hom
      ((TopCat.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff)
        (TopCat.ofHom (PD11.originalInteriorInclusion x d n hn)) 2).hom
        (((actualCapPair x d n hn).singularCohomologyπ coeff ℚ coeff 2).hom A)) =
    (TopCat.singularCohomologyMap (R := coeff) (k := ℚ) (M := values)
      (TopCat.ofHom (PD11.originalInteriorInclusion x d n hn)) 2).hom
      ((PD12.originalValueHomologyMap (awQChains (capTop x d n)) 2).hom
        (((actualCapPair x d n hn).singularCohomologyπ coeff ℚ coeff 2).hom A)) at hinclusion
  rw [← hforget]
  change _ = (originalInteriorValue x d n hn).hom
    (PD11.originalCompactForget x d n hn 2 z)
  exact hinclusion.symm.trans (congrArg (originalInteriorValue x d n hn).hom
    (PD11.originalCollarExcision_forget x d n hn 2 z))

/-- The old original extension is now applied to the new J, and its
restriction is identified with the new literal compact-support forget map. -/
theorem original_extension_collar_forget
    (z : compactSupportCohomology (TopCat.of (PD11.OriginalInterior x d n hn)) coeff 2) :
    (TopCat.singularCohomologyMap (R := coeff) (k := ℚ) (M := values)
      (TopCat.ofHom (PD11.originalInteriorInclusion x d n hn)) 2).hom
      ((restrictionH2 x d n hn).hom
        ((capExtensionH2 x d n hn).hom
          ((PD12.originalCapRelativeValue x d n hn).hom
            (PD11.originalCollarExcision x d n hn 2 z)))) =
      (originalInteriorValue x d n hn).hom (PD11.originalCompactForget x d n hn 2 z) := by
  have h := ConcreteCategory.congr_hom (capExtensionH2_restrict x d n hn)
    ((PD12.originalCapRelativeValue x d n hn).hom
      (PD11.originalCollarExcision x d n hn 2 z))
  change (restrictionH2 x d n hn).hom ((capExtensionH2 x d n hn).hom _) = _ at h
  rw [h]
  exact original_value_collar_forget x d n hn z

/-- The very same extended J class has the physical double-cap readback;
the cap class is the actual excised PD06 class, not a separately chosen generator. -/
theorem original_collar_extension_physical_cap
    (z : compactSupportCohomology (TopCat.of (PD11.OriginalInterior x d n hn)) coeff 2) :
    Absolute.capH24 (doubleTop x d n hn)
      ((extendRationalH2 x d n hn).hom (PD11.originalCollarExcision x d n hn 2 z))
      (PD11.originalDoubleFundamentalClass x d n hn) =
    (HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom
      (capH24 (actualCapPair x d n hn)
        (PD11.originalCollarExcision x d n hn 2 z)
        (PD11.originalRelativeFundamentalClass x d n hn)) := by
  exact original_rational_extension_physical_cap x d n hn
    (PD11.originalCollarExcision x d n hn 2 z)

#print axioms original_coefficient_extension_restriction
#print axioms original_extension_collar_forget
#print axioms original_collar_extension_physical_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01P028
