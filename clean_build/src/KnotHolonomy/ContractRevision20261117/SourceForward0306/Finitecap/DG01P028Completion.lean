import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01P028CollarReceiver
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11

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

/-- The literal original extension now consumes the canonical NEW PD11
physical-class identity. The fundamental class is the same retained PD06
double class used throughout PD09, PD10, and PD11. -/
theorem original_extension_physical_duality
    (A : (dualQ (actualCapPair x d n hn)).homology 2) :
    Absolute.capH24 (doubleTop x d n hn)
      ((extendRationalH2 x d n hn).hom A)
      (PD11.originalDoubleFundamentalClass x d n hn) =
    (HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom
      (PD11.originalPhysicalDuality x d n hn A) := by
  rw [PD11.actual.physical_class x d n hn A]
  exact original_rational_extension_physical_cap x d n hn A

/-- The original cap-double extension is compatible with the NEW
canonical D_F/J/h/D_M square, with no extra premise. -/
theorem original_extension_duality_square
    (z : compactSupportCohomology (TopCat.of (PD11.OriginalInterior x d n hn)) coeff 2) :
    Absolute.capH24 (doubleTop x d n hn)
      ((extendRationalH2 x d n hn).hom (PD11.originalCollarExcision x d n hn 2 z))
      (PD11.originalDoubleFundamentalClass x d n hn) =
    (HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom
      ((PD11.originalInteriorHomologyIso x d n hn 2).toLinearEquiv
        (PD10.originalInteriorD2 x d n hn z)) := by
  rw [original_extension_physical_duality,PD11.actual.cap_square x d n hn z]

/-- Actual DG01 completion slice: its original i/e/j maps, the literal
coefficient comparison, the new forget-support readback, and compatibility
with the cap by [double]. This asserts only the requested slice. -/
theorem original_first_copy_collar_extension
    (z : compactSupportCohomology (TopCat.of (PD11.OriginalInterior x d n hn)) coeff 2) :
    (capExtensionH2 x d n hn ≫ restrictionH2 x d n hn = forgetCapH2 x d n hn) ∧
    (extendRationalH2 x d n hn ≫ PD12.originalDoubleAbsoluteValue x d n hn ≫
      restrictionH2 x d n hn = PD12.originalCapRelativeValue x d n hn ≫ forgetCapH2 x d n hn) ∧
    ((TopCat.singularCohomologyMap (R := coeff) (k := ℚ) (M := values)
      (TopCat.ofHom (PD11.originalInteriorInclusion x d n hn)) 2).hom
      ((restrictionH2 x d n hn).hom
        ((capExtensionH2 x d n hn).hom
          ((PD12.originalCapRelativeValue x d n hn).hom
            (PD11.originalCollarExcision x d n hn 2 z)))) =
      (originalInteriorValue x d n hn).hom (PD11.originalCompactForget x d n hn 2 z)) ∧
    (Absolute.capH24 (doubleTop x d n hn)
      ((extendRationalH2 x d n hn).hom (PD11.originalCollarExcision x d n hn 2 z))
      (PD11.originalDoubleFundamentalClass x d n hn) =
    (HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom
      ((PD11.originalInteriorHomologyIso x d n hn 2).toLinearEquiv
        (PD10.originalInteriorD2 x d n hn z))) := by
  exact ⟨capExtensionH2_restrict x d n hn,
    original_coefficient_extension_restriction x d n hn,
    original_extension_collar_forget x d n hn z,
    original_extension_duality_square x d n hn z⟩

#print axioms original_extension_physical_duality
#print axioms original_extension_duality_square
#print axioms original_first_copy_collar_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01P028
