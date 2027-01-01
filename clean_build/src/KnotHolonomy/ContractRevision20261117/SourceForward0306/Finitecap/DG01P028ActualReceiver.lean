import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11Physical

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
open DG01 DG01.RationalCap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The actual first-copy extension applied to the new physical PD11 cap.
The same PD06 double fundamental class occurs on both sides. -/
theorem original_rational_extension_physical_cap
    (A : (dualQ (actualCapPair x d n hn)).homology 2) :
    Absolute.capH24 (doubleTop x d n hn)
      ((extendRationalH2 x d n hn).hom A)
      (PD11.originalDoubleFundamentalClass x d n hn) =
    (HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom
      (PD11.originalPhysicalCap x d n hn A) := by
  let E := originalRationalCohIso x d n hn 2
  have h := PD11.originalPhysicalCap_firstCopy x d n hn (E.inv.hom A)
  have hA : E.hom.hom (E.inv.hom A) = A :=
    ConcreteCategory.congr_hom E.inv_hom_id A
  change _ = (HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom
    (PD11.originalPhysicalCap x d n hn (E.hom.hom (E.inv.hom A))) at h
  change Absolute.capH24 (doubleTop x d n hn)
    ((HomologicalComplex.homologyMap (forgetQ (actualDoublePair x d n hn)) 2).hom
      (E.inv.hom A)) (PD11.originalDoubleFundamentalClass x d n hn) = _
  exact h.trans (congrArg (fun a =>
    (HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom
      (PD11.originalPhysicalCap x d n hn a)) hA)

/-- The retained complex-valued extension/restriction carriers, kept
literal while the rational physical cap comparison is transported. -/
theorem original_complex_extension_restriction :
    capExtensionH2 x d n hn ≫ restrictionH2 x d n hn =
      forgetCapH2 x d n hn := capExtensionH2_restrict x d n hn

#print axioms original_rational_extension_physical_cap
#print axioms original_complex_extension_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01P028
