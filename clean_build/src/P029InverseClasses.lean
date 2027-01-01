import P029OrdinaryInverse
import P029DeRhamEquiv

universe uRaw36

/-! The actual selected ordinary inverse representatives represent precisely
the inverses of the proved original global de Rham equivalences. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
open CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordinary
open SC01 SC20Actual P022Homological
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀ q, AddCommGroup (OmegaF x d n hn q) := filledGroups x d n hn
local instance : ∀ q, Module ℂ (OmegaF x d n hn q) := filledMods x d n hn
local instance : ∀ q, AddCommGroup (Erel x d n hn q) := relativeGroups x d n hn
local instance : ∀ q, Module ℂ (Erel x d n hn q) := relativeMods x d n hn

/-- The selected actual original form is an inverse representative for the
exact ordinary cohomology class under the proved global DR04 equivalence. -/
theorem absolute_inverse_class (q : ℕ)
    (c : (AD06.absoluteOrdinary x d n hn).X q ⟶ complexCoeff)
    (hc : (AD06.absoluteOrdinary x d n hn).d (q+1) q ≫ c = 0) :
    (Boundaries (dFilled x d n hn) (dFilled_sq x d n hn) q).mkQ
      (absoluteInverseRepresentative x d n hn raw q c hc) =
    (P029DeRham.absolute x d n hn raw q).symm
      (cochainClass (coefficientDualComplex ℂ complexCoeff
        (AD06.absoluteOrdinary x d n hn)) q c hc) := by
  apply (P029DeRham.absolute x d n hn raw q).injective
  exact (absolute_inverse_image x d n hn raw q c hc).trans
    ((P029DeRham.absolute x d n hn raw q).apply_symm_apply _).symm

/-- Inverse representative readback also gives the original closed form back
when the supplied ordinary cocycle is its actual integrated representative. -/
theorem absolute_inverse_representative_roundtrip (q : ℕ)
    (a : Cycles (dFilled x d n hn) q) :
    (Boundaries (dFilled x d n hn) (dFilled_sq x d n hn) q).mkQ
      (absoluteInverseRepresentative x d n hn raw q
        (absoluteRepresentative x d n hn raw q a.val)
        (absoluteRepresentative_closed x d n hn raw q a.val a.property)) =
      (Boundaries (dFilled x d n hn) (dFilled_sq x d n hn) q).mkQ a := by
  apply (P029DeRham.absolute x d n hn raw q).injective
  exact (absolute_inverse_image x d n hn raw q
    (absoluteRepresentative x d n hn raw q a.val)
    (absoluteRepresentative_closed x d n hn raw q a.val a.property)).trans
    (absoluteH_mk x d n hn raw q a).symm

/-- The selected actual original form is an inverse representative for the
exact ordinary cohomology class under the proved global DR04 equivalence. -/
theorem relative_inverse_class (q : ℕ)
    (c : (AD06.relativeOrdinary x d n hn).X q ⟶ complexCoeff)
    (hc : (AD06.relativeOrdinary x d n hn).d (q+1) q ≫ c = 0) :
    (Boundaries (dRel x d n hn) (dRel_sq x d n hn) q).mkQ
      (relativeInverseRepresentative x d n hn raw q c hc) =
    (P029DeRham.relative x d n hn raw q).symm
      (cochainClass (coefficientDualComplex ℂ complexCoeff
        (AD06.relativeOrdinary x d n hn)) q c hc) := by
  apply (P029DeRham.relative x d n hn raw q).injective
  exact (relative_inverse_image x d n hn raw q c hc).trans
    ((P029DeRham.relative x d n hn raw q).apply_symm_apply _).symm

/-- Inverse representative readback also gives the original closed form back
when the supplied ordinary cocycle is its actual integrated representative. -/
theorem relative_inverse_representative_roundtrip (q : ℕ)
    (a : Cycles (dRel x d n hn) q) :
    (Boundaries (dRel x d n hn) (dRel_sq x d n hn) q).mkQ
      (relativeInverseRepresentative x d n hn raw q
        (relativeRepresentative x d n hn raw q a.val)
        (relativeRepresentative_closed x d n hn raw q a.val a.property)) =
      (Boundaries (dRel x d n hn) (dRel_sq x d n hn) q).mkQ a := by
  apply (P029DeRham.relative x d n hn raw q).injective
  exact (relative_inverse_image x d n hn raw q
    (relativeRepresentative x d n hn raw q a.val)
    (relativeRepresentative_closed x d n hn raw q a.val a.property)).trans
    (relativeH_mk x d n hn raw q a).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordinary
