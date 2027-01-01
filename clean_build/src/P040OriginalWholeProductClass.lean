import P040ProductPositiveSupport
import P040SigmaOriginalProductSupport

universe uRaw36

/-! Independently fixed positive absolute fundamental class of the
original auxiliary double product, with original PD05 point uniqueness. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Product
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap DG07 PD05 PD06
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => doubleTop x d n hn
local instance : T2Space Y := GC01.actualAuxiliaryDouble_hausdorff x d n hn
local instance : CompactSpace Y := GC01.actualAuxiliaryDouble_compact x d n hn

def originalWholeProductOrientation : ∀ q : Y × Y, supportH 8 ({q} : Set (Y × Y)) :=
  primitivePointOrientation 8 PD04.literalEightClass
    (originalPositiveProductChart x d n hn) (originalPositiveProductChart_mem x d n hn)

include raw in
theorem originalWholeProductSupport :
    Subsingleton (supportH 9 (univ : Set (Y × Y))) ∧
      allPointRestrictionInjective 8 (univ : Set (Y × Y)) ∧
      ∃! z : supportH 8 (univ : Set (Y × Y)),
        positiveReadback (X:=Y × Y) 8 (originalWholeProductOrientation x d n hn) z := by
  obtain ⟨L,cov,_,_,h9,h8,z,hz⟩ := originalPositiveSupportFamily x d n hn raw
    univ univ isCompact_univ isOpen_univ Subset.rfl
  have eq : L = univ := subset_antisymm (subset_univ _) (cov.trans interior_subset)
  subst L
  refine ⟨h9,h8,z,hz,?_⟩
  intro w hw
  exact h8 _ _ (fun p => (hw p).trans (hz p).symm)

include raw in
theorem originalWholeProductClass_exists :
    ∃! a : AbsoluteH (Y × Y) 8, ∀ q : Y × Y,
      (absoluteRestriction (Y × Y) 8 {q}).hom a = originalWholeProductOrientation x d n hn q :=
  absolutePositiveUnique (Y × Y) 8 (originalWholeProductOrientation x d n hn)
    (originalWholeProductSupport x d n hn raw).2.2

def originalWholeProductClass : AbsoluteH (Y × Y) 8 :=
  Classical.choose (originalWholeProductClass_exists x d n hn raw)

include raw in
theorem originalWholeProductClass_positive (q : Y × Y) :
    (absoluteRestriction (Y × Y) 8 {q}).hom (originalWholeProductClass x d n hn raw) =
      originalWholeProductOrientation x d n hn q :=
  (Classical.choose_spec (originalWholeProductClass_exists x d n hn raw)).1 q

include raw in
theorem originalWholeProductClass_ext (a b : AbsoluteH (Y × Y) 8)
    (same : ∀ q : Y × Y, (absoluteRestriction (Y × Y) 8 {q}).hom a =
      (absoluteRestriction (Y × Y) 8 {q}).hom b) : a=b := by
  apply (absoluteToUnivSupport (Y × Y) 8).toLinearEquiv.injective
  apply (originalWholeProductSupport x d n hn raw).2.1
  intro q
  exact same q.val

include raw in
theorem originalWholeProductClass_eq_of_positive (a : AbsoluteH (Y × Y) 8)
    (positive : ∀ q : Y × Y, (absoluteRestriction (Y × Y) 8 {q}).hom a =
      originalWholeProductOrientation x d n hn q) : a = originalWholeProductClass x d n hn raw := by
  apply originalWholeProductClass_ext x d n hn raw
  intro q
  exact (positive q).trans (originalWholeProductClass_positive x d n hn raw q).symm

#print axioms originalWholeProductSupport
#print axioms originalWholeProductClass
#print axioms originalWholeProductClass_ext
#print axioms originalWholeProductClass_eq_of_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Product
