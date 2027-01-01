import DG07OriginalPDInverse

/-! Actual supported rational cocycles representing the original closed
dual classes.  Forgetting is the literal relative quotient projection. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap PD07Reentry1056

theorem rationalCocycle_exists (P : TopPair.{0}) (A : (dualQ P).homology 2) :
    ∃ a : (dualQ P).X 2, ∃ ha : ((dualQ P).d 2 3).hom a = 0,
      relCoclass P a ha = A :=
  HomologicalComplex.exists_homologyπ_moduleCatCyclesMk_eq (dualQ P) 3 (by simp) A

theorem rationalForget_closed (P : TopPair.{0}) (a : (dualQ P).X 2)
    (ha : ((dualQ P).d 2 3).hom a = 0) :
    ((Absolute.dualQ P.right).d 2 3).hom (pairπ P 2 ≫ a) = 0 := by
  have h := ConcreteCategory.congr_hom ((forgetQ P).comm 2 3) a
  change ((Absolute.dualQ P.right).d 2 3).hom ((forgetQ P).f 2 |>.hom a) =
    ((forgetQ P).f 3).hom (((dualQ P).d 2 3).hom a) at h
  rw [ha, map_zero] at h
  exact h

theorem rationalForget_class (P : TopPair.{0}) (a : (dualQ P).X 2)
    (ha : ((dualQ P).d 2 3).hom a = 0) :
    (HomologicalComplex.homologyMap (forgetQ P) 2).hom (relCoclass P a ha) =
      Absolute.relCoclass P.right (pairπ P 2 ≫ a) (rationalForget_closed P a ha) := by
  unfold relCoclass Absolute.relCoclass
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (forgetQ P) 2)
    ((dualQ P).moduleCatCyclesMk a 3 (by simp) ha)
  refine h.trans ?_
  apply congrArg ((Absolute.dualQ P.right).homologyπ 2).hom
  apply (Absolute.dualQ P.right).moduleCat_iCycles_injective 2
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  have hi := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (forgetQ P) 2)
    ((dualQ P).moduleCatCyclesMk a 3 (by simp) ha)
  change ((Absolute.dualQ P.right).iCycles 2).hom
      ((HomologicalComplex.cyclesMap (forgetQ P) 2).hom
        ((dualQ P).moduleCatCyclesMk a 3 (by simp) ha)) =
    ((forgetQ P).f 2).hom
      (((dualQ P).iCycles 2).hom ((dualQ P).moduleCatCyclesMk a 3 (by simp) ha)) at hi
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk] at hi
  exact hi

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def originalSupportPair (A : OriginalH2 x d n hn) : TopPair.{0} :=
  TopPair.ofSubset (originalPhysicalSupport x d n hn A).valᶜ

def originalRelativeInverseCochain (A : OriginalH2 x d n hn) :
    (dualQ (originalSupportPair x d n hn A)).X 2 :=
  Classical.choose (rationalCocycle_exists (originalSupportPair x d n hn A)
    (originalSupportedInverse x d n hn A))

theorem originalRelativeInverseCochain_closed (A : OriginalH2 x d n hn) :
    ((dualQ (originalSupportPair x d n hn A)).d 2 3).hom
      (originalRelativeInverseCochain x d n hn A) = 0 :=
  Classical.choose (Classical.choose_spec (rationalCocycle_exists
    (originalSupportPair x d n hn A) (originalSupportedInverse x d n hn A)))

theorem originalRelativeInverseCochain_class (A : OriginalH2 x d n hn) :
    relCoclass (originalSupportPair x d n hn A) (originalRelativeInverseCochain x d n hn A)
      (originalRelativeInverseCochain_closed x d n hn A) =
      originalSupportedInverse x d n hn A :=
  Classical.choose_spec (Classical.choose_spec (rationalCocycle_exists
    (originalSupportPair x d n hn A) (originalSupportedInverse x d n hn A)))

def originalInverseCochain (A : OriginalH2 x d n hn) :
    (Absolute.dualQ (doubleTop x d n hn)).X 2 :=
  pairπ (originalSupportPair x d n hn A) 2 ≫ originalRelativeInverseCochain x d n hn A

theorem originalInverseCochain_closed (A : OriginalH2 x d n hn) :
    ((Absolute.dualQ (doubleTop x d n hn)).d 2 3).hom
      (originalInverseCochain x d n hn A) = 0 :=
  rationalForget_closed (originalSupportPair x d n hn A)
    (originalRelativeInverseCochain x d n hn A) (originalRelativeInverseCochain_closed x d n hn A)

theorem originalInverseCochain_class (A : OriginalH2 x d n hn) :
    Absolute.relCoclass (doubleTop x d n hn) (originalInverseCochain x d n hn A)
      (originalInverseCochain_closed x d n hn A) = originalOrdinaryInverse x d n hn A := by
  have h := rationalForget_class (originalSupportPair x d n hn A)
    (originalRelativeInverseCochain x d n hn A) (originalRelativeInverseCochain_closed x d n hn A)
  rw [originalRelativeInverseCochain_class] at h
  exact h.symm

theorem originalInverseCochain_cap (A : OriginalH2 x d n hn) :
    Absolute.capH24 (doubleTop x d n hn)
      (Absolute.relCoclass _ (originalInverseCochain x d n hn A)
        (originalInverseCochain_closed x d n hn A))
      (PD11.originalDoubleFundamentalClass x d n hn) = A := by
  rw [originalInverseCochain_class, originalOrdinaryInverse_cap]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
