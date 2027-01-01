import SC24ActualCallSites

/-! The actual closed-double H2 inputs at the DG07 receiver.  Every inverse
class comes from the retained PD10/PD11 compact cap equivalence and keeps an
actual compact support representative.  There is no supplied PD hypothesis. -/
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
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056 PD08Reentry1057

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance dg07DoubleT2 : T2Space (doubleTop x d n hn) :=
  GC01.actualAuxiliaryDouble_hausdorff x d n hn

abbrev OriginalH2 := ((awQChains (doubleTop x d n hn)).homology 2 : Type)
abbrev DoubleWhole := TopCat.of (Set.univ : Set (doubleTop x d n hn))

def doubleWholeLift : doubleTop x d n hn ⟶ DoubleWhole x d n hn :=
  TopCat.ofHom ⟨fun z => ⟨z, Set.mem_univ z⟩, continuous_id.subtype_mk _⟩

def doubleWholeInclusion : DoubleWhole x d n hn ⟶ doubleTop x d n hn :=
  (subsetPair (doubleTop x d n hn) Set.univ).hom

theorem doubleWhole_lift_inclusion :
    doubleWholeLift x d n hn ≫ doubleWholeInclusion x d n hn = 𝟙 _ := rfl

theorem doubleWhole_inclusion_lift :
    doubleWholeInclusion x d n hn ≫ doubleWholeLift x d n hn = 𝟙 _ := rfl

def wholeHomologyLift (A : OriginalH2 x d n hn) :
    (awQChains (DoubleWhole x d n hn)).homology 2 :=
  (HomologicalComplex.homologyMap (qPush (doubleWholeLift x d n hn)) 2).hom A

theorem wholeHomologyLift_inclusion (A : OriginalH2 x d n hn) :
    (HomologicalComplex.homologyMap (qPush (doubleWholeInclusion x d n hn)) 2).hom
      (wholeHomologyLift x d n hn A) = A := by
  let F := TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff ⋙
    HomologicalComplex.homologyFunctor _ _ 2
  have h : F.map (doubleWholeLift x d n hn) ≫ F.map (doubleWholeInclusion x d n hn) = 𝟙 _ := by
    rw [← F.map_comp, doubleWhole_lift_inclusion, F.map_id]
  exact ConcreteCategory.congr_hom h A

def originalCompactInverse (A : OriginalH2 x d n hn) :
    compactSupportCohomology (DoubleWhole x d n hn) coeff 2 :=
  (PD10.originalDoubleD2 x d n hn).symm (wholeHomologyLift x d n hn A)

def originalInverseSupport (A : OriginalH2 x d n hn) :
    CompactSupportIndex (DoubleWhole x d n hn) :=
  Classical.choose (PD07Data.actual.representative _ coeff 2
    (originalCompactInverse x d n hn A))

def originalInverseStage (A : OriginalH2 x d n hn) :
    SupportStage (DoubleWhole x d n hn) coeff 2 (originalInverseSupport x d n hn A) :=
  Classical.choose (Classical.choose_spec (PD07Data.actual.representative _ coeff 2
    (originalCompactInverse x d n hn A)))

theorem originalInverseStage_class (A : OriginalH2 x d n hn) :
    compactSupportOf _ coeff 2 (originalInverseSupport x d n hn A)
      (originalInverseStage x d n hn A) = originalCompactInverse x d n hn A :=
  Classical.choose_spec (Classical.choose_spec (PD07Data.actual.representative _ coeff 2
    (originalCompactInverse x d n hn A)))

def originalPhysicalSupport (A : OriginalH2 x d n hn) :
    CompactSupportIndex (doubleTop x d n hn) :=
  imageCompactSupport (doubleTop x d n hn) Set.univ (originalInverseSupport x d n hn A)

def originalSupportedInverse (A : OriginalH2 x d n hn) :
    supportCohomology (doubleTop x d n hn) coeff
      (originalPhysicalSupport x d n hn A).val 2 :=
  (intrinsicCompactExtension (doubleTop x d n hn) Set.univ isOpen_univ
    (originalInverseSupport x d n hn A) 2).hom (originalInverseStage x d n hn A)

def originalOrdinaryInverse (A : OriginalH2 x d n hn) :
    (Absolute.dualQ (doubleTop x d n hn)).homology 2 :=
  (PD11.supportForget (doubleTop x d n hn) (originalPhysicalSupport x d n hn A).val 2).hom
    (originalSupportedInverse x d n hn A)

/-- The support-forgotten inverse really caps to the original arbitrary H2
class, using the same original normalized double fundamental class. -/
theorem originalOrdinaryInverse_cap (A : OriginalH2 x d n hn) :
    Absolute.capH24 (doubleTop x d n hn) (originalOrdinaryInverse x d n hn A)
      (PD11.originalDoubleFundamentalClass x d n hn) = A := by
  have h := PD11.compact_cap_support_representative (doubleTop x d n hn)
    Set.univ isOpen_univ (PD11.originalDoubleFundamentalClass x d n hn)
    (originalInverseSupport x d n hn A) (originalInverseStage x d n hn A)
  rw [originalInverseStage_class] at h
  change (HomologicalComplex.homologyMap (qPush (doubleWholeInclusion x d n hn)) 2).hom
      (PD10.originalDoubleD2 x d n hn (originalCompactInverse x d n hn A)) =
    Absolute.capH24 (doubleTop x d n hn) (originalOrdinaryInverse x d n hn A)
      (PD11.originalDoubleFundamentalClass x d n hn) at h
  rw [originalCompactInverse, LinearEquiv.apply_symm_apply,
    wholeHomologyLift_inclusion] at h
  exact h.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
