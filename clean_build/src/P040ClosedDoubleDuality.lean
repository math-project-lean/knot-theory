import P040DG01Pairing
import DG07CapKronecker

/-! The genuine ordinary closed-double cap isomorphism, obtained from
the original compact-support cap and the final compact support stage. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap PD07Reentry1056 PD08Reentry1057

theorem supportForget_univ_bijective (Y : TopCat.{0}) (q : ℕ) :
    Function.Bijective (PD11.supportForget Y Set.univ q).hom := by
  let P : TopPair.{0} := TopPair.ofSubset (X := Y) (Set.univ : Set Y)ᶜ
  haveI : IsEmpty P.left := ⟨fun z => z.property (Set.mem_univ z.val)⟩
  haveI : IsIso (PD11.supportForget Y Set.univ q) :=
    TopPair.isIso_singularCohomologyπ_of_isEmpty P coeff ℚ coeff q
  exact (asIso (PD11.supportForget Y Set.univ q)).toLinearEquiv.bijective

theorem compactSupportForget_bijective (Y : TopCat.{0}) [CompactSpace Y] (q : ℕ) :
    Function.Bijective (PD11.compactSupportForget Y q) := by
  apply PD11.supportColimitMap_bijective
  intro K
  refine ⟨⟨Set.univ, isCompact_univ⟩, Set.subset_univ _, ?_⟩
  exact supportForget_univ_bijective Y q

def compactSupportForgetEquiv (Y : TopCat.{0}) [CompactSpace Y] (q : ℕ) :
    compactSupportCohomology Y coeff q ≃ₗ[ℚ]
      TopCat.singularCohomology coeff ℚ coeff Y q :=
  LinearEquiv.ofBijective (PD11.compactSupportForget Y q)
    (compactSupportForget_bijective Y q)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local instance : T2Space (doubleTop x d n hn) := GC01.actualAuxiliaryDouble_hausdorff x d n hn
local instance : CompactSpace (doubleTop x d n hn) := GC01.actualAuxiliaryDouble_compact x d n hn
local instance : CompactSpace (DG07.DoubleWhole x d n hn) :=
  isCompact_iff_compactSpace.mp (isCompact_univ : IsCompact (Set.univ : Set (doubleTop x d n hn)))

def doubleWholeIso : doubleTop x d n hn ≅ DG07.DoubleWhole x d n hn where
  hom := DG07.doubleWholeLift x d n hn
  inv := DG07.doubleWholeInclusion x d n hn
  hom_inv_id := DG07.doubleWhole_lift_inclusion x d n hn
  inv_hom_id := DG07.doubleWhole_inclusion_lift x d n hn

def wholeCohomologyIso (q : ℕ) :
    TopCat.singularCohomology coeff ℚ coeff (DG07.DoubleWhole x d n hn) q ≅
      TopCat.singularCohomology coeff ℚ coeff (doubleTop x d n hn) q where
  hom := TopCat.singularCohomologyMap (DG07.doubleWholeLift x d n hn) q
  inv := TopCat.singularCohomologyMap (DG07.doubleWholeInclusion x d n hn) q
  hom_inv_id := by
    rw [← TopCat.singularCohomologyMap_comp, DG07.doubleWhole_inclusion_lift,
      TopCat.singularCohomologyMap_id]
  inv_hom_id := by
    rw [← TopCat.singularCohomologyMap_comp, DG07.doubleWhole_lift_inclusion,
      TopCat.singularCohomologyMap_id]

def compactToOrdinary :
    compactSupportCohomology (DG07.DoubleWhole x d n hn) coeff 2 ≃ₗ[ℚ]
      (Absolute.dualQ (doubleTop x d n hn)).homology 2 :=
  (compactSupportForgetEquiv (DG07.DoubleWhole x d n hn) 2).trans
    (wholeCohomologyIso x d n hn 2).toLinearEquiv

theorem compactToOrdinary_stage
    (K : CompactSupportIndex (DG07.DoubleWhole x d n hn))
    (a : SupportStage (DG07.DoubleWhole x d n hn) coeff 2 K) :
    compactToOrdinary x d n hn (compactSupportOf _ coeff 2 K a) =
      (PD11.supportForget (doubleTop x d n hn)
        (imageCompactSupport (doubleTop x d n hn) Set.univ K).val 2).hom
        ((intrinsicCompactExtension (doubleTop x d n hn) Set.univ isOpen_univ K 2).hom a) := by
  apply (wholeCohomologyIso x d n hn 2).toLinearEquiv.symm.injective
  change (wholeCohomologyIso x d n hn 2).toLinearEquiv.symm
      ((wholeCohomologyIso x d n hn 2).toLinearEquiv
        (PD11.compactSupportForget _ 2 (compactSupportOf _ coeff 2 K a))) = _
  rw [LinearEquiv.symm_apply_apply]
  rw [PD11.compactSupportForget_of]
  exact (ConcreteCategory.congr_hom
    (PD11.intrinsicCompactExtension_forget (doubleTop x d n hn) Set.univ
      isOpen_univ K 2) a).symm

theorem originalCompact_cap_fidelity
    (z : compactSupportCohomology (DG07.DoubleWhole x d n hn) coeff 2) :
    (HomologicalComplex.homologyMap (qPush (DG07.doubleWholeInclusion x d n hn)) 2).hom
      (PD10.originalDoubleD2 x d n hn z) =
    Absolute.capH24 (doubleTop x d n hn) (compactToOrdinary x d n hn z)
      (PD11.originalDoubleFundamentalClass x d n hn) := by
  obtain ⟨K,a,rfl⟩ := PD07Data.actual.representative _ coeff 2 z
  rw [compactToOrdinary_stage]
  exact PD11.compact_cap_support_representative (doubleTop x d n hn)
    Set.univ isOpen_univ (PD11.originalDoubleFundamentalClass x d n hn) K a

def wholeHomologyIso (q : ℕ) :
    (awQChains (DG07.DoubleWhole x d n hn)).homology q ≅
      (awQChains (doubleTop x d n hn)).homology q :=
  (TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff ⋙
    HomologicalComplex.homologyFunctor _ _ q).mapIso (doubleWholeIso x d n hn).symm

/-- A material equivalence for the original AW cap and positive [double].
Its inverse is derived from the already verified PD10 map. -/
def originalDoubleCapIso :
    (Absolute.dualQ (doubleTop x d n hn)).homology 2 ≃ₗ[ℚ]
      (awQChains (doubleTop x d n hn)).homology 2 :=
  ((compactToOrdinary x d n hn).symm.trans (PD10.originalDoubleD2 x d n hn)).trans
    (wholeHomologyIso x d n hn 2).toLinearEquiv

theorem originalDoubleCapIso_apply
    (A : (Absolute.dualQ (doubleTop x d n hn)).homology 2) :
    originalDoubleCapIso x d n hn A =
      Absolute.capH24 (doubleTop x d n hn) A
        (PD11.originalDoubleFundamentalClass x d n hn) := by
  have h := originalCompact_cap_fidelity x d n hn ((compactToOrdinary x d n hn).symm A)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

theorem originalOrdinaryInverse_eq_cap_inverse (A : DG07.OriginalH2 x d n hn) :
    DG07.originalOrdinaryInverse x d n hn A = (originalDoubleCapIso x d n hn).symm A := by
  apply (originalDoubleCapIso x d n hn).injective
  rw [originalDoubleCapIso_apply, DG07.originalOrdinaryInverse_cap,
    LinearEquiv.apply_symm_apply]

theorem originalOrdinaryInverse_extension
    (V : (awQChains (capTop x d n)).homology 2) :
    DG07.originalOrdinaryInverse x d n hn
        ((HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom V) =
      (extendRationalH2 x d n hn).hom ((PD11.originalPhysicalDuality x d n hn).symm V) := by
  apply (originalDoubleCapIso x d n hn).injective
  rw [originalDoubleCapIso_apply, DG07.originalOrdinaryInverse_cap,
    originalDoubleCapIso_apply, DG01P028.original_extension_physical_duality,
    LinearEquiv.apply_symm_apply]

theorem originalInverseValueClass_readback (A : DG07.OriginalH2 x d n hn) :
    DG07.originalInverseValueClass x d n hn A =
      (PD12.originalDoubleAbsoluteValue x d n hn).hom
        (DG07.originalOrdinaryInverse x d n hn A) := by
  have h := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    (PD12.originalValueCochainMap (awQChains (doubleTop x d n hn)))
    (DG07.originalInverseCochain x d n hn A) 3 (by simp)
    (DG07.originalInverseCochain_closed x d n hn A)
  change (PD12.originalDoubleAbsoluteValue x d n hn).hom
      (Absolute.relCoclass _ (DG07.originalInverseCochain x d n hn A)
        (DG07.originalInverseCochain_closed x d n hn A)) =
    DG07.originalInverseValueClass x d n hn A at h
  rw [DG07.originalInverseCochain_class] at h
  exact h.symm

/-- The unchanged P035 complex scalar equals the rational original
physical pairing on the actual PD11 cap preimages of the two membranes. -/
theorem originalIntersectionPairing_physical
    (U V : (awQChains (capTop x d n)).homology 2) :
    DG07.originalIntersectionPairing x d n hn
        ((HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom U)
        ((HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom V) =
      (PD12.originalPhysicalCupPairing x d n hn
        ((PD11.originalPhysicalDuality x d n hn).symm U)
        ((PD11.originalPhysicalDuality x d n hn).symm V) : ℂ) := by
  unfold DG07.originalIntersectionPairing
  rw [originalInverseValueClass_readback, originalOrdinaryInverse_extension]
  exact P040DG01.original_membrane_cap_inverse_pairing x d n hn U V

#print axioms compactSupportForget_bijective
#print axioms originalCompact_cap_fidelity
#print axioms originalDoubleCapIso
#print axioms originalDoubleCapIso_apply
#print axioms originalOrdinaryInverse_eq_cap_inverse
#print axioms originalOrdinaryInverse_extension
#print axioms originalInverseValueClass_readback
#print axioms originalIntersectionPairing_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG07
