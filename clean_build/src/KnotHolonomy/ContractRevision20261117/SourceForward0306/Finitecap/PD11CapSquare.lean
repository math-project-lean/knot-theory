import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11DoubleExcision
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11CompactCapFidelity

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GC01 DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056 PD08Reentry1057

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local instance : T2Space (doubleTop x d n hn) := actualAuxiliaryDouble_hausdorff x d n hn

theorem originalDoubleBoundaryStage_forget (q : ℕ)
    (K : CompactSupportIndex (TopCat.of (originalPositiveCopyOpen x d n hn))) :
    originalDoubleBoundaryStage x d n hn q K ≫
        (actualDoublePair x d n hn).singularCohomologyπ coeff ℚ coeff q =
      intrinsicCompactExtension (doubleTop x d n hn) (originalPositiveCopyOpen x d n hn)
        (originalPositiveCopyOpen x d n hn).isOpen K q ≫
      supportForget (doubleTop x d n hn)
        (imageCompactSupport (doubleTop x d n hn) (originalPositiveCopyOpen x d n hn) K).val q := by
  unfold originalDoubleBoundaryStage
  rw [Category.assoc]
  congr 1
  exact TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ _ q

/-- The actual PD08 compact cap on the positive copy has the original
absolute double cap as its ambient readback, with the actual relative
extension of its same compact-support class. -/
theorem originalPositiveCap_absolute
    (a : compactSupportCohomology (TopCat.of (originalPositiveCopyOpen x d n hn)) coeff 2) :
    (HomologicalComplex.homologyMap (qPush (originalPositiveCopyInclusion x d n hn)) 2).hom
      (actualLocalGradedCompactCap (doubleTop x d n hn) (originalPositiveCopyOpen x d n hn)
        (originalPositiveCopyOpen x d n hn).isOpen 2 2 (originalDoubleFundamentalClass x d n hn) a) =
      Absolute.capH24 (doubleTop x d n hn)
        ((HomologicalComplex.homologyMap (forgetQ (actualDoublePair x d n hn)) 2).hom
          (originalDoubleCompactRelative x d n hn 2 a))
        (originalDoubleFundamentalClass x d n hn) := by
  let f : compactSupportCohomology (TopCat.of (originalPositiveCopyOpen x d n hn)) coeff 2 →ₗ[ℚ]
      (Absolute.dualQ (doubleTop x d n hn)).homology 2 :=
    (HomologicalComplex.homologyMap (forgetQ (actualDoublePair x d n hn)) 2).hom.comp
      (originalDoubleCompactRelative x d n hn 2)
  have hf : ∀ (K : CompactSupportIndex (TopCat.of (originalPositiveCopyOpen x d n hn)))
      (b : SupportStage (TopCat.of (originalPositiveCopyOpen x d n hn)) coeff 2 K),
      f (compactSupportOf _ coeff 2 K b) =
        (supportForget (doubleTop x d n hn)
          (imageCompactSupport (doubleTop x d n hn) (originalPositiveCopyOpen x d n hn) K).val 2).hom
          ((intrinsicCompactExtension (doubleTop x d n hn) (originalPositiveCopyOpen x d n hn)
            (originalPositiveCopyOpen x d n hn).isOpen K 2).hom b) := by
    intro K b
    exact (congrArg (HomologicalComplex.homologyMap (forgetQ (actualDoublePair x d n hn)) 2).hom
      (originalDoubleCompactRelative_of x d n hn 2 K b)).trans
        (ConcreteCategory.congr_hom (originalDoubleBoundaryStage_forget x d n hn 2 K) b)
  exact compact_cap_absolute_from_stages (doubleTop x d n hn)
    (originalPositiveCopyOpen x d n hn) (originalPositiveCopyOpen x d n hn).isOpen
    (originalDoubleFundamentalClass x d n hn) f hf a

/-- The requested literal PD11 square.  The left map is cap by the same
PD06 physical relative fundamental class.  The right map is the actual
PD08 compact cap transported from the positive copy in the closed double.
The proof compares both original Alexander–Whitney maps in the double and
uses only its actual folding retraction to cancel the first copy. -/
theorem originalPhysicalCap_collar_square
    (a : compactSupportCohomology (TopCat.of (OriginalInterior x d n hn)) coeff 2) :
    originalPhysicalCap x d n hn (originalCollarExcision x d n hn 2 a) =
      (originalInteriorHomologyMap x d n hn 2).hom (originalInteriorD2 x d n hn a) := by
  apply originalFirstCopy_homology_injective x d n hn 2
  let w := originalDoubleCompactRelative x d n hn 2
    (originalPositiveCopyCompactIso x d n hn 2 a)
  have hw : (HomologicalComplex.homologyMap (relCochainMap (actualFirstCopyPair x d n hn)) 2).hom w =
      originalCollarExcision x d n hn 2 a :=
    originalDoubleCompactRelative_firstCopy x d n hn 2 a
  calc
    _ = Absolute.capH24 (doubleTop x d n hn)
        ((HomologicalComplex.homologyMap (forgetQ (actualDoublePair x d n hn)) 2).hom w)
        (originalDoubleFundamentalClass x d n hn) := by
      rw [←hw]
      exact (originalPhysicalCap_firstCopy x d n hn w).symm
    _ = (HomologicalComplex.homologyMap (qPush (originalPositiveCopyInclusion x d n hn)) 2).hom
        (actualLocalGradedCompactCap (doubleTop x d n hn) (originalPositiveCopyOpen x d n hn)
          (originalPositiveCopyOpen x d n hn).isOpen 2 2 (originalDoubleFundamentalClass x d n hn)
          (originalPositiveCopyCompactIso x d n hn 2 a)) :=
      (originalPositiveCap_absolute x d n hn _).symm
    _ = _ := (originalInteriorCompactCap_firstCopy x d n hn 2 2
      (originalDoubleFundamentalClass x d n hn) a).symm

#print axioms originalPositiveCap_absolute
#print axioms originalPhysicalCap_collar_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
