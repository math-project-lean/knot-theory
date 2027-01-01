import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11EmbeddingSupport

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
open SourceActualCapInteriorModel GC01 DG01 DG01.RationalCap PD07Reentry1056

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local instance : T2Space (doubleTop x d n hn) := actualAuxiliaryDouble_hausdorff x d n hn
local instance : T2Space (capTop x d n) := SourceCapFilledHausdorff.capFilled_t2Space x d n

theorem originalPositiveCopy_second_disjoint :
    Disjoint (originalPositiveCopyOpen x d n hn : Set (doubleTop x d n hn))
      (actualSecondCopy (x := x) (d := d) (n := n) (hn := hn)) := by
  apply Set.disjoint_left.mpr
  intro y hy hy'
  obtain ⟨p,hp⟩ := hy
  rw [←hp] at hy'
  have hb := (inclusion_true_mem_actualSecondCopy_iff (hn := hn) p.val).mp hy'
  exact hb p.property

def originalDoubleBoundaryPair
    (K : CompactSupportIndex (TopCat.of (originalPositiveCopyOpen x d n hn))) :
    actualDoublePair x d n hn ⟶
      TopPair.ofSubset (X := doubleTop x d n hn)
        (imageCompactSupport (doubleTop x d n hn) (originalPositiveCopyOpen x d n hn) K).valᶜ :=
  TopPair.ofSubsetMap (𝟙 _) (fun p hp hK =>
    Set.disjoint_left.mp (originalPositiveCopy_second_disjoint x d n hn)
      (imageCompactSupport_subset _ _ K hK) hp)

def originalDoubleBoundaryStage (q : ℕ)
    (K : CompactSupportIndex (TopCat.of (originalPositiveCopyOpen x d n hn))) :
    supportCohomology (TopCat.of (originalPositiveCopyOpen x d n hn)) coeff K.val q ⟶
      (actualDoublePair x d n hn).singularCohomology coeff ℚ coeff q :=
  intrinsicCompactExtension (doubleTop x d n hn) (originalPositiveCopyOpen x d n hn)
    (originalPositiveCopyOpen x d n hn).isOpen K q ≫
      TopPair.singularCohomologyMap (originalDoubleBoundaryPair x d n hn K) q

theorem originalDoubleBoundaryStage_natural (q : ℕ)
    (K L : CompactSupportIndex (TopCat.of (originalPositiveCopyOpen x d n hn))) (h : K ≤ L) :
    supportCohomologyMap coeff q h ≫ originalDoubleBoundaryStage x d n hn q L =
      originalDoubleBoundaryStage x d n hn q K := by
  unfold originalDoubleBoundaryStage
  rw [←Category.assoc,←intrinsicCompactExtension_natural (doubleTop x d n hn)
    (originalPositiveCopyOpen x d n hn) (originalPositiveCopyOpen x d n hn).isOpen K L h q,Category.assoc]
  congr 1
  unfold supportCohomologyMap
  rw [←TopPair.singularCohomologyMap_comp]
  rfl

def originalDoubleCompactRelative (q : ℕ) :
    compactSupportCohomology (TopCat.of (originalPositiveCopyOpen x d n hn)) coeff q →ₗ[ℚ]
      (actualDoublePair x d n hn).singularCohomology coeff ℚ coeff q :=
  supportColimitMap _ coeff q (fun K => (originalDoubleBoundaryStage x d n hn q K).hom)
    (fun K L h a => ConcreteCategory.congr_hom
      (originalDoubleBoundaryStage_natural x d n hn q K L h) a)

theorem originalDoubleCompactRelative_of (q : ℕ)
    (K : CompactSupportIndex (TopCat.of (originalPositiveCopyOpen x d n hn)))
    (a : SupportStage (TopCat.of (originalPositiveCopyOpen x d n hn)) coeff q K) :
    originalDoubleCompactRelative x d n hn q (compactSupportOf _ coeff q K a) =
      (originalDoubleBoundaryStage x d n hn q K).hom a :=
  supportColimitMap_of _ coeff q _ _ K a

theorem originalFirstCopy_injective : Injective (firstCopyTop x d n hn) := by
  intro a b h
  have hh := congrArg (projection (actualBoundary x d n hn)) h
  change projection (actualBoundary x d n hn) (inclusion (actualBoundary x d n hn) true a) =
    projection (actualBoundary x d n hn) (inclusion (actualBoundary x d n hn) true b) at hh
  simpa only [projection_inclusion] using hh

def originalFirstCopySupportPair
    (K : CompactSupportIndex (TopCat.of (OriginalInterior x d n hn))) :=
  embeddedSupportPair (X := capTop x d n) (Y := doubleTop x d n hn)
    (O := (capInteriorOpen x d n hn : Set (capTop x d n)))
    (V := (originalPositiveCopyOpen x d n hn : Set (doubleTop x d n hn))) (firstCopyTop x d n hn) (originalFirstCopy_injective x d n hn)
    (originalPositiveCopyHomeomorph x d n hn) (fun _ => rfl) K

theorem originalFirstCopyBoundary_support_square
    (K : CompactSupportIndex (TopCat.of (OriginalInterior x d n hn))) :
    actualFirstCopyPair x d n hn ≫ originalDoubleBoundaryPair x d n hn
        (homeoSupportIndex (X := TopCat.of (OriginalInterior x d n hn))
          (Y := TopCat.of (originalPositiveCopyOpen x d n hn)) (originalPositiveCopyHomeomorph x d n hn) K) =
      boundarySupportPair (capTop x d n) (capInteriorOpen x d n hn) K ≫
        originalFirstCopySupportPair x d n hn K := by
  apply TopPair.hom_ext_of_fst
  rfl

theorem originalDoubleBoundaryStage_firstCopy (q : ℕ)
    (K : CompactSupportIndex (TopCat.of (OriginalInterior x d n hn))) :
    (homeoSupportStageIso (X := TopCat.of (OriginalInterior x d n hn))
      (Y := TopCat.of (originalPositiveCopyOpen x d n hn)) (originalPositiveCopyHomeomorph x d n hn) q K).hom ≫
        originalDoubleBoundaryStage x d n hn q
          (homeoSupportIndex (X := TopCat.of (OriginalInterior x d n hn))
          (Y := TopCat.of (originalPositiveCopyOpen x d n hn)) (originalPositiveCopyHomeomorph x d n hn) K) ≫
        TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff) (actualFirstCopyPair x d n hn) q =
      ModuleCat.ofHom (originalBoundaryStageMap x d n hn q K) := by
  unfold originalDoubleBoundaryStage originalBoundaryStageMap compactBoundaryStageMap compactBoundaryStage
  change _ = intrinsicCompactExtension (capTop x d n) (capInteriorOpen x d n hn)
    (capInteriorOpen x d n hn).isOpen K q ≫
      TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff)
        (boundarySupportPair (capTop x d n) (capInteriorOpen x d n hn) K) q
  rw [Category.assoc,←TopPair.singularCohomologyMap_comp,
    originalFirstCopyBoundary_support_square,TopPair.singularCohomologyMap_comp]
  have hs := embeddedExtension_square (X := capTop x d n) (Y := doubleTop x d n hn)
    (O := (capInteriorOpen x d n hn : Set (capTop x d n)))
    (V := (originalPositiveCopyOpen x d n hn : Set (doubleTop x d n hn))) (firstCopyTop x d n hn)
    (originalFirstCopy_injective x d n hn) (originalPositiveCopyHomeomorph x d n hn)
    (fun _ => rfl) (capInteriorOpen x d n hn).isOpen
    (originalPositiveCopyOpen x d n hn).isOpen q K
  have hh := congrArg (fun t => t ≫ TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff)
      (boundarySupportPair (capTop x d n) (capInteriorOpen x d n hn) K) q) hs
  simp only [Category.assoc] at hh
  convert hh using 1
  rfl

theorem originalDoubleCompactRelative_firstCopy (q : ℕ)
    (a : compactSupportCohomology (TopCat.of (OriginalInterior x d n hn)) coeff q) :
    (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff)
      (actualFirstCopyPair x d n hn) q).hom
      (originalDoubleCompactRelative x d n hn q
        (originalPositiveCopyCompactIso x d n hn q a)) =
      originalCollarExcision x d n hn q a := by
  obtain ⟨K,b,rfl⟩ := PD07Data.actual.representative _ coeff q a
  rw [originalCollarExcision_stage]
  change (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff)
      (actualFirstCopyPair x d n hn) q).hom
    (originalDoubleCompactRelative x d n hn q
      (compactHomeomorph (originalPositiveCopyHomeomorph x d n hn) q
        (compactSupportOf _ coeff q K b))) = _
  rw [compactHomeomorph_of,originalDoubleCompactRelative_of]
  exact ConcreteCategory.congr_hom (originalDoubleBoundaryStage_firstCopy x d n hn q K) b

#print axioms originalDoubleBoundaryStage_firstCopy
#print axioms originalDoubleCompactRelative_firstCopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
