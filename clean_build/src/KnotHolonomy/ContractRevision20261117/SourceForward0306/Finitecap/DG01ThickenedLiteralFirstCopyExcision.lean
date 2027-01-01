import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ActualThickenedCohomologyExcision

/-! Identify the retained excision domain with the actual cap relative to
its collar. The resulting cohomology isomorphism is induced by the same
literal first-copy map, with enlarged subspaces on both ends. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open CategoryTheory Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

abbrev thickenedCapPair (U : Set (CapFilledCarrier x d n)) :=
  TopPair.ofSubset (X := capTop x d n) U

abbrev thickenedDoublePair (U : Set (CapFilledCarrier x d n)) :=
  TopPair.ofSubset (X := doubleTop x d n hn) (enlargedNegative (actualBoundary x d n hn) U)

def thickenedFirstCopyPair (U : Set (CapFilledCarrier x d n)) :
    thickenedCapPair x d n U ⟶ thickenedDoublePair x d n hn U :=
  TopPair.ofSubsetMap (firstCopyTop x d n hn) (fun z hz => Or.inr ⟨z,hz,rfl⟩)

def thickenedFirstCopyPairIso (U : Set (CapFilledCarrier x d n))
    (hB : actualBoundary x d n hn ⊆ U) :
    thickenedCapPair x d n U ≅ TopPair.interPair (X := doubleTop x d n hn)
      (range (GC01.inclusion (actualBoundary x d n hn) true))
      (enlargedNegative (actualBoundary x d n hn) U) :=
  TopPair.ofSubsetIso (copyRangeHomeomorph (actualBoundary x d n hn) true)
    (fun z => (enlargedNegative_true (actualBoundary x d n hn) U hB z).symm)

theorem thickenedFirstCopyPair_factor (U : Set (CapFilledCarrier x d n))
    (hB : actualBoundary x d n hn ⊆ U) :
    (thickenedFirstCopyPairIso x d n hn U hB).hom ≫ actualThickenedExcisionMap x d n hn U =
      thickenedFirstCopyPair x d n hn U := by
  apply TopPair.hom_ext_of_fst
  rfl

theorem thickenedFirstCopyCohomology_isIso (U : Set (CapFilledCarrier x d n))
    (ho : IsOpen U) (hB : actualBoundary x d n hn ⊆ U) (j : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := values)
      (thickenedFirstCopyPair x d n hn U) j) := by
  rw [← thickenedFirstCopyPair_factor x d n hn U hB, TopPair.singularCohomologyMap_comp]
  letI := thickenedCohomologyExcision_isIso x d n hn U ho hB j
  haveI : IsIso (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := values)
      (thickenedFirstCopyPairIso x d n hn U hB).hom j) := by
    change IsIso ((TopPair.singularCohomologyFunctor coeff ℚ values j).map
      (thickenedFirstCopyPairIso x d n hn U hB).hom.op)
    infer_instance
  infer_instance

#print axioms thickenedFirstCopyPair_factor
#print axioms thickenedFirstCopyCohomology_isIso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
