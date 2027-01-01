import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ThickenedLiteralFirstCopyExcision
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01VerticalEquivalences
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
variable (U : Set (CapFilledCarrier x d n)) (hB : actualBoundary x d n hn ⊆ U)

def capSupportMap : actualCapPair x d n hn ⟶ thickenedCapPair x d n U :=
  TopPair.ofSubsetMap (𝟙 (capTop x d n)) hB

def doubleSupportMap : actualDoublePair x d n hn ⟶ thickenedDoublePair x d n hn U :=
  TopPair.ofSubsetMap (𝟙 (doubleTop x d n hn)) (fun _ hz => Or.inl hz)

theorem actualSupportSquare :
    actualFirstCopyPair x d n hn ≫ doubleSupportMap x d n hn U =
    capSupportMap x d n hn U hB ≫ thickenedFirstCopyPair x d n hn U := by
  apply TopPair.hom_ext_of_fst
  rfl

theorem actualSupportSquare_cohomology (j : ℕ) :
    TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := values) (doubleSupportMap x d n hn U) j ≫
      TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := values) (actualFirstCopyPair x d n hn) j =
    TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := values) (thickenedFirstCopyPair x d n hn U) j ≫
      TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := values) (capSupportMap x d n hn U hB) j := by
  rw [← TopPair.singularCohomologyMap_comp, actualSupportSquare x d n hn U hB, TopPair.singularCohomologyMap_comp]

#print axioms actualSupportSquare
#print axioms actualSupportSquare_cohomology
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
