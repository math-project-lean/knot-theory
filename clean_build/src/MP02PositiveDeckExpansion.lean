import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.MP01
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
open CategoryTheory
open scoped TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open CurrentCoefficients SC20Actual MP01Physical MP01Port MP01Port.SheetSum
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "hn" => Nat.zero_lt_succ p
local notation "F" => CapFilledCarrier x d N
local notation "deck" => TopCat.ofHom (capFilledPositiveDeckMap x d N hn)
local notation "H" => currentH2CObject F

/-- The actual full-cap left-deck map, not a coordinate-defined substitute. -/
def positiveDeckHom : H →ₗ[ℂ] H := ((complexH 2).map deck).hom

/-- The MP01 producer is consumed before applying the actual full-cap deck. -/
theorem positiveDeck_eigen_expansion (eta : ℂ) (v : CapVector) :
    positiveDeckHom x d p (actualCapEigenClass x d p eta v) =
      ∑ j : Fin N, ∑ i : Fin 2, ((eta⁻¹ ^ j.val - 1)*v i) •
        positiveDeckHom x d p (currentFilledComplexMembrane x d N hn j i) := by
  have e := (MP01.actual.originalPhysicalCoordinates x d N hn).2 eta v
  change actualCapEigenClass x d p eta v = _ at e
  rw [e]
  simp only [map_sum, map_smul]

/-- MP01 coefficient naturality is actually evaluated on a class. -/
theorem positiveDeck_coefficient (z : complexify.obj ((rationalH 2).obj (TopCat.of F))) :
    positiveDeckHom x d p ((filledH2CoefficientExtension x d N).hom z) =
      (filledH2CoefficientExtension x d N).hom (complexify.map ((rationalH 2).map deck) z) := by
  have e := (MP01.actual.originalCapCoefficient x d N hn).2.2 (TopCat.of F) deck
  have h := congrArg (fun f => f z) e
  exact h.symm

/-- Both MP01 fields meet in the actual preimage-to-deck expansion. -/
theorem positiveDeck_eigen_preimage (eta : ℂ) (v : CapVector) :
    (filledH2CoefficientExtension x d N).hom
      (complexify.map ((rationalH 2).map deck)
        ((filledH2CoefficientExtension x d N).inv (actualCapEigenClass x d p eta v))) =
      ∑ j : Fin N, ∑ i : Fin 2, ((eta⁻¹ ^ j.val - 1)*v i) •
        positiveDeckHom x d p (currentFilledComplexMembrane x d N hn j i) := by
  rw [←positiveDeck_coefficient]
  simpa using positiveDeck_eigen_expansion x d p eta v

#print axioms positiveDeckHom
#print axioms positiveDeck_eigen_expansion
#print axioms positiveDeck_coefficient
#print axioms positiveDeck_eigen_preimage
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
