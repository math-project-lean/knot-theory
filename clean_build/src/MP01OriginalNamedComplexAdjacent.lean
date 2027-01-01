import SC30OrderedMembraneSignedReadback
import MP01PhysicalComplexDimension
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Physical
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapPositiveDeck
open SourceActualSeifertCap SourceActualCapNormalCharts SourceActualCapNativeCoverTransition
open SourceCapBranchedTopology SourceCapFullDiskTransition
open CurrentCoefficients DG08 SC20Actual
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "F" => CapFilledCarrier x d (p+1)
local notation "K" => LinearMap.ker (physicalSheetTotal x d p (Fin 2 → ℚ))
local notation "QF" => (rationalH 2).obj (TopCat.of F)
open DG08.NativeCut
/-- Positive native one-tensor of a balanced signed adjacent band is the
specific ordered filled complex membrane, including its actual zero slot. -/
theorem complexAdjacentBand_isNamedMembrane (k : Fin (p+1)) (i : Fin 2) :
    (physicalTensorBalanced x d p).hom ((1:ℂ) ⊗ₜ[ℚ]
      (⟨physicalAdjacentBandArray x d p k i, physicalAdjacentBandArray_balanced x d p k i⟩ : K)) =
    currentFilledComplexMembrane x d (p+1) (Nat.zero_lt_succ p) k i := by
  change (filledH2CoefficientExtension x d (p+1)).hom ((1:ℂ) ⊗ₜ[ℚ]
    (actualFilledCapH2Equiv x d p ⟨_,_⟩ : QF)) = _
  rw [actualBalancedEquiv_recovers_named_membrane]
  rfl
#print axioms complexAdjacentBand_isNamedMembrane
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Physical
