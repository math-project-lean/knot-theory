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
private def pairCoordinates : (Fin p → Fin 2 → ℚ) ≃ₗ[ℚ] (Fin p × Fin 2 → ℚ) where
  toFun f := fun ji => f ji.1 ji.2
  invFun f := fun j i => f (j,i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def orderedPhysicalQBasis : Module.Basis (Fin p × Fin 2) ℚ K :=
  (Pi.basisFun ℚ _).map ((physicalSheetKernelCoordinates x d p (Fin 2 → ℚ)).trans
    (pairCoordinates p)).symm
def orderedPhysicalCBasis : Module.Basis (Fin p × Fin 2) ℂ (currentH2CObject F) :=
  ((orderedPhysicalQBasis x d p).baseChange ℂ).map (physicalTensorBalanced x d p).toLinearEquiv
theorem orderedPhysicalCBasis_value (ji : Fin p × Fin 2) :
    orderedPhysicalCBasis x d p ji = (physicalTensorBalanced x d p).hom
      ((1:ℂ) ⊗ₜ[ℚ] orderedPhysicalQBasis x d p ji) :=
  congrArg (physicalTensorBalanced x d p).toLinearEquiv
    (Module.Basis.baseChange_apply ℂ (orderedPhysicalQBasis x d p) ji)
theorem orderedPhysicalCBasis_expand (z : currentH2CObject F) :
    (∑ ji : Fin p × Fin 2, (orderedPhysicalCBasis x d p).repr z ji •
      (physicalTensorBalanced x d p).hom ((1:ℂ) ⊗ₜ[ℚ] orderedPhysicalQBasis x d p ji)) = z := by
  refine Eq.trans (Finset.sum_congr rfl (fun ji _ => congrArg (fun v : currentH2CObject F => (orderedPhysicalCBasis x d p).repr z ji • v) (orderedPhysicalCBasis_value x d p ji).symm)) ?_
  exact (orderedPhysicalCBasis x d p).sum_repr z
#print axioms orderedPhysicalCBasis_expand
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Physical
