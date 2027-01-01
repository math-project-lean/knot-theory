import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentHomologyNormalizationUnique
import MP01PhysicalBalancedPositiveDeck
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
/-- The retained object's exact universe-zero expression, including the lifted complex coefficient. -/
theorem physicalH2C_exactExpression : currentH2CObject F =
    ((singularHomologyFunctor (ModuleCat.{0} ℂ) 2).obj
      (ModuleCat.of ℂ (ULift.{0} ℂ))).obj (TopCat.of F) := rfl

/-- The actual homology comparison is induced by the same normalized simplex
chain extension used by the filled-chain coefficient interface. -/
theorem physicalH2C_fromFilledChain :
    (filledH2CoefficientExtension x d (p+1)).hom =
      ((tensorHomologyNat 2).app (filledQChains x d (p+1))).inv ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) 2).map
        (filledCoefficientExtension x d (p+1)).hom :=
  tensorSingularHomologyIso_from_normalized_chain (TopCat.of F) 2
#print axioms physicalH2C_fromFilledChain

theorem physicalFilledComplexDimension :
    Module.finrank ℂ (currentH2CObject F) = p*2 := by
  let e := physicalSheetKernelCoordinates x d p (Fin 2 → ℚ)
  let : FiniteDimensional ℚ K := FiniteDimensional.of_injective e.toLinearMap e.injective
  let b := Module.finBasis ℚ K
  let B := (b.baseChange ℂ).map (physicalTensorBalanced x d p).toLinearEquiv
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  exact physicalTwoBandSheetNullity x d p
#print axioms physicalFilledComplexDimension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Physical
