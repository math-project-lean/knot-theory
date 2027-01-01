import MP02PhysicalMembraneShift
import MP01OriginalNamedComplexAdjacent
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open SourceActualSeifertCap SourceActualCapNormalCharts SourceActualCapSlitContraction
open SourceActualCapInteriorModel
open CurrentCoefficients SC20Actual MP01Physical DG08 DG08.NativeCut
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "hn" => Nat.zero_lt_succ p
local notation "f" => capFilledPositiveDeckMap x d N hn

theorem positiveDeck_sheet_class (L : C(Circle,ActualInteriorMouthSource x d)) (j k : Fin N) :
    (rationalH 2).map (TopCat.ofHom f) (sheetClassInFilled x d p L j k) =
      sheetClassInFilled x d p L (j+1) (k+1) := by
  have h := positiveDeck_difference_class x d N hn j k (namedSurfacePath x d L)
  rw [←namedFilledSheetClass,←namedFilledSheetClass] at h
  exact ConcreteCategory.congr_hom h (ULift.up (1:ℚ))

theorem positiveDeck_named_complex (j : Fin N) (i : Fin 2) :
    (complexH 2).map (TopCat.ofHom f) (currentFilledComplexMembrane x d N hn j i) =
      (filledH2CoefficientExtension x d N).hom ((1:ℂ) ⊗ₜ[ℚ]
        sheetClassInFilled x d p (originalInteriorCircle x d i)
          (currentPreviousSheet N j + 1) (j+1)) := by
  unfold currentFilledComplexMembrane
  rw [tensorSingular_naturality_on_classes]
  change (filledH2CoefficientExtension x d N).hom ((1:ℂ) ⊗ₜ[ℚ]
    ((rationalH 2).map (TopCat.ofHom f)
      (sheetClassInFilled x d p (originalInteriorCircle x d i) (currentPreviousSheet N j) j))) = _
  rw [positiveDeck_sheet_class]

#print axioms positiveDeck_sheet_class
#print axioms positiveDeck_named_complex
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
