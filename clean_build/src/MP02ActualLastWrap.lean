import MP02PhysicalTelescoping
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped BigOperators TensorProduct unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open SourceActualSeifertCap SourceActualCapNormalCharts SourceActualCapInteriorModel
open CurrentCoefficients SC20Actual MP01Physical DG08 DG08.NativeCut
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "hn" => Nat.zero_lt_succ p

theorem physical_sheet_last_negative_sum (L : C(Circle,ActualInteriorMouthSource x d)) :
    sheetClassInFilled x d p L (Fin.last p) 0 =
      -∑ j : Fin p, sheetClassInFilled x d p L j.castSucc j.succ := by
  have h := actual_class_last_negative_sum x d p (namedSurfacePath x d L)
  simp_rw [←namedFilledSheetClass] at h
  have hv := ConcreteCategory.congr_hom h (ULift.up (1:ℚ))
  simpa [sheetClassInFilled] using hv

theorem actual_complex_last_negative_sum (i : Fin 2) :
    (filledH2CoefficientExtension x d N).hom ((1:ℂ) ⊗ₜ[ℚ]
      sheetClassInFilled x d p (originalInteriorCircle x d i) (Fin.last p) 0) =
      -∑ j : Fin p, currentFilledComplexMembrane x d N hn j.succ i := by
  rw [physical_sheet_last_negative_sum,TensorProduct.tmul_neg,TensorProduct.tmul_sum,map_neg,map_sum]
  congr 1

theorem actual_adjacent_deck_last (hp : 0<p) (i : Fin 2) :
    (complexH 2).map (TopCat.ofHom (capFilledPositiveDeckMap x d N hn))
      (currentFilledComplexMembrane x d N hn (Fin.last p) i) =
      -∑ j : Fin p, currentFilledComplexMembrane x d N hn j.succ i := by
  rw [positiveDeck_named_complex,previous_positive_succ p (Fin.last p) hp,Fin.last_add_one]
  exact actual_complex_last_negative_sum x d p i

#print axioms physical_sheet_last_negative_sum
#print axioms actual_complex_last_negative_sum
#print axioms actual_adjacent_deck_last
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
