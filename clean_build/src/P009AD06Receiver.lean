import P009Augmentation
import P009Applications
import P009RelativeNaturality

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial BigOperators Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009AD06Receiver
open SC20Actual AD01Reentry1013 AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Augmentation P009Applications P009Relative
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  {m : ℕ} (U : Fin m → Set (Filled x d n))

/-- AD06's local map uses the same original filled cap, cover and ordered intersections. -/
def filledTotalInclusion :
    actualTotalChain (filledSmoothSingular x d n hn) U ⟶
      actualTotalChain (⊤ : (Singular (Y:=Filled x d n)).Subcomplex) U :=
  totalInclusion U le_top

def filledSmallInclusion :
    chains (smallSpecies (filledSmoothSingular x d n hn) U) ⟶
      chains (smallSpecies (⊤ : (Singular (Y:=Filled x d n)).Subcomplex) U) :=
  smallInclusion U le_top

theorem filled_augmentation_square :
    filledTotalInclusion x d n hn U ≫
      actualTotalToSmall (⊤ : (Singular (Y:=Filled x d n)).Subcomplex) U =
    actualTotalToSmall (filledSmoothSingular x d n hn) U ≫
      filledSmallInclusion x d n hn U :=
  total_augmentation_natural U le_top

/-- This is the AD06 comparison computed using the newly proved two AD05
    augmentation isomorphisms. It makes no claim of an AD06 comparison isomorphism. -/
def filledSmallComparisonViaAD05 (q : ℕ) :
    (chains (smallSpecies (filledSmoothSingular x d n hn) U)).homology q ⟶
      (chains (smallSpecies (⊤ : (Singular (Y:=Filled x d n)).Subcomplex) U)).homology q :=
  (actualAugmentationHomologyIso (filledSmoothSingular x d n hn) U q).inv ≫
    HomologicalComplex.homologyMap (filledTotalInclusion x d n hn U) q ≫
    (actualAugmentationHomologyIso (⊤ : (Singular (Y:=Filled x d n)).Subcomplex) U q).hom

/-- The actual AD06 local consumer recovers the literal original species inclusion,
    rather than replacing it by a separately asserted comparison. -/
theorem filledSmallComparisonViaAD05_eq (q : ℕ) :
    filledSmallComparisonViaAD05 x d n hn U q =
      HomologicalComplex.homologyMap (filledSmallInclusion x d n hn U) q := by
  have hs := congrArg (fun f => HomologicalComplex.homologyMap f q)
    (filled_augmentation_square x d n hn U)
  rw [HomologicalComplex.homologyMap_comp,HomologicalComplex.homologyMap_comp] at hs
  unfold filledSmallComparisonViaAD05
  rw [actualAugmentationHomologyIso_hom,hs,←Category.assoc,
    actualAugmentationHomologyIso_inv_hom]
  simp

/-- The actual ordinary chain codomain is transported through the original top-species iso. -/
theorem filledSmallInclusion_to_original :
    filledSmallInclusion x d n hn U ≫
      smallChainForget (⊤ : (Singular (Y:=Filled x d n)).Subcomplex) U ≫
      (ordinaryTopChainIso (Y:=Filled x d n)).hom =
    smallChainForget (filledSmoothSingular x d n hn) U ≫
      SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff := by
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  change F.map (SSet.Subcomplex.homOfLE (smallLE U
      (show filledSmoothSingular x d n hn ≤ ⊤ from le_top))) ≫
      F.map (smallForget (⊤ : (Singular (Y:=Filled x d n)).Subcomplex) U) ≫
      F.map (SSet.Subcomplex.topIso (Singular (Y:=Filled x d n))).hom =
    F.map (smallForget (filledSmoothSingular x d n hn) U) ≫
      F.map (filledSmoothSingular x d n hn).ι
  rw [←F.map_comp,←F.map_comp,←F.map_comp]
  rfl

def filledSmoothTotalToOriginalRelative :
    actualTotalChain (filledSmoothSingular x d n hn) U ⟶ filledRelativeQChains x d n hn :=
  speciesFullAugmentation (filledSmoothSingular x d n hn) U ≫
    SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff ≫
    (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff

/-- The new AD05 augmentation is consumed on the exact SC20 relative quotient. -/
theorem filledSmoothTotalToOriginalRelative_factor :
    filledSmoothTotalToOriginalRelative x d n hn U =
      speciesFullAugmentation (filledSmoothSingular x d n hn) U ≫
      (filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff ≫
      (SC20.actual.carrier x d n hn).relativeComparison := by
  unfold filledSmoothTotalToOriginalRelative
  exact congrArg (fun f : chains (filledSmoothSingular x d n hn) ⟶
    filledRelativeQChains x d n hn =>
      speciesFullAugmentation (filledSmoothSingular x d n hn) U ≫ f)
    (SC20.actual.smoothQuotient x d n hn)

theorem filled_original_quotient_on_total (q : ℕ)
    (z : actualTotal (filledSmoothSingular x d n hn) U q) :
    (((TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff).f q).hom
      (((SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff).f q).hom
        (((speciesFullAugmentation (filledSmoothSingular x d n hn) U).f q).hom z)) =
    (((SC20.actual.carrier x d n hn).relativeComparison).f q).hom
      ((((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f q).hom
        (((speciesFullAugmentation (filledSmoothSingular x d n hn) U).f q).hom z)) :=
  ConcreteCategory.congr_hom
    (congrArg (fun f => f.f q) (filledSmoothTotalToOriginalRelative_factor x d n hn U)) z

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009AD06Receiver
