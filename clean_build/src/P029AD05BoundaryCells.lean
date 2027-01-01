import P029AD05OriginalCells
import P029AD05RelativeCochains

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual
open SC20Actual SC22 AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Applications P009Relative P022Homological
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02RelativeWeightedOpenExtension

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

local notation "U" => P022SelectedOrdered.cover x d n hn raw
local notation "K" => filledSmoothSingular x d n hn
local notation "B" => filledBoundary x d n hn
local notation "β" => subsetSingularInclusion B
local notation "Labels" => Fin (P022SelectedOrdered.count x d n hn raw)

/-- The original boundary simplex on W is the same boundary-supported
ambient simplex in the AD05 ordered row. -/
def originalBoundaryCellIso {p : ℕ} (l : actualOrderedLabels (ι:=Labels) (p+1)) :
    (P023LocalIntegration.originalPair x d n hn (orderedOpen x d n hn raw l)).left ≅
      (actualIntersectionSpecies (boundarySpecies β K) U l).toSSet :=
  P022SelectedSupport.boundarySupportIso K B (orderedOpen x d n hn raw l) ≪≫
    SSet.Subcomplex.eqToIso (by
      rw [actual_intersection_positive, P022SelectedOrdered.intersection_readback]
      change supported (supported K B) _ = supported (((K).preimage β).image β) _
      rw [subset_boundary_species_eq])

def originalBoundaryCellChainIso {p : ℕ} (l : actualOrderedLabels (ι:=Labels) (p+1)) :
    ((P023LocalIntegration.originalPair x d n hn (orderedOpen x d n hn raw l)).left).chainComplex rationalCoeff ≅
      chains (actualIntersectionSpecies (boundarySpecies β K) U l) :=
  ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).mapIso
    (originalBoundaryCellIso x d n hn raw l)

theorem originalBoundaryCell_square {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+1)) :
    (originalBoundaryCellIso x d n hn raw l).hom ≫
      SSet.Subcomplex.homOfLE (intersectionLE U (boundaryLE β K) l) =
      (P023LocalIntegration.originalPair x d n hn (orderedOpen x d n hn raw l)).hom ≫
        (originalCellIso x d n hn raw l).hom := by
  ext k s
  rfl

theorem originalBoundaryCellChain_square {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+1)) :
    (originalBoundaryCellChainIso x d n hn raw l).hom ≫
      SSet.chainComplexMap (SSet.Subcomplex.homOfLE (intersectionLE U (boundaryLE β K) l)) rationalCoeff =
      SSet.chainComplexMap
        (P023LocalIntegration.originalPair x d n hn (orderedOpen x d n hn raw l)).hom rationalCoeff ≫
        (originalCellChainIso x d n hn raw l).hom := by
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
  rw [← F.map_comp, ← F.map_comp, originalBoundaryCell_square]

/-- A cochain on the original relative cell is read back as an absolute
AD05 cell cochain through exactly the original quotient projection. -/
def relativeCellAsAbsolute {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+1)) (q : ℕ) :
    (((P023LocalIntegration.originalPair x d n hn
      (orderedOpen x d n hn raw l)).chainComplex rationalCoeff).X q ⟶ complexCoeff) →ₗ[ℂ]
    ((chains (actualIntersectionSpecies K U l)).X q ⟶ complexCoeff) :=
  (originalCellCochainEquiv x d n hn raw l q).symm.toLinearMap.comp
    (coefficientPrecompose ℂ complexCoeff
      (((P023LocalIntegration.originalPair x d n hn
        (orderedOpen x d n hn raw l)).chainComplexπ rationalCoeff).f q))

theorem relativeCellAsAbsolute_readback {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+1)) (q : ℕ)
    (r : ((P023LocalIntegration.originalPair x d n hn
      (orderedOpen x d n hn raw l)).chainComplex rationalCoeff).X q ⟶ complexCoeff) :
    originalCellCochainEquiv x d n hn raw l q (relativeCellAsAbsolute x d n hn raw l q r) =
      ((P023LocalIntegration.originalPair x d n hn
        (orderedOpen x d n hn raw l)).chainComplexπ rationalCoeff).f q ≫ r :=
  (originalCellCochainEquiv x d n hn raw l q).apply_symm_apply _

/-- Every original relative cell cochain annihilates the exact boundary
species row used to form the AD05 total quotient. -/
theorem relativeCellAsAbsolute_vanish {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+1)) (q : ℕ)
    (r : ((P023LocalIntegration.originalPair x d n hn
      (orderedOpen x d n hn raw l)).chainComplex rationalCoeff).X q ⟶ complexCoeff) :
    (SSet.chainComplexMap
      (SSet.Subcomplex.homOfLE (intersectionLE U (boundaryLE β K) l)) rationalCoeff).f q ≫
      relativeCellAsAbsolute x d n hn raw l q r = 0 := by
  let P := P023LocalIntegration.originalPair x d n hn (orderedOpen x d n hn raw l)
  apply (cancel_epi ((originalBoundaryCellChainIso x d n hn raw l).hom.f q)).mp
  have hs := congrArg (fun z => z.f q) (originalBoundaryCellChain_square x d n hn raw l)
  simp only [HomologicalComplex.comp_f] at hs
  rw [← Category.assoc, hs, Category.assoc, comp_zero]
  change (SSet.chainComplexMap P.hom rationalCoeff).f q ≫
    originalCellCochainEquiv x d n hn raw l q (relativeCellAsAbsolute x d n hn raw l q r) = 0
  rw [relativeCellAsAbsolute_readback, ← Category.assoc]
  have hz := congrArg (fun z => z.f q) (P.chainComplex_condition rationalCoeff)
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] at hz
  exact (congrArg (fun z => z ≫ r) hz).trans (zero_comp)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual
