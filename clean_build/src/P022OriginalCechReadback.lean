import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD04
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD06

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022OriginalCechReadback
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Applications P009Relative
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

local notation "U" => P022SelectedOrdered.cover x d n hn raw
local notation "K" => filledSmoothSingular x d n hn
local notation "β" => subsetSingularInclusion (filledBoundary x d n hn)
local notation "hU" => P022SelectedOrdered.cover_open x d n hn raw
local notation "hcov" => P022SelectedOrdered.cover_covers x d n hn raw

/-- The preserved AD05 smooth relative iso is induced by its actual augmentation. -/
theorem smooth_iso_hom (q : ℕ) :
    (AD05.smoothRelativeHomologyIso x d n hn U hU hcov q).hom =
      HomologicalComplex.homologyMap (filledSmoothRelativeAugmentation x d n hn U) q := rfl

/-- The preserved AD05 ordinary relative iso includes the original native top-pair iso. -/
theorem ordinary_iso_hom (q : ℕ) :
    (AD05.ordinaryRelativeHomologyIso x d n hn U hU hcov q).hom =
      HomologicalComplex.homologyMap (filledOrdinaryRelativeAugmentation x d n hn U) q := rfl

/-- The preserved original AD06 Čech expression is the homology map of the
actual signed relative total inclusion, on the exact original selected cover. -/
theorem actualRelativeComparisonOnCech_eq (q : ℕ) :
    AD06Local.actualRelativeComparisonOnCech x d n hn U hU hcov q =
      HomologicalComplex.homologyMap
        (P022RelativeCech.relativeTotalInclusion β U (show K ≤ ⊤ from le_top)) q := by
  have he := congrArg (fun g : nativeRelativeTotal β K U ⟶ filledRelativeQChains x d n hn =>
      HomologicalComplex.homologyMap g q)
    (P022ActualChainComparison.actual_relative_augmentation_square x d n hn raw)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at he
  change HomologicalComplex.homologyMap
      (P022RelativeCech.relativeTotalInclusion β U (show K ≤ ⊤ from le_top)) q ≫
        (AD05.ordinaryRelativeHomologyIso x d n hn U hU hcov q).hom =
    (AD05.smoothRelativeHomologyIso x d n hn U hU hcov q).hom ≫
      HomologicalComplex.homologyMap (SC20.actual.carrier x d n hn).relativeComparison q at he
  unfold AD06Local.actualRelativeComparisonOnCech
  rw [←Category.assoc, ←he]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The actual finite relative comparison supplies the isomorphism for that
preserved expression; no isomorphism of the target conclusion is assumed. -/
theorem actualRelativeComparisonOnCech_isIso (q : ℕ) :
    IsIso (AD06Local.actualRelativeComparisonOnCech x d n hn U hU hcov q) := by
  rw [actualRelativeComparisonOnCech_eq]
  letI := P022RelativeCech.relativeTotalInclusion_quasiIso β U (show K ≤ ⊤ from le_top)
    (fun p l => P022SelectedOrdered.actual_intersection_quasiIso x d n hn raw l)
    (fun p l => P022SelectedOrdered.actual_boundary_intersection_quasiIso x d n hn raw l)
  infer_instance

include raw in
/-- Typed readback of the original accepted P013 AD04 field, with the exact
same global SC20 comparison and the original two quotient projections. -/
theorem original_AD04_quotient :
    SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff ≫
      (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff =
    (filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff ≫
      (SC20.actual.carrier x d n hn).relativeComparison :=
  (AD04Data.actual x d n hn raw).original_quotient

/-- The very same AD04 field can be consumed after the actual selected-cover
augmentation, without changing either relative quotient or comparison. -/
theorem original_AD04_quotient_on_total :
    speciesFullAugmentation K U ≫
      SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff ≫
        (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff =
    speciesFullAugmentation K U ≫
      (filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff ≫
        (SC20.actual.carrier x d n hn).relativeComparison := by
  exact congrArg (fun g : chains K ⟶ filledRelativeQChains x d n hn =>
    speciesFullAugmentation K U ≫ g) (original_AD04_quotient x d n hn raw)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022OriginalCechReadback
