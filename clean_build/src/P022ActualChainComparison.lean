import P022SelectedOrdered
import P022GlobalFromCech
import P022RelativeCech

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

open Set Function CategoryTheory CategoryTheory.Limits Opposite Manifold
open scoped Topology ContDiff Manifold Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022ActualChainComparison
open SC20Actual AD01Reentry1013 AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Applications P009Relative P009SupportedPacket
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

local notation "U" => P022SelectedOrdered.cover x d n hn raw
local notation "K" => filledSmoothSingular x d n hn
local notation "B" => filledBoundary x d n hn
local notation "β" => subsetSingularInclusion (filledBoundary x d n hn)
local notation "hU" => P022SelectedOrdered.cover_open x d n hn raw
local notation "hcov" => P022SelectedOrdered.cover_covers x d n hn raw

/-- The first actual AD05 full augmentation call, on the exact selected cover. -/
theorem ordinary_augmentation : QuasiIso (ordinaryFullAugmentation U) :=
  AD05Data.actual.ordinaryAbsolute U hU hcov

/-- The second actual AD05 call uses the same U on original filled smooth chains. -/
theorem smooth_augmentation : QuasiIso (speciesFullAugmentation K U) :=
  AD05Data.actual.filledSmoothAbsolute x d n hn U hU hcov

/-- Remove only the original top-species target isomorphism. -/
theorem ordinary_species_augmentation :
    QuasiIso (speciesFullAugmentation (⊤ : (Singular (Y:=Filled x d n)).Subcomplex) U) := by
  letI : QuasiIso (speciesFullAugmentation (⊤ : (Singular (Y:=Filled x d n)).Subcomplex) U ≫
      (ordinaryTopChainIso (Y:=Filled x d n)).hom) := ordinary_augmentation x d n hn raw
  exact quasiIso_of_comp_right (speciesFullAugmentation ⊤ U) ordinaryTopChainIso.hom

include raw in
/-- Finite Čech comparison on the literal two ambient species. -/
theorem species_comparison_quasiIso :
    QuasiIso (fullInclusion (show K ≤ ⊤ from le_top)) := by
  letI := smooth_augmentation x d n hn raw
  letI := ordinary_species_augmentation x d n hn raw
  exact P022Global.fullComparison_of_cells U le_top
    (fun p l => P022SelectedOrdered.actual_intersection_quasiIso x d n hn raw l)

/-- Read back the top-species inclusion as the original absolute comparison. -/
theorem absolute_comparison_readback :
    fullInclusion (show K ≤ ⊤ from le_top) ≫
      (ordinaryTopChainIso (Y:=Filled x d n)).hom =
    SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff := by
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  change F.map (SSet.Subcomplex.homOfLE (show K ≤ ⊤ from le_top)) ≫
    F.map (SSet.Subcomplex.topIso (Singular (Y:=Filled x d n))).hom = F.map (K).ι
  rw [←F.map_comp]
  rfl

include raw in
/-- The whole original filled-cap admissible-to-ordinary absolute chain map. -/
theorem absolute_quasiIso : QuasiIso
    (SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff) := by
  rw [←absolute_comparison_readback]
  letI := species_comparison_quasiIso x d n hn raw
  infer_instance

/-- The third actual AD05 call uses the original smooth relative quotient. -/
theorem smooth_relative_augmentation :
    QuasiIso (filledSmoothRelativeAugmentation x d n hn U) :=
  AD05Data.actual.filledSmoothRelative x d n hn U hU hcov

/-- The fourth actual AD05 call uses the original ordinary relative quotient. -/
theorem ordinary_relative_augmentation :
    QuasiIso (filledOrdinaryRelativeAugmentation x d n hn U) :=
  AD05Data.actual.filledOrdinaryRelative x d n hn U hU hcov

theorem ordinary_native_relative_augmentation :
    QuasiIso (nativeRelativeAugmentation β (⊤ : (Singular (Y:=Filled x d n)).Subcomplex) U) := by
  letI : QuasiIso (nativeRelativeAugmentation β ⊤ U ≫ (nativeTopRelativeChainIso β).hom) :=
    ordinary_relative_augmentation x d n hn raw
  exact quasiIso_of_comp_right (nativeRelativeAugmentation β ⊤ U) (nativeTopRelativeChainIso β).hom

include raw in
/-- The relative comparison before the original native top-pair isomorphism. -/
theorem native_relative_quasiIso : QuasiIso
    (SSetPair.chainComplexMap
      (P022RelativeCech.relativePairInclusion β (show K ≤ ⊤ from le_top)) rationalCoeff) := by
  letI : QuasiIso (nativeRelativeAugmentation β K U) := smooth_relative_augmentation x d n hn raw
  letI := ordinary_native_relative_augmentation x d n hn raw
  exact P022RelativeCech.relativeComparison_of_cells β U le_top
    (fun p l => P022SelectedOrdered.actual_intersection_quasiIso x d n hn raw l)
    (fun p l => P022SelectedOrdered.actual_boundary_intersection_quasiIso x d n hn raw l)

/-- Both components are the original simplicial pair inclusion. -/
theorem relative_pair_readback :
    P022RelativeCech.relativePairInclusion β (show K ≤ ⊤ from le_top) ≫
      (nativeTopPairIso β).hom = filledSmoothBoundaryInclusion x d n hn := by
  apply MorphismProperty.Arrow.Hom.ext <;> rfl

/-- Transport through the actual top-pair isomorphism recovers SC20's map. -/
theorem relative_comparison_readback :
    SSetPair.chainComplexMap
      (P022RelativeCech.relativePairInclusion β (show K ≤ ⊤ from le_top)) rationalCoeff ≫
        (nativeTopRelativeChainIso β).hom = (SC20.actual.carrier x d n hn).relativeComparison := by
  let F := (SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  change F.map (P022RelativeCech.relativePairInclusion β (show K ≤ ⊤ from le_top)) ≫
    F.map (nativeTopPairIso β).hom = F.map (filledSmoothBoundaryInclusion x d n hn)
  rw [←F.map_comp, relative_pair_readback]

include raw in
/-- The whole original SC20 relative admissible-to-ordinary chain comparison. -/
theorem relative_quasiIso : QuasiIso (SC20.actual.carrier x d n hn).relativeComparison := by
  rw [←relative_comparison_readback]
  letI := native_relative_quasiIso x d n hn raw
  infer_instance

/-- Original supported-boundary AD03 witnesses give the full augmentations
on the same ambient U, preserving the actual boundary species. -/
theorem boundary_species_augmentation (L : (Singular (Y:=Filled x d n)).Subcomplex)
    (hL : AffineClosed L) : QuasiIso (speciesFullAugmentation (boundarySpecies β L) U) :=
  species_full_quasiIso (boundarySpecies β L) (subsetBoundaryAffineClosed B L hL)
    (subdivisionPacket _ (subsetBoundaryAffineClosed B L hL))
    (subsetBoundarySmallPacket B L hL) U hU hcov

include raw in
theorem boundary_species_comparison_quasiIso :
    QuasiIso (fullInclusion (P022SelectedOrdered.boundaryLE x d n hn)) := by
  have hK : AffineClosed K := by
    letI := capFilledChartedSpace x d n hn
    intro m k s hs v
    exact smooth_affine_closed (Y:=Filled x d n) (𝓡∂ 4) SC20.actual AD01Data.actual s hs v
  letI := boundary_species_augmentation x d n hn raw K hK
  letI := boundary_species_augmentation x d n hn raw ⊤ ordinary_affine_closed
  exact P022Global.fullComparison_of_cells U (P022SelectedOrdered.boundaryLE x d n hn)
    (fun p l => P022SelectedOrdered.actual_boundary_intersection_quasiIso x d n hn raw l)

include raw in
/-- Absolute comparison on the literal original filled boundary simplices. -/
theorem boundary_quasiIso : QuasiIso
    (SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).left rationalCoeff) := by
  have hs : QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE
      (P022SelectedSupport.supportLE (show K ≤ ⊤ from le_top) B)) rationalCoeff) :=
    P022SelectedOrdered.quasiIso_homOfLE_congr _ (P022SelectedOrdered.boundaryLE x d n hn)
      (subset_boundary_species_eq B K).symm (subset_boundary_species_eq B ⊤).symm
      (boundary_species_comparison_quasiIso x d n hn raw)
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  letI := hs
  have he : F.map ((K).preimage β).ι ≫ F.map (P022SelectedSupport.ordinarySupportIso B).hom =
      F.map (P022SelectedSupport.supportIso K B).hom ≫
        F.map (SSet.Subcomplex.homOfLE (P022SelectedSupport.supportLE le_top B)) := by
    rw [←F.map_comp, ←F.map_comp, P022SelectedSupport.support_square]
  haveI : QuasiIso (F.map ((K).preimage β).ι ≫ F.map (P022SelectedSupport.ordinarySupportIso B).hom) := by
    rw [he]
    infer_instance
  exact quasiIso_of_comp_right (F.map ((K).preimage β).ι)
    (F.map (P022SelectedSupport.ordinarySupportIso B).hom)

/-- The actual finite relative Čech comparison descends through the same
two AD05 augmentations to the original global relative comparison. -/
theorem actual_relative_augmentation_square :
    P022RelativeCech.relativeTotalInclusion β U (show K ≤ ⊤ from le_top) ≫
      filledOrdinaryRelativeAugmentation x d n hn U =
    filledSmoothRelativeAugmentation x d n hn U ≫ (SC20.actual.carrier x d n hn).relativeComparison := by
  change P022RelativeCech.relativeTotalInclusion β U (show K ≤ ⊤ from le_top) ≫
    (nativeRelativeAugmentation β ⊤ U ≫ (nativeTopRelativeChainIso β).hom) =
      nativeRelativeAugmentation β K U ≫ (SC20.actual.carrier x d n hn).relativeComparison
  rw [←Category.assoc, P022RelativeCech.relative_augmentation_natural,
    Category.assoc, relative_comparison_readback]

/-- Exact original quotient identity after the actual AD05 smooth augmentation. -/
theorem actual_smooth_quotient :
    relativeTotalπ U (P009Relative.boundaryLE β K) ≫ filledSmoothRelativeAugmentation x d n hn U =
      speciesFullAugmentation K U ≫ (filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff :=
  AD05Data.actual.originalSmoothQuotient x d n hn U

theorem actual_ordinary_quotient :
    relativeTotalπ U (P009Relative.boundaryLE β (⊤ : (Singular (Y:=Filled x d n)).Subcomplex)) ≫
      filledOrdinaryRelativeAugmentation x d n hn U =
        ordinaryFullAugmentation U ≫
          (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff :=
  filledOrdinaryRelativeAugmentation_π x d n hn U

theorem original_quotient :
    SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff ≫
      (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff =
    (filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff ≫
      (SC20.actual.carrier x d n hn).relativeComparison :=
  SC20.actual.smoothQuotient x d n hn

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022ActualChainComparison
