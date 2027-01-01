import KnotHolonomy.FullContracts20261013.ExceptionalPairing
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Topology.Piecewise
import KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalIncidenceEnumeration
import KnotHolonomy.ContractRevision20261025.NativeGivenGeometryEndMetricBundle
import Mathlib.Topology.CompactOpen

/-!
Exact original compact ambient topology, integral exceptional basis and homology.

This whole owner contains sixteen exact construction bodies with actual SOURCE
successes, including the old compact-H0 source that had no output artifact.
Two explicitly identified new tails supply the original BasicIntegralHomology
conjunction and original numeric homology-rank Euler consequences; their first
native check is THIS whole owner. No individual success is invented for them.
Existing qualified boundary-cap and metric owners remain external, and no
SOURCE-only artifact is imported. BODY_PROVENANCE.json records every exact
body slice and every input receipt, log and artifact pin.

All original spaces, class signs, radii, finite indices (including empty),
full homotopy times and every degree n>=4 are retained. The exceptional +1
is the original equator-class coordinate, not a new physical orientation
or intersection-form calibration. Numeric homology-rank Euler does not
supply a characteristic Euler comparison or a signature value.

This assembled source has not yet passed whole SOURCE, all-owned recursive
axiom audit, same-source strict qualification, external restore or adoption.
Creation-time status comments in exact input bodies are historical.
Ambient fundamental four-cycles, full PD/cap/Q, Thom and normal/ambient Euler,
signature, final intersection, full03.06 and full6-10 remain separate.
-/

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualCompactAmbientH0.isConnected_sdiff_of_connected_frontier,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompactAmbientH0.actualCoordinateSphere_isConnected,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompactAmbientH0.actualPuncturedSpace_isConnected,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompactAmbientH0.actualBlowupSphere_isConnected,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompactAmbientH0.actualGlobalBlowdown_fiber_isConnected,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompactAmbientH0.actualGlobalBlowup_connectedSpace,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompactAmbientH0.actualGlobalBlowup_pathConnectedSpace,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompactAmbientH0.actualGlobalBlowup_homologyZeroEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompactAmbientH0.actualGlobalBlowup_homologyZero_finrank,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualLocalBlowupScale,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualLocalBlowupScale_sphere,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualLocalBlowupScale_blowdown,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualLocalBlowupScale_realBlowdown,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualLocalBlowupScale_continuous,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualLocalBlowupScale_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualLocalBlowupScale_one,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualLocalBlowupScale_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualGlobalLocalScale_mem,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualGlobalLocalScale,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualGlobalLocalScale_continuous,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualLocalSphereMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualLocalExceptionalMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualLocalExceptionalHomotopy,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualGlobalLocalHomotopySphere,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualGlobalLocalHomologySphereEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualGlobalLocalH2Coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualLocalExceptionalClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualGlobalLocalH2Coordinates_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualLocalExceptionalClass_spans,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualLocalInclusionMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualLocalExceptionalClass_global_image,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualLocalH2_global_image,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualGlobalLocalHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualGlobalLocalH1_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy.actualGlobalLocalH2_finrank,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualLocalExteriorOverlap,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualLocalExteriorOverlap_isOpen,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualLocalExteriorOverlap_mem_iff,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.ActualOverlapRadius,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.ActualOverlapBand,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualOverlapBand_nonzero,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualOverlapBlowdown,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualOverlapBlowup,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualLocalOverlapBandHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualLocalOverlapProductHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualOverlapRadius_contractible,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualLocalOverlapHomotopySphere,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualLocalOverlapHomologySphereEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualLocalOverlap_pathConnectedSpace,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualLocalOverlapHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualLocalOverlapH1_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualLocalOverlapH2_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualLocalAbsoluteToRelativeH2_bijective,
    `KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology.actualLocalAbsoluteToRelativeH2Equiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology.actualSimplexJoin,
    `KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology.actualSimplexJoin_injective,
    `KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology.actualSimplexJoin_surjective,
    `KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology.actualSimplexEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology.actualSimplexEquiv_symm_join,
    `KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology.actualDegreeCofan,
    `KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology.actualDegreeDesc,
    `KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology.actualDegreeDesc_component,
    `KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology.actualDegreeIsColimit,
    `KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology.actualChainCofan,
    `KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology.actualChainIsColimit,
    `KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology.actualHomologyCofan,
    `KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology.actualHomologyIsColimit,
    `KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology.actualFiniteUnionHomologyEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology.actualFiniteUnionHomologyEquiv_inclusion,
    `KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision.actualGlobalExteriorImage,
    `KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision.actualGlobalLocalImage,
    `KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision.actualGlobalExteriorImage_isOpen,
    `KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision.actualGlobalLocalImage_isOpen,
    `KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision.actualGlobalExcisionCover,
    `KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision.actualGlobalLocalOverlap,
    `KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision.actualGlobalLocalOverlap_isOpen,
    `KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision.actualGlobalLocalRangeHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision.actualGlobalLocalRangeHomeomorph_value,
    `KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision.actualGlobalLocalRangeHomeomorph_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision.actualGlobalLocalRangeHomeomorph_symm_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision.actualGlobalLocalInclusionMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision.actualGlobalLocalInclusionMap_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision.actualGlobalRelativeExcisionEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision.actualGlobalRelativeExcisionEquiv_toLinearMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision.actualGlobalRelativeExcision_absolute_square,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturePointHomology.ActualClosedUnitFourBall,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturePointHomology.actualUnitBallInterior,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturePointHomology.actualUnitBallInterior_isOpen,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturePointHomology.actualUnitBallInteriorHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturePointHomology.actualClosedUnitFourBall_contractible,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturePointHomology.actualUnitBallLocalHomologyEuclideanIso,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturePointHomology.actualUnitBallPointComplementHomologySphereEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturePointHomology.actualPunctureCenter,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturePointHomology.actualPunctureCenter_interior,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturePointHomology.ActualPuncturePointComplement,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturePointHomology.actualPuncturePointHomologySphereEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturePointHomology.actualPuncturePointHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPushRadius,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPushCoordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPushRadius_bounds,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPushCoordinates_norm,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPushCoordinates_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPushCoordinates_sphere,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPuncturePushAmbient,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPuncturePoint_ne_center,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualInverseCoordinates_nonzero,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualInverseCoordinates_ball,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualCoordinateBall_subset_target,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPuncturePushAmbient_eq_self,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPuncturePushAmbient_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPuncturePushAmbient_in_closedBall,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPuncturePushAmbient_ne_center,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPuncturePushAmbient_one_not_mem,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPuncturePushAmbient_continuous,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPuncturePointPush,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPunctureShellProjection,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPunctureShellInclusion,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPuncturePushHomotopy,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPuncturePointShellHomotopyEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPuncturedSpaceHomologySphereEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush.actualPuncturedSpaceHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.ActualPreBlowupBall,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.ActualPreBlowupBalls,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupBallMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupBallMap_injective,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupBallMap_isOpenMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupBallMap_isOpenEmbedding,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupBallsMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupBallsMap_mem_outer,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupBallsMap_injective,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupBallsMap_isOpenEmbedding,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupBallUnion,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupBallUnion_isOpen,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualExteriorBallCover,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupOverlap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupBallOverlap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupBallOverlap_mem_iff,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupBallUnionHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupBallUnionHomeomorph_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualPreBlowupBallUnionHomeomorph_symm_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualExteriorRelativeExcisionEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover.actualExteriorRelativeExcisionEquiv_toLinearMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorLowHomology.actualPreBlowupBall_contractible,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorLowHomology.actualPreBlowupBallsHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorLowHomology.actualPreBlowupOverlapBandHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorLowHomology.actualPreBlowupOverlapHomologyEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorLowHomology.actualPreBlowupBallOverlapHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorLowHomology.actualPreBlowupOverlapUnionHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorLowHomology.actualPreBlowupOverlapHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorLowHomology.actualPreBlowupRelativeHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorLowHomology.actualExteriorRelativeHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorLowHomology.actualExteriorHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorLowHomology.actualExteriorH1_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorLowHomology.actualExteriorH2_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorLowHomology.actualGlobalExteriorRangeHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualExteriorLowHomology.actualGlobalExteriorImageHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis.actualLocalUnionH2Coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis.actualLocalUnionExceptionalClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis.actualLocalUnionH2Coordinates_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis.actualLocalUnionH1_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis.actualOverlapUnionHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis.actualGlobalOverlapHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis.actualLocalUnionAbsoluteToRelativeH2Equiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis.actualLocalToGlobalRelativeH2Equiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis.actualLocalToGlobalRelativeH2Equiv_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis.actualGlobalRelativeH2Coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis.actualLocalUnionExceptionalClass_global_image,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis.actualGlobalRelativeH2Coordinates_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis.actualGlobalRelativeH2Coordinates_combination,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis.actualGlobalRelativeExceptionalCombination_bijective,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis.actualExceptionalCombination_injective,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis.actualGlobalAbsoluteToExteriorRelativeH2Equiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis.actualGlobalH2ExceptionalCoordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis.actualGlobalH2ExceptionalCoordinates_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis.actualGlobalH2ExceptionalCoordinates_combination,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis.actualExceptionalCombination_bijective,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis.actualGlobalH2_finrank,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis.actualOriginalH2FreeRankGoal,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientH1.actualOverlapChosenPoint,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientH1.actualOverlapComponentInclusion,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientH1.actualOverlapH0Retraction,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientH1.actualOverlapH0Retraction_joined,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientH1.actualGlobalOverlapH0_inclusion_injective,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientH1.actualLocalUnionRelativeH1_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientH1.actualGlobalExteriorRelativeH1_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientH1.actualGlobalBlowupH1_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientH1.actualOriginalH1ZeroGoal,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison.actualGlobalBlowdownToShellMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison.actualGlobalBlowdownToShellMap_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison.actualLocalBlowdownRawBallMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison.actualLocalUnionBlowdownRawMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison.actualLocalUnionBlowdownRawMap_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison.actualGlobalBlowdown_local_square,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison.actualOverlapBandNormalizerHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison.actualLocalOverlapBlowdownHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison.actualOverlapUnionBlowdownHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison.actualGlobalOverlapBlowdownHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison.actualGlobalOverlapBlowdownHomeomorph_eq_restriction,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison.actualGlobalBlowdown_exterior_restriction,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison.actualGlobalBlowdown_relative_excision_square,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownRelativeH4.actualLocalUnionHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownRelativeH4.actualLocalUnionConnectingH4Equiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownRelativeH4.actualPreBlowupConnectingH4Equiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownRelativeH4.actualOverlapBlowdownHomologyEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownRelativeH4.actualOverlapBlowdownHomologyEquiv_toLinearMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownRelativeH4.actualLocalRelativeBlowdownH4Equiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownRelativeH4.actualLocalRelativeBlowdownH4Equiv_toLinearMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownRelativeH4.actualGlobalRelativeBlowdownH4Equiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownRelativeH4.actualGlobalRelativeBlowdownH4Equiv_toLinearMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownRelativeH4.actualLocalUnionRelativeH3_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualBlowdownRelativeH4.actualGlobalExteriorRelativeH3_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientHigherHomology.actualBlowdownExteriorHomologyEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientHigherHomology.actualBlowdownExteriorHomologyEquiv_toLinearMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientHigherHomology.actualGlobalBlowdown_subspace_square,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientHigherHomology.actualGlobalExteriorH3Inclusion_surjective,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientHigherHomology.actualShellExteriorH3Inclusion_surjective,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientHigherHomology.actualGlobalBlowdownH3_bijective,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientHigherHomology.actualGlobalBlowdownH3Equiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientHigherHomology.actualGlobalBlowupH3Coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientHigherHomology.actualGlobalBlowupH4_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientHigherHomology.actualGlobalExteriorRelativeHighHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientHigherHomology.actualGlobalBlowupHigherHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientIntegralTopology.actualOriginalBasicIntegralHomologyGoal,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientIntegralTopology.actualOriginalBoundaryAbsoluteToRelativeH2Equiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientIntegralTopology.actualOriginalBoundaryRelativeH2Coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientIntegralTopology.actualOriginalBoundaryRelativeH2Coordinates_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientHomologyConsequences.actualGlobalBlowupH3_finrank,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientHomologyConsequences.actualOriginalRemainingHomologySizes,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientHomologyConsequences.actualGlobalBlowupH2_finrank_total,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientHomologyConsequences.actualOriginalAmbientEulerCharacteristic,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualScaledEndTime,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualScaledEndTime_at_seam,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualScaledEndTime_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualScaledEndTime_one,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualScaledEndTime_continuous,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualAttachContractionPieces,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualAttachContractionPieces_respects,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualAttachContraction,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualAttachContraction_core,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualAttachContraction_end,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualAttachContractionPieces_continuous,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualAttachContraction_continuous,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualAttachContraction_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualAttachContraction_one,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualAttachCollapseMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualAttachCoreMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualAttachCoreHomotopy,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.actualAttachHomotopyCore,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.originalAmbientHomotopyCore,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.originalAmbientIntegralHomologyEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.originalAmbientIntegralHomologyEquiv_toLinearMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.originalAmbientIntegralHomologyEquiv_symm_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy.originalAmbientIntegralHomology_finrank_eq
  ] do
    if env.contains name then
      throwError "Existing declaration cannot be replaced: {name}"

section AmbientExactBody01

/-!
Connectivity and original integral H0 of the actual compact GlobalBlowup d.

The punctured ambient space is the original closed unit four-ball with the
actual chart ball removed. Its connected boundary is used to prove connectivity
of that same complement. The original proper surjective blowdown has exactly
the original exceptional S2 fibers and singleton fibers elsewhere. These
actual fibers supply connectivity of the actual quotient; its already built
half-space atlas supplies local path connectivity. Original integral H0 is
then computed by the original singular augmentation.

No ambient H1/H2, H3, fundamental four-chain, Poincare duality, intersection
form, normal Euler, ambient Euler, signature or completed-cylinder homotopy
equivalence is asserted here.
-/

noncomputable section
open Set Function Filter Manifold Topology Module
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualCompactAmbientH0

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology

universe u

/-- Removing an open set with connected frontier from a closed connected set
preserves connectedness when its entire closure lies inside the original set.
The actual chart-ball hypotheses are supplied below, rather than assumed for d. -/
theorem isConnected_sdiff_of_connected_frontier
    {X : Type u} [TopologicalSpace X] {C U : Set X}
    (hCclosed : IsClosed C) (hC : IsConnected C) (hU : IsOpen U)
    (hUC : closure U ⊆ C) (hfront : IsConnected (frontier U)) :
    IsConnected (C \ U) := by
  have hSclosed : IsClosed (C \ U) := hCclosed.sdiff hU
  have hfrontS : frontier U ⊆ C \ U := by
    intro x hx
    exact ⟨hUC hx.1, by simpa only [hU.interior_eq] using hx.2⟩
  refine ⟨hfront.nonempty.mono hfrontS, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hSclosed]
  intro A B hA hB hcover hdisjoint
  have hside : ∀ (P Q : Set X), IsClosed P → IsClosed Q →
      C \ U ⊆ P ∪ Q → Disjoint P Q → frontier U ⊆ P → C \ U ⊆ P := by
    intro P Q hP hQ hPQ hd hFP
    have hwhole : C ⊆ (P ∪ closure U) ∪ (Q ∩ (C \ U)) := by
      intro x hx
      by_cases hxU : x ∈ U
      · exact Or.inl (Or.inr (subset_closure hxU))
      · rcases hPQ ⟨hx, hxU⟩ with hp | hq
        · exact Or.inl (Or.inl hp)
        · exact Or.inr ⟨hq, hx, hxU⟩
    have hdwhole : Disjoint (P ∪ closure U) (Q ∩ (C \ U)) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      rcases hx with hp | hc
      · exact Set.disjoint_left.mp hd hp hy.1
      · have hf : x ∈ frontier U :=
          ⟨hc, by simpa only [hU.interior_eq] using hy.2.2⟩
        exact Set.disjoint_left.mp hd (hFP hf) hy.1
    rcases (isPreconnected_iff_subset_of_fully_disjoint_closed hCclosed).mp
        hC.isPreconnected (P ∪ closure U) (Q ∩ (C \ U))
        (hP.union isClosed_closure) (hQ.inter hSclosed) hwhole hdwhole with hl | hr
    · intro x hx
      rcases hl hx.1 with hp | hc
      · exact hp
      · exact hFP ⟨hc, by simpa only [hU.interior_eq] using hx.2⟩
    · obtain ⟨x, hx⟩ := hfront.nonempty
      exact (Set.disjoint_left.mp hd (hFP hx) (hr (hUC hx.1)).1).elim
  have hfcover : frontier U ⊆ A ∪ B := hfrontS.trans hcover
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_frontier).mp
      hfront.isPreconnected A B hA hB hfcover hdisjoint with ha | hb
  · exact Or.inl (hside A B hA hB hcover hdisjoint ha)
  · exact Or.inr (hside B A hB hA
      (fun x hx => (hcover hx).symm) hdisjoint.symm hb)

/-- Connectedness of the original coordinate sphere uses its literal S3
parametrization, without replacing the given chart by a radial model. -/
theorem actualCoordinateSphere_isConnected
    {K : Representative} (d : ImmersedDisk K) :
    IsConnected (coordinateSphere (punctureGeometry d).chart (punctureGeometry d).radius) := by
  have hrank : 1 < Module.rank ℝ E4 := by
    rw [← Module.finrank_eq_rank ℝ E4]
    norm_num
  exact (isConnected_sphere hrank (0 : E4) (punctureGeometry d).radius_pos.le).image
    (punctureGeometry d).chart (punctureGeometry d).smooth.continuous.continuousOn

/-- The actual closed chart-ball complement is connected for every original disk. -/
theorem actualPuncturedSpace_isConnected
    {K : Representative} (d : ImmersedDisk K) :
    IsConnected (PuncturedSpace d : Set E4) := by
  apply isConnected_sdiff_of_connected_frontier Metric.isClosed_closedBall
    (Metric.isConnected_closedBall (by norm_num : (0 : ℝ) ≤ 1))
    (coordinateBall_isOpen _ (punctureGeometry d).chart_ball)
  · rw [closure_coordinateBall _ (punctureGeometry d).smooth.continuous
      (punctureGeometry d).radius_pos]
    rintro x ⟨v, hv, rfl⟩
    exact Metric.ball_subset_closedBall ((punctureGeometry d).target
      ((punctureGeometry d).chart.map_source ((punctureGeometry d).chart_ball hv)))
  · rw [frontier_coordinateBall _ (punctureGeometry d).smooth.continuous
      (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball]
    exact actualCoordinateSphere_isConnected d

/-- The retained original exceptional two-sphere is connected. -/
theorem actualBlowupSphere_isConnected :
    IsConnected (Metric.sphere (0 : BlowupE3) 1) := by
  apply isConnected_sphere
  · rw [← Module.finrank_eq_rank ℝ BlowupE3]
    norm_num [BlowupE3]
  · norm_num

/-- Every fiber of the original blowdown is its actual exceptional sphere or
an actual singleton; no connected-fiber hypothesis is introduced. -/
theorem actualGlobalBlowdown_fiber_isConnected
    {K : Representative} (d : ImmersedDisk K) (q : PuncturedSpace d) :
    IsConnected ((globalBlowdownToShell d) ⁻¹' {q}) := by
  by_cases hq : (q : E4) ∈ doubleImages d.map
  · let y : ActualDoublePoint d := ⟨q.val, hq⟩
    have hf : (globalBlowdownToShell d) ⁻¹' {q} = range (globalExceptionalMap d y) := by
      rw [← globalBlowdown_center_fiber d y]
      ext x
      change (globalBlowdownToShell d x = q) ↔ globalBlowdown d x = y.val
      exact Subtype.ext_iff
    rw [hf]
    letI : ConnectedSpace BlowupSphere :=
      isConnected_iff_connectedSpace.mp actualBlowupSphere_isConnected
    exact isConnected_range (globalExceptionalMap_continuous d y)
  · obtain ⟨x, hx⟩ := globalBlowdownToShell_surjective d q
    have hf : (globalBlowdownToShell d) ⁻¹' {q} = {x} := by
      ext z
      change (globalBlowdownToShell d z = q) ↔ z = x
      constructor
      · intro hz
        have hval : globalBlowdown d z = (q : E4) := congrArg Subtype.val hz
        exact globalBlowdown_injective_off_double d z x
          (congrArg Subtype.val (hz.trans hx.symm)) (hval.symm ▸ hq)
      · rintro rfl
        exact hx
    rw [hf]
    exact isConnected_singleton

/-- Actual connectivity of the same original compact quotient GlobalBlowup d. -/
theorem actualGlobalBlowup_connectedSpace
    {K : Representative} (d : ImmersedDisk K) : ConnectedSpace (GlobalBlowup d) := by
  letI : ConnectedSpace (PuncturedSpace d) :=
    isConnected_iff_connectedSpace.mp (actualPuncturedSpace_isConnected d)
  have hq := (globalBlowdownToShell_isProperMap d).isClosedMap.isQuotientMap
    (globalBlowdownToShell_continuous d) (globalBlowdownToShell_surjective d)
  have hc := hq.isCoinducing.isConnected_preimage_of_isClosed
    (actualGlobalBlowdown_fiber_isConnected d) isClosed_univ isConnected_univ
  rw [Set.preimage_univ] at hc
  exact connectedSpace_iff_univ.mpr hc

/-- The already constructed original half-space atlas upgrades this actual
connectivity to path connectivity on the same quotient. -/
theorem actualGlobalBlowup_pathConnectedSpace
    {K : Representative} (d : ImmersedDisk K) : PathConnectedSpace (GlobalBlowup d) := by
  letI := actualGlobalBlowup_connectedSpace d
  letI : LocallyPathConnectedSpace (GlobalBlowup d) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) (GlobalBlowup d)
  exact PathConnectedSpace.of_locallyPathConnectedSpace

/-- The original integral singular augmentation on the actual compact ambient
space is an equivalence with Z. The required path connectivity was just supplied. -/
def actualGlobalBlowup_homologyZeroEquiv
    {K : Representative} (d : ImmersedDisk K) :
    integralSingularHomology 0 (GlobalBlowup d) ≃ₗ[ℤ] ℤ := by
  letI := actualGlobalBlowup_pathConnectedSpace d
  exact integralSingularHomologyZeroEquiv

/-- The corresponding actual original integral H0 rank is one. -/
theorem actualGlobalBlowup_homologyZero_finrank
    {K : Representative} (d : ImmersedDisk K) :
    Module.finrank ℤ (integralSingularHomology 0 (GlobalBlowup d)) = 1 := by
  rw [(actualGlobalBlowup_homologyZeroEquiv d).finrank_eq]
  exact Module.finrank_self ℤ

end KnotHolonomy.ContractRevision20261027.NativeActualCompactAmbientH0
end
end AmbientExactBody01

section AmbientExactBody02

/-!
Actual local topology of every original exceptional neighborhood.

Real scalar multiplication in the original complex fiber preserves its literal
Hermitian projector equation. For all t in [0,1], it stays inside the original
physical E4 radius bound of globalLocalOpen d y. This gives an actual homotopy
equivalence to the same retained S2, with inverse the original exceptional map.

The local H2 coordinate uses the existing sphere2EquatorCoordinatesZ and its
already normalized positive generator. Its actual inclusion into GlobalBlowup d
sends that generator to the original exceptionalClass d y. Local H1 and other
positive degrees except two vanish. The global Mayer--Vietoris/excision step,
global exceptional basis, Poincare duality, Q, Euler and signature remain open.
-/

noncomputable section
open Set Function Manifold Topology Module ContinuousMap
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open DifferentialGeometry.Topology

/-- Scale the actual complex fiber while retaining its original sphere direction. -/
def actualLocalBlowupScale (r : ℝ) (x : LocalBlowup) : LocalBlowup :=
  ⟨(r • localBlowdown x, localBlowupSphere x), by
    apply (localBlowup_mem_iff _).mpr
    have hx := (localBlowup_mem_iff x.val).mp x.property
    constructor
    · change (1 - (blowupHeight x.val.2 : ℂ)) * (r • x.val.1.1) =
        star (blowupComplex x.val.2) * (r • x.val.1.2)
      rw [mul_smul_comm, mul_smul_comm, hx.1]
    · change (1 + (blowupHeight x.val.2 : ℂ)) * (r • x.val.1.2) =
        blowupComplex x.val.2 * (r • x.val.1.1)
      rw [mul_smul_comm, mul_smul_comm, hx.2]⟩

@[simp] theorem actualLocalBlowupScale_sphere (r : ℝ) (x : LocalBlowup) :
    localBlowupSphere (actualLocalBlowupScale r x) = localBlowupSphere x := rfl

@[simp] theorem actualLocalBlowupScale_blowdown (r : ℝ) (x : LocalBlowup) :
    localBlowdown (actualLocalBlowupScale r x) = r • localBlowdown x := rfl

/-- This is scaling in the original physical E4 coordinates, not a replacement C2 norm. -/
theorem actualLocalBlowupScale_realBlowdown (r : ℝ) (x : LocalBlowup) :
    realBlowdown (actualLocalBlowupScale r x) = r • realBlowdown x :=
  complexFour.map_smul r (localBlowdown x)

theorem actualLocalBlowupScale_continuous :
    Continuous (fun p : ℝ × LocalBlowup => actualLocalBlowupScale p.1 p.2) :=
  ((continuous_fst.smul (localBlowdown_continuous.comp continuous_snd)).prodMk
    (localBlowupSphere_continuous.comp continuous_snd)).subtype_mk _

@[simp] theorem actualLocalBlowupScale_zero (x : LocalBlowup) :
    actualLocalBlowupScale 0 x = exceptionalPoint (localBlowupSphere x) := by
  apply Subtype.ext
  change ((0 : ℝ) • localBlowdown x, localBlowupSphere x) =
    ((0, 0), localBlowupSphere x)
  simp only [zero_smul]
  rfl

@[simp] theorem actualLocalBlowupScale_one (x : LocalBlowup) :
    actualLocalBlowupScale 1 x = x := by
  apply Subtype.ext
  change ((1 : ℝ) • x.val.1, x.val.2) = x.val
  simp only [one_smul]

@[simp] theorem actualLocalBlowupScale_exceptional (r : ℝ) (s : BlowupSphere) :
    actualLocalBlowupScale r (exceptionalPoint s) = exceptionalPoint s := by
  apply Subtype.ext
  change (r • (0 : ℂ × ℂ), s) = (0, s)
  rw [smul_zero]

variable {K : Representative}

/-- The whole closed homotopy parameter stays inside each actual original
open physical-radius piece, including its exceptional zero fiber. -/
theorem actualGlobalLocalScale_mem (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (t : unitInterval) (x : globalLocalOpen d y) :
    actualLocalBlowupScale (t : ℝ) x.val ∈ globalLocalOpen d y := by
  change ‖realBlowdown (actualLocalBlowupScale (t : ℝ) x.val)‖ < _
  rw [actualLocalBlowupScale_realBlowdown, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg t.property.1]
  calc
    (t : ℝ) * ‖realBlowdown x.val‖ ≤ 1 * ‖realBlowdown x.val‖ :=
      mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)
    _ = ‖realBlowdown x.val‖ := one_mul _
    _ < (disjointDoublePointSites d y).radius := x.property

def actualGlobalLocalScale (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (t : unitInterval) (x : globalLocalOpen d y) : globalLocalOpen d y :=
  ⟨actualLocalBlowupScale (t : ℝ) x.val, actualGlobalLocalScale_mem d y t x⟩

theorem actualGlobalLocalScale_continuous (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Continuous (fun p : unitInterval × globalLocalOpen d y =>
      actualGlobalLocalScale d y p.1 p.2) :=
  (actualLocalBlowupScale_continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

def actualLocalSphereMap (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    C(globalLocalOpen d y, BlowupSphere) :=
  ⟨fun x => localBlowupSphere x.val,
    localBlowupSphere_continuous.comp continuous_subtype_val⟩

def actualLocalExceptionalMap (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    C(BlowupSphere, globalLocalOpen d y) :=
  ⟨globalExceptionalLocal d y, exceptionalPoint_continuous.subtype_mk _⟩

/-- The original exceptional inclusion following the actual sphere projection
is homotopic to identity inside that same original open local piece. -/
def actualLocalExceptionalHomotopy (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContinuousMap.Homotopy
      ((actualLocalExceptionalMap d y).comp (actualLocalSphereMap d y))
      (ContinuousMap.id (globalLocalOpen d y)) where
  toFun p := actualGlobalLocalScale d y p.1 p.2
  continuous_toFun := actualGlobalLocalScale_continuous d y
  map_zero_left x := by
    apply Subtype.ext
    exact actualLocalBlowupScale_zero x.val
  map_one_left x := by
    apply Subtype.ext
    exact actualLocalBlowupScale_one x.val

/-- Each original actual local piece deformation retracts onto its retained
exceptional sphere; the inverse is exactly the original exceptional inclusion. -/
def actualGlobalLocalHomotopySphere (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    globalLocalOpen d y ≃ₕ BlowupSphere where
  toFun := actualLocalSphereMap d y
  invFun := actualLocalExceptionalMap d y
  left_inv := ⟨actualLocalExceptionalHomotopy d y⟩
  right_inv := by
    have h : (actualLocalSphereMap d y).comp (actualLocalExceptionalMap d y) =
        ContinuousMap.id BlowupSphere := by
      ext s
      rfl
    rw [h]

def actualGlobalLocalHomologySphereEquiv (n : ℕ) (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    integralSingularHomology n (globalLocalOpen d y) ≃ₗ[ℤ]
      integralSingularHomology n BlowupSphere :=
  integralSingularHomologyHomotopyEquiv n (actualGlobalLocalHomotopySphere d y)

/-- The original positive sphere coordinate fixes the local degree-two sign. -/
def actualGlobalLocalH2Coordinates (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    integralSingularHomology 2 (globalLocalOpen d y) ≃ₗ[ℤ] ℤ :=
  (actualGlobalLocalHomologySphereEquiv 2 d y).trans sphere2EquatorCoordinatesZ

/-- The local class uses the SAME positive outward sphere generator as
the original exceptionalClass, with the SAME original exceptional inclusion. -/
def actualLocalExceptionalClass (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    integralSingularHomology 2 (globalLocalOpen d y) :=
  integralSingularHomologyMap 2 (actualLocalExceptionalMap d y) sphere2EquatorGeneratorZ

theorem actualGlobalLocalH2Coordinates_exceptional (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    actualGlobalLocalH2Coordinates d y (actualLocalExceptionalClass d y) = 1 := by
  exact (congrArg sphere2EquatorCoordinatesZ
    ((actualGlobalLocalHomologySphereEquiv 2 d y).apply_symm_apply
      (show integralSingularHomology 2 BlowupSphere from sphere2EquatorGeneratorZ))).trans
    sphere2EquatorCoordinatesZ_generator

/-- Every actual class in the local piece is its unique original positive
exceptional-generator multiple. This does not assert global independence. -/
theorem actualLocalExceptionalClass_spans (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (a : integralSingularHomology 2 (globalLocalOpen d y)) :
    actualGlobalLocalH2Coordinates d y a • actualLocalExceptionalClass d y = a := by
  apply (actualGlobalLocalH2Coordinates d y).injective
  rw [map_zsmul, actualGlobalLocalH2Coordinates_exceptional]
  simp

def actualLocalInclusionMap (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    C(globalLocalOpen d y, GlobalBlowup d) :=
  ⟨globalLocalSiteInclusion d y, (globalLocalSiteInclusion_isOpenEmbedding d y).continuous⟩

/-- The image is the literal original exceptionalClass d y, not a freely
chosen class with the same rank or an assumed diagonal intersection value. -/
theorem actualLocalExceptionalClass_global_image (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    integralSingularHomologyMap 2 (actualLocalInclusionMap d y)
      (actualLocalExceptionalClass d y) = exceptionalClass d y := by
  have hc : (actualLocalInclusionMap d y).comp (actualLocalExceptionalMap d y) =
      (⟨globalExceptionalMap d y, globalExceptionalMap_continuous d y⟩ :
        C(BlowupSphere, GlobalBlowup d)) := by
    ext s
    rfl
  have h := integralSingularHomologyMap_comp 2
    (actualLocalExceptionalMap d y) (actualLocalInclusionMap d y)
  rw [hc] at h
  exact (LinearMap.congr_fun h
    (show integralSingularHomology 2 BlowupSphere from sphere2EquatorGeneratorZ)).symm

/-- Inclusion of every local H2 class has its actual original exceptional
coefficient. A claim about all global classes requires the missing cover step. -/
theorem actualLocalH2_global_image (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (a : integralSingularHomology 2 (globalLocalOpen d y)) :
    integralSingularHomologyMap 2 (actualLocalInclusionMap d y) a =
      actualGlobalLocalH2Coordinates d y a • exceptionalClass d y := by
  conv_lhs => rw [← actualLocalExceptionalClass_spans d y a]
  rw [map_zsmul, actualLocalExceptionalClass_global_image]

/-- The actual original integral local homology vanishes in every positive
degree except two, by the supplied homotopy and existing actual sphere computation. -/
theorem actualGlobalLocalHomology_subsingleton (k : ℕ) (hk : k ≠ 0) (hk2 : k ≠ 2)
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Subsingleton (integralSingularHomology k (globalLocalOpen d y)) := by
  letI : Subsingleton (integralSingularHomology k BlowupSphere) :=
    integralSphereHomology_subsingleton 2 k BlowupE3 (by simp [BlowupE3]) hk hk2
  exact ⟨fun a b => (actualGlobalLocalHomologySphereEquiv k d y).injective
    (Subsingleton.elim _ _)⟩

theorem actualGlobalLocalH1_subsingleton (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Subsingleton (integralSingularHomology 1 (globalLocalOpen d y)) :=
  actualGlobalLocalHomology_subsingleton 1 (by omega) (by omega) d y

theorem actualGlobalLocalH2_finrank (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Module.finrank ℤ (integralSingularHomology 2 (globalLocalOpen d y)) = 1 := by
  rw [(actualGlobalLocalH2Coordinates d y).finrank_eq]
  exact Module.finrank_self ℤ

end KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy
end
end AmbientExactBody02

section AmbientExactBody03

/-!
Actual topology of each original exterior/local overlap in GlobalBlowup d.
The overlap is defined using the original quotient inclusions. Its physical
radius inequalities are proved from the existing actual gluing relation.
The original physical blowdown and its nonzero inverse identify it with the
actual E4 radial band, hence the original S3 times the actual open radius
interval. This supplies overlap H1/H2 vanishing and bijectivity of the original
local absolute-to-relative H2 map. Global excision, the global exceptional
basis, fundamental cycles, Q, Euler and signature remain separate obligations.
-/

noncomputable section
open Set Function Manifold Topology Module ContinuousMap
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusCover
open KnotHolonomy.Handoff20261011.IntegralHurewiczCoverKernel
open DifferentialGeometry.Topology

variable {K : Representative}

/-- Literal preimage of the actual exterior image under the actual local inclusion. -/
def actualLocalExteriorOverlap (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Set (globalLocalOpen d y) :=
  (globalLocalSiteInclusion d y) ⁻¹' range (globalExteriorInclusion d)

theorem actualLocalExteriorOverlap_isOpen (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    IsOpen (actualLocalExteriorOverlap d y) :=
  (globalExteriorInclusion_isOpenEmbedding d).isOpen_range.preimage
    (globalLocalSiteInclusion_isOpenEmbedding d y).continuous

/-- Exact overlap condition in the unchanged physical E4 norm. -/
theorem actualLocalExteriorOverlap_mem_iff (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) :
    x ∈ actualLocalExteriorOverlap d y ↔
      gluingInnerRadius d y < ‖realBlowdown x.val‖ := by
  rw [← globalLocalShell_mem_exterior_iff d y x]
  constructor
  · rintro ⟨q, hq⟩
    have hv : (q.val : E4) = globalLocalMap d ⟨y, x⟩ :=
      congrArg (globalBlowdown d) hq
    rw [← hv]
    exact q.property
  · intro hx
    let q : globalExteriorOpen d :=
      ⟨⟨globalLocalMap d ⟨y, x⟩, interior_subset (globalLocalMap_mem_shell_interior d ⟨y, x⟩)⟩,
        hx⟩
    exact ⟨q, (globalExterior_local_eq_iff d q ⟨y, x⟩).mpr rfl⟩

abbrev ActualOverlapRadius (d : ImmersedDisk K) (y : ActualDoublePoint d) :=
  Ioo (gluingInnerRadius d y) (disjointDoublePointSites d y).radius

abbrev ActualOverlapBand (d : ImmersedDisk K) (y : ActualDoublePoint d) :=
  radialBand (0 : E4) (ActualOverlapRadius d y)

theorem actualOverlapBand_nonzero (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (v : ActualOverlapBand d y) : (v : E4) ≠ 0 := by
  have hv : gluingInnerRadius d y < ‖(v : E4)‖ := by
    simpa only [dist_zero_right] using v.property.1
  intro h
  rw [h, norm_zero] at hv
  exact (not_lt_of_ge (gluing_radii_order d y).1.le) hv

def actualOverlapBlowdown (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : actualLocalExteriorOverlap d y) : ActualOverlapBand d y :=
  ⟨realBlowdown x.val.val, by
    change dist (realBlowdown x.val.val) 0 ∈ ActualOverlapRadius d y
    rw [dist_zero_right]
    exact ⟨(actualLocalExteriorOverlap_mem_iff d y x.val).mp x.property, x.val.property⟩⟩

def actualOverlapBlowup (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (v : ActualOverlapBand d y) : actualLocalExteriorOverlap d y := by
  let x : globalLocalOpen d y :=
    ⟨realBlowdownInverse (v : E4), by
      change ‖realBlowdown (realBlowdownInverse (v : E4))‖ < _
      rw [realBlowdown_inverse _ (actualOverlapBand_nonzero d y v)]
      simpa only [dist_zero_right] using v.property.2⟩
  refine ⟨x, (actualLocalExteriorOverlap_mem_iff d y x).mpr ?_⟩
  change gluingInnerRadius d y < ‖realBlowdown (realBlowdownInverse (v : E4))‖
  rw [realBlowdown_inverse _ (actualOverlapBand_nonzero d y v)]
  simpa only [dist_zero_right] using v.property.1

/-- Original physical blowdown and its original nonzero inverse on the actual overlap. -/
def actualLocalOverlapBandHomeomorph (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    actualLocalExteriorOverlap d y ≃ₜ ActualOverlapBand d y where
  toFun := actualOverlapBlowdown d y
  invFun := actualOverlapBlowup d y
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply realBlowdownInverse_blowdown
    exact actualOverlapBand_nonzero d y (actualOverlapBlowdown d y x)
  right_inv v := by
    apply Subtype.ext
    exact realBlowdown_inverse _ (actualOverlapBand_nonzero d y v)
  continuous_toFun :=
    (realBlowdown_smooth.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    have hi : Continuous (fun v : ActualOverlapBand d y => realBlowdownInverse (v : E4)) :=
      realBlowdownInverse_smoothOn.continuousOn.comp_continuous continuous_subtype_val
        (fun v => actualOverlapBand_nonzero d y v)
    exact (hi.subtype_mk _).subtype_mk _

/-- The literal open physical-radius interval and the same original S3. -/
def actualLocalOverlapProductHomeomorph (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    actualLocalExteriorOverlap d y ≃ₜ UnitS3 × ActualOverlapRadius d y :=
  (actualLocalOverlapBandHomeomorph d y).trans
    (radialBandHomeomorph (0 : E4) (ActualOverlapRadius d y)
      (fun r hr => (gluing_radii_order d y).1.trans hr.1)).symm

theorem actualOverlapRadius_contractible (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContractibleSpace (ActualOverlapRadius d y) :=
  (convex_Ioo (gluingInnerRadius d y) (disjointDoublePointSites d y).radius).contractibleSpace
    ⟨gluingMiddleRadius d y, (gluing_radii_order d y).2.1, (gluing_radii_order d y).2.2⟩

/-- This homotopy equivalence is induced by the displayed actual overlap coordinates. -/
def actualLocalOverlapHomotopySphere (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    actualLocalExteriorOverlap d y ≃ₕ UnitS3 := by
  letI := actualOverlapRadius_contractible d y
  exact (actualLocalOverlapProductHomeomorph d y).toHomotopyEquiv.trans
    (productContractibleHomotopyEquivZ UnitS3 (ActualOverlapRadius d y))

def actualLocalOverlapHomologySphereEquiv (n : ℕ) (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    integralSingularHomology n (actualLocalExteriorOverlap d y) ≃ₗ[ℤ]
      integralSingularHomology n UnitS3 :=
  integralSingularHomologyHomotopyEquiv n (actualLocalOverlapHomotopySphere d y)

theorem actualLocalOverlap_pathConnectedSpace (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    PathConnectedSpace (actualLocalExteriorOverlap d y) := by
  letI : PathConnectedSpace UnitS3 := unitSphere_pathConnected_of_finrank (by norm_num)
  letI := actualOverlapRadius_contractible d y
  exact (actualLocalOverlapProductHomeomorph d y).symm.pathConnectedSpace

theorem actualLocalOverlapHomology_subsingleton (k : ℕ) (hk : k ≠ 0) (hk3 : k ≠ 3)
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Subsingleton (integralSingularHomology k (actualLocalExteriorOverlap d y)) := by
  letI : Subsingleton (integralSingularHomology k UnitS3) :=
    integralSphereHomology_subsingleton 3 k E4 (by norm_num) hk hk3
  exact ⟨fun a b => (actualLocalOverlapHomologySphereEquiv k d y).injective
    (Subsingleton.elim _ _)⟩

theorem actualLocalOverlapH1_subsingleton (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Subsingleton (integralSingularHomology 1 (actualLocalExteriorOverlap d y)) :=
  actualLocalOverlapHomology_subsingleton 1 (by omega) (by omega) d y

theorem actualLocalOverlapH2_subsingleton (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Subsingleton (integralSingularHomology 2 (actualLocalExteriorOverlap d y)) :=
  actualLocalOverlapHomology_subsingleton 2 (by omega) (by omega) d y

/-- The original quotient-induced H2 map for this actual local pair is bijective. -/
theorem actualLocalAbsoluteToRelativeH2_bijective (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    Bijective (integralAbsoluteToRelative 2 (actualLocalExteriorOverlap d y)) := by
  letI := actualLocalOverlapH1_subsingleton d y
  letI := actualLocalOverlapH2_subsingleton d y
  exact ⟨absoluteToRelative_injective_of_vanishingZ 2 _,
    absoluteToRelative_surjective_of_inclusion_injectiveZ 1 _
      (fun _ _ _ => Subsingleton.elim _ _)⟩

def actualLocalAbsoluteToRelativeH2Equiv (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    integralSingularHomology 2 (globalLocalOpen d y) ≃ₗ[ℤ]
      integralRelativeHomology 2 (actualLocalExteriorOverlap d y) :=
  LinearEquiv.ofBijective (integralAbsoluteToRelative 2 (actualLocalExteriorOverlap d y))
    (actualLocalAbsoluteToRelativeH2_bijective d y)

end KnotHolonomy.ContractRevision20261027.NativeActualLocalOverlapTopology
end
end AmbientExactBody03

section AmbientExactBody04

/-!
Actual integral singular homology of a finite disjoint union.

Every original singular simplex has connected domain and therefore lies in
one original component. The actual singular chain basis then proves the
coproduct universal property of the original inclusion chain maps. Finite
additivity of the original homology functor gives the corresponding homology
equivalence, with each original inclusion identified with its literal single
coordinate. No homology ranks, component vanishing, or global exceptional
basis is assumed here.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits ContinuousMap Module Function
open scoped Topology Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology

open DifferentialGeometry.Topology

universe u
variable {ι : Type} (X : ι → Type u) [∀ i, TopologicalSpace (X i)]

/-- The literal original simplex map of the original component inclusion. -/
def actualSimplexJoin (n : ℕ) :
    (Σ i, integralSingularSimplex n (X i)) → integralSingularSimplex n (Σ i, X i)
  | ⟨i, σ⟩ => integralSingularSimplexMap n (ContinuousMap.sigmaMk i) σ

theorem actualSimplexJoin_injective (n : ℕ) : Injective (actualSimplexJoin X n) := by
  rintro ⟨i, σ⟩ ⟨j, τ⟩ h
  have hf := congrArg (integralSingularSimplexEquiv n (Σ i, X i)) h
  have hp : ∀ t, (Sigma.mk i (integralSingularSimplexEquiv n (X i) σ t) : Σ i, X i) =
      Sigma.mk j (integralSingularSimplexEquiv n (X j) τ t) := by
    intro t
    exact congrArg (fun f : C(Convexity.StdSimplex ℝ (Fin (n + 1)), Σ i, X i) => f t) hf
  have hij : i = j := congrArg Sigma.fst (hp (Convexity.StdSimplex.single 0))
  subst j
  have hστ : σ = τ := by
    apply (integralSingularSimplexEquiv n (X i)).injective
    ext t
    exact sigma_mk_injective (hp t)
  subst τ
  rfl

theorem actualSimplexJoin_surjective (n : ℕ) : Surjective (actualSimplexJoin X n) := by
  intro σ
  obtain ⟨i, g, hg, he⟩ :=
    (integralSingularSimplexEquiv n (Σ i, X i) σ).continuous.exists_lift_sigma
  refine ⟨⟨i, (integralSingularSimplexEquiv n (X i)).symm ⟨g, hg⟩⟩, ?_⟩
  apply (integralSingularSimplexEquiv n (Σ i, X i)).injective
  rw [actualSimplexJoin, integralSingularSimplexMap_apply, Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  exact (congrFun he t).symm

def actualSimplexEquiv (n : ℕ) :
    (Σ i, integralSingularSimplex n (X i)) ≃ integralSingularSimplex n (Σ i, X i) :=
  Equiv.ofBijective (actualSimplexJoin X n)
    ⟨actualSimplexJoin_injective X n, actualSimplexJoin_surjective X n⟩

@[simp] theorem actualSimplexEquiv_symm_join (n : ℕ)
    (p : Σ i, integralSingularSimplex n (X i)) :
    (actualSimplexEquiv X n).symm (actualSimplexJoin X n p) = p :=
  (actualSimplexEquiv X n).symm_apply_apply p

def actualDegreeCofan (n : ℕ) : Cofan (fun i => (integralSingularChains (X i)).X n) :=
  Cofan.mk ((integralSingularChains (Σ i, X i)).X n)
    (fun i => (integralSingularChainMap (ContinuousMap.sigmaMk i)).f n)

def actualDegreeDesc (n : ℕ)
    (s : Cofan (fun i => (integralSingularChains (X i)).X n)) :
    (integralSingularChains (Σ i, X i)).X n ⟶ s.pt :=
  ModuleCat.ofHom ((integralSingularChainBasis n (Σ i, X i)).constr ℕ
    (fun σ => let p := (actualSimplexEquiv X n).symm σ
              s.inj p.1 (integralSimplexChain n p.2)))

@[simp] theorem actualDegreeDesc_component (n : ℕ)
    (s : Cofan (fun i => (integralSingularChains (X i)).X n))
    (i : ι) (σ : integralSingularSimplex n (X i)) :
    actualDegreeDesc X n s (integralSimplexChain n (actualSimplexJoin X n ⟨i, σ⟩)) =
      s.inj i (integralSimplexChain n σ) := by
  change (integralSingularChainBasis n (Σ i, X i)).constr (M' := s.pt) ℕ _
    (integralSimplexChain n (actualSimplexJoin X n ⟨i, σ⟩)) = _
  rw [← integralSingularChainBasis_apply, Basis.constr_basis,
    actualSimplexEquiv_symm_join]

/-- The universal property is proved using the actual original simplex basis. -/
def actualDegreeIsColimit (n : ℕ) : IsColimit (actualDegreeCofan X n) := by
  refine Cofan.IsColimit.mk _ (actualDegreeDesc X n) ?_ ?_
  · intro s i
    apply ModuleCat.hom_ext
    apply (integralSingularChainBasis n (X i)).ext
    intro σ
    change actualDegreeDesc X n s
      ((integralSingularChainMap (ContinuousMap.sigmaMk i)).f n
        (integralSingularChainBasis n (X i) σ)) = s.inj i (integralSingularChainBasis n (X i) σ)
    simp only [integralSingularChainBasis_apply, integralSimplexChain_map]
    exact actualDegreeDesc_component X n s i σ
  · intro s m hm
    apply ModuleCat.hom_ext
    apply (integralSingularChainBasis n (Σ i, X i)).ext
    intro σ
    obtain ⟨⟨i, τ⟩, rfl⟩ := actualSimplexJoin_surjective X n σ
    change m (integralSingularChainBasis n (Σ i, X i) (actualSimplexJoin X n ⟨i, τ⟩)) =
      actualDegreeDesc X n s
        (integralSingularChainBasis n (Σ i, X i) (actualSimplexJoin X n ⟨i, τ⟩))
    rw [integralSingularChainBasis_apply, actualDegreeDesc_component]
    change m (integralSimplexChain n
      (integralSingularSimplexMap n (ContinuousMap.sigmaMk i) τ)) = _
    rw [← integralSimplexChain_map]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hm i))
      (integralSimplexChain n τ)

def actualChainCofan : Cofan (fun i => integralSingularChains (X i)) :=
  Cofan.mk (integralSingularChains (Σ i, X i))
    (fun i => integralSingularChainMap (ContinuousMap.sigmaMk i))

/-- The actual inclusion chain maps jointly give the coproduct chain complex. -/
def actualChainIsColimit : IsColimit (actualChainCofan X) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  exact (isColimitMapCoconeCofanMkEquiv
    (HomologicalComplex.eval (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n)
    (fun i => integralSingularChains (X i))
    (fun i => integralSingularChainMap (ContinuousMap.sigmaMk i))).symm
      (actualDegreeIsColimit X n)

variable [Fintype ι]

/-- Use the pointwise ORIGINAL integral module actions on the homology factors. -/
local instance actualHomologyPiModule (n : ℕ) :
    Module ℤ (∀ i, integralSingularHomology n (X i)) :=
  Pi.module ι (fun i => integralSingularHomology n (X i)) ℤ

def actualHomologyCofan (n : ℕ) : Cofan (fun i => integralSingularHomology n (X i)) :=
  Cofan.mk (integralSingularHomology n (Σ i, X i))
    (fun i => ModuleCat.ofHom (integralSingularHomologyMap n (ContinuousMap.sigmaMk i)))

/-- Finite additivity is applied to the actual chain coproduct just constructed. -/
def actualHomologyIsColimit (n : ℕ) : IsColimit (actualHomologyCofan X n) :=
  isColimitCofanMkObjOfIsColimit
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n)
    (fun i => integralSingularChains (X i))
    (fun i => integralSingularChainMap (ContinuousMap.sigmaMk i))
    (actualChainIsColimit X)

/-- Integral homology of the literal finite union, without a replacement space. -/
def actualFiniteUnionHomologyEquiv (n : ℕ) :
    integralSingularHomology n (Σ i, X i) ≃ₗ[ℤ] ∀ i, integralSingularHomology n (X i) := by
  classical
  exact ((actualHomologyIsColimit X n).coconePointUniqueUpToIso
    (ModuleCat.coproductCoconeIsColimit (fun i => integralSingularHomology n (X i)))).toLinearEquiv.trans
      (DirectSum.linearEquivFunOnFintype ℤ ι (fun i => integralSingularHomology n (X i)))

/-- Each ORIGINAL inclusion gives its same component, with coefficient +1. -/
theorem actualFiniteUnionHomologyEquiv_inclusion (n : ℕ) (i : ι)
    (a : integralSingularHomology n (X i)) :
    actualFiniteUnionHomologyEquiv X n
      (integralSingularHomologyMap n (ContinuousMap.sigmaMk i) a) = Pi.single i a := by
  classical
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (actualHomologyIsColimit X n)
    (ModuleCat.coproductCoconeIsColimit (fun i => integralSingularHomology n (X i)))
    (Discrete.mk i)
  have hv := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) a
  change DirectSum.linearEquivFunOnFintype ℤ ι
    (fun j => integralSingularHomology n (X j))
    (((actualHomologyIsColimit X n).coconePointUniqueUpToIso
      (ModuleCat.coproductCoconeIsColimit (fun j => integralSingularHomology n (X j)))).hom
        (integralSingularHomologyMap n (ContinuousMap.sigmaMk i) a)) = _
  change ((actualHomologyIsColimit X n).coconePointUniqueUpToIso
      (ModuleCat.coproductCoconeIsColimit (fun j => integralSingularHomology n (X j)))).hom
        (integralSingularHomologyMap n (ContinuousMap.sigmaMk i) a) =
      DirectSum.lof ℤ ι (fun j => integralSingularHomology n (X j)) i a at hv
  exact congrArg (DirectSum.linearEquivFunOnFintype ℤ ι
    (fun j => integralSingularHomology n (X j))) hv

end KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology
end
end AmbientExactBody04

section AmbientExactBody05

/-!
Actual excision for the original GlobalBlowup quotient.

The open cover is formed by the two ORIGINAL quotient inclusions. Its cover
and openness hypotheses are supplied from the actual quotient construction.
The local side is the original finite coproduct of the same local blowups,
and its subspace is the actual preimage of the original exterior. The induced
relative homology equivalence is proved to be the literal original pair map.

This supplies an actual global gluing step. It does not yet compute homology
of the exterior or the finite coproduct pair, prove the exceptional basis,
construct a fundamental cycle or PD, or assert Q, Euler or signature values.
-/

noncomputable section
open Set Function CategoryTheory ContinuousMap
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology

variable {K : Representative}

def actualGlobalExteriorImage (d : ImmersedDisk K) : Set (GlobalBlowup d) :=
  range (globalExteriorInclusion d)

def actualGlobalLocalImage (d : ImmersedDisk K) : Set (GlobalBlowup d) :=
  range (globalLocalInclusion d)

theorem actualGlobalExteriorImage_isOpen (d : ImmersedDisk K) :
    IsOpen (actualGlobalExteriorImage d) :=
  (globalExteriorInclusion_isOpenEmbedding d).isOpen_range

theorem actualGlobalLocalImage_isOpen (d : ImmersedDisk K) :
    IsOpen (actualGlobalLocalImage d) :=
  (globalLocalInclusion_isOpenEmbedding d).isOpen_range

/-- Every point of the SAME quotient is in an actual exterior or local image. -/
theorem actualGlobalExcisionCover (d : ImmersedDisk K) :
    actualGlobalExteriorImage d ∪ actualGlobalLocalImage d = univ := by
  apply Set.eq_univ_of_forall
  intro q
  obtain ⟨x, rfl⟩ := globalBlowupQuotient_surjective d q
  cases x with
  | inl x => exact Or.inl ⟨x, rfl⟩
  | inr x => exact Or.inr ⟨x, rfl⟩

/-- The literal overlap subspace inside the original local coproduct. -/
def actualGlobalLocalOverlap (d : ImmersedDisk K) : Set (GlobalLocalPieces d) :=
  globalLocalInclusion d ⁻¹' actualGlobalExteriorImage d

theorem actualGlobalLocalOverlap_isOpen (d : ImmersedDisk K) :
    IsOpen (actualGlobalLocalOverlap d) :=
  (actualGlobalExteriorImage_isOpen d).preimage
    (globalLocalInclusion_isOpenEmbedding d).continuous

def actualGlobalLocalRangeHomeomorph (d : ImmersedDisk K) :
    GlobalLocalPieces d ≃ₜ actualGlobalLocalImage d :=
  (globalLocalInclusion_isOpenEmbedding d).isEmbedding.toHomeomorph

@[simp] theorem actualGlobalLocalRangeHomeomorph_value (d : ImmersedDisk K)
    (x : GlobalLocalPieces d) :
    (actualGlobalLocalRangeHomeomorph d x).val = globalLocalInclusion d x := rfl

theorem actualGlobalLocalRangeHomeomorph_mapsTo (d : ImmersedDisk K) :
    MapsTo (actualGlobalLocalRangeHomeomorph d) (actualGlobalLocalOverlap d)
      (subspaceIntersection (actualGlobalExteriorImage d) (actualGlobalLocalImage d)) :=
  fun _ h => h

theorem actualGlobalLocalRangeHomeomorph_symm_mapsTo (d : ImmersedDisk K) :
    MapsTo (actualGlobalLocalRangeHomeomorph d).symm
      (subspaceIntersection (actualGlobalExteriorImage d) (actualGlobalLocalImage d))
      (actualGlobalLocalOverlap d) := by
  intro q hq
  change globalLocalInclusion d ((actualGlobalLocalRangeHomeomorph d).symm q) ∈
    actualGlobalExteriorImage d
  have h := congrArg Subtype.val ((actualGlobalLocalRangeHomeomorph d).apply_symm_apply q)
  change globalLocalInclusion d ((actualGlobalLocalRangeHomeomorph d).symm q) = q.val at h
  rw [h]
  exact hq

def actualGlobalLocalInclusionMap (d : ImmersedDisk K) :
    C(GlobalLocalPieces d, GlobalBlowup d) :=
  ⟨globalLocalInclusion d, (globalLocalInclusion_isOpenEmbedding d).continuous⟩

theorem actualGlobalLocalInclusionMap_mapsTo (d : ImmersedDisk K) :
    MapsTo (actualGlobalLocalInclusionMap d) (actualGlobalLocalOverlap d)
      (actualGlobalExteriorImage d) := fun _ h => h

/-- All-degree excision on these actual original pairs, with every cover and
homeomorphism premise supplied by the SAME original quotient construction. -/
def actualGlobalRelativeExcisionEquiv (n : ℕ) (d : ImmersedDisk K) :
    integralRelativeHomology n (actualGlobalLocalOverlap d) ≃ₗ[ℤ]
      integralRelativeHomology n (actualGlobalExteriorImage d) :=
  (integralRelativeHomologyHomeomorphIso n (actualGlobalLocalRangeHomeomorph d)
    (actualGlobalLocalOverlap d)
    (subspaceIntersection (actualGlobalExteriorImage d) (actualGlobalLocalImage d))
    (actualGlobalLocalRangeHomeomorph_mapsTo d)
    (actualGlobalLocalRangeHomeomorph_symm_mapsTo d)).toLinearEquiv.trans
  (integralRelativeOpenExcisionIso n (actualGlobalExteriorImage d) (actualGlobalLocalImage d)
    (actualGlobalExteriorImage_isOpen d) (actualGlobalLocalImage_isOpen d)
    (actualGlobalExcisionCover d)).toLinearEquiv

/-- Its map is exactly the original local quotient inclusion on relative
singular homology, not an abstract rank-equivalence with unrelated generators. -/
theorem actualGlobalRelativeExcisionEquiv_toLinearMap (n : ℕ) (d : ImmersedDisk K) :
    (actualGlobalRelativeExcisionEquiv n d).toLinearMap =
      integralRelativeHomologyMap n (actualGlobalLocalInclusionMap d)
        (actualGlobalLocalInclusionMap_mapsTo d) := by
  change (integralRelativeHomologyMap n
      (singularSubspaceInclusion (actualGlobalLocalImage d))
      (subspaceIntersection_mapsTo (actualGlobalExteriorImage d) (actualGlobalLocalImage d))).comp
    (integralRelativeHomologyMap n
      ⟨actualGlobalLocalRangeHomeomorph d, (actualGlobalLocalRangeHomeomorph d).continuous⟩
      (actualGlobalLocalRangeHomeomorph_mapsTo d)) = _
  rw [← integralRelativeHomologyMap_comp]
  rfl

/-- Naturality retains the original absolute classes under the same actual
local inclusion. This square is needed to track each original exceptionalClass. -/
theorem actualGlobalRelativeExcision_absolute_square (n : ℕ) (d : ImmersedDisk K) :
    (integralAbsoluteToRelative n (actualGlobalExteriorImage d)).comp
      (integralSingularHomologyMap n (actualGlobalLocalInclusionMap d)) =
    (actualGlobalRelativeExcisionEquiv n d).toLinearMap.comp
      (integralAbsoluteToRelative n (actualGlobalLocalOverlap d)) := by
  rw [actualGlobalRelativeExcisionEquiv_toLinearMap]
  exact integralAbsoluteToRelative_natural n (actualGlobalLocalInclusionMap d)
    (actualGlobalLocalInclusionMap_mapsTo d)

end KnotHolonomy.ContractRevision20261027.NativeActualGlobalRelativeExcision
end
end AmbientExactBody05

section AmbientExactBody06

/-!
The original closed unit four-ball with the actual puncture chart center removed.

The center is supplied by the original punctureGeometry d, with its original
interior bound. Original open-neighborhood excision identifies its local pair
with the Euclidean pair at the same point. The original contractible-pair
connecting maps and radial normalization then compute the original point
complement homology. No ambient coordinate-ball complement, exterior retraction,
global exceptional basis, PD, Q, Euler or signature result is assumed or claimed.
The actual chart-supported push from a deleted point to the original deleted
open chart ball remains a separate construction.
-/

noncomputable section
open Set Function CategoryTheory ContinuousMap Metric
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualPuncturePointHomology

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology

abbrev ActualClosedUnitFourBall := closedBall (0 : E4) 1

def actualUnitBallInterior : Set ActualClosedUnitFourBall :=
  Subtype.val ⁻¹' ball (0 : E4) 1

theorem actualUnitBallInterior_isOpen : IsOpen actualUnitBallInterior :=
  isOpen_ball.preimage continuous_subtype_val

/-- Both subtypes have exactly the same original Euclidean coordinate. -/
def actualUnitBallInteriorHomeomorph :
    actualUnitBallInterior ≃ₜ ball (0 : E4) 1 where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, ball_subset_closedBall x.property⟩, x.property⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem actualClosedUnitFourBall_contractible : ContractibleSpace ActualClosedUnitFourBall :=
  (convex_closedBall (0 : E4) 1).contractibleSpace ⟨0, mem_closedBall_self (by norm_num)⟩

/-- Original neighborhood pair maps at the unchanged physical point. -/
def actualUnitBallLocalHomologyEuclideanIso (n : ℕ) (p : ActualClosedUnitFourBall)
    (hp : p.val ∈ ball (0 : E4) 1) :
    integralLocalHomology n p ≅ integralLocalHomology n p.val :=
  (integralLocalHomologyNeighborhoodIso n p actualUnitBallInterior
    actualUnitBallInterior_isOpen hp).symm ≪≫
    integralLocalHomologyHomeomorphIso n actualUnitBallInteriorHomeomorph ⟨p, hp⟩ ≪≫
    integralLocalHomologyNeighborhoodIso n p.val (ball (0 : E4) 1) isOpen_ball hp

/-- Only the original positive-degree connecting maps and actual radial map are used. -/
def actualUnitBallPointComplementHomologySphereEquiv (n : ℕ) (hn : n ≠ 0)
    (p : ActualClosedUnitFourBall) (hp : p.val ∈ ball (0 : E4) 1) :
    integralSingularHomology n ({p}ᶜ : Set ActualClosedUnitFourBall) ≃ₗ[ℤ]
      integralSingularHomology n UnitS3 := by
  letI := actualClosedUnitFourBall_contractible
  let e : E4 ≃ₜ E4 := Homeomorph.addRight (-p.val)
  have he : e p.val = 0 := add_neg_cancel p.val
  have htranslate := (integralLocalHomologyHomeomorphIso (n + 1) e p.val).toLinearEquiv
  rw [he] at htranslate
  exact (integralRelativeConnectingEquivOfContractible n hn
    ({p}ᶜ : Set ActualClosedUnitFourBall)).symm.trans
    ((actualUnitBallLocalHomologyEuclideanIso (n + 1) p hp).toLinearEquiv.trans
      (htranslate.trans
        ((integralRelativeConnectingEquivOfContractible n hn ({0}ᶜ : Set E4)).trans
          (integralPuncturedSpaceSphereHomologyEquiv E4 n))))

variable {K : Representative}

/-- The actual chosen puncture chart center, not a replacement concentric point. -/
def actualPunctureCenter (d : ImmersedDisk K) : ActualClosedUnitFourBall :=
  ⟨(punctureGeometry d).chart 0, ball_subset_closedBall
    ((punctureGeometry d).target ((punctureGeometry d).chart.map_source
      ((punctureGeometry d).chart_ball
        (mem_closedBall_self (punctureGeometry d).radius_pos.le))))⟩

theorem actualPunctureCenter_interior (d : ImmersedDisk K) :
    (actualPunctureCenter d).val ∈ ball (0 : E4) 1 :=
  (punctureGeometry d).target ((punctureGeometry d).chart.map_source
    ((punctureGeometry d).chart_ball
      (mem_closedBall_self (punctureGeometry d).radius_pos.le)))

abbrev ActualPuncturePointComplement (d : ImmersedDisk K) :=
  ({actualPunctureCenter d}ᶜ : Set ActualClosedUnitFourBall)

def actualPuncturePointHomologySphereEquiv (n : ℕ) (hn : n ≠ 0) (d : ImmersedDisk K) :
    integralSingularHomology n (ActualPuncturePointComplement d) ≃ₗ[ℤ]
      integralSingularHomology n UnitS3 :=
  actualUnitBallPointComplementHomologySphereEquiv n hn
    (actualPunctureCenter d) (actualPunctureCenter_interior d)

/-- The original deleted-point complement has zero H1 and H2 (and every other
positive degree except 3). The original chart-ball exterior is not yet identified. -/
theorem actualPuncturePointHomology_subsingleton (n : ℕ) (hn : n ≠ 0) (hn3 : n ≠ 3)
    (d : ImmersedDisk K) :
    Subsingleton (integralSingularHomology n (ActualPuncturePointComplement d)) := by
  letI : Subsingleton (integralSingularHomology n UnitS3) :=
    integralSphereHomology_subsingleton 3 n E4 (by norm_num) hn hn3
  exact ⟨fun a b => (actualPuncturePointHomologySphereEquiv n hn d).injective
    (Subsingleton.elim _ _)⟩

end KnotHolonomy.ContractRevision20261027.NativeActualPuncturePointHomology
end
end AmbientExactBody06

section AmbientExactBody07

/-!
An actual chart-supported radial push in the original closed unit four-ball.
It removes exactly the original open puncture chart ball, at its original
radius, and fixes every original surviving point at every time in [0,1].
The piecewise map is glued using the original coordinate-sphere frontier.
No homotopy, exterior-homology, global exceptional-basis, PD or Euler certificate
is an input. This file is an unexecuted SOURCE candidate until a separate exact
hash diagnostic says otherwise.
-/

noncomputable section
open Set Function Filter Metric ContinuousMap
open scoped Topology Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open NativeActualPuncturePointHomology
open DifferentialGeometry.Topology

variable {K : Representative}

def actualPushRadius (r : ℝ) (t : unitInterval) (v : E4) : ℝ :=
  (1 - t.val) * ‖v‖ + t.val * r

def actualPushCoordinates (r : ℝ) (t : unitInterval) (v : E4) : E4 :=
  (actualPushRadius r t v / ‖v‖) • v

theorem actualPushRadius_bounds {r : ℝ} (t : unitInterval) (v : E4)
    (hv : ‖v‖ ≤ r) : ‖v‖ ≤ actualPushRadius r t v ∧ actualPushRadius r t v ≤ r := by
  have h₁ := mul_nonneg t.property.1 (sub_nonneg.mpr hv)
  have h₂ := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hv)
  dsimp [actualPushRadius]
  constructor <;> nlinarith

theorem actualPushCoordinates_norm {r : ℝ} (t : unitInterval) (v : E4)
    (hv0 : v ≠ 0) (hv : ‖v‖ ≤ r) :
    ‖actualPushCoordinates r t v‖ = actualPushRadius r t v := by
  have hr : 0 ≤ actualPushRadius r t v :=
    (norm_nonneg v).trans (actualPushRadius_bounds t v hv).1
  rw [actualPushCoordinates, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hr (norm_nonneg v)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv0)]

theorem actualPushCoordinates_zero (r : ℝ) (v : E4) (hv0 : v ≠ 0) :
    actualPushCoordinates r 0 v = v := by
  simp [actualPushCoordinates, actualPushRadius, norm_ne_zero_iff.mpr hv0]

theorem actualPushCoordinates_sphere {r : ℝ} (hr : 0 < r)
    (t : unitInterval) (v : E4) (hv : ‖v‖ = r) :
    actualPushCoordinates r t v = v := by
  have hρ : actualPushRadius r t v = r := by rw [actualPushRadius, hv]; ring
  rw [actualPushCoordinates, hρ, hv, div_self hr.ne', one_smul]

def actualPuncturePushAmbient (d : ImmersedDisk K) (t : unitInterval)
    (x : ActualPuncturePointComplement d) : E4 :=
  if x.val.val ∈ coordinateBall (punctureGeometry d).chart (punctureGeometry d).radius then
    (punctureGeometry d).chart
      (actualPushCoordinates (punctureGeometry d).radius t
        ((punctureGeometry d).chart.symm x.val.val))
  else x.val.val

theorem actualPuncturePoint_ne_center (d : ImmersedDisk K)
    (x : ActualPuncturePointComplement d) :
    x.val.val ≠ (punctureGeometry d).chart 0 :=
  fun h => x.property (Subtype.ext h)

theorem actualInverseCoordinates_nonzero (d : ImmersedDisk K)
    (x : ActualPuncturePointComplement d)
    (hx : x.val.val ∈ (punctureGeometry d).chart.target) :
    (punctureGeometry d).chart.symm x.val.val ≠ 0 := by
  intro h
  apply actualPuncturePoint_ne_center d x
  rw [← (punctureGeometry d).chart.right_inv hx, h]

theorem actualInverseCoordinates_ball (d : ImmersedDisk K)
    (x : ActualPuncturePointComplement d)
    (hx : x.val.val ∈ coordinateBall (punctureGeometry d).chart (punctureGeometry d).radius) :
    (punctureGeometry d).chart.symm x.val.val ∈ ball (0 : E4) (punctureGeometry d).radius := by
  obtain ⟨v, hv, he⟩ := hx
  rw [← he, (punctureGeometry d).chart.left_inv
    ((punctureGeometry d).chart_ball (ball_subset_closedBall hv))]
  exact hv

theorem actualCoordinateBall_subset_target (d : ImmersedDisk K) :
    coordinateBall (punctureGeometry d).chart (punctureGeometry d).radius ⊆
      (punctureGeometry d).chart.target := by
  rintro x ⟨v, hv, rfl⟩
  exact (punctureGeometry d).chart.map_source
    ((punctureGeometry d).chart_ball (ball_subset_closedBall hv))

theorem actualPuncturePushAmbient_eq_self (d : ImmersedDisk K) (t : unitInterval)
    (x : ActualPuncturePointComplement d)
    (hx : x.val.val ∉ coordinateBall (punctureGeometry d).chart (punctureGeometry d).radius) :
    actualPuncturePushAmbient d t x = x.val.val := if_neg hx

theorem actualPuncturePushAmbient_zero (d : ImmersedDisk K)
    (x : ActualPuncturePointComplement d) : actualPuncturePushAmbient d 0 x = x.val.val := by
  unfold actualPuncturePushAmbient
  split_ifs with hx
  · rw [actualPushCoordinates_zero _ _ (actualInverseCoordinates_nonzero d x
      (actualCoordinateBall_subset_target d hx)),
      (punctureGeometry d).chart.right_inv (actualCoordinateBall_subset_target d hx)]
  · rfl

theorem actualPuncturePushAmbient_in_closedBall (d : ImmersedDisk K)
    (t : unitInterval) (x : ActualPuncturePointComplement d) :
    actualPuncturePushAmbient d t x ∈ closedBall (0 : E4) 1 := by
  unfold actualPuncturePushAmbient
  split_ifs with hx
  · have hv := (mem_ball_zero_iff.mp (actualInverseCoordinates_ball d x hx)).le
    have hn := actualInverseCoordinates_nonzero d x (actualCoordinateBall_subset_target d hx)
    apply ball_subset_closedBall
    apply (punctureGeometry d).target
    apply (punctureGeometry d).chart.map_source
    apply (punctureGeometry d).chart_ball
    rw [mem_closedBall_zero_iff, actualPushCoordinates_norm t _ hn hv]
    exact (actualPushRadius_bounds t _ hv).2
  · exact x.val.property

theorem actualPuncturePushAmbient_ne_center (d : ImmersedDisk K)
    (t : unitInterval) (x : ActualPuncturePointComplement d) :
    actualPuncturePushAmbient d t x ≠ (punctureGeometry d).chart 0 := by
  unfold actualPuncturePushAmbient
  split_ifs with hx
  · have hv := (mem_ball_zero_iff.mp (actualInverseCoordinates_ball d x hx)).le
    have hn := actualInverseCoordinates_nonzero d x (actualCoordinateBall_subset_target d hx)
    have hw : actualPushCoordinates (punctureGeometry d).radius t
        ((punctureGeometry d).chart.symm x.val.val) ∈ (punctureGeometry d).chart.source := by
      apply (punctureGeometry d).chart_ball
      rw [mem_closedBall_zero_iff, actualPushCoordinates_norm t _ hn hv]
      exact (actualPushRadius_bounds t _ hv).2
    intro he
    have hz := (punctureGeometry d).chart.injOn hw
      ((punctureGeometry d).chart_ball (mem_closedBall_self (punctureGeometry d).radius_pos.le)) he
    have hnorm := actualPushCoordinates_norm t _ hn hv
    rw [hz, norm_zero] at hnorm
    have hpos := (norm_pos_iff.mpr hn).trans_le (actualPushRadius_bounds t _ hv).1
    exact hpos.ne' hnorm.symm
  · exact actualPuncturePoint_ne_center d x

theorem actualPuncturePushAmbient_one_not_mem (d : ImmersedDisk K)
    (x : ActualPuncturePointComplement d) :
    actualPuncturePushAmbient d 1 x ∉
      coordinateBall (punctureGeometry d).chart (punctureGeometry d).radius := by
  unfold actualPuncturePushAmbient
  split_ifs with hx
  · have hv := (mem_ball_zero_iff.mp (actualInverseCoordinates_ball d x hx)).le
    have hn := actualInverseCoordinates_nonzero d x (actualCoordinateBall_subset_target d hx)
    have hnrm : ‖actualPushCoordinates (punctureGeometry d).radius 1
        ((punctureGeometry d).chart.symm x.val.val)‖ = (punctureGeometry d).radius := by
      rw [actualPushCoordinates_norm 1 _ hn hv]
      simp [actualPushRadius]
    have hs : actualPushCoordinates (punctureGeometry d).radius 1
        ((punctureGeometry d).chart.symm x.val.val) ∈ (punctureGeometry d).chart.source :=
      (punctureGeometry d).chart_ball (mem_closedBall_zero_iff.mpr hnrm.le)
    rintro ⟨v, hvb, he⟩
    have heq := (punctureGeometry d).chart.injOn
      ((punctureGeometry d).chart_ball (ball_subset_closedBall hvb)) hs he
    have hvlt := mem_ball_zero_iff.mp hvb
    rw [heq, hnrm] at hvlt
    exact lt_irrefl _ hvlt
  · exact hx

theorem actualPuncturePushAmbient_continuous (d : ImmersedDisk K) :
    Continuous (fun p : unitInterval × ActualPuncturePointComplement d =>
      actualPuncturePushAmbient d p.1 p.2) := by
  let raw : unitInterval × ActualPuncturePointComplement d → E4 := fun p => p.2.val.val
  have hraw : Continuous raw := by fun_prop
  let U : Set (unitInterval × ActualPuncturePointComplement d) :=
    raw ⁻¹' coordinateBall (punctureGeometry d).chart (punctureGeometry d).radius
  have hclosed (p : unitInterval × ActualPuncturePointComplement d) (hp : p ∈ closure U) :
      raw p ∈ (punctureGeometry d).chart '' closedBall (0 : E4) (punctureGeometry d).radius := by
    have h := hraw.closure_preimage_subset
      (coordinateBall (punctureGeometry d).chart (punctureGeometry d).radius) hp
    rw [closure_coordinateBall (punctureGeometry d).chart
      (punctureGeometry d).smooth.continuous (punctureGeometry d).radius_pos] at h
    exact h
  have htarget (p : unitInterval × ActualPuncturePointComplement d) (hp : p ∈ closure U) :
      raw p ∈ (punctureGeometry d).chart.target := by
    obtain ⟨v, hv, he⟩ := hclosed p hp
    rw [← he]
    exact (punctureGeometry d).chart.map_source ((punctureGeometry d).chart_ball hv)
  have hv : ContinuousOn (fun p : unitInterval × ActualPuncturePointComplement d =>
      (punctureGeometry d).chart.symm (raw p)) (closure U) :=
    (punctureGeometry d).chart.continuousOn_symm.comp hraw.continuousOn htarget
  have ht : Continuous (fun p : unitInterval × ActualPuncturePointComplement d => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hρ : ContinuousOn (fun p : unitInterval × ActualPuncturePointComplement d =>
      actualPushRadius (punctureGeometry d).radius p.1
        ((punctureGeometry d).chart.symm (raw p))) (closure U) :=
    ((continuous_const.sub ht).continuousOn.mul hv.norm).add
      (ht.mul_const (punctureGeometry d).radius).continuousOn
  have hdiv := hρ.div hv.norm (fun p hp => norm_ne_zero_iff.mpr
    (actualInverseCoordinates_nonzero d p.2 (htarget p hp)))
  have hc : ContinuousOn (fun p : unitInterval × ActualPuncturePointComplement d =>
      (punctureGeometry d).chart
        (actualPushCoordinates (punctureGeometry d).radius p.1
          ((punctureGeometry d).chart.symm (raw p)))) (closure U) :=
    (punctureGeometry d).smooth.continuous.comp_continuousOn (hdiv.smul hv)
  apply continuous_if _ hc hraw.continuousOn
  intro p hp
  have hfront := hraw.frontier_preimage_subset
    (coordinateBall (punctureGeometry d).chart (punctureGeometry d).radius) hp
  rw [frontier_coordinateBall (punctureGeometry d).chart
    (punctureGeometry d).smooth.continuous (punctureGeometry d).radius_pos
      (punctureGeometry d).chart_ball] at hfront
  obtain ⟨v, hvb, he⟩ := hfront
  have hs := (punctureGeometry d).chart_ball (sphere_subset_closedBall hvb)
  have hinv : (punctureGeometry d).chart.symm (raw p) = v := by
    rw [← he, (punctureGeometry d).chart.left_inv hs]
  change (punctureGeometry d).chart
    (actualPushCoordinates (punctureGeometry d).radius p.1
      ((punctureGeometry d).chart.symm (raw p))) = raw p
  rw [hinv, actualPushCoordinates_sphere (punctureGeometry d).radius_pos p.1 v
    (mem_sphere_zero_iff_norm.mp hvb)]
  exact he

def actualPuncturePointPush (d : ImmersedDisk K) :
    C(unitInterval × ActualPuncturePointComplement d, ActualPuncturePointComplement d) where
  toFun p := ⟨⟨actualPuncturePushAmbient d p.1 p.2,
    actualPuncturePushAmbient_in_closedBall d p.1 p.2⟩,
    fun h => actualPuncturePushAmbient_ne_center d p.1 p.2 (congrArg Subtype.val h)⟩
  continuous_toFun := ((actualPuncturePushAmbient_continuous d).subtype_mk _).subtype_mk _

def actualPunctureShellProjection (d : ImmersedDisk K) :
    C(ActualPuncturePointComplement d, PuncturedSpace d) where
  toFun x := ⟨actualPuncturePushAmbient d 1 x,
    actualPuncturePushAmbient_in_closedBall d 1 x,
    actualPuncturePushAmbient_one_not_mem d x⟩
  continuous_toFun := ((actualPuncturePushAmbient_continuous d).comp
    (continuous_const.prodMk continuous_id)).subtype_mk _

private theorem actualPunctureShellPoint_ne_center (d : ImmersedDisk K)
    (x : PuncturedSpace d) :
    (⟨x.val, x.property.1⟩ : ActualClosedUnitFourBall) ≠ actualPunctureCenter d := by
  intro h
  have hv : x.val = (punctureGeometry d).chart 0 := congrArg Subtype.val h
  apply x.property.2
  exact ⟨0, mem_ball_self (punctureGeometry d).radius_pos, hv.symm⟩

def actualPunctureShellInclusion (d : ImmersedDisk K) :
    C(PuncturedSpace d, ActualPuncturePointComplement d) where
  toFun x := ⟨⟨x.val, x.property.1⟩, actualPunctureShellPoint_ne_center d x⟩
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def actualPuncturePushHomotopy (d : ImmersedDisk K) :
    (ContinuousMap.id (ActualPuncturePointComplement d)).Homotopy
      ((actualPunctureShellInclusion d).comp (actualPunctureShellProjection d)) where
  toContinuousMap := actualPuncturePointPush d
  map_zero_left x := by
    apply Subtype.ext
    apply Subtype.ext
    exact actualPuncturePushAmbient_zero d x
  map_one_left x := rfl

/-- The original surviving chart-ball complement is an actual strong retract.
Its inverse is the literal inclusion and every surviving point is fixed. -/
def actualPuncturePointShellHomotopyEquiv (d : ImmersedDisk K) :
    ActualPuncturePointComplement d ≃ₕ PuncturedSpace d where
  toFun := actualPunctureShellProjection d
  invFun := actualPunctureShellInclusion d
  left_inv := ⟨(actualPuncturePushHomotopy d).symm⟩
  right_inv := by
    have h : (actualPunctureShellProjection d).comp (actualPunctureShellInclusion d) =
        ContinuousMap.id (PuncturedSpace d) := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      exact actualPuncturePushAmbient_eq_self d 1 (actualPunctureShellInclusion d x) x.property.2
    rw [h]

def actualPuncturedSpaceHomologySphereEquiv (n : ℕ) (hn : n ≠ 0) (d : ImmersedDisk K) :
    integralSingularHomology n (PuncturedSpace d) ≃ₗ[ℤ] integralSingularHomology n UnitS3 :=
  (integralSingularHomologyHomotopyEquiv n (actualPuncturePointShellHomotopyEquiv d).symm).trans
    (actualPuncturePointHomologySphereEquiv n hn d)

theorem actualPuncturedSpaceHomology_subsingleton (n : ℕ) (hn : n ≠ 0) (hn3 : n ≠ 3)
    (d : ImmersedDisk K) : Subsingleton (integralSingularHomology n (PuncturedSpace d)) := by
  letI : Subsingleton (integralSingularHomology n UnitS3) :=
    integralSphereHomology_subsingleton 3 n E4 (by norm_num) hn hn3
  exact ⟨fun a b => (actualPuncturedSpaceHomologySphereEquiv n hn d).injective
    (Subsingleton.elim _ _)⟩

end KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush
end
end AmbientExactBody07

section AmbientExactBody08

/-!
The actual original exterior and the actual original double-point coordinate
balls cover the same original punctured four-ball. The chart radii and all
site indices are unchanged. The finite chart map is an open embedding, using
the already constructed disjoint closed site images. Its overlap is exactly
the physical coordinate band R/3 < norm(v) < R. These are supplied geometric
facts, not added homology or exceptional-basis assumptions.

This candidate supplies the literal relative open-excision map. It has not
yet been elaborated. Homology of the shell and the finite band union, absolute
exceptional generation, PD, Q, Euler and signature are separate obligations.
-/

noncomputable section
open Set Function CategoryTheory ContinuousMap Topology Metric
open scoped Topology Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology

variable {K : Representative}

abbrev ActualPreBlowupBall (d : ImmersedDisk K) (y : ActualDoublePoint d) :=
  ball (0 : E4) (disjointDoublePointSites d y).radius

abbrev ActualPreBlowupBalls (d : ImmersedDisk K) :=
  (y : ActualDoublePoint d) × ActualPreBlowupBall d y

def actualPreBlowupBallMap (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    C(ActualPreBlowupBall d y, PuncturedSpace d) where
  toFun v := ⟨(disjointDoublePointSites d y).chart v.val,
    interior_subset ((disjointDoublePointSites d y).ambientClosed_subset_interior
      ⟨v.val, ball_subset_closedBall v.property, rfl⟩)⟩
  continuous_toFun :=
    ((disjointDoublePointSites d y).smooth.continuous.comp continuous_subtype_val).subtype_mk _

theorem actualPreBlowupBallMap_injective (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Injective (actualPreBlowupBallMap d y) := by
  intro v w h
  apply Subtype.ext
  exact (disjointDoublePointSites d y).chart.injOn
    ((disjointDoublePointSites d y).closedBall_source (ball_subset_closedBall v.property))
    ((disjointDoublePointSites d y).closedBall_source (ball_subset_closedBall w.property))
    (congrArg Subtype.val h)

theorem actualPreBlowupBallMap_isOpenMap (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    IsOpenMap (actualPreBlowupBallMap d y) := by
  let e : ActualPreBlowupBall d y ≃ₜ (disjointDoublePointSites d y).ambientOpen :=
    (disjointDoublePointSites d y).chart.homeomorphOfImageSubsetSource
      (ball_subset_closedBall.trans (disjointDoublePointSites d y).closedBall_source) rfl
  have h : IsOpenMap (fun v : ActualPreBlowupBall d y =>
      (disjointDoublePointSites d y).chart v.val) :=
    (disjointDoublePointSites d y).ambientOpen_isOpen.isOpenMap_subtype_val.comp e.isOpenMap
  exact h.subtype_mk _

theorem actualPreBlowupBallMap_isOpenEmbedding (d : ImmersedDisk K)
    (y : ActualDoublePoint d) : IsOpenEmbedding (actualPreBlowupBallMap d y) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (actualPreBlowupBallMap d y).continuous
    (actualPreBlowupBallMap_injective d y) (actualPreBlowupBallMap_isOpenMap d y)

def actualPreBlowupBallsMap (d : ImmersedDisk K) :
    C(ActualPreBlowupBalls d, PuncturedSpace d) where
  toFun p := actualPreBlowupBallMap d p.1 p.2
  continuous_toFun := continuous_sigma (fun y => (actualPreBlowupBallMap d y).continuous)

theorem actualPreBlowupBallsMap_mem_outer (d : ImmersedDisk K)
    (p : ActualPreBlowupBalls d) :
    (actualPreBlowupBallsMap d p).val ∈ (disjointDoublePointSites d p.1).ambientClosed :=
  ⟨p.2.val, ball_subset_closedBall p.2.property, rfl⟩

theorem actualPreBlowupBallsMap_injective (d : ImmersedDisk K) :
    Injective (actualPreBlowupBallsMap d) := by
  rintro ⟨y, v⟩ ⟨z, w⟩ h
  have hyz : y = z := by
    by_contra hn
    have hv := actualPreBlowupBallsMap_mem_outer d ⟨y, v⟩
    have hw := actualPreBlowupBallsMap_mem_outer d ⟨z, w⟩
    rw [← h] at hw
    exact Set.disjoint_left.mp (disjointDoublePointSites_pairwise d hn) hv hw
  subst z
  exact congrArg (Sigma.mk y) (actualPreBlowupBallMap_injective d y h)

theorem actualPreBlowupBallsMap_isOpenEmbedding (d : ImmersedDisk K) :
    IsOpenEmbedding (actualPreBlowupBallsMap d) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (actualPreBlowupBallsMap d).continuous (actualPreBlowupBallsMap_injective d)
    (isOpenMap_sigma.mpr (fun y => actualPreBlowupBallMap_isOpenMap d y))

def actualPreBlowupBallUnion (d : ImmersedDisk K) : Set (PuncturedSpace d) :=
  range (actualPreBlowupBallsMap d)

theorem actualPreBlowupBallUnion_isOpen (d : ImmersedDisk K) :
    IsOpen (actualPreBlowupBallUnion d) :=
  (actualPreBlowupBallsMap_isOpenEmbedding d).isOpen_range

/-- No site is discarded, including when the original finite index is empty. -/
theorem actualExteriorBallCover (d : ImmersedDisk K) :
    (globalExteriorOpen d : Set (PuncturedSpace d)) ∪ actualPreBlowupBallUnion d = univ := by
  apply Set.eq_univ_of_forall
  intro q
  by_cases hq : q ∈ (globalExteriorOpen d : Set (PuncturedSpace d))
  · exact Or.inl hq
  · right
    change ¬ q.val ∉ ⋃ y : ActualDoublePoint d, gluingInnerClosed d y at hq
    obtain ⟨y, hy⟩ := mem_iUnion.mp (not_not.mp hq)
    obtain ⟨v, hv, he⟩ := hy
    have hv' : v ∈ ball (0 : E4) (disjointDoublePointSites d y).radius := by
      have hn := mem_closedBall_zero_iff.mp hv
      rw [mem_ball_zero_iff]
      exact hn.trans_lt ((gluing_radii_order d y).2.1.trans (gluing_radii_order d y).2.2)
    exact ⟨⟨y, ⟨v, hv'⟩⟩, Subtype.ext he⟩

def actualPreBlowupOverlap (d : ImmersedDisk K) : Set (ActualPreBlowupBalls d) :=
  actualPreBlowupBallsMap d ⁻¹' (globalExteriorOpen d : Set (PuncturedSpace d))

def actualPreBlowupBallOverlap (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Set (ActualPreBlowupBall d y) :=
  actualPreBlowupBallMap d y ⁻¹' (globalExteriorOpen d : Set (PuncturedSpace d))

/-- Literal overlap condition in the same original chart, with the exact R/3. -/
theorem actualPreBlowupBallOverlap_mem_iff (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (v : ActualPreBlowupBall d y) :
    v ∈ actualPreBlowupBallOverlap d y ↔ gluingInnerRadius d y < ‖v.val‖ := by
  change (disjointDoublePointSites d y).chart v.val ∉
    ⋃ z : ActualDoublePoint d, gluingInnerClosed d z ↔ _
  constructor
  · intro h
    by_contra hn
    apply h
    exact mem_iUnion.mpr ⟨y, v.val, mem_closedBall_zero_iff.mpr (not_lt.mp hn), rfl⟩
  · intro hv hbad
    obtain ⟨z, hz⟩ := mem_iUnion.mp hbad
    by_cases hzy : z = y
    · subst z
      obtain ⟨w, hw, he⟩ := hz
      have hwy : w ∈ (disjointDoublePointSites d y).chart.source :=
        (disjointDoublePointSites d y).closedBall_source
          ((closedBall_subset_closedBall
            ((gluing_radii_order d y).2.1.trans (gluing_radii_order d y).2.2).le) hw)
      have heq : w = v.val := (disjointDoublePointSites d y).chart.injOn hwy
        ((disjointDoublePointSites d y).closedBall_source
          (ball_subset_closedBall v.property)) he
      have hwn := mem_closedBall_zero_iff.mp hw
      rw [heq] at hwn
      exact (not_le_of_gt hv) hwn
    · exact Set.disjoint_left.mp (disjointDoublePointSites_pairwise d hzy)
        (gluingInnerClosed_subset_outer d z hz)
        (actualPreBlowupBallsMap_mem_outer d ⟨y, v⟩)

def actualPreBlowupBallUnionHomeomorph (d : ImmersedDisk K) :
    ActualPreBlowupBalls d ≃ₜ actualPreBlowupBallUnion d :=
  (actualPreBlowupBallsMap_isOpenEmbedding d).isEmbedding.toHomeomorph

theorem actualPreBlowupBallUnionHomeomorph_mapsTo (d : ImmersedDisk K) :
    MapsTo (actualPreBlowupBallUnionHomeomorph d) (actualPreBlowupOverlap d)
      (subspaceIntersection (globalExteriorOpen d : Set (PuncturedSpace d))
        (actualPreBlowupBallUnion d)) := fun _ h => h

theorem actualPreBlowupBallUnionHomeomorph_symm_mapsTo (d : ImmersedDisk K) :
    MapsTo (actualPreBlowupBallUnionHomeomorph d).symm
      (subspaceIntersection (globalExteriorOpen d : Set (PuncturedSpace d))
        (actualPreBlowupBallUnion d)) (actualPreBlowupOverlap d) := by
  intro p hp
  change actualPreBlowupBallsMap d ((actualPreBlowupBallUnionHomeomorph d).symm p) ∈
    (globalExteriorOpen d : Set (PuncturedSpace d))
  have h := congrArg Subtype.val ((actualPreBlowupBallUnionHomeomorph d).apply_symm_apply p)
  change actualPreBlowupBallsMap d ((actualPreBlowupBallUnionHomeomorph d).symm p) = p.val at h
  rw [h]
  exact hp

/-- Actual original open excision, with its cover and homeomorphism premises supplied. -/
def actualExteriorRelativeExcisionEquiv (n : ℕ) (d : ImmersedDisk K) :
    integralRelativeHomology n (actualPreBlowupOverlap d) ≃ₗ[ℤ]
      integralRelativeHomology n (globalExteriorOpen d : Set (PuncturedSpace d)) :=
  (integralRelativeHomologyHomeomorphIso n (actualPreBlowupBallUnionHomeomorph d)
    (actualPreBlowupOverlap d)
    (subspaceIntersection (globalExteriorOpen d : Set (PuncturedSpace d))
      (actualPreBlowupBallUnion d))
    (actualPreBlowupBallUnionHomeomorph_mapsTo d)
    (actualPreBlowupBallUnionHomeomorph_symm_mapsTo d)).toLinearEquiv.trans
  (integralRelativeOpenExcisionIso n (globalExteriorOpen d : Set (PuncturedSpace d))
    (actualPreBlowupBallUnion d) (globalExteriorOpen d).isOpen
    (actualPreBlowupBallUnion_isOpen d) (actualExteriorBallCover d)).toLinearEquiv

theorem actualExteriorRelativeExcisionEquiv_toLinearMap (n : ℕ) (d : ImmersedDisk K) :
    (actualExteriorRelativeExcisionEquiv n d).toLinearMap =
      integralRelativeHomologyMap n (actualPreBlowupBallsMap d) (fun _ h => h) := by
  change (integralRelativeHomologyMap n
      (singularSubspaceInclusion (actualPreBlowupBallUnion d))
      (subspaceIntersection_mapsTo (globalExteriorOpen d : Set (PuncturedSpace d))
        (actualPreBlowupBallUnion d))).comp
    (integralRelativeHomologyMap n
      ⟨actualPreBlowupBallUnionHomeomorph d, (actualPreBlowupBallUnionHomeomorph d).continuous⟩
      (actualPreBlowupBallUnionHomeomorph_mapsTo d)) = _
  rw [← integralRelativeHomologyMap_comp]
  rfl

end KnotHolonomy.ContractRevision20261027.NativeActualExteriorBallCover
end
end AmbientExactBody08

section AmbientExactBody09

/-!
Actual positive-degree homology of the original exterior in the original
punctured four-ball. The original site chart balls give an actual disjoint
finite union of contractible balls, and their original overlaps are identified
with the already computed physical R/3 < norm(v) < R bands. Actual open excision
and the original integral pair sequence, together with the actual puncture
chart push, supply exterior H1 and H2 vanishing. No exterior vanishing is an
input. This is an UNEXECUTED candidate; its new dependencies are also tracked
separately. It claims no ambient fundamental cycle, PD, Q, Euler or signature.
-/

noncomputable section
open Set Function CategoryTheory ContinuousMap Topology Metric
open scoped Topology Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualExteriorLowHomology

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Handoff20261011.IntegralHurewiczCoverKernel
open DifferentialGeometry.Topology
open NativeActualExteriorBallCover NativeActualFiniteUnionHomology
open NativeActualLocalOverlapTopology NativeActualPunctureChartPush
open NativeActualGlobalRelativeExcision

variable {K : Representative}

theorem actualPreBlowupBall_contractible (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContractibleSpace (ActualPreBlowupBall d y) :=
  (convex_ball (0 : E4) (disjointDoublePointSites d y).radius).contractibleSpace
    ⟨0, mem_ball_self (disjointDoublePointSites d y).radius_pos⟩

theorem actualPreBlowupBallsHomology_subsingleton (n : ℕ) (hn : n ≠ 0)
    (d : ImmersedDisk K) :
    Subsingleton (integralSingularHomology n (ActualPreBlowupBalls d)) := by
  letI : ∀ y : ActualDoublePoint d, ContractibleSpace (ActualPreBlowupBall d y) :=
    actualPreBlowupBall_contractible d
  letI : ∀ y : ActualDoublePoint d,
      Subsingleton (integralSingularHomology n (ActualPreBlowupBall d y)) :=
    fun y => integralSingularHomology_subsingleton_of_contractible n hn (ActualPreBlowupBall d y)
  exact ⟨fun a b =>
    (actualFiniteUnionHomologyEquiv (fun y => ActualPreBlowupBall d y) n).injective
      (Subsingleton.elim _ _)⟩

private def actualPreBlowupOverlapToBand (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (v : actualPreBlowupBallOverlap d y) : ActualOverlapBand d y :=
  ⟨v.val.val, by
    change dist v.val.val 0 ∈ ActualOverlapRadius d y
    rw [dist_zero_right]
    exact ⟨(actualPreBlowupBallOverlap_mem_iff d y v.val).mp v.property,
      mem_ball_zero_iff.mp v.val.property⟩⟩

private def actualPreBlowupBandToOverlap (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (v : ActualOverlapBand d y) : actualPreBlowupBallOverlap d y := by
  let x : ActualPreBlowupBall d y := ⟨v.val, by
    rw [mem_ball_zero_iff]
    simpa only [dist_zero_right] using v.property.2⟩
  refine ⟨x, (actualPreBlowupBallOverlap_mem_iff d y x).mpr ?_⟩
  simpa only [dist_zero_right] using v.property.1

/-- The unchanged original site-chart coordinate is the actual physical band coordinate. -/
def actualPreBlowupOverlapBandHomeomorph (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    actualPreBlowupBallOverlap d y ≃ₜ ActualOverlapBand d y where
  toFun := actualPreBlowupOverlapToBand d y
  invFun := actualPreBlowupBandToOverlap d y
  left_inv v := rfl
  right_inv v := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- This reuses the actual original overlap computation, without replacing its norm. -/
def actualPreBlowupOverlapHomologyEquiv (n : ℕ) (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    integralSingularHomology n (actualPreBlowupBallOverlap d y) ≃ₗ[ℤ]
      integralSingularHomology n (actualLocalExteriorOverlap d y) :=
  integralSingularHomologyHomotopyEquiv n
    ((actualPreBlowupOverlapBandHomeomorph d y).trans
      (actualLocalOverlapBandHomeomorph d y).symm).toHomotopyEquiv

theorem actualPreBlowupBallOverlapHomology_subsingleton (n : ℕ) (hn : n ≠ 0) (hn3 : n ≠ 3)
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Subsingleton (integralSingularHomology n (actualPreBlowupBallOverlap d y)) := by
  letI := actualLocalOverlapHomology_subsingleton n hn hn3 d y
  exact ⟨fun a b => (actualPreBlowupOverlapHomologyEquiv n d y).injective
    (Subsingleton.elim _ _)⟩

/-- The same overlap subspace, distributed over every original site. -/
def actualPreBlowupOverlapUnionHomeomorph (d : ImmersedDisk K) :
    (Σ y : ActualDoublePoint d, actualPreBlowupBallOverlap d y) ≃ₜ
      actualPreBlowupOverlap d := by
  let e : (Σ y : ActualDoublePoint d, actualPreBlowupBallOverlap d y) ≃
      actualPreBlowupOverlap d :=
    { toFun := fun p => ⟨⟨p.1, p.2.val⟩, p.2.property⟩
      invFun := fun p => ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
      left_inv := by rintro ⟨y, v⟩; rfl
      right_inv := by rintro ⟨⟨y, v⟩, h⟩; rfl }
  apply e.toHomeomorphOfIsInducing
  have h : IsInducing (fun p : Σ y : ActualDoublePoint d, actualPreBlowupBallOverlap d y =>
      (⟨p.1, p.2.val⟩ : ActualPreBlowupBalls d)) :=
    (Topology.isInducing_sigmaMap
      (σ := fun y : ActualDoublePoint d => actualPreBlowupBallOverlap d y)
      (τ := fun y : ActualDoublePoint d => ActualPreBlowupBall d y)
      (f₁ := id)
      (f₂ := fun y =>
        (Subtype.val : actualPreBlowupBallOverlap d y → ActualPreBlowupBall d y))
      Function.injective_id).mpr
      (fun y => (Topology.IsEmbedding.subtypeVal
        (p := fun v : ActualPreBlowupBall d y => v ∈ actualPreBlowupBallOverlap d y)).isInducing)
  exact Topology.IsEmbedding.subtypeVal.isInducing.of_comp_iff.mp h

theorem actualPreBlowupOverlapHomology_subsingleton (n : ℕ) (hn : n ≠ 0) (hn3 : n ≠ 3)
    (d : ImmersedDisk K) :
    Subsingleton (integralSingularHomology n (actualPreBlowupOverlap d)) := by
  letI : ∀ y : ActualDoublePoint d,
      Subsingleton (integralSingularHomology n (actualPreBlowupBallOverlap d y)) :=
    fun y => actualPreBlowupBallOverlapHomology_subsingleton n hn hn3 d y
  let e := (integralSingularHomologyHomotopyEquiv n
    (actualPreBlowupOverlapUnionHomeomorph d).symm.toHomotopyEquiv).trans
      (actualFiniteUnionHomologyEquiv (fun y => actualPreBlowupBallOverlap d y) n)
  exact ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩

/-- Original pair exactness for the actual ball union and actual band overlap. -/
theorem actualPreBlowupRelativeHomology_subsingleton (n : ℕ) (hn : n ≠ 0) (hn3 : n ≠ 3)
    (d : ImmersedDisk K) :
    Subsingleton (integralRelativeHomology (n + 1) (actualPreBlowupOverlap d)) := by
  letI := actualPreBlowupBallsHomology_subsingleton (n + 1) (by omega) d
  letI := actualPreBlowupOverlapHomology_subsingleton n hn hn3 d
  exact ⟨fun a b => (relativeConnecting_injective_of_vanishingZ n
    (actualPreBlowupOverlap d)) (Subsingleton.elim _ _)⟩

/-- The actual open-excision equivalence moves that vanishing to the original exterior pair. -/
theorem actualExteriorRelativeHomology_subsingleton (n : ℕ) (hn : n ≠ 0) (hn3 : n ≠ 3)
    (d : ImmersedDisk K) :
    Subsingleton (integralRelativeHomology (n + 1)
      (globalExteriorOpen d : Set (PuncturedSpace d))) := by
  letI := actualPreBlowupRelativeHomology_subsingleton n hn hn3 d
  exact ⟨fun a b => (actualExteriorRelativeExcisionEquiv (n + 1) d).symm.injective
    (Subsingleton.elim _ _)⟩

/-- Every hypothesis here is supplied by the actual chart push, actual bands,
actual finite union and actual original open cover. -/
theorem actualExteriorHomology_subsingleton (n : ℕ) (hn : n ≠ 0) (hn3 : n ≠ 3)
    (d : ImmersedDisk K) :
    Subsingleton (integralSingularHomology n (globalExteriorOpen d)) := by
  letI := actualPuncturedSpaceHomology_subsingleton n hn hn3 d
  letI := actualExteriorRelativeHomology_subsingleton n hn hn3 d
  have hz (a : integralSingularHomology n (globalExteriorOpen d)) : a = 0 := by
    obtain ⟨b, hb⟩ :=
      (integralRelative_exact_subspace n (globalExteriorOpen d : Set (PuncturedSpace d)) a).mp
        (Subsingleton.elim _ _)
    rw [Subsingleton.elim b 0, map_zero] at hb
    exact hb.symm
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem actualExteriorH1_subsingleton (d : ImmersedDisk K) :
    Subsingleton (integralSingularHomology 1 (globalExteriorOpen d)) :=
  actualExteriorHomology_subsingleton 1 (by omega) (by omega) d

theorem actualExteriorH2_subsingleton (d : ImmersedDisk K) :
    Subsingleton (integralSingularHomology 2 (globalExteriorOpen d)) :=
  actualExteriorHomology_subsingleton 2 (by omega) (by omega) d

def actualGlobalExteriorRangeHomeomorph (d : ImmersedDisk K) :
    globalExteriorOpen d ≃ₜ actualGlobalExteriorImage d :=
  (globalExteriorInclusion_isOpenEmbedding d).isEmbedding.toHomeomorph

/-- The SAME original exterior image inside the SAME original blow-up quotient. -/
theorem actualGlobalExteriorImageHomology_subsingleton (n : ℕ) (hn : n ≠ 0) (hn3 : n ≠ 3)
    (d : ImmersedDisk K) :
    Subsingleton (integralSingularHomology n (actualGlobalExteriorImage d)) := by
  letI := actualExteriorHomology_subsingleton n hn hn3 d
  exact ⟨fun a b => (integralSingularHomologyHomotopyEquiv n
    (actualGlobalExteriorRangeHomeomorph d).symm.toHomotopyEquiv).injective
      (Subsingleton.elim _ _)⟩

end KnotHolonomy.ContractRevision20261027.NativeActualExteriorLowHomology
end
end AmbientExactBody09

section AmbientExactBody10

/-!
The original exceptional classes form the actual relative H2 basis modulo
the original exterior. This also proves their independence in absolute H2.

The finite union, local retractions, actual overlap vanishing, and original
open excision are all supplied by their constructions. This file does not
assume global basis or ranks and does not claim absolute generation: actual
exterior H1/H2 vanishing remains to be supplied. No PD, intersection pairing,
Euler, signature, or final intersection number is asserted here.
-/

noncomputable section
open Set Function CategoryTheory ContinuousMap Module Topology
open scoped Topology Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusCover
open KnotHolonomy.Handoff20261011.IntegralHurewiczCoverKernel
open DifferentialGeometry.Topology
open NativeActualFiniteUnionHomology NativeActualLocalBlowupHomotopy
open NativeActualLocalOverlapTopology NativeActualGlobalRelativeExcision

variable {K : Representative}

/-- The original local union, with its original positive sphere coordinates. -/
def actualLocalUnionH2Coordinates (d : ImmersedDisk K) :
    integralSingularHomology 2 (GlobalLocalPieces d) ≃ₗ[ℤ] (ActualDoublePoint d → ℤ) :=
  (actualFiniteUnionHomologyEquiv (fun y => globalLocalOpen d y) 2).trans
    (LinearEquiv.piCongrRight (actualGlobalLocalH2Coordinates d))

def actualLocalUnionExceptionalClass (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    integralSingularHomology 2 (GlobalLocalPieces d) :=
  integralSingularHomologyMap 2 (ContinuousMap.sigmaMk (X := fun z => globalLocalOpen d z) y)
    (actualLocalExceptionalClass d y)

theorem actualLocalUnionH2Coordinates_exceptional (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    actualLocalUnionH2Coordinates d (actualLocalUnionExceptionalClass d y) =
      Pi.single y 1 := by
  classical
  change LinearEquiv.piCongrRight (actualGlobalLocalH2Coordinates d)
    (actualFiniteUnionHomologyEquiv (fun z => globalLocalOpen d z) 2
      (integralSingularHomologyMap 2 (ContinuousMap.sigmaMk (X := fun z => globalLocalOpen d z) y)
        (actualLocalExceptionalClass d y))) = _
  rw [actualFiniteUnionHomologyEquiv_inclusion]
  ext z
  by_cases hz : z = y
  · subst z
    simp only [LinearEquiv.piCongrRight_apply, Pi.single_eq_same,
      actualGlobalLocalH2Coordinates_exceptional]
  · simp [LinearEquiv.piCongrRight_apply, Pi.single_apply, hz, Ne.symm hz]

theorem actualLocalUnionH1_subsingleton (d : ImmersedDisk K) :
    Subsingleton (integralSingularHomology 1 (GlobalLocalPieces d)) := by
  letI : ∀ y : ActualDoublePoint d,
      Subsingleton (integralSingularHomology 1 (globalLocalOpen d y)) :=
    actualGlobalLocalH1_subsingleton d
  exact ⟨fun a b => (actualFiniteUnionHomologyEquiv (fun y => globalLocalOpen d y) 1).injective
    (Subsingleton.elim _ _)⟩

/-- The actual overlap subspace distributes across the original local pieces. -/
def actualOverlapUnionHomeomorph (d : ImmersedDisk K) :
    (Σ y : ActualDoublePoint d, actualLocalExteriorOverlap d y) ≃ₜ
      actualGlobalLocalOverlap d := by
  let e : (Σ y : ActualDoublePoint d, actualLocalExteriorOverlap d y) ≃
      actualGlobalLocalOverlap d :=
    { toFun := fun p => ⟨⟨p.1, p.2.val⟩, p.2.property⟩
      invFun := fun p => ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
      left_inv := by rintro ⟨y, x⟩; rfl
      right_inv := by rintro ⟨⟨y, x⟩, h⟩; rfl }
  apply e.toHomeomorphOfIsInducing
  have h : IsInducing (fun p : Σ y : ActualDoublePoint d, actualLocalExteriorOverlap d y =>
      (⟨p.1, p.2.val⟩ : GlobalLocalPieces d)) :=
    (Topology.isInducing_sigmaMap
      (σ := fun y : ActualDoublePoint d => actualLocalExteriorOverlap d y)
      (τ := fun y : ActualDoublePoint d => globalLocalOpen d y)
      (f₁ := id)
      (f₂ := fun y => (Subtype.val : actualLocalExteriorOverlap d y → globalLocalOpen d y))
      Function.injective_id).mpr
      (fun y => (Topology.IsEmbedding.subtypeVal
        (p := fun x : globalLocalOpen d y => x ∈ actualLocalExteriorOverlap d y)).isInducing)
  exact Topology.IsEmbedding.subtypeVal.isInducing.of_comp_iff.mp h

/-- Original overlap homology is computed from the actual sphere-band pieces. -/
theorem actualGlobalOverlapHomology_subsingleton (n : ℕ) (hn : n ≠ 0) (hn3 : n ≠ 3)
    (d : ImmersedDisk K) :
    Subsingleton (integralSingularHomology n (actualGlobalLocalOverlap d)) := by
  letI : ∀ y : ActualDoublePoint d,
      Subsingleton (integralSingularHomology n (actualLocalExteriorOverlap d y)) :=
    fun y => actualLocalOverlapHomology_subsingleton n hn hn3 d y
  let e := (integralSingularHomologyHomotopyEquiv n
    (actualOverlapUnionHomeomorph d).symm.toHomotopyEquiv).trans
      (actualFiniteUnionHomologyEquiv (fun y => actualLocalExteriorOverlap d y) n)
  exact ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩

def actualLocalUnionAbsoluteToRelativeH2Equiv (d : ImmersedDisk K) :
    integralSingularHomology 2 (GlobalLocalPieces d) ≃ₗ[ℤ]
      integralRelativeHomology 2 (actualGlobalLocalOverlap d) := by
  letI := actualGlobalOverlapHomology_subsingleton 1 (by omega) (by omega) d
  letI := actualGlobalOverlapHomology_subsingleton 2 (by omega) (by omega) d
  exact LinearEquiv.ofBijective (integralAbsoluteToRelative 2 (actualGlobalLocalOverlap d))
    ⟨absoluteToRelative_injective_of_vanishingZ 2 _,
      absoluteToRelative_surjective_of_inclusion_injectiveZ 1 _
        (fun _ _ _ => Subsingleton.elim _ _)⟩

/-- Literal local absolute H2 maps isomorphically to global H2 modulo exterior. -/
def actualLocalToGlobalRelativeH2Equiv (d : ImmersedDisk K) :
    integralSingularHomology 2 (GlobalLocalPieces d) ≃ₗ[ℤ]
      integralRelativeHomology 2 (actualGlobalExteriorImage d) :=
  (actualLocalUnionAbsoluteToRelativeH2Equiv d).trans
    (actualGlobalRelativeExcisionEquiv 2 d)

theorem actualLocalToGlobalRelativeH2Equiv_apply (d : ImmersedDisk K)
    (a : integralSingularHomology 2 (GlobalLocalPieces d)) :
    actualLocalToGlobalRelativeH2Equiv d a =
      integralAbsoluteToRelative 2 (actualGlobalExteriorImage d)
        (integralSingularHomologyMap 2 (actualGlobalLocalInclusionMap d) a) :=
  (LinearMap.congr_fun (actualGlobalRelativeExcision_absolute_square 2 d) a).symm

def actualGlobalRelativeH2Coordinates (d : ImmersedDisk K) :
    integralRelativeHomology 2 (actualGlobalExteriorImage d) ≃ₗ[ℤ]
      (ActualDoublePoint d → ℤ) :=
  (actualLocalToGlobalRelativeH2Equiv d).symm.trans (actualLocalUnionH2Coordinates d)

/-- The original quotient inclusion sends the original local class to the
same original exceptionalClass, without a sign or normalization change. -/
theorem actualLocalUnionExceptionalClass_global_image (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    integralSingularHomologyMap 2 (actualGlobalLocalInclusionMap d)
      (actualLocalUnionExceptionalClass d y) = exceptionalClass d y := by
  have h := integralSingularHomologyMap_comp 2
    (ContinuousMap.sigmaMk (X := fun z => globalLocalOpen d z) y : C(globalLocalOpen d y, GlobalLocalPieces d))
    (actualGlobalLocalInclusionMap d)
  have hc : (actualGlobalLocalInclusionMap d).comp
      (ContinuousMap.sigmaMk (X := fun z => globalLocalOpen d z) y : C(globalLocalOpen d y, GlobalLocalPieces d)) =
      actualLocalInclusionMap d y := by
    ext x
    rfl
  rw [hc] at h
  change integralSingularHomologyMap 2 (actualGlobalLocalInclusionMap d)
    (integralSingularHomologyMap 2 (ContinuousMap.sigmaMk (X := fun z => globalLocalOpen d z) y)
      (actualLocalExceptionalClass d y)) = _
  rw [← LinearMap.comp_apply, ← h, actualLocalExceptionalClass_global_image]

/-- The relative coordinates of each original exceptional class are +1
in that same original double-point component and zero elsewhere. -/
theorem actualGlobalRelativeH2Coordinates_exceptional (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    actualGlobalRelativeH2Coordinates d
      (integralAbsoluteToRelative 2 (actualGlobalExteriorImage d) (exceptionalClass d y)) =
        Pi.single y 1 := by
  rw [← actualLocalUnionExceptionalClass_global_image,
    ← actualLocalToGlobalRelativeH2Equiv_apply]
  change actualLocalUnionH2Coordinates d
    ((actualLocalToGlobalRelativeH2Equiv d).symm
      (actualLocalToGlobalRelativeH2Equiv d (actualLocalUnionExceptionalClass d y))) = _
  rw [LinearEquiv.symm_apply_apply, actualLocalUnionH2Coordinates_exceptional]

/-- Exact original exceptional combinations give every actual relative class. -/
theorem actualGlobalRelativeH2Coordinates_combination (d : ImmersedDisk K)
    (a : ActualDoublePoint d → ℤ) :
    actualGlobalRelativeH2Coordinates d
      (integralAbsoluteToRelative 2 (actualGlobalExteriorImage d) (exceptionalCombination d a)) =
        a := by
  classical
  unfold exceptionalCombination
  simp only [map_sum, map_zsmul, actualGlobalRelativeH2Coordinates_exceptional]
  ext y
  simp [Pi.single_apply]

theorem actualGlobalRelativeExceptionalCombination_bijective (d : ImmersedDisk K) :
    Bijective (fun a : ActualDoublePoint d → ℤ =>
      integralAbsoluteToRelative 2 (actualGlobalExteriorImage d) (exceptionalCombination d a)) := by
  have he : (fun a : ActualDoublePoint d → ℤ =>
      integralAbsoluteToRelative 2 (actualGlobalExteriorImage d) (exceptionalCombination d a)) =
      (actualGlobalRelativeH2Coordinates d).symm := by
    funext a
    apply (actualGlobalRelativeH2Coordinates d).injective
    rw [actualGlobalRelativeH2Coordinates_combination, LinearEquiv.apply_symm_apply]
  rw [he]
  exact (actualGlobalRelativeH2Coordinates d).symm.bijective

/-- Absolute independence follows from the actual relative coordinates.
Absolute generation remains separate until exterior homology is supplied. -/
theorem actualExceptionalCombination_injective (d : ImmersedDisk K) :
    Injective (exceptionalCombination d) := by
  intro a b hab
  have h := congrArg (fun c => actualGlobalRelativeH2Coordinates d
    (integralAbsoluteToRelative 2 (actualGlobalExteriorImage d) c)) hab
  simpa only [actualGlobalRelativeH2Coordinates_combination] using h

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeBasis
end
end AmbientExactBody10

section AmbientExactBody11

/-!
The actual original exceptional classes form an absolute integral H2 basis.
All exterior vanishing is supplied by the actual joint chart-push, ball-cover
and original pair-sequence construction; no homology rank or basis is an
input. The same original positive exceptionalClass is sent to the same index
with coefficient +1. This unexecuted candidate closes only the named H2 and
basis obligations if all its source dependencies elaborate. It does not
construct ambient fundamental cycles, PL duality, Q, Euler or signature.
-/

noncomputable section
open Set Function ContinuousMap
open scoped Topology Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011.IntegralHurewiczCoverKernel
open DifferentialGeometry.Topology
open NativeActualExceptionalRelativeBasis NativeActualExteriorLowHomology
open NativeActualGlobalRelativeExcision

variable {K : Representative}

/-- This is the original absolute-to-relative map for the actual exterior. -/
def actualGlobalAbsoluteToExteriorRelativeH2Equiv (d : ImmersedDisk K) :
    integralSingularHomology 2 (GlobalBlowup d) ≃ₗ[ℤ]
      integralRelativeHomology 2 (actualGlobalExteriorImage d) := by
  letI := actualGlobalExteriorImageHomology_subsingleton 1 (by omega) (by omega) d
  letI := actualGlobalExteriorImageHomology_subsingleton 2 (by omega) (by omega) d
  exact LinearEquiv.ofBijective (integralAbsoluteToRelative 2 (actualGlobalExteriorImage d))
    ⟨absoluteToRelative_injective_of_vanishingZ 2 _,
      absoluteToRelative_surjective_of_inclusion_injectiveZ 1 _
        (fun _ _ _ => Subsingleton.elim _ _)⟩

/-- Same absolute classes, same original double-point index, same integer scalars. -/
def actualGlobalH2ExceptionalCoordinates (d : ImmersedDisk K) :
    integralSingularHomology 2 (GlobalBlowup d) ≃ₗ[ℤ] (ActualDoublePoint d → ℤ) :=
  (actualGlobalAbsoluteToExteriorRelativeH2Equiv d).trans (actualGlobalRelativeH2Coordinates d)

theorem actualGlobalH2ExceptionalCoordinates_exceptional (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    actualGlobalH2ExceptionalCoordinates d (exceptionalClass d y) = Pi.single y 1 :=
  actualGlobalRelativeH2Coordinates_exceptional d y

theorem actualGlobalH2ExceptionalCoordinates_combination (d : ImmersedDisk K)
    (a : ActualDoublePoint d → ℤ) :
    actualGlobalH2ExceptionalCoordinates d (exceptionalCombination d a) = a :=
  actualGlobalRelativeH2Coordinates_combination d a

/-- Actual absolute generation and independence, without a preset intersection form. -/
theorem actualExceptionalCombination_bijective (d : ImmersedDisk K) :
    Bijective (exceptionalCombination d) := by
  have he : exceptionalCombination d = (actualGlobalH2ExceptionalCoordinates d).symm := by
    funext a
    apply (actualGlobalH2ExceptionalCoordinates d).injective
    rw [actualGlobalH2ExceptionalCoordinates_combination, LinearEquiv.apply_symm_apply]
  rw [he]
  exact (actualGlobalH2ExceptionalCoordinates d).symm.bijective

theorem actualGlobalH2_finrank (d : ImmersedDisk K) :
    Module.finrank ℤ (integralSingularHomology 2 (GlobalBlowup d)) =
      Fintype.card (ActualDoublePoint d) := by
  rw [(actualGlobalH2ExceptionalCoordinates d).finrank_eq]
  exact Module.finrank_fintype_fun_eq_card ℤ

/-- The exact original rank goal, without asserting the other integral topology goals. -/
theorem actualOriginalH2FreeRankGoal :
    KnotHolonomy.FullContracts20261013.IntegralTopology.H2FreeRankGoal :=
  fun _ d => ⟨actualGlobalH2ExceptionalCoordinates d⟩

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
end
end AmbientExactBody11

section AmbientExactBody12

/-!
Actual H1 of the original compact blow-up. The overlap inclusion has an
actual H0 left inverse: in every original site choose a point of its actual
nonempty physical overlap and use the sitewise constant map. Actual paths
inside each same overlap compare this composite with the identity on H0.
The actual original finite union has H1 zero; the original pair sequence
and actual open excision then give the global relative vanishing. Actual
exterior H1 vanishing makes the original absolute map injective.

This is an UNEXECUTED candidate, with all required source dependencies still
tracked separately. It has no vanishing or H0-injectivity input and makes no
ambient fundamental-cycle, PL-duality, Q, Euler or signature assertion.
-/

noncomputable section
open Set Function ContinuousMap
open scoped Topology Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientH1

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Handoff20261011.IntegralHurewiczCoverKernel
open DifferentialGeometry.Topology
open NativeActualExceptionalRelativeBasis NativeActualExteriorLowHomology
open NativeActualGlobalRelativeExcision NativeActualLocalOverlapTopology

variable {K : Representative}

/-- Actual overlap nonemptiness was supplied from the original sphere-band homeomorphism. -/
def actualOverlapChosenPoint (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    actualLocalExteriorOverlap d y := by
  letI := actualLocalOverlap_pathConnectedSpace d y
  exact Classical.arbitrary _

def actualOverlapComponentInclusion (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    C(actualLocalExteriorOverlap d y, actualGlobalLocalOverlap d) where
  toFun x := ⟨⟨y, x.val⟩, x.property⟩
  continuous_toFun := by
    have h : Continuous (fun x : actualLocalExteriorOverlap d y =>
        (⟨y, x.val⟩ : GlobalLocalPieces d)) :=
      (continuous_sigmaMk (σ := fun z : ActualDoublePoint d => globalLocalOpen d z)
        (i := y)).comp
          (continuous_subtype_val : Continuous
            (fun x : actualLocalExteriorOverlap d y => x.val))
    exact h.subtype_mk _

/-- A continuous sitewise constant map on the SAME original finite local union. -/
def actualOverlapH0Retraction (d : ImmersedDisk K) :
    C(GlobalLocalPieces d, actualGlobalLocalOverlap d) where
  toFun p := actualOverlapComponentInclusion d p.1 (actualOverlapChosenPoint d p.1)
  continuous_toFun := by
    apply continuous_sigma
    intro y
    change Continuous (fun _ : globalLocalOpen d y =>
      actualOverlapComponentInclusion d y (actualOverlapChosenPoint d y))
    exact continuous_const

theorem actualOverlapH0Retraction_joined (d : ImmersedDisk K)
    (x : actualGlobalLocalOverlap d) :
    Joined (actualOverlapH0Retraction d x.val) x := by
  rcases x with ⟨⟨y, x⟩, hx⟩
  letI := actualLocalOverlap_pathConnectedSpace d y
  let v : actualLocalExteriorOverlap d y := ⟨x, hx⟩
  have h : Joined (actualOverlapChosenPoint d y) v :=
    ⟨PathConnectedSpace.somePath _ _⟩
  change Joined
    (actualOverlapComponentInclusion d y (actualOverlapChosenPoint d y))
    (actualOverlapComponentInclusion d y v)
  exact h.map (actualOverlapComponentInclusion d y).continuous

/-- The original H0 inclusion map is injective by an actual continuous left inverse on H0. -/
theorem actualGlobalOverlapH0_inclusion_injective (d : ImmersedDisk K) :
    Injective (integralSingularHomologyMap 0
      (singularSubspaceInclusion (actualGlobalLocalOverlap d))) := by
  have he := (integralSingularHomologyMap_comp 0
    (singularSubspaceInclusion (actualGlobalLocalOverlap d)) (actualOverlapH0Retraction d)).symm.trans
      ((integralSingularHomologyMap_zero_eq_of_joined
        ((actualOverlapH0Retraction d).comp
          (singularSubspaceInclusion (actualGlobalLocalOverlap d)))
        (ContinuousMap.id (actualGlobalLocalOverlap d))
        (actualOverlapH0Retraction_joined d)).trans (integralSingularHomologyMap_id 0))
  intro a b hab
  have h := congrArg (integralSingularHomologyMap 0 (actualOverlapH0Retraction d)) hab
  change (integralSingularHomologyMap 0 (actualOverlapH0Retraction d)).comp
      (integralSingularHomologyMap 0 (singularSubspaceInclusion (actualGlobalLocalOverlap d))) a =
    (integralSingularHomologyMap 0 (actualOverlapH0Retraction d)).comp
      (integralSingularHomologyMap 0 (singularSubspaceInclusion (actualGlobalLocalOverlap d))) b at h
  simpa only [he, LinearMap.id_apply] using h

theorem actualLocalUnionRelativeH1_subsingleton (d : ImmersedDisk K) :
    Subsingleton (integralRelativeHomology 1 (actualGlobalLocalOverlap d)) := by
  letI := actualLocalUnionH1_subsingleton d
  have hs := absoluteToRelative_surjective_of_inclusion_injectiveZ 0
    (actualGlobalLocalOverlap d) (actualGlobalOverlapH0_inclusion_injective d)
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := hs a
  obtain ⟨y, rfl⟩ := hs b
  exact congrArg (integralAbsoluteToRelative 1 (actualGlobalLocalOverlap d)) (Subsingleton.elim x y)

theorem actualGlobalExteriorRelativeH1_subsingleton (d : ImmersedDisk K) :
    Subsingleton (integralRelativeHomology 1 (actualGlobalExteriorImage d)) := by
  letI := actualLocalUnionRelativeH1_subsingleton d
  exact ⟨fun a b => (actualGlobalRelativeExcisionEquiv 1 d).symm.injective
    (Subsingleton.elim _ _)⟩

/-- Actual H1 of the SAME original compact GlobalBlowup, with no homology input. -/
theorem actualGlobalBlowupH1_subsingleton (d : ImmersedDisk K) :
    Subsingleton (integralSingularHomology 1 (GlobalBlowup d)) := by
  letI := actualGlobalExteriorImageHomology_subsingleton 1 (by omega) (by omega) d
  letI := actualGlobalExteriorRelativeH1_subsingleton d
  exact ⟨fun a b => (absoluteToRelative_injective_of_vanishingZ 1
    (actualGlobalExteriorImage d)) (Subsingleton.elim _ _)⟩

theorem actualOriginalH1ZeroGoal :
    KnotHolonomy.FullContracts20261013.IntegralTopology.H1ZeroGoal :=
  fun _ d => actualGlobalBlowupH1_subsingleton d

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientH1
end
end AmbientExactBody12

section AmbientExactBody13

/-!
The actual original global blowdown as a map of the original exterior pairs.
On each original local piece its raw chart coordinate is precisely
siteNormalizer (realBlowdown x), including the original second-plane
conjugation at negative sites. The actual physical bands are unchanged.

The overlap restriction is supplied as an actual homeomorphism, and the
two actual open-excision maps commute with this same blowdown. This is an
UNEXECUTED candidate. It does not assume or establish ambient homology,
ambient fundamental cycles, PD, physical complex orientation, Q or Euler.
-/

noncomputable section
open Set Function CategoryTheory ContinuousMap Topology Metric
open scoped Topology Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology
open NativeActualGlobalRelativeExcision NativeActualLocalOverlapTopology
open NativeActualExceptionalRelativeBasis NativeActualExteriorBallCover
open NativeActualExteriorLowHomology

variable {K : Representative}

/-- The original actual blowdown, with its proved continuity. -/
def actualGlobalBlowdownToShellMap (d : ImmersedDisk K) :
    C(GlobalBlowup d, PuncturedSpace d) :=
  ⟨globalBlowdownToShell d, globalBlowdownToShell_continuous d⟩

theorem actualGlobalBlowdownToShellMap_mapsTo (d : ImmersedDisk K) :
    MapsTo (actualGlobalBlowdownToShellMap d) (actualGlobalExteriorImage d)
      (globalExteriorOpen d : Set (PuncturedSpace d)) := by
  rintro q ⟨x, rfl⟩
  exact x.property

private def actualLocalBlowdownRawBallValue (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (x : globalLocalOpen d y) : ActualPreBlowupBall d y := by
  refine ⟨siteNormalizer (disjointDoublePointSites d y) (realBlowdown x.val), ?_⟩
  rw [mem_ball_zero_iff, siteNormalizer_norm]
  exact x.property

/-- No identity replacement of the original negative-site normalization. -/
def actualLocalBlowdownRawBallMap (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    C(globalLocalOpen d y, ActualPreBlowupBall d y) where
  toFun := actualLocalBlowdownRawBallValue d y
  continuous_toFun := ((siteNormalizer (disjointDoublePointSites d y)).continuous.comp
    (realBlowdown_smooth.continuous.comp continuous_subtype_val)).subtype_mk _

/-- The same finite index, including the empty original index. -/
def actualLocalUnionBlowdownRawMap (d : ImmersedDisk K) :
    C(GlobalLocalPieces d, ActualPreBlowupBalls d) where
  toFun x := ⟨x.1, actualLocalBlowdownRawBallMap d x.1 x.2⟩
  continuous_toFun := continuous_sigma (fun y =>
    (continuous_sigmaMk (σ := fun z : ActualDoublePoint d => ActualPreBlowupBall d z)
      (i := y)).comp (actualLocalBlowdownRawBallMap d y).continuous)

theorem actualLocalUnionBlowdownRawMap_mapsTo (d : ImmersedDisk K) :
    MapsTo (actualLocalUnionBlowdownRawMap d) (actualGlobalLocalOverlap d)
      (actualPreBlowupOverlap d) := by
  intro x hx
  change actualLocalBlowdownRawBallMap d x.1 x.2 ∈ actualPreBlowupBallOverlap d x.1
  rw [actualPreBlowupBallOverlap_mem_iff]
  change gluingInnerRadius d x.1 <
    ‖siteNormalizer (disjointDoublePointSites d x.1) (realBlowdown x.2.val)‖
  rw [siteNormalizer_norm]
  exact (actualLocalExteriorOverlap_mem_iff d x.1 x.2).mp hx

/-- Actual pointwise commutativity with the original normalized site chart. -/
theorem actualGlobalBlowdown_local_square (d : ImmersedDisk K) :
    (actualGlobalBlowdownToShellMap d).comp (actualGlobalLocalInclusionMap d) =
      (actualPreBlowupBallsMap d).comp (actualLocalUnionBlowdownRawMap d) := by
  apply ContinuousMap.ext
  rintro ⟨y, x⟩
  rfl

private def actualOverlapBandNormalizeValue (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (v : ActualOverlapBand d y) : ActualOverlapBand d y := by
  refine ⟨siteNormalizer (disjointDoublePointSites d y) v.val, ?_⟩
  change dist (siteNormalizer (disjointDoublePointSites d y) v.val) 0 ∈
    ActualOverlapRadius d y
  have hv : dist v.val 0 ∈ ActualOverlapRadius d y := v.property
  simpa only [dist_zero_right, siteNormalizer_norm] using hv

/-- The original norm-preserving normalizer acts on the same physical R/3--R band. -/
def actualOverlapBandNormalizerHomeomorph (d : ImmersedDisk K)
    (y : ActualDoublePoint d) : ActualOverlapBand d y ≃ₜ ActualOverlapBand d y where
  toFun := actualOverlapBandNormalizeValue d y
  invFun := actualOverlapBandNormalizeValue d y
  left_inv v := Subtype.ext (siteNormalizer_involutive _ _)
  right_inv v := Subtype.ext (siteNormalizer_involutive _ _)
  continuous_toFun := ((siteNormalizer (disjointDoublePointSites d y)).continuous.comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((siteNormalizer (disjointDoublePointSites d y)).continuous.comp
    continuous_subtype_val).subtype_mk _

/-- The literal local overlap blowdown is an actual homeomorphism. -/
def actualLocalOverlapBlowdownHomeomorph (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    actualLocalExteriorOverlap d y ≃ₜ actualPreBlowupBallOverlap d y :=
  ((actualLocalOverlapBandHomeomorph d y).trans
    (actualOverlapBandNormalizerHomeomorph d y)).trans
      (actualPreBlowupOverlapBandHomeomorph d y).symm

def actualOverlapUnionBlowdownHomeomorph (d : ImmersedDisk K) :
    (Σ y : ActualDoublePoint d, actualLocalExteriorOverlap d y) ≃ₜ
      (Σ y : ActualDoublePoint d, actualPreBlowupBallOverlap d y) where
  toFun x := ⟨x.1, actualLocalOverlapBlowdownHomeomorph d x.1 x.2⟩
  invFun x := ⟨x.1, (actualLocalOverlapBlowdownHomeomorph d x.1).symm x.2⟩
  left_inv := by
    rintro ⟨y, x⟩
    exact congrArg (fun z : actualLocalExteriorOverlap d y =>
      (⟨y, z⟩ : Σ y : ActualDoublePoint d, actualLocalExteriorOverlap d y))
      ((actualLocalOverlapBlowdownHomeomorph d y).symm_apply_apply x)
  right_inv := by
    rintro ⟨y, x⟩
    exact congrArg (fun z : actualPreBlowupBallOverlap d y =>
      (⟨y, z⟩ : Σ y : ActualDoublePoint d, actualPreBlowupBallOverlap d y))
      ((actualLocalOverlapBlowdownHomeomorph d y).apply_symm_apply x)
  continuous_toFun := continuous_sigma (fun y =>
    (continuous_sigmaMk (σ := fun z : ActualDoublePoint d => actualPreBlowupBallOverlap d z)
      (i := y)).comp (actualLocalOverlapBlowdownHomeomorph d y).continuous)
  continuous_invFun := continuous_sigma (fun y =>
    (continuous_sigmaMk (σ := fun z : ActualDoublePoint d => actualLocalExteriorOverlap d z)
      (i := y)).comp (actualLocalOverlapBlowdownHomeomorph d y).symm.continuous)

/-- Actual original finite-overlap restriction, including every original site. -/
def actualGlobalOverlapBlowdownHomeomorph (d : ImmersedDisk K) :
    actualGlobalLocalOverlap d ≃ₜ actualPreBlowupOverlap d :=
  ((actualOverlapUnionHomeomorph d).symm.trans
    (actualOverlapUnionBlowdownHomeomorph d)).trans
      (actualPreBlowupOverlapUnionHomeomorph d)

theorem actualGlobalOverlapBlowdownHomeomorph_eq_restriction (d : ImmersedDisk K) :
    toContinuousMap (actualGlobalOverlapBlowdownHomeomorph d) =
      singularPairRestriction (actualLocalUnionBlowdownRawMap d)
        (actualLocalUnionBlowdownRawMap_mapsTo d) := by
  apply ContinuousMap.ext
  rintro ⟨⟨y, x⟩, hx⟩
  rfl

/-- The SAME blowdown is exactly the inverse of the original exterior range map. -/
theorem actualGlobalBlowdown_exterior_restriction (d : ImmersedDisk K) :
    singularPairRestriction (actualGlobalBlowdownToShellMap d)
      (actualGlobalBlowdownToShellMap_mapsTo d) =
        toContinuousMap (actualGlobalExteriorRangeHomeomorph d).symm := by
  apply ContinuousMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (actualGlobalExteriorRangeHomeomorph d).surjective q
  apply Subtype.ext
  change actualGlobalBlowdownToShellMap d
      (actualGlobalExteriorRangeHomeomorph d x).val =
    ((actualGlobalExteriorRangeHomeomorph d).symm
      (actualGlobalExteriorRangeHomeomorph d x)).val
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The literal relative map square, before any homology-isomorphism claim. -/
theorem actualGlobalBlowdown_relative_excision_square (n : ℕ) (d : ImmersedDisk K) :
    (integralRelativeHomologyMap n (actualGlobalBlowdownToShellMap d)
      (actualGlobalBlowdownToShellMap_mapsTo d)).comp
        (actualGlobalRelativeExcisionEquiv n d).toLinearMap =
    (actualExteriorRelativeExcisionEquiv n d).toLinearMap.comp
      (integralRelativeHomologyMap n (actualLocalUnionBlowdownRawMap d)
        (actualLocalUnionBlowdownRawMap_mapsTo d)) := by
  rw [actualGlobalRelativeExcisionEquiv_toLinearMap,
    actualExteriorRelativeExcisionEquiv_toLinearMap,
    ← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
  have hc : ∀ (f g : C(GlobalLocalPieces d, PuncturedSpace d))
      (hf : MapsTo f (actualGlobalLocalOverlap d)
        (globalExteriorOpen d : Set (PuncturedSpace d)))
      (hg : MapsTo g (actualGlobalLocalOverlap d)
        (globalExteriorOpen d : Set (PuncturedSpace d))),
      f = g → integralRelativeHomologyMap n f hf = integralRelativeHomologyMap n g hg := by
    intro f g hf hg hfg
    subst g
    rfl
  exact hc _ _ _ _ (actualGlobalBlowdown_local_square d)

end KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison
end
end AmbientExactBody13

section AmbientExactBody14

/-!
The original relative H4 blowdown map is an actual isomorphism. Both original
connecting maps are isomorphisms because the same local pieces have their
computed H3 and H4 vanishing. Their actual overlap restriction is the original
siteNormalizer(realBlowdown) homeomorphism, and original connecting-map
naturality supplies the comparison. Actual open excision moves it to the
original global exterior pairs. No relative-map isomorphism is assumed.

UNEXECUTED candidate. H3 and H4 of the compact global blowup, fundamental
chains, PD, physical complex orientation, Q, Euler and signature are separate.
-/

noncomputable section
open Set Function CategoryTheory ContinuousMap
open scoped Topology Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualBlowdownRelativeH4

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Handoff20261011.IntegralHurewiczCoverKernel
open DifferentialGeometry.Topology
open NativeActualFiniteUnionHomology NativeActualLocalBlowupHomotopy
open NativeActualGlobalRelativeExcision NativeActualExceptionalRelativeBasis
open NativeActualExteriorBallCover NativeActualExteriorLowHomology
open NativeActualBlowdownPairComparison

variable {K : Representative}

/-- Actual S2 piece homology and the original finite coproduct, without a nonempty index. -/
theorem actualLocalUnionHomology_subsingleton (n : ℕ) (hn : n ≠ 0) (hn2 : n ≠ 2)
    (d : ImmersedDisk K) :
    Subsingleton (integralSingularHomology n (GlobalLocalPieces d)) := by
  letI : ∀ y : ActualDoublePoint d,
      Subsingleton (integralSingularHomology n (globalLocalOpen d y)) :=
    fun y => actualGlobalLocalHomology_subsingleton n hn hn2 d y
  exact ⟨fun a b =>
    (actualFiniteUnionHomologyEquiv (fun y => globalLocalOpen d y) n).injective
      (Subsingleton.elim _ _)⟩

/-- The original local blowup-pair connecting map, with both vanishing inputs supplied. -/
def actualLocalUnionConnectingH4Equiv (d : ImmersedDisk K) :
    integralRelativeHomology 4 (actualGlobalLocalOverlap d) ≃ₗ[ℤ]
      integralSingularHomology 3 (actualGlobalLocalOverlap d) := by
  letI := actualLocalUnionHomology_subsingleton 4 (by omega) (by omega) d
  letI := actualLocalUnionHomology_subsingleton 3 (by omega) (by omega) d
  refine LinearEquiv.ofBijective (integralRelativeConnecting 3 (actualGlobalLocalOverlap d))
    ⟨relativeConnecting_injective_of_vanishingZ 3 _, ?_⟩
  intro a
  exact (integralRelative_exact_subspace 3 (actualGlobalLocalOverlap d) a).mp
    (Subsingleton.elim _ _)

/-- The original raw-ball-pair connecting map, with actual contractible components. -/
def actualPreBlowupConnectingH4Equiv (d : ImmersedDisk K) :
    integralRelativeHomology 4 (actualPreBlowupOverlap d) ≃ₗ[ℤ]
      integralSingularHomology 3 (actualPreBlowupOverlap d) := by
  letI := actualPreBlowupBallsHomology_subsingleton 4 (by omega) d
  letI := actualPreBlowupBallsHomology_subsingleton 3 (by omega) d
  refine LinearEquiv.ofBijective (integralRelativeConnecting 3 (actualPreBlowupOverlap d))
    ⟨relativeConnecting_injective_of_vanishingZ 3 _, ?_⟩
  intro a
  exact (integralRelative_exact_subspace 3 (actualPreBlowupOverlap d) a).mp
    (Subsingleton.elim _ _)

def actualOverlapBlowdownHomologyEquiv (n : ℕ) (d : ImmersedDisk K) :
    integralSingularHomology n (actualGlobalLocalOverlap d) ≃ₗ[ℤ]
      integralSingularHomology n (actualPreBlowupOverlap d) :=
  integralSingularHomologyHomotopyEquiv n
    (actualGlobalOverlapBlowdownHomeomorph d).toHomotopyEquiv

/-- This map is the ACTUAL restriction of the original normalized blowdown. -/
theorem actualOverlapBlowdownHomologyEquiv_toLinearMap (n : ℕ) (d : ImmersedDisk K) :
    (actualOverlapBlowdownHomologyEquiv n d).toLinearMap =
      integralSingularHomologyMap n
        (singularPairRestriction (actualLocalUnionBlowdownRawMap d)
          (actualLocalUnionBlowdownRawMap_mapsTo d)) := by
  change integralSingularHomologyMap n
      (toContinuousMap (actualGlobalOverlapBlowdownHomeomorph d)) = _
  rw [actualGlobalOverlapBlowdownHomeomorph_eq_restriction]

def actualLocalRelativeBlowdownH4Equiv (d : ImmersedDisk K) :
    integralRelativeHomology 4 (actualGlobalLocalOverlap d) ≃ₗ[ℤ]
      integralRelativeHomology 4 (actualPreBlowupOverlap d) :=
  ((actualLocalUnionConnectingH4Equiv d).trans
    (actualOverlapBlowdownHomologyEquiv 3 d)).trans
      (actualPreBlowupConnectingH4Equiv d).symm

/-- Original connecting naturality identifies the constructed equivalence with the SAME pair map. -/
theorem actualLocalRelativeBlowdownH4Equiv_toLinearMap (d : ImmersedDisk K) :
    (actualLocalRelativeBlowdownH4Equiv d).toLinearMap =
      integralRelativeHomologyMap 4 (actualLocalUnionBlowdownRawMap d)
        (actualLocalUnionBlowdownRawMap_mapsTo d) := by
  apply LinearMap.ext
  intro a
  apply (actualPreBlowupConnectingH4Equiv d).injective
  have he : actualPreBlowupConnectingH4Equiv d
      (actualLocalRelativeBlowdownH4Equiv d a) =
      actualOverlapBlowdownHomologyEquiv 3 d (actualLocalUnionConnectingH4Equiv d a) :=
    (actualPreBlowupConnectingH4Equiv d).apply_symm_apply _
  change actualPreBlowupConnectingH4Equiv d
      (actualLocalRelativeBlowdownH4Equiv d a) =
    actualPreBlowupConnectingH4Equiv d
      (integralRelativeHomologyMap 4 (actualLocalUnionBlowdownRawMap d)
        (actualLocalUnionBlowdownRawMap_mapsTo d) a)
  rw [he]
  change (actualOverlapBlowdownHomologyEquiv 3 d).toLinearMap
      (integralRelativeConnecting 3 (actualGlobalLocalOverlap d) a) =
    integralRelativeConnecting 3 (actualPreBlowupOverlap d)
      (integralRelativeHomologyMap 4 (actualLocalUnionBlowdownRawMap d)
        (actualLocalUnionBlowdownRawMap_mapsTo d) a)
  rw [actualOverlapBlowdownHomologyEquiv_toLinearMap]
  exact LinearMap.congr_fun (integralRelativeConnecting_natural 3
    (actualLocalUnionBlowdownRawMap d) (actualLocalUnionBlowdownRawMap_mapsTo d)) a

/-- Actual open excision at both ends transports this SAME original relative map. -/
def actualGlobalRelativeBlowdownH4Equiv (d : ImmersedDisk K) :
    integralRelativeHomology 4 (actualGlobalExteriorImage d) ≃ₗ[ℤ]
      integralRelativeHomology 4 (globalExteriorOpen d : Set (PuncturedSpace d)) :=
  ((actualGlobalRelativeExcisionEquiv 4 d).symm.trans
    (actualLocalRelativeBlowdownH4Equiv d)).trans (actualExteriorRelativeExcisionEquiv 4 d)

theorem actualGlobalRelativeBlowdownH4Equiv_toLinearMap (d : ImmersedDisk K) :
    (actualGlobalRelativeBlowdownH4Equiv d).toLinearMap =
      integralRelativeHomologyMap 4 (actualGlobalBlowdownToShellMap d)
        (actualGlobalBlowdownToShellMap_mapsTo d) := by
  apply LinearMap.ext
  intro a
  obtain ⟨b, rfl⟩ := (actualGlobalRelativeExcisionEquiv 4 d).surjective a
  change actualExteriorRelativeExcisionEquiv 4 d
    (actualLocalRelativeBlowdownH4Equiv d
      ((actualGlobalRelativeExcisionEquiv 4 d).symm (actualGlobalRelativeExcisionEquiv 4 d b))) = _
  rw [LinearEquiv.symm_apply_apply]
  change (actualExteriorRelativeExcisionEquiv 4 d).toLinearMap
    ((actualLocalRelativeBlowdownH4Equiv d).toLinearMap b) = _
  rw [actualLocalRelativeBlowdownH4Equiv_toLinearMap]
  exact (LinearMap.congr_fun (actualGlobalBlowdown_relative_excision_square 4 d) b).symm

/-- The original relative H3 of the actual local pair vanishes by actual computed groups. -/
theorem actualLocalUnionRelativeH3_subsingleton (d : ImmersedDisk K) :
    Subsingleton (integralRelativeHomology 3 (actualGlobalLocalOverlap d)) := by
  letI := actualLocalUnionHomology_subsingleton 3 (by omega) (by omega) d
  letI := actualGlobalOverlapHomology_subsingleton 2 (by omega) (by omega) d
  exact ⟨fun a b => (relativeConnecting_injective_of_vanishingZ 2
    (actualGlobalLocalOverlap d)) (Subsingleton.elim _ _)⟩

theorem actualGlobalExteriorRelativeH3_subsingleton (d : ImmersedDisk K) :
    Subsingleton (integralRelativeHomology 3 (actualGlobalExteriorImage d)) := by
  letI := actualLocalUnionRelativeH3_subsingleton d
  exact ⟨fun a b => (actualGlobalRelativeExcisionEquiv 3 d).symm.injective
    (Subsingleton.elim _ _)⟩

end KnotHolonomy.ContractRevision20261027.NativeActualBlowdownRelativeH4
end
end AmbientExactBody14

section AmbientExactBody15

/-!
Actual original compact blowup H3 is Z, and all Hn for n >= 4 vanish.
The map compared throughout is the original globalBlowdownToShell. On the
actual exterior it is the actual range-homeomorphism inverse; on the actual
relative H4 it is the actual normalized local blowdown map proved through
the original connecting/excision squares. No homology comparison is an input.

UNEXECUTED candidate. Neither this H3 isomorphism nor higher vanishing gives
an oriented ambient fundamental 4-chain, Poincare duality, the original Q,
physical complex orientation, a Thom/Euler comparison or a signature value.
-/

noncomputable section
open Set Function CategoryTheory ContinuousMap
open scoped Topology Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientHigherHomology

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Handoff20261011.IntegralHurewiczCoverKernel
open DifferentialGeometry.Topology
open NativeActualGlobalRelativeExcision NativeActualExceptionalRelativeBasis
open NativeActualExteriorBallCover NativeActualExteriorLowHomology
open NativeActualPunctureChartPush NativeActualBlowdownPairComparison
open NativeActualBlowdownRelativeH4

variable {K : Representative}

def actualBlowdownExteriorHomologyEquiv (n : ℕ) (d : ImmersedDisk K) :
    integralSingularHomology n (actualGlobalExteriorImage d) ≃ₗ[ℤ]
      integralSingularHomology n (globalExteriorOpen d) :=
  integralSingularHomologyHomotopyEquiv n
    (actualGlobalExteriorRangeHomeomorph d).symm.toHomotopyEquiv

theorem actualBlowdownExteriorHomologyEquiv_toLinearMap (n : ℕ) (d : ImmersedDisk K) :
    (actualBlowdownExteriorHomologyEquiv n d).toLinearMap =
      integralSingularHomologyMap n
        (singularPairRestriction (actualGlobalBlowdownToShellMap d)
          (actualGlobalBlowdownToShellMap_mapsTo d)) := by
  change integralSingularHomologyMap n
    (toContinuousMap (actualGlobalExteriorRangeHomeomorph d).symm) = _
  rw [actualGlobalBlowdown_exterior_restriction]

/-- The SAME original blowdown square on actual absolute subspace homology. -/
theorem actualGlobalBlowdown_subspace_square (n : ℕ) (d : ImmersedDisk K) :
    (integralSingularHomologyMap n (actualGlobalBlowdownToShellMap d)).comp
      (integralSingularHomologyMap n (singularSubspaceInclusion (actualGlobalExteriorImage d))) =
    (integralSingularHomologyMap n
      (singularSubspaceInclusion (globalExteriorOpen d : Set (PuncturedSpace d)))).comp
        (integralSingularHomologyMap n
          (singularPairRestriction (actualGlobalBlowdownToShellMap d)
            (actualGlobalBlowdownToShellMap_mapsTo d))) := by
  rw [← integralSingularHomologyMap_comp, ← integralSingularHomologyMap_comp]
  rfl

theorem actualGlobalExteriorH3Inclusion_surjective (d : ImmersedDisk K) :
    Surjective (integralSingularHomologyMap 3
      (singularSubspaceInclusion (actualGlobalExteriorImage d))) := by
  letI := actualGlobalExteriorRelativeH3_subsingleton d
  intro a
  exact (integralRelative_exact_absolute 3 (actualGlobalExteriorImage d) a).mp
    (Subsingleton.elim _ _)

theorem actualShellExteriorH3Inclusion_surjective (d : ImmersedDisk K) :
    Surjective (integralSingularHomologyMap 3
      (singularSubspaceInclusion (globalExteriorOpen d : Set (PuncturedSpace d)))) := by
  letI := actualExteriorRelativeHomology_subsingleton 2 (by omega) (by omega) d
  intro a
  exact (integralRelative_exact_absolute 3
    (globalExteriorOpen d : Set (PuncturedSpace d)) a).mp (Subsingleton.elim _ _)

/-- Original pair exactness and actual relative H4 comparison prove the original H3 map bijective. -/
theorem actualGlobalBlowdownH3_bijective (d : ImmersedDisk K) :
    Bijective (integralSingularHomologyMap 3 (actualGlobalBlowdownToShellMap d)) := by
  let A := actualGlobalExteriorImage d
  let B : Set (PuncturedSpace d) := globalExteriorOpen d
  let iA := integralSingularHomologyMap 3 (singularSubspaceInclusion A)
  let iB := integralSingularHomologyMap 3 (singularSubspaceInclusion B)
  let G := integralSingularHomologyMap 3 (actualGlobalBlowdownToShellMap d)
  let F := integralSingularHomologyMap 3
    (singularPairRestriction (actualGlobalBlowdownToShellMap d)
      (actualGlobalBlowdownToShellMap_mapsTo d))
  let T := integralRelativeHomologyMap 4 (actualGlobalBlowdownToShellMap d)
    (actualGlobalBlowdownToShellMap_mapsTo d)
  have hFi : Injective F := by
    change Injective (integralSingularHomologyMap 3 _)
    rw [← actualBlowdownExteriorHomologyEquiv_toLinearMap]
    exact (actualBlowdownExteriorHomologyEquiv 3 d).injective
  have hFs : Surjective F := by
    change Surjective (integralSingularHomologyMap 3 _)
    rw [← actualBlowdownExteriorHomologyEquiv_toLinearMap]
    exact (actualBlowdownExteriorHomologyEquiv 3 d).surjective
  have hTs : Surjective T := by
    change Surjective (integralRelativeHomologyMap 4 _ _)
    rw [← actualGlobalRelativeBlowdownH4Equiv_toLinearMap]
    exact (actualGlobalRelativeBlowdownH4Equiv d).surjective
  have hZero (z : integralSingularHomology 3 (GlobalBlowup d)) (hz : G z = 0) : z = 0 := by
    obtain ⟨a, ha⟩ := actualGlobalExteriorH3Inclusion_surjective d z
    change iA a = z at ha
    have hFa : iB (F a) = 0 := by
      have h := LinearMap.congr_fun (actualGlobalBlowdown_subspace_square 3 d) a
      change G (iA a) = iB (F a) at h
      rw [ha, hz] at h
      exact h.symm
    obtain ⟨b, hb⟩ := (integralRelative_exact_subspace 3 B (F a)).mp hFa
    obtain ⟨c, hc⟩ := hTs b
    have hFca : F (integralRelativeConnecting 3 A c) = F a := by
      have h := LinearMap.congr_fun (integralRelativeConnecting_natural 3
        (actualGlobalBlowdownToShellMap d) (actualGlobalBlowdownToShellMap_mapsTo d)) c
      change F (integralRelativeConnecting 3 A c) = integralRelativeConnecting 3 B (T c) at h
      exact h.trans ((congrArg (integralRelativeConnecting 3 B) hc).trans hb)
    have hca : integralRelativeConnecting 3 A c = a := hFi hFca
    calc
      z = iA a := ha.symm
      _ = iA (integralRelativeConnecting 3 A c) := congrArg iA hca.symm
      _ = 0 := (integralRelative_exact_subspace 3 A).apply_apply_eq_zero c
  constructor
  · intro a b hab
    apply sub_eq_zero.mp
    apply hZero
    change G (a - b) = 0
    change G a = G b at hab
    rw [map_sub, hab, sub_self]
  · intro z
    obtain ⟨b, hb⟩ := actualShellExteriorH3Inclusion_surjective d z
    change iB b = z at hb
    obtain ⟨a, ha⟩ := hFs b
    refine ⟨iA a, ?_⟩
    have h := LinearMap.congr_fun (actualGlobalBlowdown_subspace_square 3 d) a
    change G (iA a) = iB (F a) at h
    exact h.trans ((congrArg iB ha).trans hb)

/-- H3 is that of the SAME punctured four-ball, not a vanishing group. -/
def actualGlobalBlowdownH3Equiv (d : ImmersedDisk K) :
    integralSingularHomology 3 (GlobalBlowup d) ≃ₗ[ℤ]
      integralSingularHomology 3 (PuncturedSpace d) :=
  LinearEquiv.ofBijective (integralSingularHomologyMap 3 (actualGlobalBlowdownToShellMap d))
    (actualGlobalBlowdownH3_bijective d)

/-- The original H3 is Z, using the actual shell/S3 computation. -/
def actualGlobalBlowupH3Coordinates (d : ImmersedDisk K) :
    integralSingularHomology 3 (GlobalBlowup d) ≃ₗ[ℤ] ℤ :=
  ((actualGlobalBlowdownH3Equiv d).trans
    (actualPuncturedSpaceHomologySphereEquiv 3 (by omega) d)).trans
      (integralSphereTopHomologyEquiv 2 E4 (by norm_num))

/-- Actual absolute-to-relative naturality and the same relative blowdown isomorphism give H4=0. -/
theorem actualGlobalBlowupH4_subsingleton (d : ImmersedDisk K) :
    Subsingleton (integralSingularHomology 4 (GlobalBlowup d)) := by
  letI := actualGlobalExteriorImageHomology_subsingleton 4 (by omega) (by omega) d
  letI := actualPuncturedSpaceHomology_subsingleton 4 (by omega) (by omega) d
  have hTi : Injective (integralRelativeHomologyMap 4 (actualGlobalBlowdownToShellMap d)
      (actualGlobalBlowdownToShellMap_mapsTo d)) := by
    rw [← actualGlobalRelativeBlowdownH4Equiv_toLinearMap]
    exact (actualGlobalRelativeBlowdownH4Equiv d).injective
  have hZero (a : integralSingularHomology 4 (GlobalBlowup d)) : a = 0 := by
    apply absoluteToRelative_injective_of_vanishingZ 4 (actualGlobalExteriorImage d)
    apply hTi
    rw [map_zero, map_zero]
    have h := LinearMap.congr_fun (integralAbsoluteToRelative_natural 4
      (actualGlobalBlowdownToShellMap d) (actualGlobalBlowdownToShellMap_mapsTo d)) a
    change integralAbsoluteToRelative 4 (globalExteriorOpen d : Set (PuncturedSpace d))
        (integralSingularHomologyMap 4 (actualGlobalBlowdownToShellMap d) a) =
      integralRelativeHomologyMap 4 (actualGlobalBlowdownToShellMap d)
        (actualGlobalBlowdownToShellMap_mapsTo d)
        (integralAbsoluteToRelative 4 (actualGlobalExteriorImage d) a) at h
    exact h.symm.trans (by rw [Subsingleton.elim
      (integralSingularHomologyMap 4 (actualGlobalBlowdownToShellMap d) a) 0, map_zero])
  exact ⟨fun a b => (hZero a).trans (hZero b).symm⟩

theorem actualGlobalExteriorRelativeHighHomology_subsingleton (n : ℕ) (hn : 5 ≤ n)
    (d : ImmersedDisk K) :
    Subsingleton (integralRelativeHomology n (actualGlobalExteriorImage d)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  letI := actualLocalUnionHomology_subsingleton (k + 1) (by omega) (by omega) d
  letI := actualGlobalOverlapHomology_subsingleton k (by omega) (by omega) d
  letI : Subsingleton (integralRelativeHomology (k + 1) (actualGlobalLocalOverlap d)) :=
    ⟨fun a b => (relativeConnecting_injective_of_vanishingZ k
      (actualGlobalLocalOverlap d)) (Subsingleton.elim _ _)⟩
  exact ⟨fun a b => (actualGlobalRelativeExcisionEquiv (k + 1) d).symm.injective
    (Subsingleton.elim _ _)⟩

/-- All original degrees n >= 4, with no truncation of the original quantifier. -/
theorem actualGlobalBlowupHigherHomology_subsingleton (n : ℕ) (hn : 4 ≤ n)
    (d : ImmersedDisk K) :
    Subsingleton (integralSingularHomology n (GlobalBlowup d)) := by
  by_cases h4 : n = 4
  · subst n
    exact actualGlobalBlowupH4_subsingleton d
  · letI := actualGlobalExteriorImageHomology_subsingleton n (by omega) (by omega) d
    letI := actualGlobalExteriorRelativeHighHomology_subsingleton n (by omega) d
    exact ⟨fun a b => (absoluteToRelative_injective_of_vanishingZ n
      (actualGlobalExteriorImage d)) (Subsingleton.elim _ _)⟩

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientHigherHomology
end
end AmbientExactBody15

section AmbientExactBody16

/-!
The original basic integral homology contract, supplied by actual ambient
H1/H2 and the already qualified original intrinsic-boundary supplier.
The original absolute-to-boundary-relative map is retained literally, as
are the original exceptional classes and their integral coordinate +1.
No boundary theorem is reproduced or owned anew in this file.

UNEXECUTED candidate: the H1 construction still awaits its next SOURCE run.
The original boundary supplier must be imported from its pinned qualified
authority. These homology equivalences supply neither PD nor an intrinsic
cap pairing or any fundamental chain.
-/

noncomputable section
open Set Function Manifold
open scoped Topology Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientIntegralTopology

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open ExceptionalPairing
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open NativeActualAmbientExceptionalBasis NativeActualAmbientH1

variable {K : Representative}

/-- Every original conjunct is supplied by its actual construction. -/
theorem actualOriginalBasicIntegralHomologyGoal : IntegralTopology.BasicIntegralHomologyGoal :=
  ⟨actualOriginalH1ZeroGoal, actualOriginalH2FreeRankGoal,
    originalBoundaryH1ZeroGoal, originalBoundaryH2ZeroGoal,
    originalAbsoluteToRelativeH2BijectiveGoal⟩

/-- This is the original quotient-induced map for the intrinsic boundary. -/
def actualOriginalBoundaryAbsoluteToRelativeH2Equiv (d : ImmersedDisk K) :
    integralSingularHomology 2 (GlobalBlowup d) ≃ₗ[ℤ]
      integralRelativeHomology 2 ((𝓡∂ 4).boundary (GlobalBlowup d)) :=
  LinearEquiv.ofBijective (integralAbsoluteToRelative 2 ((𝓡∂ 4).boundary (GlobalBlowup d)))
    (originalAbsoluteToRelativeH2_bijective d)

/-- The same integer coordinates on the actual boundary-relative group. -/
def actualOriginalBoundaryRelativeH2Coordinates (d : ImmersedDisk K) :
    integralRelativeHomology 2 ((𝓡∂ 4).boundary (GlobalBlowup d)) ≃ₗ[ℤ]
      (ActualDoublePoint d → ℤ) :=
  (actualOriginalBoundaryAbsoluteToRelativeH2Equiv d).symm.trans
    (actualGlobalH2ExceptionalCoordinates d)

/-- The literal original exceptional class has the same +1 relative coordinate. -/
theorem actualOriginalBoundaryRelativeH2Coordinates_exceptional (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    actualOriginalBoundaryRelativeH2Coordinates d
      (integralAbsoluteToRelative 2 ((𝓡∂ 4).boundary (GlobalBlowup d))
        (exceptionalClass d y)) = Pi.single y 1 := by
  change actualGlobalH2ExceptionalCoordinates d
    ((actualOriginalBoundaryAbsoluteToRelativeH2Equiv d).symm
      (actualOriginalBoundaryAbsoluteToRelativeH2Equiv d (exceptionalClass d y))) = _
  rw [LinearEquiv.symm_apply_apply, actualGlobalH2ExceptionalCoordinates_exceptional]

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientIntegralTopology
end
end AmbientExactBody16

section AmbientExactBody17

/-!
Actual consequences of the same original ambient homology constructions.
All H0/H1/H2/H3/higher inputs below are supplied by actual construction
modules, not new hypotheses. The Euler quantity is precisely the original
alternating integral ranks through dimension four. No intersection form,
signature, ambient fundamental chain, PD, or Thom--Euler comparison follows
from this numeric Euler computation.

UNEXECUTED candidate. Several imported construction modules still await
SOURCE validation. The compact H0 exact source was validated earlier without
an output artifact and must be owned as that exact body in the eventual joint
source, or compiled as an explicit provider before importing this candidate.
-/

noncomputable section
open Set Function
open scoped Topology Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientHomologyConsequences

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open DifferentialGeometry.Topology
open NativeActualCompactAmbientH0 NativeActualAmbientExceptionalBasis
open NativeActualAmbientH1 NativeActualAmbientHigherHomology

variable {K : Representative}

/-- The original H3 rank is one, not zero. -/
theorem actualGlobalBlowupH3_finrank (d : ImmersedDisk K) :
    Module.finrank ℤ (integralSingularHomology 3 (GlobalBlowup d)) = 1 := by
  rw [(actualGlobalBlowupH3Coordinates d).finrank_eq]
  exact Module.finrank_self ℤ

/-- The same original remaining-size contract, including every degree n >= 4. -/
theorem actualOriginalRemainingHomologySizes (d : ImmersedDisk K) :
    RemainingHomologySizes d :=
  ⟨⟨actualGlobalBlowup_homologyZeroEquiv d⟩,
    ⟨actualGlobalBlowupH3Coordinates d⟩,
    fun n hn => actualGlobalBlowupHigherHomology_subsingleton n hn d⟩

/-- The actual original finite double-point count, through the SAME exceptional basis. -/
theorem actualGlobalBlowupH2_finrank_total (d : ImmersedDisk K) :
    Module.finrank ℤ (integralSingularHomology 2 (GlobalBlowup d)) =
      totalDoublePointCount d :=
  (actualGlobalH2_finrank d).trans (actualDoublePoint_card d)

/-- The actual original alternating homology-rank Euler number only. -/
theorem actualOriginalAmbientEulerCharacteristic (d : ImmersedDisk K) :
    eulerCharacteristic d = (totalDoublePointCount d : ℤ) := by
  have h0 := actualGlobalBlowup_homologyZero_finrank d
  have h1 : Module.finrank ℤ (integralSingularHomology 1 (GlobalBlowup d)) = 0 := by
    letI := actualGlobalBlowupH1_subsingleton d
    exact Module.finrank_zero_of_subsingleton
  have h2 := actualGlobalBlowupH2_finrank_total d
  have h3 := actualGlobalBlowupH3_finrank d
  have h4 : Module.finrank ℤ (integralSingularHomology 4 (GlobalBlowup d)) = 0 := by
    letI := actualGlobalBlowupH4_subsingleton d
    exact Module.finrank_zero_of_subsingleton
  norm_num [eulerCharacteristic, Finset.sum_range_succ, h0, h1, h2, h3, h4]

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientHomologyConsequences
end
end AmbientExactBody17

section AmbientExactBody18

/-!
An actual deformation homotopy of the original cylindrical attachment.

The already qualified original attachCollapse and its continuity are reused.
At every actual boundary point, the entire original nonnegative end time r is
sent to t*r, for t in the whole closed unit interval. The actual seam relation
is preserved, the operation descends to the same quotient, and its continuity
uses the original quotient topology and compactness of the homotopy parameter.
The core is fixed for every t.

This supplies the actual homotopy equivalence Completion.Ambient d ->
GlobalBlowup d and the induced maps on the same integral singular homology
in every degree. It neither computes the missing compact ambient H1/H2/H3,
nor constructs a fundamental chain, a Poincare-duality equivalence, Q,
ambient Euler, signature, analytic transport or a final intersection number.
-/

noncomputable section
open Set Function Topology ContinuousMap
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy

open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamSurfacePreimage
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology

universe u

/-- Actual original nonnegative end time, scaled over all t in [0,1]. -/
def actualScaledEndTime (t : unitInterval) (r : EndTime) : EndTime :=
  ⟨(t : ℝ) * (r : ℝ), mul_nonneg t.property.1 r.property⟩

@[simp] theorem actualScaledEndTime_at_seam (t : unitInterval) :
    actualScaledEndTime t endTimeZero = endTimeZero := by
  apply Subtype.ext
  exact mul_zero _

@[simp] theorem actualScaledEndTime_zero (r : EndTime) :
    actualScaledEndTime 0 r = endTimeZero := by
  apply Subtype.ext
  exact zero_mul _

@[simp] theorem actualScaledEndTime_one (r : EndTime) :
    actualScaledEndTime 1 r = r := by
  apply Subtype.ext
  exact one_mul _

theorem actualScaledEndTime_continuous :
    Continuous (fun p : unitInterval × EndTime => actualScaledEndTime p.1 p.2) :=
  ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

section OriginalAdjunction

variable {M : Type u} [TopologicalSpace M]

/-- The original core and original cylinders, before descending the seam. -/
def actualAttachContractionPieces (A : Set M) (t : unitInterval) :
    Pieces M A → Attach M A
  | Sum.inl m => core A m
  | Sum.inr p => endMap A (p.1, actualScaledEndTime t p.2)

/-- The original seam is respected at every homotopy time, including both endpoints. -/
theorem actualAttachContractionPieces_respects (A : Set M) (t : unitInterval)
    {x y : Pieces M A} (h : Relation.EqvGen (seam A) x y) :
    actualAttachContractionPieces A t x = actualAttachContractionPieces A t y := by
  induction h with
  | rel x y h =>
      obtain ⟨a, rfl, rfl⟩ := h
      change core A a.val = endMap A (a, actualScaledEndTime t endTimeZero)
      rw [actualScaledEndTime_at_seam]
      exact core_eq_end_zero A a
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A map on the same original quotient, using its original seam setoid. -/
def actualAttachContraction (A : Set M) (t : unitInterval) : Attach M A → Attach M A :=
  Quotient.lift (actualAttachContractionPieces A t)
    (fun _ _ h => actualAttachContractionPieces_respects A t h)

@[simp] theorem actualAttachContraction_core (A : Set M) (t : unitInterval) (m : M) :
    actualAttachContraction A t (core A m) = core A m := rfl

@[simp] theorem actualAttachContraction_end (A : Set M) (t : unitInterval)
    (p : A × EndTime) :
    actualAttachContraction A t (endMap A p) =
      endMap A (p.1, actualScaledEndTime t p.2) := rfl

/-- Continuity on time times the original piece space is verified on each
actual summand, with no compactness assumption on M or on the end time. -/
theorem actualAttachContractionPieces_continuous (A : Set M) :
    Continuous (fun p : unitInterval × Pieces M A =>
      actualAttachContractionPieces A p.1 p.2) := by
  have hcore : Continuous (fun p : unitInterval × M => core A p.2) :=
    (core_continuous A).comp continuous_snd
  have hend : Continuous (fun p : unitInterval × (A × EndTime) =>
      endMap A (p.2.1, actualScaledEndTime p.1 p.2.2)) :=
    (endMap_continuous A).comp
      ((continuous_fst.comp continuous_snd).prodMk
        (actualScaledEndTime_continuous.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  have h := (hcore.sumElim hend).comp
    (Homeomorph.prodSumDistrib :
      unitInterval × (M ⊕ (A × EndTime)) ≃ₜ
        (unitInterval × M) ⊕ (unitInterval × (A × EndTime))).continuous
  convert h using 1
  funext p
  rcases p with ⟨t, p⟩
  cases p <;> rfl

/-- The time-dependent piece map descends continuously to the original
quotient. Local compactness is needed only for the actual parameter [0,1]. -/
theorem actualAttachContraction_continuous (A : Set M) :
    Continuous (fun p : unitInterval × Attach M A =>
      actualAttachContraction A p.1 p.2) := by
  apply (isQuotientMap_quotient_mk' (s := seamSetoid A)).continuous_lift_prod_right
  exact actualAttachContractionPieces_continuous A

@[simp] theorem actualAttachContraction_zero (A : Set M) (q : Attach M A) :
    actualAttachContraction A 0 q = core A (attachCollapse A q) := by
  refine Quotient.inductionOn q ?_
  intro p
  cases p with
  | inl m => rfl
  | inr p =>
      change endMap A (p.1, actualScaledEndTime 0 p.2) = core A p.1.val
      rw [actualScaledEndTime_zero]
      exact (core_eq_end_zero A p.1).symm

@[simp] theorem actualAttachContraction_one (A : Set M) (q : Attach M A) :
    actualAttachContraction A 1 q = q := by
  refine Quotient.inductionOn q ?_
  intro p
  cases p with
  | inl m => rfl
  | inr p =>
      change endMap A (p.1, actualScaledEndTime 1 p.2) = endMap A p
      rw [actualScaledEndTime_one]

/-- The already qualified original collapse, packaged without changing its map. -/
def actualAttachCollapseMap (A : Set M) : C(Attach M A, M) :=
  ⟨attachCollapse A, attachCollapse_continuous A⟩

/-- The original quotient core inclusion, with its existing continuity proof. -/
def actualAttachCoreMap (A : Set M) : C(M, Attach M A) :=
  ⟨core A, core_continuous A⟩

/-- An explicit homotopy from the original collapse-followed-by-core to the
identity. Its value on the original core is constant for the whole parameter interval. -/
def actualAttachCoreHomotopy (A : Set M) :
    ContinuousMap.Homotopy
      ((actualAttachCoreMap A).comp (actualAttachCollapseMap A))
      (ContinuousMap.id (Attach M A)) where
  toFun p := actualAttachContraction A p.1 p.2
  continuous_toFun := actualAttachContraction_continuous A
  map_zero_left q := actualAttachContraction_zero A q
  map_one_left q := actualAttachContraction_one A q

/-- Actual homotopy equivalence of the same attachment to its actual compact
core. No substitute model or hypothetical retraction is used. -/
def actualAttachHomotopyCore (A : Set M) : Attach M A ≃ₕ M where
  toFun := actualAttachCollapseMap A
  invFun := actualAttachCoreMap A
  left_inv := ⟨actualAttachCoreHomotopy A⟩
  right_inv := by
    have h : (actualAttachCollapseMap A).comp (actualAttachCoreMap A) =
        ContinuousMap.id M := by
      ext m
      rfl
    rw [h]

end OriginalAdjunction

/-- The fixed original completed ambient quotient and its fixed compact core
are related by the displayed collapse and original core inclusion. -/
def originalAmbientHomotopyCore {K : Representative} (d : ImmersedDisk K) :
    Completion.Ambient d ≃ₕ GlobalBlowup d :=
  actualAttachHomotopyCore (Completion.AmbientBoundary d)

/-- Every original integral homology degree is transported by that actual
homotopy equivalence. The compact ranks and actual exceptional basis are separate. -/
def originalAmbientIntegralHomologyEquiv (n : ℕ) {K : Representative} (d : ImmersedDisk K) :
    integralSingularHomology n (Completion.Ambient d) ≃ₗ[ℤ]
      integralSingularHomology n (GlobalBlowup d) :=
  integralSingularHomologyHomotopyEquiv n (originalAmbientHomotopyCore d)

/-- The forward map is the original singular map of the existing collapse. -/
theorem originalAmbientIntegralHomologyEquiv_toLinearMap
    (n : ℕ) {K : Representative} (d : ImmersedDisk K) :
    (originalAmbientIntegralHomologyEquiv n d).toLinearMap =
      integralSingularHomologyMap n (actualAttachCollapseMap (Completion.AmbientBoundary d)) := rfl

/-- Its inverse is the original singular map of the actual core inclusion. -/
theorem originalAmbientIntegralHomologyEquiv_symm_apply
    (n : ℕ) {K : Representative} (d : ImmersedDisk K)
    (a : integralSingularHomology n (GlobalBlowup d)) :
    (originalAmbientIntegralHomologyEquiv n d).symm a =
      integralSingularHomologyMap n (actualAttachCoreMap (Completion.AmbientBoundary d)) a := rfl

/-- All ranks here are ranks of the original singular homology modules. -/
theorem originalAmbientIntegralHomology_finrank_eq
    (n : ℕ) {K : Representative} (d : ImmersedDisk K) :
    Module.finrank ℤ (integralSingularHomology n (Completion.Ambient d)) =
      Module.finrank ℤ (integralSingularHomology n (GlobalBlowup d)) :=
  (originalAmbientIntegralHomologyEquiv n d).finrank_eq

end KnotHolonomy.ContractRevision20261027.NativeActualCompletionHomotopy
end
end AmbientExactBody18

