import KnotHolonomy.ContractRevision20261027.NativeActualAmbientTopologyBundle
import KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainsBundle
import KnotHolonomy.ContractRevision20261027.NativeActualOriginalSurfaceCapBundle
import Mathlib.Analysis.Convex.Contractible

/-!
Exact original SOURCE bodies, ownership group 2: Actual exceptional complement, cocycle and all-fiber normalization.
Every original nonimport byte, complete public type, private helper, scope,
proof, local option, sign, weight and quantifier is preserved below.
Original individual imports migrate only to their unique earlier owner.
Qualified historical owners remain external. This reassembly creates
zero new distinct mathematical declarations and has not yet passed
whole SOURCE, strict SOURCE/AUDIT/SAME_SOURCE, external restoration
or formal adoption. Creation-time comments in exact bodies are historical.
Full Thom--Euler, full03.06 and integrated6--10 remain separate obligations.
-/

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPerturbationHomology.actualGlobalExceptionalPerturbationMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPerturbationHomology.actualGlobalExceptionalPerturbation_homotopic,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPerturbationHomology.actualGlobalExceptionalPerturbation_homologyMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPerturbationHomology.actualGlobalExceptionalPerturbation_class,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPerturbationHomology.exists_actualNegativeExceptionalRepresentative,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization.ActualExceptionalComplement,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization.actualExceptionalPerturbation_exceptional_preimage,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization.actualExceptionalPerturbation_complement_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization.actualExceptionalClass_relative_localization,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization.actualOtherExceptionalClass_relative_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization.actualExceptionalCombination_relative_single,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocal,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocal_isOpen,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.ActualPuncturedRadius,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.ActualPuncturedBand,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalBandHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalProductHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedRadius_contractible,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalHomotopySphere,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalHomologySphereEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalH1_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalH2_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalAbsoluteToRelativeH2_bijective,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalAbsoluteToRelativeH2Equiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalRelativeH2Coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalRelativeH2Coordinates_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalRelativeH3_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalComplement_isOpen,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.ActualExceptionalNeighborhood,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalNeighborhood_isOpen,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalPair_cover,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualLocalSite_mem_exceptional_iff,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualPuncturedLocal_preimage,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualPuncturedLocalInclusion_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalNeighborhoodHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalNeighborhoodHomeomorph_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalNeighborhoodHomeomorph_symm_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalPairExcisionEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalPairExcisionEquiv_toLinearMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalPairExcision_absolute_square,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalPairH2Coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalPairH2Coordinates_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalPairH2Coordinates_absolute,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalPairH3_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalAbsoluteToRelativeH2_surjective,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalComplementHomology.actualExceptionalComplementH2_inclusion_injective,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalComplementHomology.actualExceptionalComplementH2_image_iff,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalComplementHomology.actualExceptionalComplementH1_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalComplementHomology.actualExceptionalCoordinate_inclusion_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeCocycles.actualOriginalBoundary_subset_exceptionalComplement,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeCocycles.actualExceptionalCoordinateRelativeCocycle,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeCocycles.actualNegativeExceptionalCoordinateRelativeCocycle,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCocycleEvaluation.actualExceptionalCoordinateRelativeCocycle_all_relative_cycles,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCocycleEvaluation.actualNegativeExceptionalCoordinateRelativeCocycle_all_relative_cycles,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass.actualExceptionalPositiveNormalSquare,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass.actualExceptionalPositiveNormalSquare_coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass.actualExceptionalPositiveNormalSquare_center_coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass.actualExceptionalPositiveNormalDiskChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass.actualExceptionalPositiveNormalDisk_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass.actualExceptionalPositiveNormalDisk_relative_class,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass.actualExceptionalPositiveNormalDisk_pair_coordinate,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass.exists_actualExceptionalSupportedCocycle_normalDisk_one,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.ActualExceptionalFiberProxy,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.ActualExceptionalFiberProxyComplement,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.actualExceptionalFiberProxy_contractible,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.actualExceptionalFiberProxy_H2_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.actualExceptionalFiberProxySquare,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.actualExceptionalFiberProxySquare_boundary_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.actualExceptionalFiberProxyBoundaryHomotopy,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.actualExceptionalFiberProxy_relativeMap_eq,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.actualExceptionalFiberProxy_relativeClass_eq,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberScale,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberScale_pos,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberScale_continuous,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberScale_of_fiberRadius,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberLocalValue,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberLocalValue_continuous,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberLocalValue_physical_radius_sq,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberLocalValue_physical_radius,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberLocalMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberGlobalMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberGlobalMap_complement_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberLocalValue_coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberLocalValue_overlap_one,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberSquare,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberSquare_boundary_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberSquare_overlap_one,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberSquare_middle_north_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization.actualExceptionalFiberSquare_relativeMap_same_chart,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization.actualExceptionalFiberSquare_relativeMap_north_middle,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization.actualExceptionalFiberDiskChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization.actualExceptionalFiberDiskChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization.actualExceptionalFiberDiskChain_relativeClass_normalDisk,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization.actualExceptionalFiberDiskChain_pair_coordinate,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization.exists_actualExceptionalSupportedCocycle_allFibers_one
  ] do
    if env.contains name then
      throwError "Existing declaration cannot be replaced: {name}"

section ExceptionalOutputGroup2ExactBody01

/-!
The SAME actual small exceptional perturbation and its original integral class.

The qualified local fiber contraction is composed with the existing actual
perturbed sphere inside its original physical-radius local piece, and then
with the original global inclusion. This supplies a real homotopy to the
original exceptional sphere, for every allowed perturbation and every original
homology degree. The positive original exceptionalClass is therefore unchanged.

The final construction fixes the original radius/2 and joins this SAME class
to the existing genuine smooth embedding, unique south-zero intersection,
disjointness from every other site, actual transverse tangent map and negative
determinant in a proved positive original global chart. No rank, homology-class
comparison, intersection value, degree or orientation conclusion is an input.

UNEXECUTED. This is geometric and homological input for the remaining actual
cap calculation. It does NOT identify geometric intersections with capTwoFour,
construct PD or Q, or assert a normal/ambient Euler or signature theorem.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Manifold ContinuousMap
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPerturbationHomology.actualGlobalExceptionalPerturbationMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPerturbationHomology.actualGlobalExceptionalPerturbation_homotopic,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPerturbationHomology.actualGlobalExceptionalPerturbation_homologyMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPerturbationHomology.actualGlobalExceptionalPerturbation_class,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPerturbationHomology.exists_actualNegativeExceptionalRepresentative
  ] do
    if env.contains name then
      throwError "Actual exceptional perturbation homology already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPerturbationHomology

variable {K : Representative}

private def localPerturbationMap (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    C(BlowupSphere, globalLocalOpen d y) :=
  ⟨globalExceptionalPerturbationLocal d y ε hε,
    (globalExceptionalPerturbationLocal_smooth d y ε hε).continuous⟩

private theorem localPerturbation_homotopic (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    (actualLocalExceptionalMap d y).Homotopic (localPerturbationMap d y ε hε) := by
  let p := localPerturbationMap d y ε hε
  have h : (((actualLocalExceptionalMap d y).comp (actualLocalSphereMap d y)).comp p).Homotopic
      ((ContinuousMap.id (globalLocalOpen d y)).comp p) :=
    ⟨(actualLocalExceptionalHomotopy d y).compContinuousMap p⟩
  have hleft : ((actualLocalExceptionalMap d y).comp (actualLocalSphereMap d y)).comp p =
      actualLocalExceptionalMap d y := by
    apply ContinuousMap.ext
    intro s
    rfl
  simpa only [hleft, ContinuousMap.id_comp] using h

/-- The original global perturbation, with its already proved continuity. -/
def actualGlobalExceptionalPerturbationMap (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    C(BlowupSphere, GlobalBlowup d) :=
  ⟨globalExceptionalPerturbation d y ε hε,
    (globalExceptionalPerturbation_smooth d y ε hε).continuous⟩

/-- The actual homotopy stays in the same original local piece throughout;
its global endpoint is the original map, with no new representative premise. -/
theorem actualGlobalExceptionalPerturbation_homotopic
    (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    (⟨globalExceptionalMap d y, globalExceptionalMap_continuous d y⟩ :
      C(BlowupSphere, GlobalBlowup d)).Homotopic
        (actualGlobalExceptionalPerturbationMap d y ε hε) := by
  have h := (ContinuousMap.Homotopic.refl (actualLocalInclusionMap d y)).comp
    (localPerturbation_homotopic d y ε hε)
  have he : (actualLocalInclusionMap d y).comp (actualLocalExceptionalMap d y) =
      (⟨globalExceptionalMap d y, globalExceptionalMap_continuous d y⟩ :
        C(BlowupSphere, GlobalBlowup d)) := by
    apply ContinuousMap.ext
    intro s
    rfl
  have hp : (actualLocalInclusionMap d y).comp (localPerturbationMap d y ε hε) =
      actualGlobalExceptionalPerturbationMap d y ε hε := by
    apply ContinuousMap.ext
    intro s
    rfl
  simpa only [he, hp] using h

/-- Equality of the SAME original maps in every original homology degree. -/
theorem actualGlobalExceptionalPerturbation_homologyMap
    (n : ℕ) (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    integralSingularHomologyMap n (actualGlobalExceptionalPerturbationMap d y ε hε) =
      integralSingularHomologyMap n
        (⟨globalExceptionalMap d y, globalExceptionalMap_continuous d y⟩ :
          C(BlowupSphere, GlobalBlowup d)) :=
  (integralSingularHomologyMap_homotopic n
    (actualGlobalExceptionalPerturbation_homotopic d y ε hε)).symm

/-- The SAME positive original sphere generator gives the SAME exceptionalClass. -/
theorem actualGlobalExceptionalPerturbation_class
    (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    integralSingularHomologyMap 2 (actualGlobalExceptionalPerturbationMap d y ε hε)
      sphere2EquatorGeneratorZ = exceptionalClass d y := by
  rw [actualGlobalExceptionalPerturbation_homologyMap]
  rfl

/-- One actual perturbation supplies the original class, geometry and sign
jointly. The cap/intersection identification is a separate obligation. -/
theorem exists_actualNegativeExceptionalRepresentative
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ∃ ε : ℝ, ∃ hε : |ε| < (disjointDoublePointSites d y).radius,
      0 < ε ∧
      IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (globalExceptionalPerturbation d y ε hε) ∧
      integralSingularHomologyMap 2 (actualGlobalExceptionalPerturbationMap d y ε hε)
        sphere2EquatorGeneratorZ = exceptionalClass d y ∧
      (∀ s t : BlowupSphere,
        globalExceptionalPerturbation d y ε hε s = globalExceptionalMap d y t ↔
          s = southSphere 0 ∧ t = southSphere 0) ∧
      (∀ z : ActualDoublePoint d, y ≠ z →
        Disjoint (range (globalExceptionalPerturbation d y ε hε))
          (range (globalExceptionalMap d z))) ∧
      Bijective (globalExceptionalTangentSum d y ε hε) ∧
      (∃ a : GlobalBlowupPieces d, globalPieceChart d a = globalExceptionalSouthChart d y ∧
        ∀ v : E4, globalOrientationCoefficient d a v = 1) ∧
      globalExceptionalIntersectionFrame d y ε hε < 0 := by
  let ε := (disjointDoublePointSites d y).radius / 2
  have hp : 0 < ε := half_pos (disjointDoublePointSites d y).radius_pos
  have hr : |ε| < (disjointDoublePointSites d y).radius := by
    rw [abs_of_pos hp]
    exact half_lt_self (disjointDoublePointSites d y).radius_pos
  refine ⟨ε, hr, hp, globalExceptionalPerturbation_isSmoothEmbedding d y ε hr,
    actualGlobalExceptionalPerturbation_class d y ε hr, ?_, ?_,
    globalExceptionalTangentSum_bijective d y ε hr hp.ne',
    globalExceptionalSouthChart_positive_orientation d y,
    globalExceptionalIntersectionFrame_negative d y ε hr hp.ne'⟩
  · intro s t
    exact globalExceptionalPerturbation_eq_exceptional_iff d y ε hr hp.ne' s t
  · intro z hyz
    exact globalExceptionalPerturbation_disjoint_other d y z hyz ε hr

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPerturbationHomology
end
end ExceptionalOutputGroup2ExactBody01

section ExceptionalOutputGroup2ExactBody02

/-!
The SAME positive exceptional classes in the actual pairs (W, W \ E_y).

The original perturbed sphere has exactly one preimage of its SAME exceptional
sphere: the original south pole. The literal pair map therefore transports the
localization of the original positive sphere generator to the absolute-to-relative
image of the SAME exceptionalClass. The actual global homotopy supplies that
absolute class; it is not introduced as a new comparison assumption.

Every other original site's positive exceptional class has zero image in this
pair. Its actual representative lies in the literal complement by the existing
global disjointness theorem, and the original pair exact sequence kills that
actual inclusion image. Finite sums therefore retain exactly the SAME site's
coefficient. The empty-site case is not excluded by a nonempty assumption.

UNEXECUTED. The predecessor perturbation-homology5 requires actual SOURCE PASS.
The relative normal disk generator and the south normal-map comparison remain
to be connected in this same pair. No cap matrix, PD, Q, normal/ambient Euler,
signature, intersection value or whole Thom--Euler result is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory ContinuousMap
open scoped Topology BigOperators
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPerturbationHomology

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization.ActualExceptionalComplement,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization.actualExceptionalPerturbation_exceptional_preimage,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization.actualExceptionalPerturbation_complement_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization.actualExceptionalClass_relative_localization,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization.actualOtherExceptionalClass_relative_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization.actualExceptionalCombination_relative_single
  ] do
    if env.contains name then
      throwError "Actual exceptional pair localization already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization

variable {K : Representative}

/-- The literal complement of the SAME globally embedded exceptional sphere. -/
abbrev ActualExceptionalComplement (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Set (GlobalBlowup d) := (range (globalExceptionalMap d y))ᶜ

/-- The actual unique south intersection gives the exact pair preimage. -/
theorem actualExceptionalPerturbation_exceptional_preimage
    (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) (hε0 : ε ≠ 0) :
    (actualGlobalExceptionalPerturbationMap d y ε hε) ⁻¹'
      range (globalExceptionalMap d y) = ({southSphere 0} : Set BlowupSphere) := by
  ext s
  constructor
  · rintro ⟨t, ht⟩
    exact ((globalExceptionalPerturbation_eq_exceptional_iff d y ε hε hε0 s t).mp
      ht.symm).1
  · intro hs
    have hs' : s = southSphere 0 := hs
    subst s
    exact ⟨southSphere 0, (globalExceptionalPerturbation_south_zero d y ε hε).symm⟩

/-- The original punctured sphere maps into the SAME actual exceptional complement. -/
theorem actualExceptionalPerturbation_complement_mapsTo
    (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) (hε0 : ε ≠ 0) :
    MapsTo (actualGlobalExceptionalPerturbationMap d y ε hε)
      ({southSphere 0}ᶜ : Set BlowupSphere) (ActualExceptionalComplement d y) := by
  intro s hs he
  apply hs
  have hm : s ∈ (actualGlobalExceptionalPerturbationMap d y ε hε) ⁻¹'
      range (globalExceptionalMap d y) := he
  rwa [actualExceptionalPerturbation_exceptional_preimage d y ε hε hε0] at hm

/-- The original positive class, not an independently selected generator, is
the image of the original sphere's local class under this SAME actual pair map. -/
theorem actualExceptionalClass_relative_localization
    (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) (hε0 : ε ≠ 0) :
    integralAbsoluteToRelative 2 (ActualExceptionalComplement d y)
      (exceptionalClass d y) =
      integralRelativeHomologyMap 2 (actualGlobalExceptionalPerturbationMap d y ε hε)
        (actualExceptionalPerturbation_complement_mapsTo d y ε hε hε0)
        (integralAbsoluteToRelative 2 ({southSphere 0}ᶜ : Set BlowupSphere)
          sphere2EquatorGeneratorZ) := by
  have h := LinearMap.congr_fun
    (integralAbsoluteToRelative_natural 2 (actualGlobalExceptionalPerturbationMap d y ε hε)
      (actualExceptionalPerturbation_complement_mapsTo d y ε hε hε0))
    sphere2EquatorGeneratorZ
  change integralAbsoluteToRelative 2 (ActualExceptionalComplement d y)
      (integralSingularHomologyMap 2 (actualGlobalExceptionalPerturbationMap d y ε hε)
        sphere2EquatorGeneratorZ) = _ at h
  rw [actualGlobalExceptionalPerturbation_class] at h
  exact h

/-- Every other actual positive exceptional class is carried by the literal
complement, so the ORIGINAL pair exact sequence sends it to zero. -/
theorem actualOtherExceptionalClass_relative_zero
    (d : ImmersedDisk K) (y z : ActualDoublePoint d) (hyz : y ≠ z) :
    integralAbsoluteToRelative 2 (ActualExceptionalComplement d z)
      (exceptionalClass d y) = 0 := by
  have hzero : |(0 : ℝ)| < (disjointDoublePointSites d y).radius := by
    simpa only [abs_zero] using (disjointDoublePointSites d y).radius_pos
  let f := actualGlobalExceptionalPerturbationMap d y 0 hzero
  have hmiss (s : BlowupSphere) : f s ∈ ActualExceptionalComplement d z := by
    intro hs
    exact Set.disjoint_left.mp
      (globalExceptionalPerturbation_disjoint_other d y z hyz 0 hzero)
      ⟨s, rfl⟩ hs
  let g : C(BlowupSphere, ActualExceptionalComplement d z) :=
    ⟨fun s => ⟨f s, hmiss s⟩, f.continuous.subtype_mk _⟩
  have hcomp : (singularSubspaceInclusion (ActualExceptionalComplement d z)).comp g = f := by
    apply ContinuousMap.ext
    intro s
    rfl
  apply (integralRelative_exact_absolute 2 (ActualExceptionalComplement d z)
    (exceptionalClass d y)).mpr
  refine ⟨integralSingularHomologyMap 2 g sphere2EquatorGeneratorZ, ?_⟩
  calc
    integralSingularHomologyMap 2 (singularSubspaceInclusion (ActualExceptionalComplement d z))
        (integralSingularHomologyMap 2 g sphere2EquatorGeneratorZ) =
      integralSingularHomologyMap 2
        ((singularSubspaceInclusion (ActualExceptionalComplement d z)).comp g)
        sphere2EquatorGeneratorZ :=
      (LinearMap.congr_fun (integralSingularHomologyMap_comp 2 g
        (singularSubspaceInclusion (ActualExceptionalComplement d z)))
          sphere2EquatorGeneratorZ).symm
    _ = integralSingularHomologyMap 2 f sphere2EquatorGeneratorZ := by rw [hcomp]
    _ = exceptionalClass d y := actualGlobalExceptionalPerturbation_class d y 0 hzero

/-- The same original exceptional combination has exactly its SAME site's
coefficient in the actual relative pair; no matrix or intersection form is assumed. -/
theorem actualExceptionalCombination_relative_single
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (a : ActualDoublePoint d → ℤ) :
    integralAbsoluteToRelative 2 (ActualExceptionalComplement d y)
      (exceptionalCombination d a) =
      a y • integralAbsoluteToRelative 2 (ActualExceptionalComplement d y)
        (exceptionalClass d y) := by
  classical
  rw [exceptionalCombination, map_sum]
  simp only [map_zsmul]
  apply Finset.sum_eq_single y
  · intro z hz hzy
    rw [actualOtherExceptionalClass_relative_zero d z y hzy, zsmul_zero]
  · simp

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization

end
end ExceptionalOutputGroup2ExactBody02

section ExceptionalOutputGroup2ExactBody03

/-!
The actual punctured local piece, with the original physical radius (0,R).

This is a different subspace from the already verified exterior overlap:
the lower radius is genuinely zero, while every actual point has nonzero
physical E4 blowdown. The original blowdown and its nonzero inverse give the
actual radial-band homeomorphism. The existing radial-band/product and sphere
homology suppliers then give H1=H2=0 without changing any site normalizer.

The original local H2-to-relative map is therefore an actual bijection. Its
integer coordinate is fixed by the SAME already verified positive local
exceptional generator. The same pair's H3 vanishes by the actual pair exact
sequence and the already verified local H3 and new punctured-local H2.

UNEXECUTED. No new local generator, normal Euler value, cap pairing or PD
assumption is introduced. Global (W,W\E_y) excision and complement exactness
are subsequent actual constructions. SOURCE, strict and adoption are separate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Manifold Topology Module ContinuousMap
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusCover
open KnotHolonomy.Handoff20261011.IntegralHurewiczCoverKernel
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocal,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocal_isOpen,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.ActualPuncturedRadius,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.ActualPuncturedBand,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalBandHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalProductHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedRadius_contractible,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalHomotopySphere,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalHomologySphereEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalHomology_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalH1_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalH2_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalAbsoluteToRelativeH2_bijective,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalAbsoluteToRelativeH2Equiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalRelativeH2Coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalRelativeH2Coordinates_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology.actualPuncturedLocalRelativeH3_subsingleton
  ] do
    if env.contains name then
      throwError "Actual punctured-local declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology

variable {K : Representative}

/-- Exactly the nonzero physical blowdown locus in the original open local piece. -/
def actualPuncturedLocal (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Set (globalLocalOpen d y) := {x | realBlowdown x.val ≠ 0}

theorem actualPuncturedLocal_isOpen (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    IsOpen (actualPuncturedLocal d y) :=
  isOpen_ne.preimage (realBlowdown_smooth.continuous.comp continuous_subtype_val)

abbrev ActualPuncturedRadius (d : ImmersedDisk K) (y : ActualDoublePoint d) :=
  Ioo (0 : ℝ) (disjointDoublePointSites d y).radius

abbrev ActualPuncturedBand (d : ImmersedDisk K) (y : ActualDoublePoint d) :=
  radialBand (0 : E4) (ActualPuncturedRadius d y)

private theorem puncturedBand_nonzero (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (v : ActualPuncturedBand d y) : (v : E4) ≠ 0 := by
  apply norm_pos_iff.mp
  simpa only [dist_zero_right] using v.property.1

private def puncturedBlowdown (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : actualPuncturedLocal d y) : ActualPuncturedBand d y :=
  ⟨realBlowdown x.val.val, by
    change dist (realBlowdown x.val.val) 0 ∈ ActualPuncturedRadius d y
    rw [dist_zero_right]
    exact ⟨norm_pos_iff.mpr x.property, x.val.property⟩⟩

private def puncturedBlowup (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (v : ActualPuncturedBand d y) : actualPuncturedLocal d y := by
  let x : globalLocalOpen d y :=
    ⟨realBlowdownInverse (v : E4), by
      change ‖realBlowdown (realBlowdownInverse (v : E4))‖ < _
      rw [realBlowdown_inverse _ (puncturedBand_nonzero d y v)]
      simpa only [dist_zero_right] using v.property.2⟩
  refine ⟨x, ?_⟩
  change realBlowdown (realBlowdownInverse (v : E4)) ≠ 0
  rw [realBlowdown_inverse _ (puncturedBand_nonzero d y v)]
  exact puncturedBand_nonzero d y v

/-- The ORIGINAL physical blowdown and inverse, now on the entire punctured
radius interval (0,R), including arbitrarily small positive radii. -/
def actualPuncturedLocalBandHomeomorph (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    actualPuncturedLocal d y ≃ₜ ActualPuncturedBand d y where
  toFun := puncturedBlowdown d y
  invFun := puncturedBlowup d y
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact realBlowdownInverse_blowdown x.val.val x.property
  right_inv v := by
    apply Subtype.ext
    exact realBlowdown_inverse _ (puncturedBand_nonzero d y v)
  continuous_toFun :=
    (realBlowdown_smooth.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    have hi : Continuous (fun v : ActualPuncturedBand d y => realBlowdownInverse (v : E4)) :=
      realBlowdownInverse_smoothOn.continuousOn.comp_continuous continuous_subtype_val
        (fun v => puncturedBand_nonzero d y v)
    exact (hi.subtype_mk _).subtype_mk _

/-- Reuse the actual original radial-band homeomorphism and original S3. -/
def actualPuncturedLocalProductHomeomorph (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    actualPuncturedLocal d y ≃ₜ UnitS3 × ActualPuncturedRadius d y :=
  (actualPuncturedLocalBandHomeomorph d y).trans
    (radialBandHomeomorph (0 : E4) (ActualPuncturedRadius d y) (fun r hr => hr.1)).symm

theorem actualPuncturedRadius_contractible (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContractibleSpace (ActualPuncturedRadius d y) :=
  (convex_Ioo (0 : ℝ) (disjointDoublePointSites d y).radius).contractibleSpace
    ⟨(disjointDoublePointSites d y).radius / 2,
      half_pos (disjointDoublePointSites d y).radius_pos,
      half_lt_self (disjointDoublePointSites d y).radius_pos⟩

def actualPuncturedLocalHomotopySphere (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    actualPuncturedLocal d y ≃ₕ UnitS3 := by
  letI := actualPuncturedRadius_contractible d y
  exact (actualPuncturedLocalProductHomeomorph d y).toHomotopyEquiv.trans
    (productContractibleHomotopyEquivZ UnitS3 (ActualPuncturedRadius d y))

def actualPuncturedLocalHomologySphereEquiv (n : ℕ) (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    integralSingularHomology n (actualPuncturedLocal d y) ≃ₗ[ℤ]
      integralSingularHomology n UnitS3 :=
  integralSingularHomologyHomotopyEquiv n (actualPuncturedLocalHomotopySphere d y)

theorem actualPuncturedLocalHomology_subsingleton (k : ℕ) (hk : k ≠ 0) (hk3 : k ≠ 3)
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Subsingleton (integralSingularHomology k (actualPuncturedLocal d y)) := by
  letI : Subsingleton (integralSingularHomology k UnitS3) :=
    integralSphereHomology_subsingleton 3 k E4 (by norm_num) hk hk3
  exact ⟨fun a b => (actualPuncturedLocalHomologySphereEquiv k d y).injective
    (Subsingleton.elim _ _)⟩

theorem actualPuncturedLocalH1_subsingleton (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Subsingleton (integralSingularHomology 1 (actualPuncturedLocal d y)) :=
  actualPuncturedLocalHomology_subsingleton 1 (by omega) (by omega) d y

theorem actualPuncturedLocalH2_subsingleton (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Subsingleton (integralSingularHomology 2 (actualPuncturedLocal d y)) :=
  actualPuncturedLocalHomology_subsingleton 2 (by omega) (by omega) d y

/-- The same literal local absolute-to-relative H2 map is bijective. -/
theorem actualPuncturedLocalAbsoluteToRelativeH2_bijective
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Bijective (integralAbsoluteToRelative 2 (actualPuncturedLocal d y)) := by
  letI := actualPuncturedLocalH1_subsingleton d y
  letI := actualPuncturedLocalH2_subsingleton d y
  exact ⟨absoluteToRelative_injective_of_vanishingZ 2 _,
    absoluteToRelative_surjective_of_inclusion_injectiveZ 1 _
      (fun _ _ _ => Subsingleton.elim _ _)⟩

def actualPuncturedLocalAbsoluteToRelativeH2Equiv
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    integralSingularHomology 2 (globalLocalOpen d y) ≃ₗ[ℤ]
      integralRelativeHomology 2 (actualPuncturedLocal d y) :=
  LinearEquiv.ofBijective (integralAbsoluteToRelative 2 (actualPuncturedLocal d y))
    (actualPuncturedLocalAbsoluteToRelativeH2_bijective d y)

/-- The integer coordinate is fixed by the existing positive original sphere
generator, not by an assumed local Thom degree or intersection sign. -/
def actualPuncturedLocalRelativeH2Coordinates (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    integralRelativeHomology 2 (actualPuncturedLocal d y) ≃ₗ[ℤ] ℤ :=
  (actualPuncturedLocalAbsoluteToRelativeH2Equiv d y).symm.trans
    (actualGlobalLocalH2Coordinates d y)

theorem actualPuncturedLocalRelativeH2Coordinates_exceptional
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    actualPuncturedLocalRelativeH2Coordinates d y
      (integralAbsoluteToRelative 2 (actualPuncturedLocal d y)
        (actualLocalExceptionalClass d y)) = 1 := by
  change actualGlobalLocalH2Coordinates d y
    ((actualPuncturedLocalAbsoluteToRelativeH2Equiv d y).symm
      ((actualPuncturedLocalAbsoluteToRelativeH2Equiv d y) (actualLocalExceptionalClass d y))) = 1
  rw [LinearEquiv.symm_apply_apply, actualGlobalLocalH2Coordinates_exceptional]

/-- Actual local H3=0 and actual punctured-local H2=0 kill the same pair H3. -/
theorem actualPuncturedLocalRelativeH3_subsingleton
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Subsingleton (integralRelativeHomology 3 (actualPuncturedLocal d y)) := by
  letI := actualGlobalLocalHomology_subsingleton 3 (by omega) (by omega) d y
  letI := actualPuncturedLocalH2_subsingleton d y
  have hz (h : integralRelativeHomology 3 (actualPuncturedLocal d y)) : h = 0 := by
    obtain ⟨c, hc⟩ := (integralRelative_exact_relative 2 (actualPuncturedLocal d y) h).mp
      (Subsingleton.elim _ _)
    have hc0 : c = 0 := Subsingleton.elim _ _
    simpa only [hc0, map_zero] using hc.symm
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

end KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology

end
end ExceptionalOutputGroup2ExactBody03

section ExceptionalOutputGroup2ExactBody04

/-!
Actual excision for the original pair (W,W\\E_y), with its original generator.

The actual complement C_y and the image U_y of the SAME original local piece
form an open cover. The literal preimage of C_y in that piece is exactly the
nonzero physical blowdown locus, with the original radius (0,R). The original
open-excision theorem and actual range homeomorphism therefore supply an
all-degree equivalence whose map is proved to be the actual local inclusion.

Its H2 coordinate uses the qualified positive local exceptional generator.
Naturality identifies the image of the SAME global exceptionalClass with +1;
the already constructed actual pair localization of the original finite basis
then identifies every absolute class with its SAME y-coordinate. The pair H3
vanishes and its literal absolute-to-relative H2 map is onto.

UNEXECUTED. The actual punctured-local17 and pair-localization6 predecessors
require SOURCE PASS. These are actual homology facts, not a normal Thom degree,
cap matrix, PD, intersection form, Euler or signature assumption or conclusion.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory ContinuousMap
open scoped Topology
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
open KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalComplement_isOpen,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.ActualExceptionalNeighborhood,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalNeighborhood_isOpen,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalPair_cover,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualLocalSite_mem_exceptional_iff,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualPuncturedLocal_preimage,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualPuncturedLocalInclusion_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalNeighborhoodHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalNeighborhoodHomeomorph_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalNeighborhoodHomeomorph_symm_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalPairExcisionEquiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalPairExcisionEquiv_toLinearMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalPairExcision_absolute_square,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalPairH2Coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalPairH2Coordinates_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalPairH2Coordinates_absolute,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalPairH3_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision.actualExceptionalAbsoluteToRelativeH2_surjective
  ] do
    if env.contains name then
      throwError "Actual exceptional pair excision already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision

variable {K : Representative}

theorem actualExceptionalComplement_isOpen (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    IsOpen (ActualExceptionalComplement d y) :=
  (globalExceptionalMap_isClosedEmbedding d y).isClosed_range.isOpen_compl

/-- The image of the SAME original open local piece, with no radius change. -/
def ActualExceptionalNeighborhood (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Set (GlobalBlowup d) := range (globalLocalSiteInclusion d y)

theorem actualExceptionalNeighborhood_isOpen (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    IsOpen (ActualExceptionalNeighborhood d y) :=
  (globalLocalSiteInclusion_isOpenEmbedding d y).isOpen_range

theorem actualExceptionalPair_cover (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ActualExceptionalComplement d y ∪ ActualExceptionalNeighborhood d y = univ := by
  classical
  apply Set.eq_univ_of_forall
  intro q
  by_cases hq : q ∈ range (globalExceptionalMap d y)
  · obtain ⟨s, rfl⟩ := hq
    exact Or.inr ⟨globalExceptionalLocal d y s, rfl⟩
  · exact Or.inl hq

/-- The SAME local inclusion sees precisely its original zero blowdown fiber. -/
theorem actualLocalSite_mem_exceptional_iff (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (x : globalLocalOpen d y) :
    globalLocalSiteInclusion d y x ∈ range (globalExceptionalMap d y) ↔
      realBlowdown x.val = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    have hx : globalExceptionalLocal d y s = x :=
      (globalLocalSiteInclusion_isOpenEmbedding d y).injective hs
    have hv : exceptionalPoint s = x.val := congrArg Subtype.val hx
    rw [← hv]
    change complexFour (localBlowdown (exceptionalPoint s)) = 0
    simp only [localBlowdown_exceptionalPoint, map_zero]
  · intro hx
    have hl : localBlowdown x.val = 0 := by
      apply complexFour.injective
      simpa only [realBlowdown, map_zero] using hx
    have hv : exceptionalPoint (localBlowupSphere x.val) = x.val := by
      apply Subtype.ext
      exact Prod.ext hl.symm rfl
    refine ⟨localBlowupSphere x.val, ?_⟩
    exact congrArg (globalLocalSiteInclusion d y) (Subtype.ext hv)

theorem actualPuncturedLocal_preimage (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    actualPuncturedLocal d y =
      globalLocalSiteInclusion d y ⁻¹' ActualExceptionalComplement d y := by
  ext x
  change realBlowdown x.val ≠ 0 ↔
    ¬ globalLocalSiteInclusion d y x ∈ range (globalExceptionalMap d y)
  exact (not_congr (actualLocalSite_mem_exceptional_iff d y x)).symm

theorem actualPuncturedLocalInclusion_mapsTo (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    MapsTo (actualLocalInclusionMap d y) (actualPuncturedLocal d y)
      (ActualExceptionalComplement d y) := by
  intro x hx
  change globalLocalSiteInclusion d y x ∈ ActualExceptionalComplement d y
  exact (show x ∈ globalLocalSiteInclusion d y ⁻¹' ActualExceptionalComplement d y from
    (actualPuncturedLocal_preimage d y) ▸ hx)

def actualExceptionalNeighborhoodHomeomorph (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    globalLocalOpen d y ≃ₜ ActualExceptionalNeighborhood d y :=
  (globalLocalSiteInclusion_isOpenEmbedding d y).isEmbedding.toHomeomorph

theorem actualExceptionalNeighborhoodHomeomorph_mapsTo (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    MapsTo (actualExceptionalNeighborhoodHomeomorph d y) (actualPuncturedLocal d y)
      (subspaceIntersection (ActualExceptionalComplement d y)
        (ActualExceptionalNeighborhood d y)) :=
  actualPuncturedLocalInclusion_mapsTo d y

theorem actualExceptionalNeighborhoodHomeomorph_symm_mapsTo (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    MapsTo (actualExceptionalNeighborhoodHomeomorph d y).symm
      (subspaceIntersection (ActualExceptionalComplement d y)
        (ActualExceptionalNeighborhood d y)) (actualPuncturedLocal d y) := by
  intro q hq
  rw [actualPuncturedLocal_preimage]
  change globalLocalSiteInclusion d y
    ((actualExceptionalNeighborhoodHomeomorph d y).symm q) ∈ ActualExceptionalComplement d y
  have h := congrArg Subtype.val
    ((actualExceptionalNeighborhoodHomeomorph d y).apply_symm_apply q)
  change globalLocalSiteInclusion d y
    ((actualExceptionalNeighborhoodHomeomorph d y).symm q) = q.val at h
  rw [h]
  exact hq

/-- All-degree excision with every open-cover and pair premise actually supplied. -/
def actualExceptionalPairExcisionEquiv (n : ℕ) (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    integralRelativeHomology n (actualPuncturedLocal d y) ≃ₗ[ℤ]
      integralRelativeHomology n (ActualExceptionalComplement d y) :=
  (integralRelativeHomologyHomeomorphIso n (actualExceptionalNeighborhoodHomeomorph d y)
    (actualPuncturedLocal d y)
    (subspaceIntersection (ActualExceptionalComplement d y) (ActualExceptionalNeighborhood d y))
    (actualExceptionalNeighborhoodHomeomorph_mapsTo d y)
    (actualExceptionalNeighborhoodHomeomorph_symm_mapsTo d y)).toLinearEquiv.trans
  (integralRelativeOpenExcisionIso n (ActualExceptionalComplement d y)
    (ActualExceptionalNeighborhood d y) (actualExceptionalComplement_isOpen d y)
    (actualExceptionalNeighborhood_isOpen d y) (actualExceptionalPair_cover d y)).toLinearEquiv

/-- The actual equivalence is the literal local inclusion on the original pair. -/
theorem actualExceptionalPairExcisionEquiv_toLinearMap (n : ℕ) (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    (actualExceptionalPairExcisionEquiv n d y).toLinearMap =
      integralRelativeHomologyMap n (actualLocalInclusionMap d y)
        (actualPuncturedLocalInclusion_mapsTo d y) := by
  change (integralRelativeHomologyMap n
      (singularSubspaceInclusion (ActualExceptionalNeighborhood d y))
      (subspaceIntersection_mapsTo (ActualExceptionalComplement d y)
        (ActualExceptionalNeighborhood d y))).comp
    (integralRelativeHomologyMap n
      ⟨actualExceptionalNeighborhoodHomeomorph d y,
        (actualExceptionalNeighborhoodHomeomorph d y).continuous⟩
      (actualExceptionalNeighborhoodHomeomorph_mapsTo d y)) = _
  rw [← integralRelativeHomologyMap_comp]
  rfl

theorem actualExceptionalPairExcision_absolute_square (n : ℕ) (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    (integralAbsoluteToRelative n (ActualExceptionalComplement d y)).comp
      (integralSingularHomologyMap n (actualLocalInclusionMap d y)) =
    (actualExceptionalPairExcisionEquiv n d y).toLinearMap.comp
      (integralAbsoluteToRelative n (actualPuncturedLocal d y)) := by
  rw [actualExceptionalPairExcisionEquiv_toLinearMap]
  exact integralAbsoluteToRelative_natural n (actualLocalInclusionMap d y)
    (actualPuncturedLocalInclusion_mapsTo d y)

/-- This coordinate is fixed by the SAME qualified positive exceptional class. -/
def actualExceptionalPairH2Coordinates (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    integralRelativeHomology 2 (ActualExceptionalComplement d y) ≃ₗ[ℤ] ℤ :=
  (actualExceptionalPairExcisionEquiv 2 d y).symm.trans
    (actualPuncturedLocalRelativeH2Coordinates d y)

theorem actualExceptionalPairH2Coordinates_exceptional
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    actualExceptionalPairH2Coordinates d y
      (integralAbsoluteToRelative 2 (ActualExceptionalComplement d y)
        (exceptionalClass d y)) = 1 := by
  have h := LinearMap.congr_fun (actualExceptionalPairExcision_absolute_square 2 d y)
    (actualLocalExceptionalClass d y)
  change integralAbsoluteToRelative 2 (ActualExceptionalComplement d y)
      (integralSingularHomologyMap 2 (actualLocalInclusionMap d y)
        (actualLocalExceptionalClass d y)) =
    actualExceptionalPairExcisionEquiv 2 d y
      (integralAbsoluteToRelative 2 (actualPuncturedLocal d y)
        (actualLocalExceptionalClass d y)) at h
  rw [actualLocalExceptionalClass_global_image] at h
  change actualPuncturedLocalRelativeH2Coordinates d y
    ((actualExceptionalPairExcisionEquiv 2 d y).symm
      (integralAbsoluteToRelative 2 (ActualExceptionalComplement d y)
        (exceptionalClass d y))) = 1
  rw [h, LinearEquiv.symm_apply_apply]
  exact actualPuncturedLocalRelativeH2Coordinates_exceptional d y

/-- Every original absolute H2 class retains its literal y-coordinate in this
pair. This is obtained from the actual finite basis and pair maps, not PD. -/
theorem actualExceptionalPairH2Coordinates_absolute
    (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (h : integralSingularHomology 2 (GlobalBlowup d)) :
    actualExceptionalPairH2Coordinates d y
      (integralAbsoluteToRelative 2 (ActualExceptionalComplement d y) h) =
      actualGlobalH2ExceptionalCoordinates d h y := by
  let a := actualGlobalH2ExceptionalCoordinates d h
  have ha : exceptionalCombination d a = h := by
    apply (actualGlobalH2ExceptionalCoordinates d).injective
    rw [actualGlobalH2ExceptionalCoordinates_combination]
  calc
    actualExceptionalPairH2Coordinates d y
        (integralAbsoluteToRelative 2 (ActualExceptionalComplement d y) h) =
      actualExceptionalPairH2Coordinates d y
        (integralAbsoluteToRelative 2 (ActualExceptionalComplement d y)
          (exceptionalCombination d a)) := by rw [ha]
    _ = a y := by
      rw [actualExceptionalCombination_relative_single, map_zsmul,
        actualExceptionalPairH2Coordinates_exceptional]
      simp
    _ = actualGlobalH2ExceptionalCoordinates d h y := rfl

theorem actualExceptionalPairH3_subsingleton
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Subsingleton (integralRelativeHomology 3 (ActualExceptionalComplement d y)) := by
  letI := actualPuncturedLocalRelativeH3_subsingleton d y
  exact ⟨fun a b => (actualExceptionalPairExcisionEquiv 3 d y).symm.injective
    (Subsingleton.elim _ _)⟩

/-- Surjectivity of the SAME absolute-to-relative map is witnessed by multiples
of the SAME exceptionalClass, and is not assumed from a Thom isomorphism. -/
theorem actualExceptionalAbsoluteToRelativeH2_surjective
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Surjective (integralAbsoluteToRelative 2 (ActualExceptionalComplement d y)) := by
  intro r
  refine ⟨actualExceptionalPairH2Coordinates d y r • exceptionalClass d y, ?_⟩
  apply (actualExceptionalPairH2Coordinates d y).injective
  rw [map_zsmul, map_zsmul, actualExceptionalPairH2Coordinates_exceptional]
  simp

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision
end
end ExceptionalOutputGroup2ExactBody04

section ExceptionalOutputGroup2ExactBody05

/-!
The actual low homology of C_y = W \\ range(globalExceptionalMap d y).

These are consequences of the SAME original pair exact sequence. The actual
pair H3=0 makes H2(C_y) -> H2(W) injective. Actual pair excision, with the SAME
positive exceptional generator, identifies the image with the kernel of the
original y-coordinate. Its literal absolute-to-relative H2 map is onto; the
already qualified H1(W)=0 then gives H1(C_y)=0.

No cap pairing, PD, Thom degree, intersection form or new final assumption is
used. These actual complement facts will supply the missing hypotheses for a
relative integer cocycle carried by (W,C_y), rather than assume such a cocycle.
UNEXECUTED; all SOURCE predecessors and strict/adoption gates remain separate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function ContinuousMap
open scoped Topology
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientH1
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalComplementHomology.actualExceptionalComplementH2_inclusion_injective,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalComplementHomology.actualExceptionalComplementH2_image_iff,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalComplementHomology.actualExceptionalComplementH1_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalComplementHomology.actualExceptionalCoordinate_inclusion_zero
  ] do
    if env.contains name then
      throwError "Actual exceptional complement homology already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalComplementHomology

variable {K : Representative}

/-- The literal original inclusion is injective on H2 because the actual
relative H3 of this same pair vanishes. -/
theorem actualExceptionalComplementH2_inclusion_injective
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Injective (integralSingularHomologyMap 2
      (singularSubspaceInclusion (ActualExceptionalComplement d y))) := by
  letI := actualExceptionalPairH3_subsingleton d y
  intro a b hab
  have hz : integralSingularHomologyMap 2
      (singularSubspaceInclusion (ActualExceptionalComplement d y)) (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  obtain ⟨r, hr⟩ := (integralRelative_exact_subspace 2
    (ActualExceptionalComplement d y) (a - b)).mp hz
  have hr0 : r = 0 := Subsingleton.elim _ _
  have hab0 : a - b = 0 := by
    simpa only [hr0, map_zero] using hr.symm
  exact sub_eq_zero.mp hab0

/-- Exact range, with the SAME original exceptional basis and y-coordinate. -/
theorem actualExceptionalComplementH2_image_iff
    (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (h : integralSingularHomology 2 (GlobalBlowup d)) :
    h ∈ range (integralSingularHomologyMap 2
      (singularSubspaceInclusion (ActualExceptionalComplement d y))) ↔
      actualGlobalH2ExceptionalCoordinates d h y = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    have hz := (integralRelative_exact_absolute 2 (ActualExceptionalComplement d y)
      (integralSingularHomologyMap 2
        (singularSubspaceInclusion (ActualExceptionalComplement d y)) a)).mpr ⟨a, rfl⟩
    have hc := congrArg (actualExceptionalPairH2Coordinates d y) hz
    simpa only [actualExceptionalPairH2Coordinates_absolute, map_zero] using hc
  · intro hc
    apply (integralRelative_exact_absolute 2 (ActualExceptionalComplement d y) h).mp
    apply (actualExceptionalPairH2Coordinates d y).injective
    simpa only [actualExceptionalPairH2Coordinates_absolute, map_zero] using hc

/-- Actual surjectivity at relative H2 and qualified H1(W)=0 force the same
complement's H1 to vanish; no simply-connected or cohomology premise is added. -/
theorem actualExceptionalComplementH1_subsingleton
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Subsingleton (integralSingularHomology 1 (ActualExceptionalComplement d y)) := by
  letI := actualGlobalBlowupH1_subsingleton d
  have hconnecting (r : integralRelativeHomology 2 (ActualExceptionalComplement d y)) :
      integralRelativeConnecting 1 (ActualExceptionalComplement d y) r = 0 :=
    (integralRelative_exact_relative 1 (ActualExceptionalComplement d y) r).mpr
      (actualExceptionalAbsoluteToRelativeH2_surjective d y r)
  have hz (c : integralSingularHomology 1 (ActualExceptionalComplement d y)) : c = 0 := by
    obtain ⟨r, hr⟩ := (integralRelative_exact_subspace 1
      (ActualExceptionalComplement d y) c).mp (Subsingleton.elim _ _)
    exact hr.symm.trans (hconnecting r)
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- The original coordinate functional annihilates every actual complement
H2 class, supplying the precise vanishing needed in the relative cochain step. -/
theorem actualExceptionalCoordinate_inclusion_zero
    (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (a : integralSingularHomology 2 (ActualExceptionalComplement d y)) :
    actualGlobalH2ExceptionalCoordinates d
      (integralSingularHomologyMap 2
        (singularSubspaceInclusion (ActualExceptionalComplement d y)) a) y = 0 :=
  (actualExceptionalComplementH2_image_iff d y _).mp ⟨a, rfl⟩

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalComplementHomology
end
end ExceptionalOutputGroup2ExactBody05

section ExceptionalOutputGroup2ExactBody06

/-!
Actual original integer cocycles relative to C_y = W \\ E_y.

The actual original y-coordinate is first extended to an ambient cocycle by
the existing low-chain construction. On the SAME actual complement every
cycle has zero coordinate, by the actual inclusion-image theorem. Its actual
H1=0 and the existing original one-cycle retraction then supply a complement
primitive. Extend that primitive and subtract its coboundary. The resulting
literal integer cochain vanishes on the entire original complement-chain
image and retains the requested value on EVERY original representing cycle.

The actual intrinsic boundary lies in C_y, so this SAME cochain is also a
relative cocycle for the original boundary. Its negative is constructed with
the literal negative exceptional-coordinate evaluations, not declared to be
a normalized Thom class. The original normal-disk comparison and actual AW
local cap calculation remain necessary before any cap-minus-identity or PD.

UNEXECUTED. Original low-chain/interface/cochain and actual C_y predecessor
SOURCE gates, including the original RepresentsH2 naturality bridge, remain
required. No new final vanishing, extension, degree, cap, PD or Euler input
is introduced. The already fixed original global four-chain is unchanged.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory Manifold
open scoped Topology Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalComplementHomology
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces
open KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting
open KnotHolonomy.ContractRevision20261027.NativeActualAbsoluteCochainConstruction
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalH2Naturality

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeCocycles.actualOriginalBoundary_subset_exceptionalComplement,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeCocycles.actualExceptionalCoordinateRelativeCocycle,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeCocycles.actualNegativeExceptionalCoordinateRelativeCocycle
  ] do
    if env.contains name then
      throwError "Actual exceptional relative cocycle already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeCocycles

variable {K : Representative}

private def complementInclusion (d : ImmersedDisk K) (y : ActualDoublePoint d) (n : ℕ) :
    Chain n (ActualExceptionalComplement d y) →ₗ[ℤ] Chain n (GlobalBlowup d) :=
  ((integralSingularChainMap (singularSubspaceInclusion (ActualExceptionalComplement d y))).f n).hom

private theorem complementInclusion_d (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (j i : ℕ) (c : Chain j (ActualExceptionalComplement d y)) :
    (integralSingularChains (GlobalBlowup d)).d j i (complementInclusion d y j c) =
      complementInclusion d y i
        ((integralSingularChains (ActualExceptionalComplement d y)).d j i c) :=
  congrArg (fun k : (integralSingularChains (ActualExceptionalComplement d y)).X j ⟶
    (integralSingularChains (GlobalBlowup d)).X i => k c)
    ((integralSingularChainMap
      (singularSubspaceInclusion (ActualExceptionalComplement d y))).comm j i)

/-- The actual local pieces are interior, so the SAME intrinsic boundary
misses the whole original exceptional sphere. -/
theorem actualOriginalBoundary_subset_exceptionalComplement
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    OriginalBoundary d ⊆ ActualExceptionalComplement d y := by
  intro q hq
  rintro ⟨s, rfl⟩
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).mp
    (globalLocalSite_interior d y (globalExceptionalLocal d y s)) hq

private theorem complementPrimitive (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (φ : Cochain 2 (ActualExceptionalComplement d y))
    (hzero : ∀ c : Chain 2 (ActualExceptionalComplement d y),
      (integralSingularChains (ActualExceptionalComplement d y)).d 2 1 c = 0 → φ c = 0) :
    ∃ ψ : Cochain 1 (ActualExceptionalComplement d y),
      ∀ c : Chain 2 (ActualExceptionalComplement d y),
        φ c = ψ ((integralSingularChains (ActualExceptionalComplement d y)).d 2 1 c) := by
  let C := ActualExceptionalComplement d y
  let f := integralSingularBoundaryToCycles 0 C
  have hf : Surjective f := by
    intro c
    obtain ⟨b, hb⟩ := (integralSingularHomology_vanishing_iff 0 C).mp
      (actualExceptionalComplementH1_subsingleton d y) c.val c.property
    exact ⟨b, Subtype.ext hb⟩
  have hker : LinearMap.ker f ≤ LinearMap.ker φ := by
    intro c hc
    apply hzero c
    exact congrArg Subtype.val (show f c = 0 from hc)
  let γadd : integralSingularCycles 0 C →+ ℤ :=
    ((LinearMap.ker f).liftQ φ hker).toAddMonoidHom.comp
      (f.quotKerEquivOfSurjective hf).symm.toAddMonoidHom
  let γ : integralSingularCycles 0 C →ₗ[ℤ] ℤ :=
    { toFun := γadd
      map_add' := γadd.map_add
      map_smul' := by
        intro n c
        simpa using (map_intCast_smul γadd ℤ ℤ n c) }
  have hγ (c : Chain 2 C) : γ (f c) = φ c := by
    change (LinearMap.ker f).liftQ φ hker
      ((f.quotKerEquivOfSurjective hf).symm (f c)) = φ c
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  obtain ⟨r, hr⟩ := actualOriginalOneCycles_retract C
  refine ⟨γ.comp r, ?_⟩
  intro c
  calc
    φ c = γ (f c) := (hγ c).symm
    _ = γ (r ((integralSingularChains C).d 2 1 c)) :=
      congrArg γ (LinearMap.congr_fun hr (f c)).symm

private theorem relative_boundary_of_complement (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ) :
    RelativeCocycleTwo (OriginalBoundary d) φ := by
  refine ⟨?_, hφ.2⟩
  intro c hc
  apply hφ.1 c
  change c ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion (OriginalBoundary d))).f 2).hom at hc
  rw [← integralSingularChainsIn_eq_range] at hc
  change c ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion (ActualExceptionalComplement d y))).f 2).hom
  rw [← integralSingularChainsIn_eq_range]
  exact integralSingularChainsIn_mono 2
    (actualOriginalBoundary_subset_exceptionalComplement d y) hc

/-- One ACTUAL original cocycle has the SAME y-coordinate on EVERY
representing cycle and is relative to both the actual complement and boundary. -/
theorem actualExceptionalCoordinateRelativeCocycle
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ∃ φ : Cochain 2 (GlobalBlowup d),
      RelativeCocycleTwo (ActualExceptionalComplement d y) φ ∧
      RelativeCocycleTwo (OriginalBoundary d) φ ∧
      ∀ (c : Chain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d)),
        RepresentsH2 c h → φ c = actualGlobalH2ExceptionalCoordinates d h y := by
  let α : integralSingularHomology 2 (GlobalBlowup d) →ₗ[ℤ] ℤ :=
    (LinearMap.proj y).comp (actualGlobalH2ExceptionalCoordinates d).toLinearMap
  obtain ⟨φ0, hclosed, hvalue⟩ := actualOriginalAmbientCocycleExtension d α
  let φC : Cochain 2 (ActualExceptionalComplement d y) :=
    φ0.comp (complementInclusion d y 2)
  have hCzero (c : Chain 2 (ActualExceptionalComplement d y))
      (hc : (integralSingularChains (ActualExceptionalComplement d y)).d 2 1 c = 0) :
      φC c = 0 := by
    let a := actualOriginalTwoCycleClass (ActualExceptionalComplement d y) ⟨c, hc⟩
    have ha : RepresentsH2 c a := actualOriginalTwoCycleClass_represents ⟨c, hc⟩
    have hmap := actualOriginalRepresentsH2_map
      (singularSubspaceInclusion (ActualExceptionalComplement d y)) c a ha
    change φ0 (complementInclusion d y 2 c) = 0
    exact (hvalue _ _ hmap).trans (actualExceptionalCoordinate_inclusion_zero d y a)
  obtain ⟨ψC, hψC⟩ := complementPrimitive d y φC hCzero
  obtain ⟨ψ, hψ⟩ := actualOriginalCochainSubspaceExtension 1 (ActualExceptionalComplement d y) ψC
  let φ : Cochain 2 (GlobalBlowup d) :=
    φ0 - ψ.comp ((integralSingularChains (GlobalBlowup d)).d 2 1).hom
  have hrelative : RelativeCochain 2 (ActualExceptionalComplement d y) φ := by
    apply (actualOriginalRelativeCochain_iff_restriction_zero 2
      (ActualExceptionalComplement d y) φ).mpr
    apply LinearMap.ext
    intro c
    change φ0 (complementInclusion d y 2 c) -
      ψ ((integralSingularChains (GlobalBlowup d)).d 2 1
        (complementInclusion d y 2 c)) = 0
    rw [complementInclusion_d]
    have h := LinearMap.congr_fun hψ
      ((integralSingularChains (ActualExceptionalComplement d y)).d 2 1 c)
    change ψ (complementInclusion d y 1
      ((integralSingularChains (ActualExceptionalComplement d y)).d 2 1 c)) =
      ψC ((integralSingularChains (ActualExceptionalComplement d y)).d 2 1 c) at h
    rw [h]
    exact sub_eq_zero.mpr (hψC c)
  have hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ := by
    refine ⟨hrelative, ?_⟩
    intro b
    have hdd : (integralSingularChains (GlobalBlowup d)).d 2 1
        ((integralSingularChains (GlobalBlowup d)).d 3 2 b) = 0 :=
      congrArg (fun f : (integralSingularChains (GlobalBlowup d)).X 3 ⟶
        (integralSingularChains (GlobalBlowup d)).X 1 => f b)
        ((integralSingularChains (GlobalBlowup d)).d_comp_d 3 2 1)
    change φ0 ((integralSingularChains (GlobalBlowup d)).d 3 2 b) -
      ψ ((integralSingularChains (GlobalBlowup d)).d 2 1
        ((integralSingularChains (GlobalBlowup d)).d 3 2 b)) = 0
    rw [hclosed, hdd, map_zero, sub_self]
  refine ⟨φ, hφ, relative_boundary_of_complement d y φ hφ, ?_⟩
  intro c h hc
  obtain ⟨hz, he⟩ := hc
  change φ0 c - ψ ((integralSingularChains (GlobalBlowup d)).d 2 1 c) =
    actualGlobalH2ExceptionalCoordinates d h y
  rw [hz, map_zero, sub_zero]
  exact hvalue c h ⟨hz, he⟩

/-- The SAME actual supported construction also gives its literal negative.
Calling it a positively normalized Thom cocycle still requires the original
normal-disk comparison; no such degree or cap conclusion is asserted here. -/
theorem actualNegativeExceptionalCoordinateRelativeCocycle
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ∃ φ : Cochain 2 (GlobalBlowup d),
      RelativeCocycleTwo (ActualExceptionalComplement d y) φ ∧
      RelativeCocycleTwo (OriginalBoundary d) φ ∧
      ∀ (c : Chain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d)),
        RepresentsH2 c h → φ c = -actualGlobalH2ExceptionalCoordinates d h y := by
  obtain ⟨φ, hC, hB, hv⟩ := actualExceptionalCoordinateRelativeCocycle d y
  have hnC : RelativeCocycleTwo (ActualExceptionalComplement d y) (-φ) := by
    constructor
    · intro c hc
      change -(φ c) = 0
      rw [hC.1 c hc, neg_zero]
    · intro b
      change -(φ ((integralSingularChains (GlobalBlowup d)).d 3 2 b)) = 0
      rw [hC.2 b, neg_zero]
  refine ⟨-φ, hnC, relative_boundary_of_complement d y (-φ) hnC, ?_⟩
  intro c h hc
  change -(φ c) = -actualGlobalH2ExceptionalCoordinates d h y
  rw [hv c h hc]

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeCocycles
end
end ExceptionalOutputGroup2ExactBody06

section ExceptionalOutputGroup2ExactBody07

/-!
Evaluation of the SAME actually constructed supported cocycles on EVERY
original relative two-cycle for (W,W\\E_y).

The actual absolute-to-relative H2 map is onto. The existing qualified92
cycle representative and its actual relative projection therefore supply an
absolute cycle with the SAME relative class as any original relative cycle.
The qualified90 original class criterion supplies the actual three-chain:
their difference is its boundary plus a chain in the SAME complement.
The SAME relative cocycle kills both terms, retaining its absolute values.

The final outputs reuse the actual positive and negative coordinate cocycles;
no relative evaluation or chain-lifting premise is added. All original
relative two-cycles, literal integers and original differentials are kept.
Positive normal-disk normalization, actual AW cap, PD and Q remain separate.
UNEXECUTED; every new predecessor SOURCE gate remains required.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeCocycles
open KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCocycleEvaluation.actualExceptionalCoordinateRelativeCocycle_all_relative_cycles,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCocycleEvaluation.actualNegativeExceptionalCoordinateRelativeCocycle_all_relative_cycles
  ] do
    if env.contains name then
      throwError "Actual supported cocycle evaluation already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCocycleEvaluation

variable {K : Representative}

private theorem actual_relative_evaluation (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ)
    (f : integralRelativeHomology 2 (ActualExceptionalComplement d y) → ℤ)
    (hv : ∀ (z : Chain 2 (GlobalBlowup d))
      (h : integralSingularHomology 2 (GlobalBlowup d)),
      RepresentsH2 z h →
        φ z = f (integralAbsoluteToRelative 2 (ActualExceptionalComplement d y) h))
    (c : Chain 2 (GlobalBlowup d))
    (hc : SupportedIn 1 (ActualExceptionalComplement d y)
      ((integralSingularChains (GlobalBlowup d)).d 2 1 c)) :
    φ c = f (originalRelativeTwoClass (ActualExceptionalComplement d y) c hc) := by
  obtain ⟨h, hh⟩ := actualExceptionalAbsoluteToRelativeH2_surjective d y
    (originalRelativeTwoClass (ActualExceptionalComplement d y) c hc)
  obtain ⟨z, hz⟩ := moduleHomologyClass_surjective
    ((integralSingularChains (GlobalBlowup d)).sc 2) h
  have hzrep := originalAbsoluteTwoCycle_class_represents z
  have hzboundary : (integralSingularChains (GlobalBlowup d)).d 2 1 z.val = 0 := by
    obtain ⟨hz0, _⟩ := hzrep
    exact hz0
  have hzs : SupportedIn 1 (ActualExceptionalComplement d y)
      ((integralSingularChains (GlobalBlowup d)).d 2 1 z.val) := by
    rw [hzboundary]
    exact Submodule.zero_mem _
  have hclass : originalRelativeTwoClass (ActualExceptionalComplement d y) c hc =
      originalRelativeTwoClass (ActualExceptionalComplement d y) z.val hzs := by
    calc
      _ = integralAbsoluteToRelative 2 (ActualExceptionalComplement d y) h := hh.symm
      _ = integralAbsoluteToRelative 2 (ActualExceptionalComplement d y)
          (moduleHomologyClass ((integralSingularChains (GlobalBlowup d)).sc 2) z) :=
        congrArg (integralAbsoluteToRelative 2 (ActualExceptionalComplement d y)) hz.symm
      _ = _ := originalAbsoluteTwoCycle_relative_class (ActualExceptionalComplement d y) z
  obtain ⟨b, hb⟩ := (originalRelativeTwoClass_eq_iff
    (ActualExceptionalComplement d y) c z.val hc hzs).mp hclass
  have heval := hφ.1 _ hb
  rw [map_sub, map_sub, hφ.2 b, sub_zero] at heval
  calc
    φ c = φ z.val := sub_eq_zero.mp heval
    _ = f (integralAbsoluteToRelative 2 (ActualExceptionalComplement d y)
        (moduleHomologyClass ((integralSingularChains (GlobalBlowup d)).sc 2) z)) :=
      hv z.val _ hzrep
    _ = f (integralAbsoluteToRelative 2 (ActualExceptionalComplement d y) h) :=
      congrArg (fun a => f (integralAbsoluteToRelative 2
        (ActualExceptionalComplement d y) a)) hz
    _ = _ := congrArg f hh

/-- One actually constructed original cocycle simultaneously has its original
absolute coordinate values and the SAME pair coordinate on every relative
two-cycle. No cycle or local disk is selected as a new assumption. -/
theorem actualExceptionalCoordinateRelativeCocycle_all_relative_cycles
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ∃ φ : Cochain 2 (GlobalBlowup d),
      RelativeCocycleTwo (ActualExceptionalComplement d y) φ ∧
      RelativeCocycleTwo (OriginalBoundary d) φ ∧
      (∀ (c : Chain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d)),
        RepresentsH2 c h → φ c = actualGlobalH2ExceptionalCoordinates d h y) ∧
      ∀ (c : Chain 2 (GlobalBlowup d))
        (hc : SupportedIn 1 (ActualExceptionalComplement d y)
          ((integralSingularChains (GlobalBlowup d)).d 2 1 c)),
        φ c = actualExceptionalPairH2Coordinates d y
          (originalRelativeTwoClass (ActualExceptionalComplement d y) c hc) := by
  obtain ⟨φ, hC, hB, hv⟩ := actualExceptionalCoordinateRelativeCocycle d y
  refine ⟨φ, hC, hB, hv, ?_⟩
  intro c hc
  apply actual_relative_evaluation d y φ hC (actualExceptionalPairH2Coordinates d y) _ c hc
  intro z h hz
  exact (hv z h hz).trans (actualExceptionalPairH2Coordinates_absolute d y h).symm

/-- The actual negative-coordinate cocycle has the negative SAME pair
coordinate on every relative two-cycle as well as every absolute cycle.
Its positive normal-disk/Thom normalization is a later actual calculation. -/
theorem actualNegativeExceptionalCoordinateRelativeCocycle_all_relative_cycles
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ∃ φ : Cochain 2 (GlobalBlowup d),
      RelativeCocycleTwo (ActualExceptionalComplement d y) φ ∧
      RelativeCocycleTwo (OriginalBoundary d) φ ∧
      (∀ (c : Chain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d)),
        RepresentsH2 c h → φ c = -actualGlobalH2ExceptionalCoordinates d h y) ∧
      ∀ (c : Chain 2 (GlobalBlowup d))
        (hc : SupportedIn 1 (ActualExceptionalComplement d y)
          ((integralSingularChains (GlobalBlowup d)).d 2 1 c)),
        φ c = -actualExceptionalPairH2Coordinates d y
          (originalRelativeTwoClass (ActualExceptionalComplement d y) c hc) := by
  obtain ⟨φ, hC, hB, hv⟩ := actualNegativeExceptionalCoordinateRelativeCocycle d y
  refine ⟨φ, hC, hB, hv, ?_⟩
  intro c hc
  apply actual_relative_evaluation d y φ hC
    (fun a => -actualExceptionalPairH2Coordinates d y a) _ c hc
  intro z h hz
  exact (hv z h hz).trans
    (congrArg Neg.neg (actualExceptionalPairH2Coordinates_absolute d y h)).symm

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCocycleEvaluation
end
end ExceptionalOutputGroup2ExactBody07

section ExceptionalOutputGroup2ExactBody08

/-!
The SAME actual positive complex normal disk at the original north pole of
each exceptional sphere, and its actual supported-cocycle normalization.

The already SOURCE-proved first-axis disk-minus-cap cycle has class -E_y.
Its SAME cap lies wholly in the actual complement C_y=W\\E_y, so its relative
class is the class of the SAME disk. The existing actual relative coordinate
therefore gives minus1, and the SAME constructed negative-coordinate cocycle
evaluates to plus1 on this original normal disk.

This is the unchanged first axis at EVERY signed site; it has no conjugation.
The literal north fiber coordinate is the original positive middle radius
times the existing positively parametrized clipped square. Its center chart
retains the positive factor2 and the original ordered real/imaginary axes.
No new disk degree, cap matrix, orientation or cocycle value is assumed.

UNEXECUTED. The previously SOURCE-proved disk/cap and sphere computations
are reused, not reproved. All-fiber Thom normalization, actual AW cap for the
one ambient4chain, full PD/Q/Euler/signature/intersection remain separate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory ContinuousMap
open scoped Topology
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareChainNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCocycleEvaluation
open KnotHolonomy.ContractRevision20261027.NativeActualAxisDiskCaps
open KnotHolonomy.ContractRevision20261027.NativeActualAxisClippedSquare
open KnotHolonomy.ContractRevision20261027.NativeActualAxisSquareCapCycle
open KnotHolonomy.ContractRevision20261027.NativeActualAxisSphereCapLocalClass
open KnotHolonomy.ContractRevision20261027.NativeActualAxisDiskCapGlobalClass
open KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass.actualExceptionalPositiveNormalSquare,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass.actualExceptionalPositiveNormalSquare_coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass.actualExceptionalPositiveNormalSquare_center_coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass.actualExceptionalPositiveNormalDiskChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass.actualExceptionalPositiveNormalDisk_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass.actualExceptionalPositiveNormalDisk_relative_class,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass.actualExceptionalPositiveNormalDisk_pair_coordinate,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass.exists_actualExceptionalSupportedCocycle_normalDisk_one
  ] do
    if env.contains name then
      throwError "Actual original normal-disk class already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass

variable {K : Representative}

private theorem chain_comp_apply {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (n : ℕ)
    (f : C(X, Y)) (g : C(Y, Z)) (c : Chain n X) :
    (integralSingularChainMap (g.comp f)).f n c =
      (integralSingularChainMap g).f n ((integralSingularChainMap f).f n c) :=
  congrArg (fun k : integralSingularChains X ⟶ integralSingularChains Z => k.f n c)
    (integralSingularChainMap_comp f g)

private def globalCapSquare (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    C(SquareZ, GlobalBlowup d) :=
  (actualLocalInclusionMap d y).comp (actualAxisCapSquare d y false)

private theorem globalCapSquare_mem_complement (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (q : SquareZ) :
    globalCapSquare d y q ∈ ActualExceptionalComplement d y := by
  intro h
  have hz := (actualLocalSite_mem_exceptional_iff d y (actualAxisCapSquare d y false q)).mp h
  change realBlowdown (actualAxisOverlapCap d y false
    (actualAxisSignedClippedSquareMap d y false q)).val.val = 0 at hz
  rw [actualAxisOverlapCap_blowdown] at hz
  exact actualAxisCapVector_ne_zero d y false
    (actualAxisSignedClippedSquareMap d y false q) hz

private theorem globalCapSquare_chain_supported (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    SupportedIn 2 (ActualExceptionalComplement d y)
      ((integralSingularChainMap (globalCapSquare d y)).f 2
        (square2ChainZ (ULift.up (1 : ℤ)))) := by
  let F : C(SquareZ, ActualExceptionalComplement d y) :=
    ⟨fun q => ⟨globalCapSquare d y q, globalCapSquare_mem_complement d y q⟩,
      (globalCapSquare d y).continuous.subtype_mk _⟩
  refine ⟨(integralSingularChainMap F).f 2 (square2ChainZ (ULift.up (1 : ℤ))), ?_⟩
  exact (chain_comp_apply 2 F (singularSubspaceInclusion (ActualExceptionalComplement d y))
    (square2ChainZ (ULift.up (1 : ℤ)))).symm

/-- The original first-axis normal square, with exactly the existing positive
parameter at every original site, including every negative site. -/
def actualExceptionalPositiveNormalSquare (d : ImmersedDisk K)
    (y : ActualDoublePoint d) : C(SquareZ, GlobalBlowup d) :=
  (actualLocalInclusionMap d y).comp (actualAxisDiskSquare d y false)

/-- The SAME local disk has fixed base0 and the literal complex normal fiber.
The original positive radius and ordered complex parameter are unchanged. -/
theorem actualExceptionalPositiveNormalSquare_coordinates
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (q : SquareZ) :
    northBlowupTo (actualAxisDiskSquare d y false q).val =
      (0, (gluingMiddleRadius d y : ℂ) * (actualAxisClippedSquareMap q : ℂ)) := by
  rw [actualAxisDiskSquare_first_original_parameter]
  change northBlowupTo (northBlowupFrom
    (0, (gluingMiddleRadius d y : ℂ) * (actualAxisClippedSquareMap q : ℂ))) = _
  exact northBlowupTo_from _

/-- On the original central disk clipping is the identity. The normal
coordinate uses the actual positive radius and the original positive affine
factor2 in both ordered real coordinates; no degree is assumed here. -/
theorem actualExceptionalPositiveNormalSquare_center_coordinates
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    0 < gluingMiddleRadius d y ∧
      ∀ q : SquareZ, ‖actualAxisClippedSquareComplex q‖ ≤ 1 →
        northBlowupTo (actualAxisDiskSquare d y false q).val =
          (0, (gluingMiddleRadius d y : ℂ) * actualAxisClippedSquareComplex q) := by
  refine ⟨(gluing_radii_order d y).1.trans (gluing_radii_order d y).2.1, ?_⟩
  intro q hq
  rw [actualExceptionalPositiveNormalSquare_coordinates,
    actualAxisClippedSquareMap_of_norm_le_one q hq]

/-- The SAME original B-minus-A integer square chain in this actual normal disk. -/
def actualExceptionalPositiveNormalDiskChain (d : ImmersedDisk K)
    (y : ActualDoublePoint d) : Chain 2 (GlobalBlowup d) :=
  (integralSingularChainMap (actualExceptionalPositiveNormalSquare d y)).f 2
    (square2ChainZ (ULift.up (1 : ℤ)))

private theorem positiveNormalSquare_boundary_mapsTo (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    MapsTo (actualExceptionalPositiveNormalSquare d y) originalSquareBoundary
      (ActualExceptionalComplement d y) := by
  intro q hq
  change globalLocalSiteInclusion d y (actualAxisDiskSquare d y false q) ∈
    ActualExceptionalComplement d y
  rw [← actualAxisCapSquare_boundary_eq_disk d y false q hq]
  exact globalCapSquare_mem_complement d y q

theorem actualExceptionalPositiveNormalDisk_boundary_supported
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    SupportedIn 1 (ActualExceptionalComplement d y)
      ((integralSingularChains (GlobalBlowup d)).d 2 1
        (actualExceptionalPositiveNormalDiskChain d y)) :=
  originalRelativeTwoChain_map_boundary_supported (actualExceptionalPositiveNormalSquare d y)
    (positiveNormalSquare_boundary_mapsTo d y) (square2ChainZ (ULift.up (1 : ℤ)))
    originalSquareChain_boundary_supported

/-- The original actual disk-minus-cap class is reused. Its cap is literally
supported in C_y, so the SAME relative normal disk has class -E_y. -/
theorem actualExceptionalPositiveNormalDisk_relative_class
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    originalRelativeTwoClass (ActualExceptionalComplement d y)
      (actualExceptionalPositiveNormalDiskChain d y)
      (actualExceptionalPositiveNormalDisk_boundary_supported d y) =
      integralAbsoluteToRelative 2 (ActualExceptionalComplement d y) (-exceptionalClass d y) := by
  let F : (integralSingularChains (globalLocalOpen d y)).sc 2 ⟶
      (integralSingularChains (GlobalBlowup d)).sc 2 :=
    (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
      (integralSingularChainMap (actualLocalInclusionMap d y))
  let z := moduleCycleMap F (actualAxisDiskCapKernelCycle d y false)
  have hzrep := originalAbsoluteTwoCycle_class_represents z
  have hzboundary : (integralSingularChains (GlobalBlowup d)).d 2 1 z.val = 0 := by
    obtain ⟨hz0, _⟩ := hzrep
    exact hz0
  have hzs : SupportedIn 1 (ActualExceptionalComplement d y)
      ((integralSingularChains (GlobalBlowup d)).d 2 1 z.val) := by
    rw [hzboundary]
    exact Submodule.zero_mem _
  have hm := moduleHomologyClass_map F (actualAxisDiskCapKernelCycle d y false)
  change integralSingularHomologyMap 2 (actualLocalInclusionMap d y)
      (actualAxisDiskCapH2Class d y false) =
    moduleHomologyClass ((integralSingularChains (GlobalBlowup d)).sc 2) z at hm
  have hzclass : moduleHomologyClass ((integralSingularChains (GlobalBlowup d)).sc 2) z =
      -exceptionalClass d y := by
    rw [← hm, actualAxisDiskCapH2Class_global_image]
    norm_num [actualAxisCapOrientationSign]
  have hzchain : z.val = actualExceptionalPositiveNormalDiskChain d y -
      (integralSingularChainMap (globalCapSquare d y)).f 2
        (square2ChainZ (ULift.up (1 : ℤ))) := by
    change (integralSingularChainMap (actualLocalInclusionMap d y)).f 2
      ((integralSingularChainMap (actualAxisDiskSquare d y false)).f 2
          (square2ChainZ (ULift.up (1 : ℤ))) -
        (integralSingularChainMap (actualAxisCapSquare d y false)).f 2
          (square2ChainZ (ULift.up (1 : ℤ)))) = _
    rw [map_sub]
    exact congrArg₂ (fun a b => a - b)
      (chain_comp_apply 2 (actualAxisDiskSquare d y false) (actualLocalInclusionMap d y)
        (square2ChainZ (ULift.up (1 : ℤ)))).symm
      (chain_comp_apply 2 (actualAxisCapSquare d y false) (actualLocalInclusionMap d y)
        (square2ChainZ (ULift.up (1 : ℤ)))).symm
  have hrel : originalRelativeTwoClass (ActualExceptionalComplement d y)
      (actualExceptionalPositiveNormalDiskChain d y)
      (actualExceptionalPositiveNormalDisk_boundary_supported d y) =
      originalRelativeTwoClass (ActualExceptionalComplement d y) z.val hzs := by
    apply (originalRelativeTwoClass_eq_iff (ActualExceptionalComplement d y)
      (actualExceptionalPositiveNormalDiskChain d y) z.val
      (actualExceptionalPositiveNormalDisk_boundary_supported d y) hzs).mpr
    refine ⟨0, ?_⟩
    rw [hzchain, map_zero, sub_zero, sub_sub_cancel]
    exact globalCapSquare_chain_supported d y
  calc
    _ = originalRelativeTwoClass (ActualExceptionalComplement d y) z.val hzs := hrel
    _ = integralAbsoluteToRelative 2 (ActualExceptionalComplement d y)
        (moduleHomologyClass ((integralSingularChains (GlobalBlowup d)).sc 2) z) :=
      (originalAbsoluteTwoCycle_relative_class (ActualExceptionalComplement d y) z).symm
    _ = _ := congrArg (integralAbsoluteToRelative 2 (ActualExceptionalComplement d y)) hzclass

/-- The actual positive complex normal disk has coordinate minus1 in the
pair coordinate fixed by the SAME positive exceptionalClass. -/
theorem actualExceptionalPositiveNormalDisk_pair_coordinate
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    actualExceptionalPairH2Coordinates d y
      (originalRelativeTwoClass (ActualExceptionalComplement d y)
        (actualExceptionalPositiveNormalDiskChain d y)
        (actualExceptionalPositiveNormalDisk_boundary_supported d y)) = -1 := by
  rw [actualExceptionalPositiveNormalDisk_relative_class, map_neg, map_neg,
    actualExceptionalPairH2Coordinates_exceptional]

/-- One SAME actually constructed complement/boundary-relative cocycle has
all original negative absolute and relative evaluations and normal-disk value
plus1. The disk is constructed above, never an extra normalization premise. -/
theorem exists_actualExceptionalSupportedCocycle_normalDisk_one
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ∃ φ : Cochain 2 (GlobalBlowup d),
      RelativeCocycleTwo (ActualExceptionalComplement d y) φ ∧
      RelativeCocycleTwo (OriginalBoundary d) φ ∧
      (∀ (c : Chain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d)),
        RepresentsH2 c h → φ c = -actualGlobalH2ExceptionalCoordinates d h y) ∧
      (∀ (c : Chain 2 (GlobalBlowup d))
        (hc : SupportedIn 1 (ActualExceptionalComplement d y)
          ((integralSingularChains (GlobalBlowup d)).d 2 1 c)),
        φ c = -actualExceptionalPairH2Coordinates d y
          (originalRelativeTwoClass (ActualExceptionalComplement d y) c hc)) ∧
      φ (actualExceptionalPositiveNormalDiskChain d y) = 1 := by
  obtain ⟨φ, hC, hB, ha, hr⟩ :=
    actualNegativeExceptionalCoordinateRelativeCocycle_all_relative_cycles d y
  refine ⟨φ, hC, hB, ha, hr, ?_⟩
  rw [hr _ (actualExceptionalPositiveNormalDisk_boundary_supported d y),
    actualExceptionalPositiveNormalDisk_pair_coordinate]
  norm_num

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass
end
end ExceptionalOutputGroup2ExactBody08

section ExceptionalOutputGroup2ExactBody09

/-!
Actual contractible proxy for the original exceptional complex fiber disks.
The proxy is the literal complex base times the existing closed unit disk;
its pair subspace consists of the SAME nonzero complex fiber parameters.

The original positively ordered clipped square is retained. Every positive
scale at most one and every two complex base values are compared by an
explicit homotopy of their original boundary restrictions, over the entire
closed time interval. Positivity keeps the same boundary away from zero.
Actual contractibility supplies H2=0 inside the existing relative-map theorem.

UNEXECUTED. This is the concrete proxy, not a Thom assumption. Actual maps
into the physical radius-R blowup, all-fiber cocycle normalization, and the
original ambient4chain Alexander--Whitney cap/PD remain separate suppliers.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function CategoryTheory ContinuousMap
open scoped Topology
open DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareChainNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualAxisDiskCaps
open KnotHolonomy.ContractRevision20261027.NativeActualAxisClippedSquare

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.ActualExceptionalFiberProxy,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.ActualExceptionalFiberProxyComplement,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.actualExceptionalFiberProxy_contractible,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.actualExceptionalFiberProxy_H2_subsingleton,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.actualExceptionalFiberProxySquare,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.actualExceptionalFiberProxySquare_boundary_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.actualExceptionalFiberProxyBoundaryHomotopy,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.actualExceptionalFiberProxy_relativeMap_eq,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy.actualExceptionalFiberProxy_relativeClass_eq
  ] do
    if env.contains name then
      throwError "Actual exceptional fiber proxy already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy

abbrev ActualExceptionalFiberProxy := ℂ × ActualAxisParameterDisk

def ActualExceptionalFiberProxyComplement : Set ActualExceptionalFiberProxy :=
  {p | (p.2 : ℂ) ≠ 0}

private theorem disk_contractible : ContractibleSpace ActualAxisParameterDisk := by
  have he : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
  change ContractibleSpace {z : ℂ | ‖z‖ ≤ 1}
  rw [he]
  exact (convex_closedBall (0 : ℂ) (1 : ℝ)).contractibleSpace ⟨0, by simp⟩

theorem actualExceptionalFiberProxy_contractible :
    ContractibleSpace ActualExceptionalFiberProxy := by
  letI : ContractibleSpace ActualAxisParameterDisk := disk_contractible
  change ContractibleSpace (ℂ × ActualAxisParameterDisk)
  infer_instance

theorem actualExceptionalFiberProxy_H2_subsingleton :
    Subsingleton (integralSingularHomology 2 ActualExceptionalFiberProxy) := by
  letI := actualExceptionalFiberProxy_contractible
  exact integralSingularHomology_subsingleton_of_contractible 2 (by decide)
    ActualExceptionalFiberProxy

private theorem scaled_parameter_mem (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (z : ActualAxisParameterDisk) : ‖s • (z : ℂ)‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  calc
    s * ‖(z : ℂ)‖ ≤ s * 1 := mul_le_mul_of_nonneg_left z.property hs.le
    _ = s := mul_one _
    _ ≤ 1 := hs1

private theorem boundary_parameter_ne_zero (q : SquareZ)
    (hq : q ∈ originalSquareBoundary) : (actualAxisClippedSquareMap q : ℂ) ≠ 0 := by
  intro hz
  have h := actualAxisClippedSquareMap_boundary q hq
  rw [hz, norm_zero] at h
  exact zero_ne_one h

/-- Same original clipped square, any original complex base and every
strictly positive scale up to the entire existing unit disk. -/
def actualExceptionalFiberProxySquare (a : ℂ) (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    C(SquareZ, ActualExceptionalFiberProxy) where
  toFun q := (a, ⟨s • (actualAxisClippedSquareMap q : ℂ),
    scaled_parameter_mem s hs hs1 (actualAxisClippedSquareMap q)⟩)
  continuous_toFun := by
    have hz : Continuous (fun q : SquareZ => (actualAxisClippedSquareMap q : ℂ)) :=
      continuous_subtype_val.comp actualAxisClippedSquareMap.continuous
    have hs' : Continuous (fun _ : SquareZ => s) := continuous_const
    have hf : Continuous (fun q : SquareZ => s • (actualAxisClippedSquareMap q : ℂ)) :=
      hs'.smul hz
    have ha : Continuous (fun _ : SquareZ => a) := continuous_const
    exact ha.prodMk (hf.subtype_mk _)

theorem actualExceptionalFiberProxySquare_boundary_mapsTo
    (a : ℂ) (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    MapsTo (actualExceptionalFiberProxySquare a s hs hs1) originalSquareBoundary
      ActualExceptionalFiberProxyComplement := by
  intro q hq
  change s • (actualAxisClippedSquareMap q : ℂ) ≠ 0
  exact smul_ne_zero hs.ne' (boundary_parameter_ne_zero q hq)

private def positiveBlend (s t : ℝ) (τ : unitInterval) : ℝ :=
  (1 - (τ : ℝ)) * s + (τ : ℝ) * t

private theorem positiveBlend_pos (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (τ : unitInterval) : 0 < positiveBlend s t τ := by
  by_cases hτ : (τ : ℝ) = 0
  · simpa only [positiveBlend, hτ, sub_zero, one_mul, zero_mul, add_zero] using hs
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr τ.property.2) hs.le)
      (mul_pos (lt_of_le_of_ne τ.property.1 (Ne.symm hτ)) ht)

private theorem positiveBlend_le_one (s t : ℝ) (hs : s ≤ 1) (ht : t ≤ 1)
    (τ : unitInterval) : positiveBlend s t τ ≤ 1 := by
  calc
    (1 - (τ : ℝ)) * s + (τ : ℝ) * t ≤
        (1 - (τ : ℝ)) * 1 + (τ : ℝ) * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr τ.property.2))
        (mul_le_mul_of_nonneg_left ht τ.property.1)
    _ = 1 := by ring

/-- An actual homotopy on EVERY original boundary point and EVERY closed time;
no sphere degree, normalization or class equality is an input. -/
def actualExceptionalFiberProxyBoundaryHomotopy (a b : ℂ) (s t : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    (singularPairRestriction (actualExceptionalFiberProxySquare a s hs hs1)
      (actualExceptionalFiberProxySquare_boundary_mapsTo a s hs hs1)).Homotopy
    (singularPairRestriction (actualExceptionalFiberProxySquare b t ht ht1)
      (actualExceptionalFiberProxySquare_boundary_mapsTo b t ht ht1)) where
  toFun z := ⟨((1 - (z.1 : ℝ)) • a + (z.1 : ℝ) • b,
      ⟨positiveBlend s t z.1 • (actualAxisClippedSquareMap z.2.val : ℂ),
        scaled_parameter_mem _ (positiveBlend_pos s t hs ht z.1)
          (positiveBlend_le_one s t hs1 ht1 z.1) (actualAxisClippedSquareMap z.2.val)⟩),
    smul_ne_zero (positiveBlend_pos s t hs ht z.1).ne'
      (boundary_parameter_ne_zero z.2.val z.2.property)⟩
  continuous_toFun := by
    have hτ : Continuous (fun z : unitInterval × originalSquareBoundary => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hq : Continuous (fun z : unitInterval × originalSquareBoundary => (z.2 : SquareZ)) :=
      continuous_subtype_val.comp continuous_snd
    have hz : Continuous (fun z : unitInterval × originalSquareBoundary =>
        (actualAxisClippedSquareMap z.2.val : ℂ)) :=
      continuous_subtype_val.comp (actualAxisClippedSquareMap.continuous.comp hq)
    have hb : Continuous (fun z : unitInterval × originalSquareBoundary =>
        (1 - (z.1 : ℝ)) • a + (z.1 : ℝ) • b) :=
      ((continuous_const.sub hτ).smul continuous_const).add (hτ.smul continuous_const)
    have hc : Continuous (fun z : unitInterval × originalSquareBoundary =>
        positiveBlend s t z.1) :=
      ((continuous_const.sub hτ).mul continuous_const).add (hτ.mul continuous_const)
    exact (hb.prodMk ((hc.smul hz).subtype_mk _)).subtype_mk _
  map_zero_left q := by
    apply Subtype.ext
    apply Prod.ext
    · change (1 - (0 : ℝ)) • a + (0 : ℝ) • b = a
      simp only [sub_zero, one_smul, zero_smul, add_zero]
    · apply Subtype.ext
      change positiveBlend s t 0 • (actualAxisClippedSquareMap q.val : ℂ) =
        s • (actualAxisClippedSquareMap q.val : ℂ)
      simp only [positiveBlend, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
  map_one_left q := by
    apply Subtype.ext
    apply Prod.ext
    · change (1 - (1 : ℝ)) • a + (1 : ℝ) • b = b
      simp only [sub_self, zero_smul, one_smul, zero_add]
    · apply Subtype.ext
      change positiveBlend s t 1 • (actualAxisClippedSquareMap q.val : ℂ) =
        t • (actualAxisClippedSquareMap q.val : ℂ)
      simp only [positiveBlend, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]

theorem actualExceptionalFiberProxy_relativeMap_eq (a b : ℂ) (s t : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    integralRelativeHomologyMap 2 (actualExceptionalFiberProxySquare a s hs hs1)
      (actualExceptionalFiberProxySquare_boundary_mapsTo a s hs hs1) =
    integralRelativeHomologyMap 2 (actualExceptionalFiberProxySquare b t ht ht1)
      (actualExceptionalFiberProxySquare_boundary_mapsTo b t ht ht1) := by
  letI := actualExceptionalFiberProxy_H2_subsingleton
  exact integralRelativeHomologyMap_eq_of_restriction_homotopic 1
    (actualExceptionalFiberProxySquare a s hs hs1)
    (actualExceptionalFiberProxySquare b t ht ht1)
    originalSquareBoundary ActualExceptionalFiberProxyComplement
    (actualExceptionalFiberProxySquare_boundary_mapsTo a s hs hs1)
    (actualExceptionalFiberProxySquare_boundary_mapsTo b t ht ht1)
    ⟨actualExceptionalFiberProxyBoundaryHomotopy a b s t hs hs1 ht ht1⟩

/-- The same original integral B-minus-A square class is compared, without
choosing a replacement class or assuming that the boundary homotopy extends. -/
theorem actualExceptionalFiberProxy_relativeClass_eq (a b : ℂ) (s t : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    integralRelativeHomologyMap 2 (actualExceptionalFiberProxySquare a s hs hs1)
      (actualExceptionalFiberProxySquare_boundary_mapsTo a s hs hs1)
      originalSquareBoundaryTwoClass =
    integralRelativeHomologyMap 2 (actualExceptionalFiberProxySquare b t ht ht1)
      (actualExceptionalFiberProxySquare_boundary_mapsTo b t ht ht1)
      originalSquareBoundaryTwoClass :=
  LinearMap.congr_fun (actualExceptionalFiberProxy_relativeMap_eq a b s t hs hs1 ht ht1)
    originalSquareBoundaryTwoClass

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy
end
end ExceptionalOutputGroup2ExactBody09

section ExceptionalOutputGroup2ExactBody10

/-!
Actual physical normal-disk maps in BOTH original complex blowup charts.
The fiber coordinate is rho/sqrt(1+normSq(a)) times the SAME original complex
parameter. Its physical E4 radius is exactly rho*norm(z). Thus EVERY original
positive physical radius rho<R is available over EVERY complex chart base.

The proxy complement maps into the SAME exceptional complement C_y. At north
base0 and the original middle radius this is literally the existing first-axis
square at every signed site. At base1 the north/south maps are literally equal,
with the SAME positive fiber factor and no conjugation. The inverse radius
formula retains every original admissible complex-fiber radius as well.

UNEXECUTED. These are actual maps, support and coordinate identities. The
subsequent relative-class/cocycle comparison must use these SAME maps and the
actual proxy homotopy. Actual AW cap/PD/Q/Euler remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function CategoryTheory ContinuousMap
open scoped Topology
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking
open KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision
open KnotHolonomy.ContractRevision20261027.NativeActualAxisDiskCaps
open KnotHolonomy.ContractRevision20261027.NativeActualAxisClippedSquare
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberScale,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberScale_pos,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberScale_continuous,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberScale_of_fiberRadius,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberLocalValue,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberLocalValue_continuous,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberLocalValue_physical_radius_sq,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberLocalValue_physical_radius,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberLocalMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberGlobalMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberGlobalMap_complement_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberLocalValue_coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberLocalValue_overlap_one,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberSquare,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberSquare_boundary_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberSquare_overlap_one,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry.actualExceptionalFiberSquare_middle_north_zero
  ] do
    if env.contains name then
      throwError "Actual exceptional fiber geometry already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry

variable {K : Representative}

private theorem denominator_pos (a : ℂ) : 0 < Real.sqrt (1 + Complex.normSq a) :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg a))

/-- The original chart coordinate has a strictly positive real scale. -/
def actualExceptionalFiberScale (rho : ℝ) (a : ℂ) : ℝ :=
  rho / Real.sqrt (1 + Complex.normSq a)

theorem actualExceptionalFiberScale_pos (rho : ℝ) (h : 0 < rho) (a : ℂ) :
    0 < actualExceptionalFiberScale rho a :=
  div_pos h (denominator_pos a)

theorem actualExceptionalFiberScale_continuous (rho : ℝ) :
    Continuous (actualExceptionalFiberScale rho) :=
  continuous_const.div
    (Real.continuous_sqrt.comp (continuous_const.add Complex.continuous_normSq))
    (fun a => (denominator_pos a).ne')

/-- No original admissible fiber radius is discarded by the physical parameter. -/
theorem actualExceptionalFiberScale_of_fiberRadius (a : ℂ) (epsilon : ℝ) :
    actualExceptionalFiberScale (epsilon * Real.sqrt (1 + Complex.normSq a)) a = epsilon := by
  change epsilon * Real.sqrt (1 + Complex.normSq a) /
    Real.sqrt (1 + Complex.normSq a) = epsilon
  field_simp [(denominator_pos a).ne']

def actualExceptionalFiberLocalValue (south : Bool) (rho : ℝ)
    (p : ActualExceptionalFiberProxy) : LocalBlowup :=
  if south then southBlowupFrom
    (p.1, (actualExceptionalFiberScale rho p.1 : ℂ) * (p.2 : ℂ))
  else northBlowupFrom
    (p.1, (actualExceptionalFiberScale rho p.1 : ℂ) * (p.2 : ℂ))

theorem actualExceptionalFiberLocalValue_continuous (south : Bool) (rho : ℝ) :
    Continuous (actualExceptionalFiberLocalValue south rho) := by
  have hs : Continuous (fun p : ActualExceptionalFiberProxy =>
      (actualExceptionalFiberScale rho p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp ((actualExceptionalFiberScale_continuous rho).comp continuous_fst)
  have hz : Continuous (fun p : ActualExceptionalFiberProxy => (p.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  cases south
  · exact northBlowupFrom_continuous.comp (continuous_fst.prodMk (hs.mul hz))
  · exact southBlowupFrom_continuous.comp (continuous_fst.prodMk (hs.mul hz))

theorem actualExceptionalFiberLocalValue_physical_radius_sq
    (south : Bool) (rho : ℝ) (p : ActualExceptionalFiberProxy) :
    ‖realBlowdown (actualExceptionalFiberLocalValue south rho p)‖ ^ 2 =
      rho ^ 2 * Complex.normSq (p.2 : ℂ) := by
  have hp : 0 < 1 + Complex.normSq p.1 :=
    add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg p.1)
  have hf : (1 + Complex.normSq p.1) * (actualExceptionalFiberScale rho p.1) ^ 2 =
      rho ^ 2 := by
    change (1 + Complex.normSq p.1) *
      (rho / Real.sqrt (1 + Complex.normSq p.1)) ^ 2 = rho ^ 2
    rw [div_pow, Real.sq_sqrt hp.le]
    field_simp [hp.ne']
  have he : (1 + Complex.normSq p.1) *
      Complex.normSq ((actualExceptionalFiberScale rho p.1 : ℂ) * (p.2 : ℂ)) =
      rho ^ 2 * Complex.normSq (p.2 : ℂ) := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal]
    calc
      _ = ((1 + Complex.normSq p.1) * (actualExceptionalFiberScale rho p.1) ^ 2) *
          Complex.normSq (p.2 : ℂ) := by ring
      _ = _ := by rw [hf]
  cases south
  · change ‖realBlowdown (northBlowupFrom
      (p.1, (actualExceptionalFiberScale rho p.1 : ℂ) * (p.2 : ℂ)))‖ ^ 2 = _
    rw [northBlowupFrom_physical_radius_sq]
    exact he
  · change ‖realBlowdown (southBlowupFrom
      (p.1, (actualExceptionalFiberScale rho p.1 : ℂ) * (p.2 : ℂ)))‖ ^ 2 = _
    rw [southBlowupFrom_physical_radius_sq]
    exact he

theorem actualExceptionalFiberLocalValue_physical_radius
    (south : Bool) (rho : ℝ) (h : 0 < rho) (p : ActualExceptionalFiberProxy) :
    ‖realBlowdown (actualExceptionalFiberLocalValue south rho p)‖ = rho * ‖(p.2 : ℂ)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg h.le (norm_nonneg _))).mp
  simpa only [Complex.normSq_eq_norm_sq, mul_pow] using
    actualExceptionalFiberLocalValue_physical_radius_sq south rho p

private theorem fiberLocalValue_mem (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (south : Bool) (rho : ℝ) (hrho : 0 < rho)
    (hR : rho < (disjointDoublePointSites d y).radius) (p : ActualExceptionalFiberProxy) :
    actualExceptionalFiberLocalValue south rho p ∈ globalLocalOpen d y := by
  change ‖realBlowdown (actualExceptionalFiberLocalValue south rho p)‖ <
    (disjointDoublePointSites d y).radius
  rw [actualExceptionalFiberLocalValue_physical_radius south rho hrho p]
  exact (calc
    rho * ‖(p.2 : ℂ)‖ ≤ rho * 1 := mul_le_mul_of_nonneg_left p.2.property hrho.le
    _ = rho := mul_one _).trans_lt hR

/-- Every point of the SAME proxy lies in the ORIGINAL open local radius R. -/
def actualExceptionalFiberLocalMap (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (south : Bool) (rho : ℝ) (hrho : 0 < rho)
    (hR : rho < (disjointDoublePointSites d y).radius) :
    C(ActualExceptionalFiberProxy, globalLocalOpen d y) where
  toFun p := ⟨actualExceptionalFiberLocalValue south rho p,
    fiberLocalValue_mem d y south rho hrho hR p⟩
  continuous_toFun := (actualExceptionalFiberLocalValue_continuous south rho).subtype_mk
    (fiberLocalValue_mem d y south rho hrho hR)

def actualExceptionalFiberGlobalMap (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (south : Bool) (rho : ℝ) (hrho : 0 < rho)
    (hR : rho < (disjointDoublePointSites d y).radius) :
    C(ActualExceptionalFiberProxy, GlobalBlowup d) :=
  (actualLocalInclusionMap d y).comp (actualExceptionalFiberLocalMap d y south rho hrho hR)

/-- The SAME actual nonzero fiber maps into the SAME sphere complement C_y. -/
theorem actualExceptionalFiberGlobalMap_complement_mapsTo
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (south : Bool)
    (rho : ℝ) (hrho : 0 < rho) (hR : rho < (disjointDoublePointSites d y).radius) :
    MapsTo (actualExceptionalFiberGlobalMap d y south rho hrho hR)
      ActualExceptionalFiberProxyComplement (ActualExceptionalComplement d y) := by
  intro p hp he
  have hz := (actualLocalSite_mem_exceptional_iff d y
    (actualExceptionalFiberLocalMap d y south rho hrho hR p)).mp he
  have hn := actualExceptionalFiberLocalValue_physical_radius south rho hrho p
  change realBlowdown (actualExceptionalFiberLocalValue south rho p) = 0 at hz
  rw [hz, norm_zero] at hn
  have hpos : 0 < rho * ‖(p.2 : ℂ)‖ := mul_pos hrho (norm_pos_iff.mpr hp)
  exact hpos.ne' hn.symm

/-- Literal original base/fiber coordinates in both charts, with positive scale. -/
theorem actualExceptionalFiberLocalValue_coordinates
    (south : Bool) (rho : ℝ) (p : ActualExceptionalFiberProxy) :
    (if south then southBlowupTo (actualExceptionalFiberLocalValue south rho p)
      else northBlowupTo (actualExceptionalFiberLocalValue south rho p)) =
      (p.1, (actualExceptionalFiberScale rho p.1 : ℂ) * (p.2 : ℂ)) := by
  cases south
  · exact northBlowupTo_from _
  · exact southBlowupTo_from _

private theorem south_north_one : southSphere (1 : ℂ) = northSphere (1 : ℂ) := by
  have ht : blowupHeight (northSphere (1 : ℂ)) ≠ 1 := by
    intro h
    exact one_ne_zero ((northSphere_height_eq_one_iff (1 : ℂ)).mp h)
  have hs := southSphere_southSlope (northSphere (1 : ℂ)) ht
  simpa only [southSlope_northSphere (1 : ℂ) one_ne_zero, inv_one] using hs

/-- Same positive complex fiber on the actual chart overlap; no sign reversal. -/
theorem actualExceptionalFiberLocalValue_overlap_one (rho : ℝ) (z : ActualAxisParameterDisk) :
    actualExceptionalFiberLocalValue true rho (1, z) =
      actualExceptionalFiberLocalValue false rho (1, z) := by
  apply Subtype.ext
  apply Prod.ext
  · change ((1 : ℂ) * ((actualExceptionalFiberScale rho 1 : ℂ) * (z : ℂ)),
        (actualExceptionalFiberScale rho 1 : ℂ) * (z : ℂ)) =
      ((actualExceptionalFiberScale rho 1 : ℂ) * (z : ℂ),
        ((actualExceptionalFiberScale rho 1 : ℂ) * (z : ℂ)) * (1 : ℂ))
    simp only [one_mul, mul_one]
  · exact south_north_one

def actualExceptionalFiberSquare (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (south : Bool) (a : ℂ) (rho : ℝ) (hrho : 0 < rho)
    (hR : rho < (disjointDoublePointSites d y).radius) : C(SquareZ, GlobalBlowup d) :=
  (actualExceptionalFiberGlobalMap d y south rho hrho hR).comp
    (actualExceptionalFiberProxySquare a 1 zero_lt_one le_rfl)

theorem actualExceptionalFiberSquare_boundary_mapsTo
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (south : Bool) (a : ℂ)
    (rho : ℝ) (hrho : 0 < rho) (hR : rho < (disjointDoublePointSites d y).radius) :
    MapsTo (actualExceptionalFiberSquare d y south a rho hrho hR) originalSquareBoundary
      (ActualExceptionalComplement d y) :=
  (actualExceptionalFiberGlobalMap_complement_mapsTo d y south rho hrho hR).comp
    (actualExceptionalFiberProxySquare_boundary_mapsTo a 1 zero_lt_one le_rfl)

theorem actualExceptionalFiberSquare_overlap_one
    (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (rho : ℝ) (hrho : 0 < rho) (hR : rho < (disjointDoublePointSites d y).radius) :
    actualExceptionalFiberSquare d y true 1 rho hrho hR =
      actualExceptionalFiberSquare d y false 1 rho hrho hR := by
  apply ContinuousMap.ext
  intro q
  apply congrArg (globalLocalSiteInclusion d y)
  apply Subtype.ext
  exact actualExceptionalFiberLocalValue_overlap_one rho
    ⟨1 • (actualAxisClippedSquareMap q : ℂ), by simpa using (actualAxisClippedSquareMap q).property⟩

/-- At north0 the actual original middle-radius disk is returned literally,
at all signed sites; no new orientation or disk-class assumption is used. -/
theorem actualExceptionalFiberSquare_middle_north_zero
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    actualExceptionalFiberSquare d y false 0 (gluingMiddleRadius d y)
      ((gluing_radii_order d y).1.trans (gluing_radii_order d y).2.1)
      (gluing_radii_order d y).2.2 =
    (actualLocalInclusionMap d y).comp (actualAxisDiskSquare d y false) := by
  apply ContinuousMap.ext
  intro q
  apply congrArg (globalLocalSiteInclusion d y)
  apply Subtype.ext
  change actualExceptionalFiberLocalValue false (gluingMiddleRadius d y)
    (actualExceptionalFiberProxySquare 0 1 zero_lt_one le_rfl q) =
      (actualAxisDiskSquare d y false q).val
  rw [actualAxisDiskSquare_first_original_parameter]
  change northBlowupFrom (0,
      (actualExceptionalFiberScale (gluingMiddleRadius d y) 0 : ℂ) *
        (1 • (actualAxisClippedSquareMap q : ℂ))) =
    northBlowupFrom (0, (gluingMiddleRadius d y : ℂ) * (actualAxisClippedSquareMap q : ℂ))
  have hscale : actualExceptionalFiberScale (gluingMiddleRadius d y) 0 =
      gluingMiddleRadius d y := by
    simp only [actualExceptionalFiberScale, map_zero, add_zero, Real.sqrt_one, div_one]
  rw [hscale, one_smul]

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry
end
end ExceptionalOutputGroup2ExactBody10

section ExceptionalOutputGroup2ExactBody11

/-!
The SAME constructed complement/boundary-relative integer cocycle on every
original exceptional complex fiber, in BOTH charts and at EVERY allowed
positive physical radius. Its chosen north0 value is supplied by the existing
actual disk-minus-cap class; no new value, degree or Thom premise is assumed.

Two physical radii are factored through their positive maximum, still below
the ORIGINAL R. The actual proxy homotopy compares their positive scale ratios
and their arbitrary complex bases over all closed times. Its relative class
is then mapped by the SAME actual physical pair map into (W,C_y). The literal
north/south overlap at base1 preserves the positive fiber parameter. A single
cocycle is selected BEFORE the full south/base/radius quantifiers.

UNEXECUTED. This supplies the written all-fiber normalization construction,
not SOURCE/strict/adoption credit. The original global AW cap, PD kernel and
surjectivity, Q, Euler, signature and final intersection remain separate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function CategoryTheory ContinuousMap
open scoped Topology
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareChainNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalNormalDiskClass
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualAxisClippedSquare

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization.actualExceptionalFiberSquare_relativeMap_same_chart,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization.actualExceptionalFiberSquare_relativeMap_north_middle,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization.actualExceptionalFiberDiskChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization.actualExceptionalFiberDiskChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization.actualExceptionalFiberDiskChain_relativeClass_normalDisk,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization.actualExceptionalFiberDiskChain_pair_coordinate,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization.exists_actualExceptionalSupportedCocycle_allFibers_one
  ] do
    if env.contains name then
      throwError "Actual exceptional fiber normalization already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization

variable {K : Representative}

private theorem middle_pos (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    0 < gluingMiddleRadius d y :=
  (gluing_radii_order d y).1.trans (gluing_radii_order d y).2.1

private theorem middle_lt (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    gluingMiddleRadius d y < (disjointDoublePointSites d y).radius :=
  (gluing_radii_order d y).2.2

private theorem relativeMap_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f g : C(X, Y)) (hf : MapsTo f A B) (hg : MapsTo g A B)
    (h : f = g) : integralRelativeHomologyMap 2 f hf = integralRelativeHomologyMap 2 g hg := by
  subst g
  rfl

private theorem relativeClass_congr {X : Type} [TopologicalSpace X] (A : Set X)
    (c e : Chain 2 X) (hc : SupportedIn 1 A ((integralSingularChains X).d 2 1 c))
    (he : SupportedIn 1 A ((integralSingularChains X).d 2 1 e)) (h : c = e) :
    originalRelativeTwoClass A c hc = originalRelativeTwoClass A e he := by
  subst e
  rfl

private theorem fiberScale_ratio (rho sigma : ℝ) (hsigma : 0 < sigma) (a : ℂ) :
    actualExceptionalFiberScale sigma a * (rho / sigma) =
      actualExceptionalFiberScale rho a := by
  have hp : 0 < Real.sqrt (1 + Complex.normSq a) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg a))
  change (sigma / Real.sqrt (1 + Complex.normSq a)) * (rho / sigma) =
    rho / Real.sqrt (1 + Complex.normSq a)
  field_simp [hsigma.ne', hp.ne'] <;> ring

/-- Exact physical square factorization through the larger original disk;
only a strictly positive real scale is inserted into the SAME parameter. -/
private theorem square_factorization (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (south : Bool) (a : ℂ) (rho sigma : ℝ) (hrho : 0 < rho) (hsigma : 0 < sigma)
    (hrhoR : rho < (disjointDoublePointSites d y).radius)
    (hsigmaR : sigma < (disjointDoublePointSites d y).radius) (hle : rho ≤ sigma) :
    actualExceptionalFiberSquare d y south a rho hrho hrhoR =
    (actualExceptionalFiberGlobalMap d y south sigma hsigma hsigmaR).comp
      (actualExceptionalFiberProxySquare a (rho / sigma) (div_pos hrho hsigma)
        ((div_le_one hsigma).mpr hle)) := by
  apply ContinuousMap.ext
  intro q
  apply congrArg (globalLocalSiteInclusion d y)
  apply Subtype.ext
  have hscalar : (actualExceptionalFiberScale sigma a : ℂ) * ((rho / sigma : ℝ) : ℂ) =
      (actualExceptionalFiberScale rho a : ℂ) := by
    exact_mod_cast fiberScale_ratio rho sigma hsigma a
  have he : (actualExceptionalFiberScale sigma a : ℂ) *
      ((rho / sigma : ℝ) • (actualAxisClippedSquareMap q : ℂ)) =
      (actualExceptionalFiberScale rho a : ℂ) * (actualAxisClippedSquareMap q : ℂ) := by
    rw [Complex.real_smul, ← mul_assoc, hscalar]
  cases south
  · apply congrArg northBlowupFrom
    apply Prod.ext
    · rfl
    · change (actualExceptionalFiberScale rho a : ℂ) *
        ((1 : ℝ) • (actualAxisClippedSquareMap q : ℂ)) =
        (actualExceptionalFiberScale sigma a : ℂ) *
          ((rho / sigma : ℝ) • (actualAxisClippedSquareMap q : ℂ))
      simpa only [one_smul] using he.symm
  · apply congrArg southBlowupFrom
    apply Prod.ext
    · rfl
    · change (actualExceptionalFiberScale rho a : ℂ) *
        ((1 : ℝ) • (actualAxisClippedSquareMap q : ℂ)) =
        (actualExceptionalFiberScale sigma a : ℂ) *
          ((rho / sigma : ℝ) • (actualAxisClippedSquareMap q : ℂ))
      simpa only [one_smul] using he.symm

/-- Both original complex bases and all positive physical radii are retained.
The SAME maximum radius remains strictly inside the original local R. -/
theorem actualExceptionalFiberSquare_relativeMap_same_chart
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (south : Bool) (a b : ℂ)
    (rho sigma : ℝ) (hrho : 0 < rho) (hsigma : 0 < sigma)
    (hrhoR : rho < (disjointDoublePointSites d y).radius)
    (hsigmaR : sigma < (disjointDoublePointSites d y).radius) :
    integralRelativeHomologyMap 2 (actualExceptionalFiberSquare d y south a rho hrho hrhoR)
      (actualExceptionalFiberSquare_boundary_mapsTo d y south a rho hrho hrhoR) =
    integralRelativeHomologyMap 2 (actualExceptionalFiberSquare d y south b sigma hsigma hsigmaR)
      (actualExceptionalFiberSquare_boundary_mapsTo d y south b sigma hsigma hsigmaR) := by
  let R := max rho sigma
  have hR : 0 < R := hrho.trans_le (le_max_left _ _)
  have hRR : R < (disjointDoublePointSites d y).radius := max_lt_iff.mpr ⟨hrhoR, hsigmaR⟩
  have ha0 : 0 < rho / R := div_pos hrho hR
  have hb0 : 0 < sigma / R := div_pos hsigma hR
  have ha1 : rho / R ≤ 1 := (div_le_one hR).mpr (le_max_left _ _)
  have hb1 : sigma / R ≤ 1 := (div_le_one hR).mpr (le_max_right _ _)
  let G := actualExceptionalFiberGlobalMap d y south R hR hRR
  let f := actualExceptionalFiberProxySquare a (rho / R) ha0 ha1
  let g := actualExceptionalFiberProxySquare b (sigma / R) hb0 hb1
  have hG := actualExceptionalFiberGlobalMap_complement_mapsTo d y south R hR hRR
  have hf := actualExceptionalFiberProxySquare_boundary_mapsTo a (rho / R) ha0 ha1
  have hg := actualExceptionalFiberProxySquare_boundary_mapsTo b (sigma / R) hb0 hb1
  have he1 : actualExceptionalFiberSquare d y south a rho hrho hrhoR = G.comp f :=
    square_factorization d y south a rho R hrho hR hrhoR hRR (le_max_left _ _)
  have he2 : actualExceptionalFiberSquare d y south b sigma hsigma hsigmaR = G.comp g :=
    square_factorization d y south b sigma R hsigma hR hsigmaR hRR (le_max_right _ _)
  calc
    _ = integralRelativeHomologyMap 2 (G.comp f) (hG.comp hf) :=
      relativeMap_congr _ _ _ _ he1
    _ = (integralRelativeHomologyMap 2 G hG).comp (integralRelativeHomologyMap 2 f hf) :=
      integralRelativeHomologyMap_comp 2 f G hf hG
    _ = (integralRelativeHomologyMap 2 G hG).comp (integralRelativeHomologyMap 2 g hg) :=
      congrArg (fun k => (integralRelativeHomologyMap 2 G hG).comp k)
        (actualExceptionalFiberProxy_relativeMap_eq a b (rho / R) (sigma / R) ha0 ha1 hb0 hb1)
    _ = integralRelativeHomologyMap 2 (G.comp g) (hG.comp hg) :=
      (integralRelativeHomologyMap_comp 2 g G hg hG).symm
    _ = _ := (relativeMap_congr _ _ _ _ he2).symm

/-- Both charts are compared with the SAME original north0 middle-radius disk.
The south chart passes through base1, where the positive complex fibers agree. -/
theorem actualExceptionalFiberSquare_relativeMap_north_middle
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (south : Bool) (a : ℂ)
    (rho : ℝ) (hrho : 0 < rho) (hrhoR : rho < (disjointDoublePointSites d y).radius) :
    integralRelativeHomologyMap 2 (actualExceptionalFiberSquare d y south a rho hrho hrhoR)
      (actualExceptionalFiberSquare_boundary_mapsTo d y south a rho hrho hrhoR) =
    integralRelativeHomologyMap 2
      (actualExceptionalFiberSquare d y false 0 (gluingMiddleRadius d y) (middle_pos d y) (middle_lt d y))
      (actualExceptionalFiberSquare_boundary_mapsTo d y false 0 (gluingMiddleRadius d y)
        (middle_pos d y) (middle_lt d y)) := by
  cases south
  · exact actualExceptionalFiberSquare_relativeMap_same_chart d y false a 0 rho
      (gluingMiddleRadius d y) hrho (middle_pos d y) hrhoR (middle_lt d y)
  · exact (actualExceptionalFiberSquare_relativeMap_same_chart d y true a 1 rho
      (gluingMiddleRadius d y) hrho (middle_pos d y) hrhoR (middle_lt d y)).trans
      ((relativeMap_congr _ _ _ _
        (actualExceptionalFiberSquare_overlap_one d y (gluingMiddleRadius d y)
          (middle_pos d y) (middle_lt d y))).trans
        (actualExceptionalFiberSquare_relativeMap_same_chart d y false 1 0
          (gluingMiddleRadius d y) (gluingMiddleRadius d y)
          (middle_pos d y) (middle_pos d y) (middle_lt d y) (middle_lt d y)))

/-- The literal original integer B-minus-A two-chain on that SAME physical disk. -/
def actualExceptionalFiberDiskChain (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (south : Bool) (a : ℂ) (rho : ℝ) (hrho : 0 < rho)
    (hrhoR : rho < (disjointDoublePointSites d y).radius) : Chain 2 (GlobalBlowup d) :=
  (integralSingularChainMap (actualExceptionalFiberSquare d y south a rho hrho hrhoR)).f 2
    (square2ChainZ (ULift.up (1 : ℤ)))

theorem actualExceptionalFiberDiskChain_boundary_supported
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (south : Bool) (a : ℂ)
    (rho : ℝ) (hrho : 0 < rho) (hrhoR : rho < (disjointDoublePointSites d y).radius) :
    SupportedIn 1 (ActualExceptionalComplement d y)
      ((integralSingularChains (GlobalBlowup d)).d 2 1
        (actualExceptionalFiberDiskChain d y south a rho hrho hrhoR)) :=
  originalRelativeTwoChain_map_boundary_supported
    (actualExceptionalFiberSquare d y south a rho hrho hrhoR)
    (actualExceptionalFiberSquare_boundary_mapsTo d y south a rho hrho hrhoR)
    (square2ChainZ (ULift.up (1 : ℤ))) originalSquareChain_boundary_supported

theorem actualExceptionalFiberDiskChain_relativeClass_normalDisk
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (south : Bool) (a : ℂ)
    (rho : ℝ) (hrho : 0 < rho) (hrhoR : rho < (disjointDoublePointSites d y).radius) :
    originalRelativeTwoClass (ActualExceptionalComplement d y)
      (actualExceptionalFiberDiskChain d y south a rho hrho hrhoR)
      (actualExceptionalFiberDiskChain_boundary_supported d y south a rho hrho hrhoR) =
    originalRelativeTwoClass (ActualExceptionalComplement d y)
      (actualExceptionalPositiveNormalDiskChain d y)
      (actualExceptionalPositiveNormalDisk_boundary_supported d y) := by
  have h := LinearMap.congr_fun
    (actualExceptionalFiberSquare_relativeMap_north_middle d y south a rho hrho hrhoR)
    originalSquareBoundaryTwoClass
  rw [originalSquareBoundaryTwoClass, originalRelativeTwoClass_map,
    originalRelativeTwoClass_map] at h
  have he : actualExceptionalFiberDiskChain d y false 0 (gluingMiddleRadius d y)
      (middle_pos d y) (middle_lt d y) = actualExceptionalPositiveNormalDiskChain d y := by
    change (integralSingularChainMap
      (actualExceptionalFiberSquare d y false 0 (gluingMiddleRadius d y)
        (middle_pos d y) (middle_lt d y))).f 2 (square2ChainZ (ULift.up (1 : ℤ))) = _
    rw [actualExceptionalFiberSquare_middle_north_zero]
    rfl
  exact h.trans (relativeClass_congr (ActualExceptionalComplement d y) _ _ _ _ he)

theorem actualExceptionalFiberDiskChain_pair_coordinate
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (south : Bool) (a : ℂ)
    (rho : ℝ) (hrho : 0 < rho) (hrhoR : rho < (disjointDoublePointSites d y).radius) :
    actualExceptionalPairH2Coordinates d y
      (originalRelativeTwoClass (ActualExceptionalComplement d y)
        (actualExceptionalFiberDiskChain d y south a rho hrho hrhoR)
        (actualExceptionalFiberDiskChain_boundary_supported d y south a rho hrho hrhoR)) = -1 := by
  rw [actualExceptionalFiberDiskChain_relativeClass_normalDisk,
    actualExceptionalPositiveNormalDisk_pair_coordinate]

/-- A SINGLE SAME original cocycle, selected before all chart/base/radius
quantifiers, has value plus1 on every actual positive complex normal disk. -/
theorem exists_actualExceptionalSupportedCocycle_allFibers_one
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ∃ φ : Cochain 2 (GlobalBlowup d),
      RelativeCocycleTwo (ActualExceptionalComplement d y) φ ∧
      RelativeCocycleTwo (OriginalBoundary d) φ ∧
      (∀ (c : Chain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d)),
        RepresentsH2 c h → φ c = -actualGlobalH2ExceptionalCoordinates d h y) ∧
      (∀ (c : Chain 2 (GlobalBlowup d))
        (hc : SupportedIn 1 (ActualExceptionalComplement d y)
          ((integralSingularChains (GlobalBlowup d)).d 2 1 c)),
        φ c = -actualExceptionalPairH2Coordinates d y
          (originalRelativeTwoClass (ActualExceptionalComplement d y) c hc)) ∧
      ∀ (south : Bool) (a : ℂ) (rho : ℝ) (hrho : 0 < rho)
        (hrhoR : rho < (disjointDoublePointSites d y).radius),
        φ (actualExceptionalFiberDiskChain d y south a rho hrho hrhoR) = 1 := by
  obtain ⟨φ, hC, hB, ha, hr, _⟩ := exists_actualExceptionalSupportedCocycle_normalDisk_one d y
  refine ⟨φ, hC, hB, ha, hr, ?_⟩
  intro south a rho hrho hrhoR
  rw [hr _ (actualExceptionalFiberDiskChain_boundary_supported d y south a rho hrho hrhoR),
    actualExceptionalFiberDiskChain_pair_coordinate]
  norm_num

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization
end
end ExceptionalOutputGroup2ExactBody11

