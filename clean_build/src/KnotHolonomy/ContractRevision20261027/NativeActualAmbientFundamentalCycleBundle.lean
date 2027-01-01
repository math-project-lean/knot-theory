import KnotHolonomy.ContractRevision20261027.NativeActualAmbientTopologyBundle
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Constructions.SumProd
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import KnotHolonomy.ContractRevision20261026.NativeActualSourceFundamentalCycleBundle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
The SAME original global ambient four-chain and AmbientFundamentalCycle.

Fifteen exact individually SOURCE-passed bodies supply the actual shell and
intrinsic-boundary relative H4 class, one original singular4-chain, all-point
signed chart normalization, the original24 permutation small cube at an actual
positive radius, and an actual5-chain with the literal c - e - d b sign.
The one global chain is selected before any point or chart. Original signs,
maps, interior-point quantifiers and differential degrees are preserved.

Qualified source90 and ambient91 stay external as single owners. No existing
body is re-owned. Creation-time status comments inside exact bodies are
historical; actual input receipts, not those comments, determine their status.
This assembled owner requires its own whole SOURCE, all-owned axiom audit,
same-source strict check, actual external restoration and separate adoption.

Original cap/PD/Q, same-source surface-class glue, normal and ambient Euler,
signature, final intersection, full03.06 and6-10 integration remain separate.
-/

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4.OriginalShellBoundary,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4.actualGlobalBlowdown_intrinsicBoundary_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4.actualGlobalBoundaryBlowdownMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4.actualGlobalBoundaryBlowdownMap_bijective,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4.actualGlobalBoundaryBlowdownHomeomorph,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4.actualGlobalBoundaryBlowdownHomeomorph_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4.actualGlobalBoundaryBlowdownHomology_bijective,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4.actualGlobalBoundaryBlowdown_inclusion_square,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4.actualGlobalBoundaryConnectingH4_injective,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4.actualShellBoundaryConnectingH4_injective,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4.actualGlobalBoundaryRelativeH4_bijective,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4.actualGlobalBoundaryRelativeH4Equiv,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4.actualGlobalBoundaryRelativeH4Equiv_toLinearMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRegularDensity.actualLocalBlowupNonexceptional_dense,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRegularDensity.actualLocalPieceNonexceptional_dense,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRegularDensity.actualGlobalLocalNonexceptional_mem_regular,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRegularDensity.actualGlobalExterior_mem_regular,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRegularDensity.actualGlobalRegularSource_dense,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary.originalAmbientCubeSimplex,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary.originalAmbientCubeSimplex_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary.originalAmbientCubeFaceSum,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary.originalAmbientCubeInteriorFaceSum,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary.originalAmbientCubeFirstFace_coordinate,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary.originalAmbientCubeLastFace_coordinate,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary.originalAmbientCubeChain_boundary,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary.originalAmbientCubeFirstFace_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary.originalAmbientCubeLastFace_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary.originalAmbientCubeChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualFourBallClipValue,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualFourBallClipValue_continuous,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualFourBallClipValue_norm,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualFourBallClipValue_norm_le_one,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualFourBallClipValue_of_norm_le_one,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualFourBallClipValue_norm_of_one_le,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualFourBallClipValue_eq_interior_iff,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.ActualEuclideanPunctureComplement,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualOpenShellPair,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualOpenShellPair_isOpen,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualEuclideanPunctureComplement_isOpen,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualOpenShellPair_cover,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualPuncturedFourBallClip,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualEuclideanShellProjection,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualEuclideanShellInclusion,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualEuclideanShellProjection_inclusion,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualEuclideanShellProjection_pair_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualEuclideanShellProjection_value_of_not_mem_pair,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualEuclideanShellProjection_interior_preimage,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualShellOpenExcisionIso,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellClipping.actualShellExcisionTransfer,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellLocalTransfer.actualShellInterior_not_mem_openPair,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellLocalTransfer.actualShellBoundary_to_EuclideanPoint,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellLocalTransfer.actualEuclideanShellProjection_local_map,
    `KnotHolonomy.ContractRevision20261027.NativeActualShellLocalTransfer.actualShellExcisionTransfer_local_map,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass.originalRelativeFourCycle,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass.originalRelativeFourClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass.actualOriginalCubeFourRelativeCycle,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass.actualOriginalCubeFourLocalClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass.actualOriginalUnitFourBallRelativeClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass.actualOriginalUnitFourBallRelativeClass_local_normalization,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass.actualOriginalShellRelativeFourClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass.actualOriginalShellRelativeFourClass_local_normalization,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass.actualOriginalAmbientRelativeFourClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass.actualOriginalAmbientRelativeFourClass_blowdown,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass.actualOriginalAmbientRelativeFourClass_has_representative,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass.actualOriginalAmbientBoundaryFourChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass.actualOriginalAmbientBoundaryFourChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass.actualOriginalAmbientBoundaryFourChain_represents,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts.actualOriginalAmbientInteriorChart,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts.actualOriginalAmbientInteriorChart_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts.actualOriginalAmbientInteriorChart_symm_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts.actualOriginalAmbientInteriorChart_target,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts.actualOriginalAmbientInteriorChart_source,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts.actualOriginalAmbientInteriorChart_mem_source,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts.actualOriginalAmbientInteriorCharts_cover,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts.actualOriginalAmbientInteriorTransition_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts.actualOriginalAmbientInteriorTransition_differentiableAt,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts.actualOriginalAmbientInteriorTransition_weighted_positive,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBlowdownCoordinates.actualOriginalAmbientChartBlowdown,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBlowdownCoordinates.actualOriginalAmbientChartBlowdown_exterior,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBlowdownCoordinates.actualOriginalAmbientChartBlowdown_local,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBlowdownCoordinates.actualOriginalAmbientChartBlowdown_inverse_value,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBlowdownCoordinates.actualOriginalAmbientChartBlowdown_at_source,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBlowdownCoordinates.actualOriginalAmbientChartBlowdown_smoothOn,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBlowdownCoordinates.actualOriginalAmbientChartBlowdown_weighted_positive,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientBlowdownCoordinates.actualOriginalAmbientChartBlowdown_det_ne_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison.actualOriginalAmbientLocalFourClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison.actualOriginalAmbientChartFourValue,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison.actualOriginalAmbientChartFourValue_eq_regular,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientRegularLocalMap.exists_actualOriginalAmbientRegularLocalMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization.actualOriginalAmbientLocalFourClass_physical_normalization,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization.actualOriginalAmbientChartFourValue_regular_normalization,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization.actualOriginalAmbientChartFourValue_normalization,
    `KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives.originalRelativeFourClass_eq_iff,
    `KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives.originalRelativeFourChain_map_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives.originalRelativeFourClass_map,
    `KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives.originalRelativeFourChain_zsmul_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives.originalRelativeFourClass_zsmul,
    `KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives.originalCubeFourChain_map,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall.actualAmbientCubeVertex_norm_le,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall.actualAmbientCubeSimplex_norm_le,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall.ActualAmbientCubeBall,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall.actualAmbientCubeBallOrigin,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall.actualAmbientCubeBallSimplex,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall.actualAmbientCubeBallChain_inclusion,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall.actualAmbientCubeBallChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall.actualAmbientCubeBallFourClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall.actualAmbientCubeBallFourClass_inclusion,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall.actualAmbientFourLocalNormalization,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall.actualAmbientFourLocalNormalization_injective,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall.actualAmbientScaledFourBallMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall.actualAmbientScaledFourBallMap_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall.actualAmbientScaledFourBallFourClass_normalization,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientSmallCube.exists_actualOriginalAmbientCubeBallChart,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientSmallCube.actualOriginalAmbientSmallCubeFamily,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientSmallCube.actualOriginalAmbientSmallCube_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientSmallCube.actualOriginalAmbientSmallCube_local_normalization,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientFundamentalCycle.actualOriginalAmbientBoundaryFourChain_local_class,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientFundamentalCycle.actualOriginalAmbientBoundaryFourChain_fundamental,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientFundamentalCycle.exists_actualOriginalAmbientFundamentalCycle
  ] do
    if env.contains name then
      throwError "Existing declaration cannot be replaced: {name}"

section AmbientFundamentalExactBody01

/-!
The original global blowdown on the SAME intrinsic-boundary pair.

The actual boundary restriction is a homeomorphism, using the already proved
description of every original boundary point in the unchanged exterior. The
qualified actual H3 blowdown bijection and actual H4 vanishing on both spaces
then supply a bijection on relative H4 by the original connecting maps.

No boundary isomorphism, rank, orientation, local degree or fundamental cycle
is an input. This is the concrete lifting map needed for the future ambient
fundamental4 construction. It does not yet choose a shell fundamental chain
or compare its lift with all original signed four-cubes.
UNEXECUTED source candidate; no SOURCE, strict or adoption claim.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Manifold CategoryTheory ContinuousMap
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011.IntegralHurewiczCoverKernel
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientHigherHomology
open KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4

variable {K : Representative}

abbrev OriginalShellBoundary (d : ImmersedDisk K) :=
  (𝓡∂ 4).boundary (PuncturedSpace d)

/-- This is the original blowdown's exact intrinsic-boundary restriction. -/
theorem actualGlobalBlowdown_intrinsicBoundary_mapsTo (d : ImmersedDisk K) :
    MapsTo (actualGlobalBlowdownToShellMap d)
      (OriginalBoundary d) (OriginalShellBoundary d) := by
  intro q hq
  exact (globalBlowdown_boundary_iff d q).mp hq

def actualGlobalBoundaryBlowdownMap (d : ImmersedDisk K) :
    C(OriginalBoundary d, OriginalShellBoundary d) :=
  singularPairRestriction (actualGlobalBlowdownToShellMap d)
    (actualGlobalBlowdown_intrinsicBoundary_mapsTo d)

/-- Both directions use the literal original quotient and its actual boundary. -/
theorem actualGlobalBoundaryBlowdownMap_bijective (d : ImmersedDisk K) :
    Bijective (actualGlobalBoundaryBlowdownMap d) := by
  constructor
  · intro a b hab
    have ha : a.val ∈ range (fun p : frontier (PuncturedSpace d) =>
        globalExteriorInclusion d (globalOldBoundaryPoint d p)) := by
      rw [← globalBoundary_eq_oldBoundaryRange d]
      exact a.property
    have hb : b.val ∈ range (fun p : frontier (PuncturedSpace d) =>
        globalExteriorInclusion d (globalOldBoundaryPoint d p)) := by
      rw [← globalBoundary_eq_oldBoundaryRange d]
      exact b.property
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    have hpq : p = q := by
      apply Subtype.ext
      calc
        p.val = globalBlowdown d a.val := by rw [← hp]; rfl
        _ = globalBlowdown d b.val :=
          congrArg (fun z : OriginalShellBoundary d => (z.val : E4)) hab
        _ = q.val := by rw [← hq]; rfl
    apply Subtype.ext
    exact hp.symm.trans ((congrArg
      (fun x : frontier (PuncturedSpace d) =>
        globalExteriorInclusion d (globalOldBoundaryPoint d x)) hpq).trans hq)
  · intro b
    obtain ⟨q, hq⟩ := globalBlowdownToShell_surjective d b.val
    have hqb : q ∈ OriginalBoundary d := by
      apply (globalBlowdown_boundary_iff d q).mpr
      rw [hq]
      exact b.property
    exact ⟨⟨q, hqb⟩, Subtype.ext hq⟩

/-- Compactness and the actual continuous bijection supply the inverse topology. -/
def actualGlobalBoundaryBlowdownHomeomorph (d : ImmersedDisk K) :
    OriginalBoundary d ≃ₜ OriginalShellBoundary d := by
  have hb : IsClosed (OriginalBoundary d) :=
    (𝓡∂ 4).isClosed_boundary (M := GlobalBlowup d) (n := ∞) (by simp)
  letI : CompactSpace (OriginalBoundary d) := isCompact_iff_compactSpace.mp hb.isCompact
  let e : OriginalBoundary d ≃ OriginalShellBoundary d :=
    Equiv.ofBijective (actualGlobalBoundaryBlowdownMap d)
      (actualGlobalBoundaryBlowdownMap_bijective d)
  exact Continuous.homeoOfEquivCompactToT2
    (f := e) (actualGlobalBoundaryBlowdownMap d).continuous

@[simp] theorem actualGlobalBoundaryBlowdownHomeomorph_apply (d : ImmersedDisk K)
    (q : OriginalBoundary d) :
    actualGlobalBoundaryBlowdownHomeomorph d q = actualGlobalBoundaryBlowdownMap d q := rfl

/-- All degrees, for this same original restriction, not an abstract rank map. -/
theorem actualGlobalBoundaryBlowdownHomology_bijective (n : ℕ) (d : ImmersedDisk K) :
    Bijective (integralSingularHomologyMap n (actualGlobalBoundaryBlowdownMap d)) := by
  have h := (integralSingularHomologyHomotopyEquiv n
    (actualGlobalBoundaryBlowdownHomeomorph d).toHomotopyEquiv).bijective
  exact h

theorem actualGlobalBoundaryBlowdown_inclusion_square (n : ℕ) (d : ImmersedDisk K) :
    (integralSingularHomologyMap n (actualGlobalBlowdownToShellMap d)).comp
      (integralSingularHomologyMap n (singularSubspaceInclusion (OriginalBoundary d))) =
    (integralSingularHomologyMap n (singularSubspaceInclusion (OriginalShellBoundary d))).comp
      (integralSingularHomologyMap n (actualGlobalBoundaryBlowdownMap d)) := by
  rw [← integralSingularHomologyMap_comp, ← integralSingularHomologyMap_comp]
  rfl

theorem actualGlobalBoundaryConnectingH4_injective (d : ImmersedDisk K) :
    Injective (integralRelativeConnecting 3 (OriginalBoundary d)) := by
  letI := actualGlobalBlowupH4_subsingleton d
  exact relativeConnecting_injective_of_vanishingZ 3 (OriginalBoundary d)

theorem actualShellBoundaryConnectingH4_injective (d : ImmersedDisk K) :
    Injective (integralRelativeConnecting 3 (OriginalShellBoundary d)) := by
  letI := actualPuncturedSpaceHomology_subsingleton 4 (by omega) (by omega) d
  exact relativeConnecting_injective_of_vanishingZ 3 (OriginalShellBoundary d)

/-- The original H3 computation and actual boundary homeomorphism supply the
entire relative-H4 lifting map for the original intrinsic-boundary pair. -/
theorem actualGlobalBoundaryRelativeH4_bijective (d : ImmersedDisk K) :
    Bijective (integralRelativeHomologyMap 4 (actualGlobalBlowdownToShellMap d)
      (actualGlobalBlowdown_intrinsicBoundary_mapsTo d)) := by
  let A := OriginalBoundary d
  let B := OriginalShellBoundary d
  let δA := integralRelativeConnecting 3 A
  let δB := integralRelativeConnecting 3 B
  let iA := integralSingularHomologyMap 3 (singularSubspaceInclusion A)
  let iB := integralSingularHomologyMap 3 (singularSubspaceInclusion B)
  let F := integralSingularHomologyMap 3 (actualGlobalBoundaryBlowdownMap d)
  let G := integralSingularHomologyMap 3 (actualGlobalBlowdownToShellMap d)
  let T := integralRelativeHomologyMap 4 (actualGlobalBlowdownToShellMap d)
    (actualGlobalBlowdown_intrinsicBoundary_mapsTo d)
  have hF : Bijective F := actualGlobalBoundaryBlowdownHomology_bijective 3 d
  have hG : Injective G := (actualGlobalBlowdownH3_bijective d).1
  have hδA : Injective δA := actualGlobalBoundaryConnectingH4_injective d
  have hδB : Injective δB := actualShellBoundaryConnectingH4_injective d
  have hδ (a : integralRelativeHomology 4 A) : F (δA a) = δB (T a) :=
    LinearMap.congr_fun (integralRelativeConnecting_natural 3
      (actualGlobalBlowdownToShellMap d)
      (actualGlobalBlowdown_intrinsicBoundary_mapsTo d)) a
  have hi (a : integralSingularHomology 3 A) : G (iA a) = iB (F a) :=
    LinearMap.congr_fun (actualGlobalBoundaryBlowdown_inclusion_square 3 d) a
  constructor
  · intro a b hab
    apply hδA
    apply hF.1
    exact (hδ a).trans ((congrArg δB hab).trans (hδ b).symm)
  · intro b
    obtain ⟨c, hc⟩ := hF.2 (δB b)
    have hic : iA c = 0 := by
      apply hG
      calc
        G (iA c) = iB (F c) := hi c
        _ = iB (δB b) := congrArg iB hc
        _ = 0 := (integralRelative_exact_subspace 3 B).apply_apply_eq_zero b
        _ = G 0 := (map_zero G).symm
    obtain ⟨a, ha⟩ := (integralRelative_exact_subspace 3 A c).mp hic
    refine ⟨a, hδB ?_⟩
    exact (hδ a).symm.trans ((congrArg F ha).trans hc)

/-- This equivalence's forward map is literally the original blowdown pair map. -/
def actualGlobalBoundaryRelativeH4Equiv (d : ImmersedDisk K) :
    integralRelativeHomology 4 (OriginalBoundary d) ≃ₗ[ℤ]
      integralRelativeHomology 4 (OriginalShellBoundary d) :=
  LinearEquiv.ofBijective (integralRelativeHomologyMap 4 (actualGlobalBlowdownToShellMap d)
    (actualGlobalBlowdown_intrinsicBoundary_mapsTo d))
      (actualGlobalBoundaryRelativeH4_bijective d)

theorem actualGlobalBoundaryRelativeH4Equiv_toLinearMap (d : ImmersedDisk K) :
    (actualGlobalBoundaryRelativeH4Equiv d).toLinearMap =
      integralRelativeHomologyMap 4 (actualGlobalBlowdownToShellMap d)
        (actualGlobalBlowdown_intrinsicBoundary_mapsTo d) := rfl

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4
end
end AmbientFundamentalExactBody01

section AmbientFundamentalExactBody02

/-!
Actual density of the original nonexceptional global blowdown domain.

The original north and south complex charts have nonzero fiber coordinate
dense in their full parameter planes. Their literal blowdown formulas then
give actual nonzero physical blowdown. Openness of each original radius-cut
local piece and the exact original center-fiber theorem pass this to every
global local piece. The unchanged exterior already misses every original
double image. The resulting dense open set is exactly globalRegularSource,
whose genuine global blowdown diffeomorphism is already constructed.

No density, frame, connectedness, orientation or nonempty double-point set is
assumed. This supplies the dense comparison locus needed to transfer a future
actual relative4class's local normalization through compact chart classes.
It does not itself supply that class or its local comparisons.
UNEXECUTED; no SOURCE/strict/adoption or full fundamental4 claim.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientRegularDensity

variable {K : Representative}

private theorem north_nonzero_fiber (v : ℂ × ℂ) (hv : v.2 ≠ 0) :
    realBlowdown (northBlowupFrom v) ≠ 0 := by
  intro h
  have hc : localBlowdown (northBlowupFrom v) = 0 := by
    apply complexFour.injective
    simpa only [realBlowdown, map_zero] using h
  rw [northCanonicalBlowdown_actual] at hc
  exact hv (congrArg Prod.fst hc)

private theorem south_nonzero_fiber (v : ℂ × ℂ) (hv : v.2 ≠ 0) :
    realBlowdown (southBlowupFrom v) ≠ 0 := by
  intro h
  have hc : localBlowdown (southBlowupFrom v) = 0 := by
    apply complexFour.injective
    simpa only [realBlowdown, map_zero] using h
  rw [southCanonicalBlowdown_actual] at hc
  exact hv (congrArg Prod.snd hc)

/-- Actual nonzero physical blowdown points are dense in the original local
blowup, including every point of its actual exceptional sphere. -/
theorem actualLocalBlowupNonexceptional_dense :
    Dense {x : LocalBlowup | realBlowdown x ≠ 0} := by
  have hpair : Dense ((univ : Set ℂ) ×ˢ ({0}ᶜ : Set ℂ)) :=
    dense_univ.prod (dense_compl_singleton (0 : ℂ))
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  rcases localBlowupCharts_cover x with hn | hs
  · have hpre : IsOpen (northBlowupFrom ⁻¹' U) := hU.preimage northBlowupFrom_continuous
    have hnepre : (northBlowupFrom ⁻¹' U).Nonempty := by
      refine ⟨northBlowupChart x, ?_⟩
      change northBlowupChart.symm (northBlowupChart x) ∈ U
      rwa [northBlowupChart.left_inv hn]
    obtain ⟨v, hvU, hv⟩ := hpair.inter_open_nonempty _ hpre hnepre
    exact ⟨northBlowupFrom v, hvU, north_nonzero_fiber v hv.2⟩
  · have hpre : IsOpen (southBlowupFrom ⁻¹' U) := hU.preimage southBlowupFrom_continuous
    have hnepre : (southBlowupFrom ⁻¹' U).Nonempty := by
      refine ⟨southBlowupChart x, ?_⟩
      change southBlowupChart.symm (southBlowupChart x) ∈ U
      rwa [southBlowupChart.left_inv hs]
    obtain ⟨v, hvU, hv⟩ := hpair.inter_open_nonempty _ hpre hnepre
    exact ⟨southBlowupFrom v, hvU, south_nonzero_fiber v hv.2⟩

/-- Density survives the original strict physical-radius local cut. -/
theorem actualLocalPieceNonexceptional_dense (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Dense {x : globalLocalOpen d y | realBlowdown x.val ≠ 0} :=
  actualLocalBlowupNonexceptional_dense.preimage
    (globalLocalOpen d y).isOpen.isOpenMap_subtype_val

/-- An actual local point with nonzero physical blowdown misses ALL original
double images, using the original disjoint-site center-fiber calculation. -/
theorem actualGlobalLocalNonexceptional_mem_regular (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (x : globalLocalOpen d y) (hx : realBlowdown x.val ≠ 0) :
    globalLocalSiteInclusion d y x ∈ globalRegularSource d := by
  change globalLocalMap d ⟨y, x⟩ ∉ doubleImages d.map
  intro hc
  let z : ActualDoublePoint d := ⟨globalLocalMap d ⟨y, x⟩, hc⟩
  have hyz : y = z := globalLocal_center_index d ⟨y, x⟩ z rfl
  have hcenter : globalLocalMap d ⟨y, x⟩ = y.val :=
    congrArg Subtype.val hyz.symm
  have he := globalLocal_at_center d y x hcenter
  apply hx
  rw [he]
  simp [realBlowdown, localBlowdown, exceptionalPoint]

/-- Every point of the unchanged exterior is in the same regular source. -/
theorem actualGlobalExterior_mem_regular (d : ImmersedDisk K) (x : globalExteriorOpen d) :
    globalExteriorInclusion d x ∈ globalRegularSource d := by
  change (x.val : E4) ∉ doubleImages d.map
  intro hx
  exact globalExterior_ne_center d x ⟨(x.val : E4), hx⟩ rfl

/-- The literal original domain of the proved global regular blowdown
diffeomorphism is dense in the SAME entire original global blowup. -/
theorem actualGlobalRegularSource_dense (d : ImmersedDisk K) :
    Dense (globalRegularSource d : Set (GlobalBlowup d)) := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨q, hq⟩ := hne
  obtain ⟨a, rfl⟩ := globalBlowupQuotient_surjective d q
  cases a with
  | inl x =>
    exact ⟨globalExteriorInclusion d x, hq, actualGlobalExterior_mem_regular d x⟩
  | inr x =>
    obtain ⟨y, x⟩ := x
    have hpre : IsOpen ((globalLocalSiteInclusion d y) ⁻¹' U) :=
      hU.preimage (globalLocalSiteInclusion_isOpenEmbedding d y).continuous
    obtain ⟨w, hwU, hw⟩ := (actualLocalPieceNonexceptional_dense d y).inter_open_nonempty
      _ hpre ⟨x, hq⟩
    exact ⟨globalLocalSiteInclusion d y w, hwU,
      actualGlobalLocalNonexceptional_mem_regular d y w hw⟩

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientRegularDensity
end
end AmbientFundamentalExactBody02

section AmbientFundamentalExactBody03

/-!
The literal original signed triangulation of the four-cube is an actual
relative singular four-cycle at its center. All twenty-four original
permutations and all five original ordered faces are retained.

For each of the three interior face positions, right multiplication by the
adjacent transposition pairs equal original face simplices with opposite
integer signs. The two remaining face families have an original coordinate
identically +1 or -1 and therefore miss the SAME center. Their actual singular
chains lie in the original subspace-chain range.

This supplies a concrete local four-cycle, with no relative-cycle, degree or
orientation hypothesis. It does not construct a global ambient relative
four-chain, propagate the atlas orientation, or prove ambient fundamental4,
Poincare duality, Q, characteristic Euler, signature or final intersection.
UNEXECUTED source candidate; no SOURCE/strict/adoption claim.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory AlgebraicTopology ContinuousMap Module
open scoped BigOperators Simplicial
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary

/-- The literal original four-cube simplex, with unchanged ordered vertices. -/
def originalAmbientCubeSimplex (π : Equiv.Perm (Fin 4)) :
    C(Convexity.StdSimplex ℝ (Fin 5), E4) :=
  affineSimplexMap (cubeVertex 4 π)

@[simp] theorem originalAmbientCubeSimplex_apply (π : Equiv.Perm (Fin 4))
    (t : Convexity.StdSimplex ℝ (Fin 5)) :
    originalAmbientCubeSimplex π t = cubeSimplexValue 4 π t := rfl

/-- One original ordered-face family, with the same permutation coefficients. -/
def originalAmbientCubeFaceSum (i : Fin 5) : Chain 3 E4 :=
  ∑ π : Equiv.Perm (Fin 4), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
    integralSimplexChain 3 (affineSingularSimplex 3 (cubeVertex 4 π ∘ i.succAbove))

private def interiorFace (j : Fin 3) : Fin 5 := ⟨j.val + 1, by omega⟩

private def interiorSwap (j : Fin 3) : Equiv.Perm (Fin 4) :=
  Equiv.swap j.castSucc j.succ

private theorem adjacent_ne (j : Fin 3) : j.castSucc ≠ j.succ := by
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_succ] at hval
  omega

private theorem interiorFace_vertices (π : Equiv.Perm (Fin 4)) (j : Fin 3) :
    cubeVertex 4 (π * interiorSwap j) ∘ (interiorFace j).succAbove =
      cubeVertex 4 π ∘ (interiorFace j).succAbove := by
  funext k
  ext i
  have hinv : (π * interiorSwap j).symm i = interiorSwap j (π.symm i) := by
    simp [Equiv.Perm.mul_def, interiorSwap]
  change (if ((π * interiorSwap j).symm i).val < ((interiorFace j).succAbove k).val
      then (1 : ℝ) else -1) =
    (if (π.symm i).val < ((interiorFace j).succAbove k).val then (1 : ℝ) else -1)
  rw [hinv]
  generalize π.symm i = v
  fin_cases j <;> fin_cases k <;> fin_cases v <;>
    norm_num [interiorFace, interiorSwap, Fin.succAbove, Equiv.swap_apply_def]

private theorem interiorSwap_sign (π : Equiv.Perm (Fin 4)) (j : Fin 3) :
    ((Equiv.Perm.sign (π * interiorSwap j) : ℤˣ) : ℤ) =
      -((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
  simp [interiorSwap, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (adjacent_ne j)]

/-- Every one of the three interior face families cancels in the original
integral singular chain group, before any quotient or homology operation. -/
theorem originalAmbientCubeInteriorFaceSum (j : Fin 3) :
    originalAmbientCubeFaceSum (interiorFace j) = 0 := by
  classical
  unfold originalAmbientCubeFaceSum
  refine Finset.sum_ninvolution (g := fun π : Equiv.Perm (Fin 4) => π * interiorSwap j)
    ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · intro π
    change ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
        integralSimplexChain 3 (affineSingularSimplex 3
          (cubeVertex 4 π ∘ (interiorFace j).succAbove)) +
      ((Equiv.Perm.sign (π * interiorSwap j) : ℤˣ) : ℤ) •
        integralSimplexChain 3 (affineSingularSimplex 3
          (cubeVertex 4 (π * interiorSwap j) ∘ (interiorFace j).succAbove)) = 0
    rw [interiorFace_vertices π j, interiorSwap_sign π j]
    simp only [neg_smul, neg_zsmul, add_neg_cancel]
  · intro π _ h
    exact adjacent_ne j (Equiv.mul_swap_eq_iff.mp h)
  · intro π
    exact Equiv.mul_swap_mul_self j.castSucc j.succ π

/-- On every first original face, coordinate π(0) is identically +1. -/
theorem originalAmbientCubeFirstFace_coordinate (π : Equiv.Perm (Fin 4))
    (t : Convexity.StdSimplex ℝ (Fin 4)) :
    affineSimplexMap (cubeVertex 4 π ∘ (0 : Fin 5).succAbove) t (π 0) = 1 := by
  have hv (k : Fin 4) : cubeVertex 4 π ((0 : Fin 5).succAbove k) (π 0) = 1 := by
    simp [cubeVertex, Fin.succAbove_zero]
  calc
    _ = ∑ k : Fin 4, t.weights k * cubeVertex 4 π ((0 : Fin 5).succAbove k) (π 0) := by
      simp [affineSimplexMap, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply]
    _ = ∑ k : Fin 4, t.weights k := by simp_rw [hv, mul_one]
    _ = 1 := t.total_of_fintype

/-- On every last original face, coordinate π(3) is identically -1. -/
theorem originalAmbientCubeLastFace_coordinate (π : Equiv.Perm (Fin 4))
    (t : Convexity.StdSimplex ℝ (Fin 4)) :
    affineSimplexMap (cubeVertex 4 π ∘ (4 : Fin 5).succAbove) t (π 3) = -1 := by
  have hv (k : Fin 4) : cubeVertex 4 π ((4 : Fin 5).succAbove k) (π 3) = -1 := by
    have hk : ¬ 3 < k.val := by omega
    change (if (π.symm (π 3)).val < ((4 : Fin 5).succAbove k).val
      then (1 : ℝ) else -1) = -1
    simp only [Equiv.symm_apply_apply, show (4 : Fin 5) = Fin.last 4 from rfl,
      Fin.succAbove_last, Fin.val_castSucc]
    change (if (3 : ℕ) < k.val then (1 : ℝ) else -1) = -1
    exact ite_eq_right hk
  calc
    _ = ∑ k : Fin 4, t.weights k * cubeVertex 4 π ((4 : Fin 5).succAbove k) (π 3) := by
      simp [affineSimplexMap, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply]
    _ = -(∑ k : Fin 4, t.weights k) := by simp_rw [hv, mul_neg_one]; rw [Finset.sum_neg_distrib]
    _ = -1 := congrArg Neg.neg t.total_of_fintype

/-- The SAME original chain boundary is precisely its two exterior face
families. No permutation is discarded and no coefficient is replaced. -/
theorem originalAmbientCubeChain_boundary :
    (integralSingularChains E4).d 4 3 (cubeChain 4 originalAmbientCubeSimplex) =
      originalAmbientCubeFaceSum 0 + originalAmbientCubeFaceSum 4 := by
  classical
  have h1 : originalAmbientCubeFaceSum 1 = 0 := originalAmbientCubeInteriorFaceSum 0
  have h2 : originalAmbientCubeFaceSum 2 = 0 := originalAmbientCubeInteriorFaceSum 1
  have h3 : originalAmbientCubeFaceSum 3 = 0 := originalAmbientCubeInteriorFaceSum 2
  calc
    _ = ∑ i : Fin 5, (-1 : ℤ) ^ i.val • originalAmbientCubeFaceSum i := by
      change (integralSingularChains E4).d 4 3
        (∑ π : Equiv.Perm (Fin 4), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
          integralSimplexChain 4 (affineSingularSimplex 4 (cubeVertex 4 π))) = _
      simp only [map_sum, map_zsmul, integralSimplexChain_boundary,
        affineSingularSimplex_face, ← Finset.sum_zsmul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      unfold originalAmbientCubeFaceSum
      rw [← Finset.sum_zsmul]
      apply Finset.sum_congr rfl
      intro π _
      simp only [← mul_zsmul]
      rw [mul_comm]
    _ = originalAmbientCubeFaceSum 0 + originalAmbientCubeFaceSum 4 := by
      simp [Fin.sum_univ_succ, h1, h2, h3]

/-- The first exterior face family belongs to the actual punctured-space
subchain range of this SAME E4 and this SAME center. -/
theorem originalAmbientCubeFirstFace_supported :
    SupportedIn 3 ({0}ᶜ : Set E4) (originalAmbientCubeFaceSum 0) := by
  classical
  rw [SupportedIn, ← integralSingularChainsIn_eq_range]
  unfold originalAmbientCubeFaceSum
  apply Submodule.sum_mem
  intro π _
  refine (integralSingularChainsIn 3 ({0}ᶜ : Set E4)).toAddSubgroup.zsmul_mem
    ?_ (((Equiv.Perm.sign π : ℤˣ) : ℤ))
  apply Submodule.subset_span
  refine ⟨affineSingularSimplex 3 (cubeVertex 4 π ∘ (0 : Fin 5).succAbove), ?_, rfl⟩
  rintro _ ⟨t, rfl⟩
  change integralSingularSimplexEquiv 3 E4
    (affineSingularSimplex 3 (cubeVertex 4 π ∘ (0 : Fin 5).succAbove)) t ≠ 0
  simp only [affineSingularSimplex, Equiv.apply_symm_apply]
  intro h
  have hc := congrArg (fun x : E4 => x (π 0)) h
  rw [originalAmbientCubeFirstFace_coordinate] at hc
  norm_num at hc

/-- The last exterior face family belongs to the same actual punctured-space
subchain range, with its original -1 coordinate. -/
theorem originalAmbientCubeLastFace_supported :
    SupportedIn 3 ({0}ᶜ : Set E4) (originalAmbientCubeFaceSum 4) := by
  classical
  rw [SupportedIn, ← integralSingularChainsIn_eq_range]
  unfold originalAmbientCubeFaceSum
  apply Submodule.sum_mem
  intro π _
  refine (integralSingularChainsIn 3 ({0}ᶜ : Set E4)).toAddSubgroup.zsmul_mem
    ?_ (((Equiv.Perm.sign π : ℤˣ) : ℤ))
  apply Submodule.subset_span
  refine ⟨affineSingularSimplex 3 (cubeVertex 4 π ∘ (4 : Fin 5).succAbove), ?_, rfl⟩
  rintro _ ⟨t, rfl⟩
  change integralSingularSimplexEquiv 3 E4
    (affineSingularSimplex 3 (cubeVertex 4 π ∘ (4 : Fin 5).succAbove)) t ≠ 0
  simp only [affineSingularSimplex, Equiv.apply_symm_apply]
  intro h
  have hc := congrArg (fun x : E4 => x (π 3)) h
  rw [originalAmbientCubeLastFace_coordinate] at hc
  norm_num at hc

/-- Concrete local relative-cycle obligation for the exact original signed
twenty-four-simplex four-cube, with no cycle certificate assumed. -/
theorem originalAmbientCubeChain_boundary_supported :
    SupportedIn 3 ({0}ᶜ : Set E4)
      ((integralSingularChains E4).d 4 3 (cubeChain 4 originalAmbientCubeSimplex)) := by
  rw [originalAmbientCubeChain_boundary]
  exact (LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion ({0}ᶜ : Set E4))).f 3).hom).add_mem
      originalAmbientCubeFirstFace_supported originalAmbientCubeLastFace_supported

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
end
end AmbientFundamentalExactBody03

section AmbientFundamentalExactBody04

/-!
Actual relative-class transfer into the original punctured four-ball.

The open pair is the union of the complement of the original closed unit
four-ball with the ORIGINAL puncture coordinate ball. Excision removes only
the ORIGINAL puncture center. Literal outer radial clipping, followed by the
qualified actual puncture push, sends the two parts of this pair to the same
two intrinsic boundary components of the original shell.

No shell fundamental class, orientation, local degree, homology rank or
normalization premise is an input. The resulting homology map is a concrete
construction to be applied to the original signed four-cube class. This file
does not yet assert all local normalizations or AmbientFundamentalCycle.
UNEXECUTED; SOURCE, strict validation and adoption remain separate events.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Metric Manifold CategoryTheory ContinuousMap
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261027.NativeActualPuncturePointHomology
open KnotHolonomy.ContractRevision20261027.NativeActualPunctureChartPush

namespace KnotHolonomy.ContractRevision20261027.NativeActualShellClipping

variable {K : Representative}

private theorem denominator_pos (v : E4) : 0 < max 1 ‖v‖ :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- The same physical four-vector is fixed on the whole closed unit ball. -/
def actualFourBallClipValue (v : E4) : E4 := (max 1 ‖v‖)⁻¹ • v

theorem actualFourBallClipValue_continuous : Continuous actualFourBallClipValue :=
  (((continuous_const : Continuous (fun _ : E4 => (1 : ℝ))).max
    continuous_norm).inv₀ (fun v => (denominator_pos v).ne')).smul continuous_id

theorem actualFourBallClipValue_norm (v : E4) :
    ‖actualFourBallClipValue v‖ = ‖v‖ / max 1 ‖v‖ := by
  rw [actualFourBallClipValue, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (denominator_pos v)), div_eq_mul_inv]
  exact mul_comm _ _

theorem actualFourBallClipValue_norm_le_one (v : E4) :
    ‖actualFourBallClipValue v‖ ≤ 1 := by
  rw [actualFourBallClipValue_norm]
  exact (div_le_one (denominator_pos v)).mpr (le_max_right _ _)

theorem actualFourBallClipValue_of_norm_le_one (v : E4) (hv : ‖v‖ ≤ 1) :
    actualFourBallClipValue v = v := by
  simp [actualFourBallClipValue, max_eq_left hv]

theorem actualFourBallClipValue_norm_of_one_le (v : E4) (hv : 1 ≤ ‖v‖) :
    ‖actualFourBallClipValue v‖ = 1 := by
  rw [actualFourBallClipValue_norm, max_eq_right hv,
    div_self (zero_lt_one.trans_le hv).ne']

/-- No actual interior point acquires an additional preimage under clipping. -/
theorem actualFourBallClipValue_eq_interior_iff (v p : E4) (hp : ‖p‖ < 1) :
    actualFourBallClipValue v = p ↔ v = p := by
  constructor
  · intro h
    by_cases hv : ‖v‖ ≤ 1
    · exact (actualFourBallClipValue_of_norm_le_one v hv).symm.trans h
    · have hn := actualFourBallClipValue_norm_of_one_le v (le_of_lt (lt_of_not_ge hv))
      rw [h] at hn
      exact (hp.ne hn).elim
  · intro h
    rw [h]
    exact actualFourBallClipValue_of_norm_le_one p hp.le

/-- The original center, viewed in the whole physical Euclidean space. -/
abbrev ActualEuclideanPunctureComplement (d : ImmersedDisk K) :=
  ({(actualPunctureCenter d).val}ᶜ : Set E4)

/-- The open set required by the actual existing open-excision theorem. -/
def actualOpenShellPair (d : ImmersedDisk K) : Set E4 :=
  (closedBall (0 : E4) 1)ᶜ ∪
    coordinateBall (punctureGeometry d).chart (punctureGeometry d).radius

theorem actualOpenShellPair_isOpen (d : ImmersedDisk K) :
    IsOpen (actualOpenShellPair d) :=
  isClosed_closedBall.isOpen_compl.union
    (coordinateBall_isOpen (punctureGeometry d).chart (punctureGeometry d).chart_ball)

theorem actualEuclideanPunctureComplement_isOpen (d : ImmersedDisk K) :
    IsOpen (ActualEuclideanPunctureComplement d) := isClosed_singleton.isOpen_compl

theorem actualOpenShellPair_cover (d : ImmersedDisk K) :
    actualOpenShellPair d ∪ ActualEuclideanPunctureComplement d = univ := by
  ext v
  simp only [mem_union, mem_univ, iff_true]
  by_cases hv : v = (actualPunctureCenter d).val
  · apply Or.inl
    apply Or.inr
    exact ⟨0, mem_ball_self (punctureGeometry d).radius_pos, hv.symm⟩
  · exact Or.inr hv

/-- Clipping into the original closed-ball point complement is well-defined
because the original chosen puncture center is an actual interior point. -/
def actualPuncturedFourBallClip (d : ImmersedDisk K) :
    C(ActualEuclideanPunctureComplement d, ActualPuncturePointComplement d) where
  toFun v := ⟨⟨actualFourBallClipValue v.val,
    mem_closedBall_zero_iff.mpr (actualFourBallClipValue_norm_le_one v.val)⟩, by
      intro he
      apply v.property
      exact (actualFourBallClipValue_eq_interior_iff v.val (actualPunctureCenter d).val
        (mem_ball_zero_iff.mp (actualPunctureCenter_interior d))).mp
          (congrArg Subtype.val he)⟩
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun v : ActualEuclideanPunctureComplement d =>
      actualFourBallClipValue v.val)
    exact actualFourBallClipValue_continuous.comp continuous_subtype_val

/-- This uses the qualified actual chart-supported puncture push without
changing its original chart, center, radius or full-time construction. -/
def actualEuclideanShellProjection (d : ImmersedDisk K) :
    C(ActualEuclideanPunctureComplement d, PuncturedSpace d) :=
  (actualPunctureShellProjection d).comp (actualPuncturedFourBallClip d)

def actualEuclideanShellInclusion (d : ImmersedDisk K) :
    C(PuncturedSpace d, ActualEuclideanPunctureComplement d) where
  toFun q := ⟨q.val, by
    intro he
    apply q.property.2
    exact ⟨0, mem_ball_self (punctureGeometry d).radius_pos, he.symm⟩⟩
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun q : PuncturedSpace d => q.val)
    exact continuous_subtype_val

theorem actualEuclideanShellProjection_inclusion (d : ImmersedDisk K)
    (q : PuncturedSpace d) :
    actualEuclideanShellProjection d (actualEuclideanShellInclusion d q) = q := by
  apply Subtype.ext
  have hc : (actualPuncturedFourBallClip d
      (actualEuclideanShellInclusion d q)).val.val = q.val :=
    actualFourBallClipValue_of_norm_le_one q.val (mem_closedBall_zero_iff.mp q.property.1)
  have hp : (actualPuncturedFourBallClip d
      (actualEuclideanShellInclusion d q)).val.val ∉
      coordinateBall (punctureGeometry d).chart (punctureGeometry d).radius :=
    hc.symm ▸ q.property.2
  exact (actualPuncturePushAmbient_eq_self d 1 _ hp).trans hc

private theorem outer_boundary (d : ImmersedDisk K) (q : PuncturedSpace d)
    (hq : ‖q.val‖ = 1) : (𝓡∂ 4).IsBoundaryPoint q := by
  apply (oldShell_boundary_iff d q).mpr
  change q.val ∈ frontier (ambientPuncturedBall
    (punctureGeometry d).chart (punctureGeometry d).radius)
  rw [frontier_ambientPuncturedBall (punctureGeometry d).chart
    (punctureGeometry d).smooth.continuous (punctureGeometry d).radius_pos
    (punctureGeometry d).chart_ball (punctureGeometry d).target]
  exact Or.inl (mem_sphere_zero_iff_norm.mpr hq)

private theorem inner_boundary (d : ImmersedDisk K) (q : PuncturedSpace d)
    (hq : q.val ∈ coordinateSphere (punctureGeometry d).chart
      (punctureGeometry d).radius) : (𝓡∂ 4).IsBoundaryPoint q := by
  apply (oldShell_boundary_iff d q).mpr
  change q.val ∈ frontier (ambientPuncturedBall
    (punctureGeometry d).chart (punctureGeometry d).radius)
  rw [frontier_ambientPuncturedBall (punctureGeometry d).chart
    (punctureGeometry d).smooth.continuous (punctureGeometry d).radius_pos
    (punctureGeometry d).chart_ball (punctureGeometry d).target]
  exact Or.inr hq

/-- The two actual components of the excised open pair go to the two actual
intrinsic boundary components, with no boundary identification input. -/
theorem actualEuclideanShellProjection_pair_mapsTo (d : ImmersedDisk K) :
    MapsTo (actualEuclideanShellProjection d)
      (subspaceIntersection (actualOpenShellPair d) (ActualEuclideanPunctureComplement d))
      ((𝓡∂ 4).boundary (PuncturedSpace d)) := by
  intro v hv
  change v.val ∈ actualOpenShellPair d at hv
  rcases hv with hv | hv
  · have hn : 1 ≤ ‖v.val‖ := le_of_lt (lt_of_not_ge
      (show ¬ ‖v.val‖ ≤ 1 from fun h => hv (mem_closedBall_zero_iff.mpr h)))
    have hc : ‖(actualPuncturedFourBallClip d v).val.val‖ = 1 :=
      actualFourBallClipValue_norm_of_one_le v.val hn
    have hnot : (actualPuncturedFourBallClip d v).val.val ∉
        coordinateBall (punctureGeometry d).chart (punctureGeometry d).radius := by
      intro h
      have hlt := mem_ball_zero_iff.mp
        ((punctureGeometry d).target (actualCoordinateBall_subset_target d h))
      rw [hc] at hlt
      exact lt_irrefl _ hlt
    apply outer_boundary
    change ‖actualPuncturePushAmbient d 1 (actualPuncturedFourBallClip d v)‖ = 1
    rw [actualPuncturePushAmbient_eq_self d 1 _ hnot]
    exact hc
  · have hn : ‖v.val‖ < 1 := mem_ball_zero_iff.mp
      ((punctureGeometry d).target (actualCoordinateBall_subset_target d hv))
    have hc : (actualPuncturedFourBallClip d v).val.val = v.val :=
      actualFourBallClipValue_of_norm_le_one v.val hn.le
    have hp : (actualPuncturedFourBallClip d v).val.val ∈
        coordinateBall (punctureGeometry d).chart (punctureGeometry d).radius :=
      hc.symm ▸ hv
    let u := (punctureGeometry d).chart.symm (actualPuncturedFourBallClip d v).val.val
    have hub : ‖u‖ ≤ (punctureGeometry d).radius :=
      (mem_ball_zero_iff.mp (actualInverseCoordinates_ball d _ hp)).le
    have hun : u ≠ 0 := actualInverseCoordinates_nonzero d _
      (actualCoordinateBall_subset_target d hp)
    apply inner_boundary
    refine ⟨actualPushCoordinates (punctureGeometry d).radius 1 u, ?_, ?_⟩
    · apply mem_sphere_zero_iff_norm.mpr
      rw [actualPushCoordinates_norm 1 u hun hub]
      simp [actualPushRadius]
    · change (punctureGeometry d).chart
        (actualPushCoordinates (punctureGeometry d).radius 1 u) =
          actualPuncturePushAmbient d 1 (actualPuncturedFourBallClip d v)
      rw [actualPuncturePushAmbient, if_pos hp]

theorem actualEuclideanShellProjection_value_of_not_mem_pair (d : ImmersedDisk K)
    (v : ActualEuclideanPunctureComplement d) (hv : v.val ∉ actualOpenShellPair d) :
    (actualEuclideanShellProjection d v).val = v.val := by
  have hball : v.val ∈ closedBall (0 : E4) 1 := by
    by_contra h
    exact hv (Or.inl h)
  have hnot : v.val ∉ coordinateBall (punctureGeometry d).chart
      (punctureGeometry d).radius := fun h => hv (Or.inr h)
  have hc : (actualPuncturedFourBallClip d v).val.val = v.val :=
    actualFourBallClipValue_of_norm_le_one v.val (mem_closedBall_zero_iff.mp hball)
  exact (actualPuncturePushAmbient_eq_self d 1 _ (hc.symm ▸ hnot)).trans hc

/-- Every original intrinsic interior point has exactly its original physical
point as preimage; clipping/push do not create extra interior preimages. -/
theorem actualEuclideanShellProjection_interior_preimage (d : ImmersedDisk K)
    (q : PuncturedSpace d) (hq : (𝓡∂ 4).IsInteriorPoint q)
    (v : ActualEuclideanPunctureComplement d)
    (hv : actualEuclideanShellProjection d v = q) : v.val = q.val := by
  by_cases hpair : v.val ∈ actualOpenShellPair d
  · have hb := actualEuclideanShellProjection_pair_mapsTo d
      (show v ∈ subspaceIntersection (actualOpenShellPair d)
        (ActualEuclideanPunctureComplement d) from hpair)
    rw [hv] at hb
    exact (((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint q).mp hq hb).elim
  · exact (actualEuclideanShellProjection_value_of_not_mem_pair d v hpair).symm.trans
      (congrArg Subtype.val hv)

/-- All degrees: the forward map of this isomorphism is the actual inclusion
of the unchanged punctured Euclidean space into the unchanged open pair. -/
def actualShellOpenExcisionIso (n : ℕ) (d : ImmersedDisk K) :
    integralRelativeHomology n
      (subspaceIntersection (actualOpenShellPair d) (ActualEuclideanPunctureComplement d)) ≅
      integralRelativeHomology n (actualOpenShellPair d) :=
  integralRelativeOpenExcisionIso n (actualOpenShellPair d) (ActualEuclideanPunctureComplement d)
    (actualOpenShellPair_isOpen d) (actualEuclideanPunctureComplement_isOpen d)
    (actualOpenShellPair_cover d)

/-- A concrete map supplying the future shell class. The closed unit ball,
puncture, excision and final intrinsic boundary are all the original ones. -/
def actualShellExcisionTransfer (n : ℕ) (d : ImmersedDisk K) :
    integralRelativeHomology n ((closedBall (0 : E4) 1)ᶜ) →ₗ[ℤ]
      integralRelativeHomology n ((𝓡∂ 4).boundary (PuncturedSpace d)) :=
  (integralRelativeHomologyMap n (actualEuclideanShellProjection d)
    (actualEuclideanShellProjection_pair_mapsTo d)).comp
    ((actualShellOpenExcisionIso n d).inv.hom.comp
      (integralRelativeHomologyMap n (ContinuousMap.id E4)
        (show MapsTo (ContinuousMap.id E4) (closedBall (0 : E4) 1)ᶜ
          (actualOpenShellPair d) from fun _ h => Or.inl h)))

end KnotHolonomy.ContractRevision20261027.NativeActualShellClipping
end
end AmbientFundamentalExactBody04

section AmbientFundamentalExactBody05

/-!
Local behavior of the concrete original shell class transfer.

At EVERY original intrinsic interior point, the actual clipping/puncture-push
map has its unique original preimage and is literally the identity on an open
neighborhood. The original neighborhood-excision map therefore identifies its
induced local map with the original inclusion. Naturality of the SAME open
excision then computes the shell transfer at every such point.

No local degree, chosen fundamental class or orientation hypothesis is used.
This is an actual map identity for the concrete transfer already constructed;
the future original cube class can be substituted without a new premise.
UNEXECUTED, depending on the unexecuted clipping candidate until exact receipts
say otherwise. This is not an AmbientFundamentalCycle or Thom-Euler assertion.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Metric Manifold CategoryTheory ContinuousMap
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261027.NativeActualPuncturePointHomology
open KnotHolonomy.ContractRevision20261027.NativeActualShellClipping

namespace KnotHolonomy.ContractRevision20261027.NativeActualShellLocalTransfer

variable {K : Representative}

/-- The original open excision pair excludes every original intrinsic
interior point of the SAME shell. -/
theorem actualShellInterior_not_mem_openPair (d : ImmersedDisk K)
    (q : PuncturedSpace d) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    q.val ∉ actualOpenShellPair d := by
  intro h
  have hb := actualEuclideanShellProjection_pair_mapsTo d
    (show actualEuclideanShellInclusion d q ∈
      subspaceIntersection (actualOpenShellPair d) (ActualEuclideanPunctureComplement d) from h)
  rw [actualEuclideanShellProjection_inclusion] at hb
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint q).mp hq hb

private theorem openPair_to_point (d : ImmersedDisk K)
    (q : PuncturedSpace d) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    actualOpenShellPair d ⊆ ({q.val}ᶜ : Set E4) := by
  intro v hv he
  exact actualShellInterior_not_mem_openPair d q hq (he ▸ hv)

/-- The literal physical inclusion is a map from the original intrinsic
boundary pair to the original Euclidean point complement. -/
theorem actualShellBoundary_to_EuclideanPoint (d : ImmersedDisk K)
    (q : PuncturedSpace d) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    MapsTo (singularSubspaceInclusion (PuncturedSpace d))
      ((𝓡∂ 4).boundary (PuncturedSpace d)) ({q.val}ᶜ : Set E4) := by
  intro v hv he
  have heq : v = q := Subtype.ext he
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint q).mp hq (heq ▸ hv)

private theorem shell_point_inclusion (d : ImmersedDisk K) (q : PuncturedSpace d) :
    MapsTo (singularSubspaceInclusion (PuncturedSpace d))
      ({q}ᶜ : Set (PuncturedSpace d)) ({q.val}ᶜ : Set E4) :=
  fun _ hv he => hv (Subtype.ext he)

private theorem punctured_point_inclusion (d : ImmersedDisk K) (q : PuncturedSpace d) :
    MapsTo (singularSubspaceInclusion (ActualEuclideanPunctureComplement d))
      ({actualEuclideanShellInclusion d q}ᶜ : Set (ActualEuclideanPunctureComplement d))
      ({q.val}ᶜ : Set E4) :=
  fun _ hv he => hv (Subtype.ext he)

private theorem projection_point_mapsTo (d : ImmersedDisk K)
    (q : PuncturedSpace d) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    MapsTo (actualEuclideanShellProjection d)
      ({actualEuclideanShellInclusion d q}ᶜ : Set (ActualEuclideanPunctureComplement d))
      ({q}ᶜ : Set (PuncturedSpace d)) := by
  intro v hv he
  apply hv
  apply Subtype.ext
  exact actualEuclideanShellProjection_interior_preimage d q hq v he

private theorem excised_pair_to_point (d : ImmersedDisk K)
    (q : PuncturedSpace d) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    subspaceIntersection (actualOpenShellPair d) (ActualEuclideanPunctureComplement d) ⊆
      ({actualEuclideanShellInclusion d q}ᶜ : Set (ActualEuclideanPunctureComplement d)) := by
  intro v hv he
  apply actualShellInterior_not_mem_openPair d q hq
  exact (congrArg Subtype.val he) ▸ hv

/-- The actual projection's local map is exactly the original inclusion's
map, in ALL degrees, at EVERY original intrinsic interior point. -/
theorem actualEuclideanShellProjection_local_map (n : ℕ) (d : ImmersedDisk K)
    (q : PuncturedSpace d) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    (integralRelativeHomologyMap n (singularSubspaceInclusion (PuncturedSpace d))
      (shell_point_inclusion d q)).comp
      (integralRelativeHomologyMap n (actualEuclideanShellProjection d)
        (projection_point_mapsTo d q hq)) =
    integralRelativeHomologyMap n
      (singularSubspaceInclusion (ActualEuclideanPunctureComplement d))
      (punctured_point_inclusion d q) := by
  rw [← integralRelativeHomologyMap_comp]
  let U : Set (ActualEuclideanPunctureComplement d) :=
    {v | v.val ∈ interior (PuncturedSpace d)}
  have hU : IsOpen U := isOpen_interior.preimage continuous_subtype_val
  have hqU : actualEuclideanShellInclusion d q ∈ U :=
    (oldShell_interior_iff d q).mp hq
  refine integralRelativeHomologyMap_eq_of_eqOn_neighborhood n _ _
    (actualEuclideanShellInclusion d q) q.val _ _ U hU hqU ?_
  intro v hv
  let z : PuncturedSpace d := ⟨v.val, interior_subset hv⟩
  have hz : actualEuclideanShellInclusion d z = v := Subtype.ext rfl
  change (actualEuclideanShellProjection d v).val = v.val
  rw [← hz, actualEuclideanShellProjection_inclusion]
  rfl

/-- The concrete shell transfer has exactly the original Euclidean local
restriction at every original intrinsic interior point. It is this actual map,
not an assumed isomorphism or degree, that supplies future class normalization. -/
theorem actualShellExcisionTransfer_local_map (n : ℕ) (d : ImmersedDisk K)
    (q : PuncturedSpace d) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    (integralRelativeHomologyMap n (singularSubspaceInclusion (PuncturedSpace d))
      (actualShellBoundary_to_EuclideanPoint d q hq)).comp (actualShellExcisionTransfer n d) =
    integralRelativeHomologyMap n (ContinuousMap.id E4)
      (show (closedBall (0 : E4) 1)ᶜ ⊆ ({q.val}ᶜ : Set E4) from
        fun _ hv he => hv (he.symm ▸ q.property.1)) := by
  let J := actualShellOpenExcisionIso n d
  let R := integralRelativeHomologyMap n (ContinuousMap.id (ActualEuclideanPunctureComplement d))
    (excised_pair_to_point d q hq)
  let L := integralRelativeHomologyMap n (singularSubspaceInclusion (PuncturedSpace d))
    (actualShellBoundary_to_EuclideanPoint d q hq)
  let P := integralRelativeHomologyMap n (actualEuclideanShellProjection d)
    (actualEuclideanShellProjection_pair_mapsTo d)
  let C := integralRelativeHomologyMap n (ContinuousMap.id E4)
    (show (closedBall (0 : E4) 1)ᶜ ⊆ actualOpenShellPair d from fun _ h => Or.inl h)
  let T := integralRelativeHomologyMap n (ContinuousMap.id E4) (openPair_to_point d q hq)
  have hleft : L.comp P =
      ((integralRelativeHomologyMap n (singularSubspaceInclusion (PuncturedSpace d))
        (shell_point_inclusion d q)).comp
        (integralRelativeHomologyMap n (actualEuclideanShellProjection d)
          (projection_point_mapsTo d q hq))).comp R := by
    dsimp only [L, P, R]
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp,
      ← integralRelativeHomologyMap_comp]
    rfl
  have hright : (integralRelativeHomologyMap n
      (singularSubspaceInclusion (ActualEuclideanPunctureComplement d))
      (punctured_point_inclusion d q)).comp R = T.comp J.hom.hom := by
    change (integralRelativeHomologyMap n
      (singularSubspaceInclusion (ActualEuclideanPunctureComplement d))
      (punctured_point_inclusion d q)).comp
      (integralRelativeHomologyMap n (ContinuousMap.id (ActualEuclideanPunctureComplement d))
        (excised_pair_to_point d q hq)) =
      (integralRelativeHomologyMap n (ContinuousMap.id E4) (openPair_to_point d q hq)).comp
        (integralRelativeHomologyMap n
          (singularSubspaceInclusion (ActualEuclideanPunctureComplement d))
          (subspaceIntersection_mapsTo (actualOpenShellPair d) (ActualEuclideanPunctureComplement d)))
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    rfl
  have hsquare : L.comp P = T.comp J.hom.hom :=
    hleft.trans ((congrArg (fun f => f.comp R)
      (actualEuclideanShellProjection_local_map n d q hq)).trans hright)
  apply LinearMap.ext
  intro a
  have h := LinearMap.congr_fun hsquare (J.inv.hom (C a))
  have hJ : J.hom.hom (J.inv.hom (C a)) = C a :=
    congrArg (fun f => f.hom (C a)) J.inv_hom_id
  change L (P (J.inv.hom (C a))) = T (J.hom.hom (J.inv.hom (C a))) at h
  rw [hJ] at h
  change L (P (J.inv.hom (C a))) = _
  rw [h]
  change (T.comp C) a = _
  dsimp only [T, C]
  rw [← integralRelativeHomologyMap_comp]
  rfl

end KnotHolonomy.ContractRevision20261027.NativeActualShellLocalTransfer
end
end AmbientFundamentalExactBody05

section AmbientFundamentalExactBody06

/-!
An actual relative four-class and actual original ambient four-chain.

The normalization is the SAME original 24-permutation signed four-cube. Its
actual boundary support supplies the local class. The original closed-ball
local-homology theorem supplies the closed-ball relative class, and the
concrete original open-excision/clipping/puncture-push construction supplies
the shell class with all original interior Euclidean local normalizations.
The actual intrinsic-boundary blowdown H4 equivalence then lifts this class
to the same GlobalBlowup. Surjectivity of the original cycle class and chain
cokernel projection supply an actual singular four-chain supported on the
original boundary under its differential.

No fundamental cycle, homology rank, local-degree or orientation conclusion
is an input. The remaining AmbientFundamentalCycle obligation is the exact
comparison of this SAME chain with every original signed ambient chart cube,
including the original orientation coefficient at every interior point.
That comparison, PD, cap/Q, Euler and signature are NOT asserted here.
UNEXECUTED; every new SOURCE dependency must pass before first execution.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Metric Manifold CategoryTheory ContinuousMap Module
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open KnotHolonomy.ContractRevision20261027.NativeActualShellClipping
open KnotHolonomy.ContractRevision20261027.NativeActualShellLocalTransfer
open KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass

variable {K : Representative}

/-- The original generic projection criterion is reused from its single
qualified owner; only its degree-four cycle is instantiated here. -/
private def relativeFourCycle {X : Type} [TopologicalSpace X]
    (A : Set X) (c : Chain 4 X)
    (hc : SupportedIn 3 A ((integralSingularChains X).d 4 3 c)) :
    LinearMap.ker ((integralRelativeChains A).sc 4).g.hom := by
  refine ⟨(integralRelativeChainSequence A).g.f 4 c, ?_⟩
  change (integralRelativeChains A).d 4 ((ComplexShape.down ℕ).next 4)
    ((integralRelativeChainSequence A).g.f 4 c) = 0
  rw [ChainComplex.next_nat_succ 3]
  have h := congrArg (fun k : (integralSingularChains X).X 4 ⟶
      (integralRelativeChains A).X 3 => k c)
    ((integralRelativeChainSequence A).g.comm 4 3)
  change (integralRelativeChains A).d 4 3
      ((integralRelativeChainSequence A).g.f 4 c) =
    (integralRelativeChainSequence A).g.f 3 ((integralSingularChains X).d 4 3 c) at h
  exact h.trans ((originalRelativeProjection_eq_zero_iff 3 A _).mpr hc)

/-- Public alias of the SAME already constructed projected four-cycle.
This exposes its existing value for the actual five-chain comparison; it
introduces no alternate chain, quotient, support proof or assumption. -/
abbrev originalRelativeFourCycle {X : Type} [TopologicalSpace X]
    (A : Set X) (c : Chain 4 X)
    (hc : SupportedIn 3 A ((integralSingularChains X).d 4 3 c)) :
    LinearMap.ker ((integralRelativeChains A).sc 4).g.hom :=
  relativeFourCycle A c hc

/-- The original class of that SAME projected cycle. -/
def originalRelativeFourClass {X : Type} [TopologicalSpace X]
    (A : Set X) (c : Chain 4 X)
    (hc : SupportedIn 3 A ((integralSingularChains X).d 4 3 c)) :
    integralRelativeHomology 4 A :=
  moduleHomologyClass ((integralRelativeChains A).sc 4)
    (originalRelativeFourCycle A c hc)

/-- The actual 24 original simplices and their original integer signs. -/
def actualOriginalCubeFourRelativeCycle :
    LinearMap.ker ((integralRelativeChains ({0}ᶜ : Set E4)).sc 4).g.hom :=
  relativeFourCycle ({0}ᶜ : Set E4) (cubeChain 4 originalAmbientCubeSimplex)
    originalAmbientCubeChain_boundary_supported

def actualOriginalCubeFourLocalClass : integralLocalHomology 4 (0 : E4) :=
  moduleHomologyClass ((integralRelativeChains ({0}ᶜ : Set E4)).sc 4)
    actualOriginalCubeFourRelativeCycle

private theorem normalize_to_zero (p : E4) :
    MapsTo (Homeomorph.addRight ((0 : E4) - p)) ({p}ᶜ : Set E4) ({0}ᶜ : Set E4) := by
  intro v hv he
  apply hv
  apply sub_eq_zero.mp
  change v + (0 - p) = 0 at he
  simpa only [zero_sub, sub_eq_add_neg, zero_add] using he

/-- The original closed unit ball class, selected from the already proved
unique class theorem with the actual cube class supplied explicitly. -/
def actualOriginalUnitFourBallRelativeClass :
    integralRelativeHomology 4 ((closedBall (0 : E4) 1)ᶜ) :=
  Classical.choose (existsUnique_closedBall_class_with_normalized_local_maps
    4 (0 : E4) 1 (by norm_num) actualOriginalCubeFourLocalClass)

theorem actualOriginalUnitFourBallRelativeClass_local_normalization
    (p : E4) (hp : p ∈ closedBall (0 : E4) 1) :
    integralRelativeHomologyMap 4
      (toContinuousMap (Homeomorph.addRight ((0 : E4) - p))) (normalize_to_zero p)
      (integralRelativeHomologyMap 4 (ContinuousMap.id E4)
        (show (closedBall (0 : E4) 1)ᶜ ⊆ ({p}ᶜ : Set E4) from
          fun _ hv he => hv (he.symm ▸ hp)) actualOriginalUnitFourBallRelativeClass) =
      actualOriginalCubeFourLocalClass :=
  (Classical.choose_spec (existsUnique_closedBall_class_with_normalized_local_maps
    4 (0 : E4) 1 (by norm_num) actualOriginalCubeFourLocalClass)).1 p hp

/-- The SAME original puncture, with its actual center and radius, is used
by the concrete excision transfer; no replacement shell class is assumed. -/
def actualOriginalShellRelativeFourClass (d : ImmersedDisk K) :
    integralRelativeHomology 4 (OriginalShellBoundary d) :=
  actualShellExcisionTransfer 4 d actualOriginalUnitFourBallRelativeClass

/-- Every original intrinsic shell interior point has the original physical
Euclidean local normalization, with no restricted chart or point quantifier. -/
theorem actualOriginalShellRelativeFourClass_local_normalization
    (d : ImmersedDisk K) (q : PuncturedSpace d) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    integralRelativeHomologyMap 4
      (toContinuousMap (Homeomorph.addRight ((0 : E4) - q.val))) (normalize_to_zero q.val)
      (integralRelativeHomologyMap 4 (singularSubspaceInclusion (PuncturedSpace d))
        (actualShellBoundary_to_EuclideanPoint d q hq)
          (actualOriginalShellRelativeFourClass d)) = actualOriginalCubeFourLocalClass := by
  have h := LinearMap.congr_fun (actualShellExcisionTransfer_local_map 4 d q hq)
    actualOriginalUnitFourBallRelativeClass
  exact (congrArg (integralRelativeHomologyMap 4
    (toContinuousMap (Homeomorph.addRight ((0 : E4) - q.val))) (normalize_to_zero q.val)) h).trans
      (actualOriginalUnitFourBallRelativeClass_local_normalization q.val q.property.1)

/-- The actual class in the original intrinsic-boundary pair is obtained by
the already constructed literal blowdown equivalence, not a chosen rank map. -/
def actualOriginalAmbientRelativeFourClass (d : ImmersedDisk K) :
    integralRelativeHomology 4 (OriginalBoundary d) :=
  (actualGlobalBoundaryRelativeH4Equiv d).symm (actualOriginalShellRelativeFourClass d)

theorem actualOriginalAmbientRelativeFourClass_blowdown (d : ImmersedDisk K) :
    integralRelativeHomologyMap 4 (actualGlobalBlowdownToShellMap d)
      (actualGlobalBlowdown_intrinsicBoundary_mapsTo d)
        (actualOriginalAmbientRelativeFourClass d) = actualOriginalShellRelativeFourClass d :=
  (actualGlobalBoundaryRelativeH4Equiv d).apply_symm_apply _

/-- An ACTUAL singular four-chain representing this constructed class; the
support proof is supplied from the original quotient cycle condition. -/
theorem actualOriginalAmbientRelativeFourClass_has_representative (d : ImmersedDisk K) :
    ∃ (z : Chain 4 (GlobalBlowup d))
      (hz : SupportedIn 3 (OriginalBoundary d) ((integralSingularChains (GlobalBlowup d)).d 4 3 z)),
      moduleHomologyClass ((integralRelativeChains (OriginalBoundary d)).sc 4)
        (relativeFourCycle (OriginalBoundary d) z hz) = actualOriginalAmbientRelativeFourClass d := by
  obtain ⟨c, hc⟩ := moduleHomologyClass_surjective
    ((integralRelativeChains (OriginalBoundary d)).sc 4) (actualOriginalAmbientRelativeFourClass d)
  obtain ⟨z, hz⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion (OriginalBoundary d))) 4 c.val
  have hcycle : (integralRelativeChains (OriginalBoundary d)).d 4 3 c.val = 0 := by
    have h := c.property
    change (integralRelativeChains (OriginalBoundary d)).d 4
      ((ComplexShape.down ℕ).next 4) c.val = 0 at h
    rwa [ChainComplex.next_nat_succ 3] at h
  have hcomm := congrArg (fun k : (integralSingularChains (GlobalBlowup d)).X 4 ⟶
      (integralRelativeChains (OriginalBoundary d)).X 3 => k z)
    ((integralRelativeChainSequence (OriginalBoundary d)).g.comm 4 3)
  change (integralRelativeChains (OriginalBoundary d)).d 4 3
      ((integralRelativeChainSequence (OriginalBoundary d)).g.f 4 z) =
    (integralRelativeChainSequence (OriginalBoundary d)).g.f 3
      ((integralSingularChains (GlobalBlowup d)).d 4 3 z) at hcomm
  have hb : SupportedIn 3 (OriginalBoundary d)
      ((integralSingularChains (GlobalBlowup d)).d 4 3 z) := by
    apply (originalRelativeProjection_eq_zero_iff 3 (OriginalBoundary d) _).mp
    exact hcomm.symm.trans ((congrArg
      ((integralRelativeChains (OriginalBoundary d)).d 4 3) hz).trans hcycle)
  refine ⟨z, hb, ?_⟩
  have he : relativeFourCycle (OriginalBoundary d) z hb = c := Subtype.ext hz
  exact (congrArg (moduleHomologyClass ((integralRelativeChains (OriginalBoundary d)).sc 4)) he).trans hc

/-- One actual chain is chosen once, before every later point/chart comparison. -/
def actualOriginalAmbientBoundaryFourChain (d : ImmersedDisk K) : Chain 4 (GlobalBlowup d) :=
  Classical.choose (actualOriginalAmbientRelativeFourClass_has_representative d)

theorem actualOriginalAmbientBoundaryFourChain_boundary_supported (d : ImmersedDisk K) :
    SupportedIn 3 (OriginalBoundary d) ((integralSingularChains (GlobalBlowup d)).d 4 3
      (actualOriginalAmbientBoundaryFourChain d)) :=
  Classical.choose (Classical.choose_spec (actualOriginalAmbientRelativeFourClass_has_representative d))

theorem actualOriginalAmbientBoundaryFourChain_represents (d : ImmersedDisk K) :
    moduleHomologyClass ((integralRelativeChains (OriginalBoundary d)).sc 4)
      (relativeFourCycle (OriginalBoundary d) (actualOriginalAmbientBoundaryFourChain d)
        (actualOriginalAmbientBoundaryFourChain_boundary_supported d)) =
      actualOriginalAmbientRelativeFourClass d :=
  Classical.choose_spec (Classical.choose_spec (actualOriginalAmbientRelativeFourClass_has_representative d))

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
end
end AmbientFundamentalExactBody06

section AmbientFundamentalExactBody07

/-!
Ordinary Euclidean charts on the original intrinsic interior, obtained by
restricting the SAME original extended globalPieceChart to its open target
interior. Neither the topology nor the original atlas is replaced.

The forward and inverse values are literally the original extended chart
and inverse. Every original intrinsic interior point is covered. The ordinary
transitions are literally the original globalOrientationTransition; their
smoothness and weighted determinant positivity are supplied by the original
proved atlas. This permits use of the already qualified arbitrary-dimensional
local-homology derivative comparison without re-proving that theorem in 4D.

UNEXECUTED. These actual chart suppliers do not by themselves construct or
normalize a global fundamental chain, PD, Euler, cap/Q or signature.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts

variable {K : Representative}

/-- This is a restriction of the actual extended chart, on the original
GlobalBlowup carrier and topology, with its literal original inverse. -/
def actualOriginalAmbientInteriorChart (d : ImmersedDisk K) (a : GlobalBlowupPieces d) :
    OpenPartialHomeomorph (GlobalBlowup d) E4 where
  toFun := (globalPieceChart d a).extend (𝓡∂ 4)
  invFun := ((globalPieceChart d a).extend (𝓡∂ 4)).symm
  source := ((globalPieceChart d a).extend (𝓡∂ 4)).source ∩
    ((globalPieceChart d a).extend (𝓡∂ 4)) ⁻¹'
      interior ((globalPieceChart d a).extend (𝓡∂ 4)).target
  target := interior ((globalPieceChart d a).extend (𝓡∂ 4)).target
  map_source' _ h := h.2
  map_target' v hv := by
    refine ⟨((globalPieceChart d a).extend (𝓡∂ 4)).map_target (interior_subset hv), ?_⟩
    change ((globalPieceChart d a).extend (𝓡∂ 4))
      (((globalPieceChart d a).extend (𝓡∂ 4)).symm v) ∈
        interior ((globalPieceChart d a).extend (𝓡∂ 4)).target
    rwa [((globalPieceChart d a).extend (𝓡∂ 4)).right_inv (interior_subset hv)]
  left_inv' _ h := ((globalPieceChart d a).extend (𝓡∂ 4)).left_inv h.1
  right_inv' _ h := ((globalPieceChart d a).extend (𝓡∂ 4)).right_inv (interior_subset h)
  open_source := (globalPieceChart d a).isOpen_extend_preimage' isOpen_interior
  open_target := isOpen_interior
  continuousOn_toFun := (globalPieceChart d a).continuousOn_extend.mono inter_subset_left
  continuousOn_invFun := (globalPieceChart d a).continuousOn_extend_symm.mono interior_subset

@[simp] theorem actualOriginalAmbientInteriorChart_apply
    (d : ImmersedDisk K) (a : GlobalBlowupPieces d) (q : GlobalBlowup d) :
    actualOriginalAmbientInteriorChart d a q = ((globalPieceChart d a).extend (𝓡∂ 4)) q := rfl

@[simp] theorem actualOriginalAmbientInteriorChart_symm_apply
    (d : ImmersedDisk K) (a : GlobalBlowupPieces d) (v : E4) :
    (actualOriginalAmbientInteriorChart d a).symm v =
      ((globalPieceChart d a).extend (𝓡∂ 4)).symm v := rfl

@[simp] theorem actualOriginalAmbientInteriorChart_target
    (d : ImmersedDisk K) (a : GlobalBlowupPieces d) :
    (actualOriginalAmbientInteriorChart d a).target =
      interior ((globalPieceChart d a).extend (𝓡∂ 4)).target := rfl

/-- The restriction excludes exactly the original intrinsic boundary,
without shrinking the original interior part of this chart. -/
theorem actualOriginalAmbientInteriorChart_source
    (d : ImmersedDisk K) (a : GlobalBlowupPieces d) :
    (actualOriginalAmbientInteriorChart d a).source =
      (globalPieceChart d a).source ∩ (𝓡∂ 4).interior (GlobalBlowup d) := by
  ext q
  change (q ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).source ∧
    ((globalPieceChart d a).extend (𝓡∂ 4)) q ∈
      interior ((globalPieceChart d a).extend (𝓡∂ 4)).target) ↔
    (q ∈ (globalPieceChart d a).source ∧ (𝓡∂ 4).IsInteriorPoint q)
  rw [OpenPartialHomeomorph.extend_source]
  constructor
  · rintro ⟨hq, hi⟩
    exact ⟨hq, ((𝓡∂ 4).isInteriorPoint_iff_of_mem_atlas
      (n := ∞) (by simp) (show globalPieceChart d a ∈
        atlas (EuclideanHalfSpace 4) (GlobalBlowup d) from ⟨a, rfl⟩) hq).mpr hi⟩
  · rintro ⟨hq, hi⟩
    exact ⟨hq, ((𝓡∂ 4).isInteriorPoint_iff_of_mem_atlas
      (n := ∞) (by simp) (show globalPieceChart d a ∈
        atlas (EuclideanHalfSpace 4) (GlobalBlowup d) from ⟨a, rfl⟩) hq).mp hi⟩

theorem actualOriginalAmbientInteriorChart_mem_source
    (d : ImmersedDisk K) (a : GlobalBlowupPieces d) (q : GlobalBlowup d)
    (ha : q ∈ (globalPieceChart d a).source) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    q ∈ (actualOriginalAmbientInteriorChart d a).source := by
  rw [actualOriginalAmbientInteriorChart_source]
  exact ⟨ha, hq⟩

theorem actualOriginalAmbientInteriorCharts_cover (d : ImmersedDisk K)
    (q : GlobalBlowup d) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    ∃ a : GlobalBlowupPieces d, q ∈ (actualOriginalAmbientInteriorChart d a).source := by
  obtain ⟨a, ha⟩ := (actual_global_oriented_atlas d).1 q
  exact ⟨a, actualOriginalAmbientInteriorChart_mem_source d a q ha hq⟩

/-- The ordinary transition uses exactly the original coordinate function. -/
theorem actualOriginalAmbientInteriorTransition_apply
    (d : ImmersedDisk K) (a b : GlobalBlowupPieces d) (v : E4) :
    ((actualOriginalAmbientInteriorChart d a).symm.trans
      (actualOriginalAmbientInteriorChart d b)) v =
      globalOrientationTransition d a b v := rfl

private theorem interior_transition_extended_source
    (d : ImmersedDisk K) (a b : GlobalBlowupPieces d) :
    ((actualOriginalAmbientInteriorChart d a).symm.trans
      (actualOriginalAmbientInteriorChart d b)).source ⊆
      ((𝓡∂ 4).extendCoordChange (globalPieceChart d a) (globalPieceChart d b)).source := by
  intro v hv
  exact ⟨interior_subset hv.1, hv.2.1⟩

/-- Existing original C-infinity compatibility supplies differentiability
on every actual ordinary interior overlap. -/
theorem actualOriginalAmbientInteriorTransition_differentiableAt
    (d : ImmersedDisk K) (a b : GlobalBlowupPieces d) (v : E4)
    (hv : v ∈ ((actualOriginalAmbientInteriorChart d a).symm.trans
      (actualOriginalAmbientInteriorChart d b)).source) :
    DifferentiableAt ℝ ((actualOriginalAmbientInteriorChart d a).symm.trans
      (actualOriginalAmbientInteriorChart d b)) v := by
  have h := (𝓡∂ 4).contDiffOn_extendCoordChange
    (n := ∞) (IsManifold.subset_maximalAtlas
      (show globalPieceChart d a ∈ atlas (EuclideanHalfSpace 4) (GlobalBlowup d) from ⟨a, rfl⟩))
    (IsManifold.subset_maximalAtlas
      (show globalPieceChart d b ∈ atlas (EuclideanHalfSpace 4) (GlobalBlowup d) from ⟨b, rfl⟩))
  exact ((h.mono (interior_transition_extended_source d a b)).contDiffAt
    (((actualOriginalAmbientInteriorChart d a).symm.trans
      (actualOriginalAmbientInteriorChart d b)).open_source.mem_nhds hv)).differentiableAt (by simp)

/-- On the actual open interior target the original within-derivative is
the ordinary derivative; the original two coefficient signs are retained. -/
theorem actualOriginalAmbientInteriorTransition_weighted_positive
    (d : ImmersedDisk K) (a b : GlobalBlowupPieces d) (v : E4)
    (hv : v ∈ ((actualOriginalAmbientInteriorChart d a).symm.trans
      (actualOriginalAmbientInteriorChart d b)).source) :
    0 < globalOrientationCoefficient d a v *
      globalOrientationCoefficient d b
        (((actualOriginalAmbientInteriorChart d a).symm.trans
          (actualOriginalAmbientInteriorChart d b)) v) *
      LinearMap.det (fderiv ℝ ((actualOriginalAmbientInteriorChart d a).symm.trans
        (actualOriginalAmbientInteriorChart d b)) v).toLinearMap := by
  have ht : v ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target := interior_subset hv.1
  have hta : (𝓡∂ 4).symm v ∈ (globalPieceChart d a).target ∧
      v ∈ range (𝓡∂ 4) := by
    rwa [OpenPartialHomeomorph.extend_target] at ht
  have htb : (globalPieceChart d a).symm ((𝓡∂ 4).symm v) ∈
      (globalPieceChart d b).source := by
    have h := hv.2.1
    rwa [OpenPartialHomeomorph.extend_source] at h
  have hdom : v ∈ globalOrientationTransitionDomain d a b := ⟨⟨hta.1, htb⟩, hta.2⟩
  have hnhds : range (𝓡∂ 4) ∈ 𝓝 v := mem_interior_iff_mem_nhds.mp
    ((globalPieceChart d a).interior_extend_target_subset_interior_range hv.1)
  have h := globalOrientation_transition_positive d a b hdom
  rw [fderivWithin_of_mem_nhds hnhds] at h
  exact h

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
end
end AmbientFundamentalExactBody07

section AmbientFundamentalExactBody08

/-!
The literal physical blowdown in EVERY original extended global-piece chart.

On the old exterior this is the original ambient inverse chart. On each
original local site it is the existing selectedNormalizedBlowdown, including
the actual original site normalizer and its negative-site conjugation. Its
literal value, smoothness and weighted determinant sign are supplied from the
original already proved geometry, without computing those Jacobians again.

The sign is compared with the SAME globalOrientationCoefficient occurring in
the original AmbientFundamentalCycle contract. At every actual regular point
the derivative is invertible. No orientation or regularity premise replaces
the actual data; regularity is the original explicit globalRegularSource
condition for this intermediate local comparison only. UNEXECUTED.
No local homology normalization or global fundamental cycle is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientBlowdownCoordinates

variable {K : Representative}

/-- A named literal smooth formula for the original physical blowdown in
the SAME original extended chart; it does not change the chart or its inverse. -/
def actualOriginalAmbientChartBlowdown (d : ImmersedDisk K) :
    GlobalBlowupPieces d → E4 → E4
  | .inl a => (oldShellAmbientChartAt d a.val).ambient.symm
  | .inr ⟨y, x⟩ => selectedNormalizedBlowdown d y x

@[simp] theorem actualOriginalAmbientChartBlowdown_exterior (d : ImmersedDisk K)
    (a : globalExteriorOpen d) (v : E4) :
    actualOriginalAmbientChartBlowdown d (.inl a) v =
      (oldShellAmbientChartAt d a.val).ambient.symm v := rfl

@[simp] theorem actualOriginalAmbientChartBlowdown_local (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (x : globalLocalOpen d y) (v : E4) :
    actualOriginalAmbientChartBlowdown d (.inr ⟨y, x⟩) v =
      selectedNormalizedBlowdown d y x v := rfl

/-- The formula agrees with the literal original inverse at EVERY point of
its original extended target, not only on an auxiliary overlap. -/
theorem actualOriginalAmbientChartBlowdown_inverse_value (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) (v : E4)
    (hv : v ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target) :
    globalBlowdown d (((globalPieceChart d a).extend (𝓡∂ 4)).symm v) =
      actualOriginalAmbientChartBlowdown d a v := by
  have ht : (𝓡∂ 4).symm v ∈ (globalPieceChart d a).target ∧
      v ∈ range (𝓡∂ 4) := by
    rwa [OpenPartialHomeomorph.extend_target] at hv
  cases a with
  | inl a =>
    have hta : (𝓡∂ 4).symm v ∈ (chartAt (EuclideanHalfSpace 4) a).target := ht.1
    have hfull : (𝓡∂ 4).symm v ∈ (chartAt (EuclideanHalfSpace 4) a.val).target :=
      (chartAt (EuclideanHalfSpace 4) a.val).subtypeRestr_target_subset ⟨a⟩ hta
    change (((chartAt (EuclideanHalfSpace 4) a).symm ((𝓡∂ 4).symm v)).val : E4) =
      (oldShellAmbientChartAt d a.val).ambient.symm v
    rw [open_halfspace_chart_inverse_val a ((𝓡∂ 4).symm v) hta]
    have hi := halfspaceChart_symm_val a.val (oldShellAmbientChartAt d a.val).ambient
      (oldShellAmbientChartAt d a.val).cut hfull
    exact hi.trans (congrArg (oldShellAmbientChartAt d a.val).ambient.symm
      ((𝓡∂ 4).right_inv ht.2))
  | inr a =>
    obtain ⟨y, x⟩ := a
    change normalizedSiteChart (disjointDoublePointSites d y)
      (realBlowdown (((chartAt (EuclideanHalfSpace 4) x).symm ((𝓡∂ 4).symm v)).val)) =
      normalizedSiteChart (disjointDoublePointSites d y) (selectedLocalPhysicalBlowdown x.val v)
    exact congrArg (normalizedSiteChart (disjointDoublePointSites d y))
      (selectedLocalPhysicalBlowdown_actual_piece d y x v ht.1 ht.2)

theorem actualOriginalAmbientChartBlowdown_at_source (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) (q : GlobalBlowup d)
    (hq : q ∈ (globalPieceChart d a).source) :
    actualOriginalAmbientChartBlowdown d a (((globalPieceChart d a).extend (𝓡∂ 4)) q) =
      globalBlowdown d q := by
  have hqe : q ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).source := by
    rwa [OpenPartialHomeomorph.extend_source]
  have h := actualOriginalAmbientChartBlowdown_inverse_value d a _
    (((globalPieceChart d a).extend (𝓡∂ 4)).map_source hqe)
  rw [((globalPieceChart d a).extend (𝓡∂ 4)).left_inv hqe] at h
  exact h.symm

/-- Original smooth formulas supply actual smoothness on the original full
target. Ordinary interior differentiability follows without a boundary clamp. -/
theorem actualOriginalAmbientChartBlowdown_smoothOn (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) :
    ContDiffOn ℝ ∞ (actualOriginalAmbientChartBlowdown d a)
      ((globalPieceChart d a).extend (𝓡∂ 4)).target := by
  cases a with
  | inl a =>
    exact (oldShellAmbientChartAt d a.val).smooth_symm.mono
      (globalExteriorChart_extended_target_subset d a)
  | inr a =>
    obtain ⟨y, x⟩ := a
    exact (selectedNormalizedBlowdown_smooth d y x).contDiffOn

private theorem actual_local_regular_data (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (x : globalLocalOpen d y) (v : E4)
    (hv : v ∈ ((globalPieceChart d (.inr ⟨y, x⟩)).extend (𝓡∂ 4)).target)
    (hr : ((globalPieceChart d (.inr ⟨y, x⟩)).extend (𝓡∂ 4)).symm v ∈
      globalRegularSource d) :
    selectedLocalPhysicalBlowdown x.val v ≠ 0 ∧
      selectedLocalPhysicalBlowdown x.val v ∈
        (normalizedSiteChart (disjointDoublePointSites d y)).source := by
  have ht : (𝓡∂ 4).symm v ∈ (chartAt (EuclideanHalfSpace 4) x).target ∧
      v ∈ range (𝓡∂ 4) := by
    rwa [OpenPartialHomeomorph.extend_target] at hv
  let z : globalLocalOpen d y := (chartAt (EuclideanHalfSpace 4) x).symm ((𝓡∂ 4).symm v)
  have hzreg : globalLocalMap d ⟨y, z⟩ ∉ doubleImages d.map := hr
  have hzero := globalLocal_nonexceptional_off_double d ⟨y, z⟩ hzreg
  have hsource := globalLocal_real_mem_chart d y z
  have hphysical : realBlowdown z.val = selectedLocalPhysicalBlowdown x.val v :=
    selectedLocalPhysicalBlowdown_actual_piece d y x v ht.1 ht.2
  exact ⟨hphysical ▸ hzero, hphysical ▸ hsource⟩

/-- The actual blowdown coordinate determinant has EXACTLY the original
coefficient sign at every original regular point, including negative sites. -/
theorem actualOriginalAmbientChartBlowdown_weighted_positive (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) (v : E4)
    (hv : v ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target)
    (hr : ((globalPieceChart d a).extend (𝓡∂ 4)).symm v ∈ globalRegularSource d) :
    0 < globalOrientationCoefficient d a v *
      LinearMap.det (fderiv ℝ (actualOriginalAmbientChartBlowdown d a) v).toLinearMap := by
  cases a with
  | inl a =>
    change 0 < orientationDensity (oldShellAmbientChartAt d a.val) v *
      orientationDensity (oldShellAmbientChartAt d a.val) v
    exact mul_self_pos.mpr (orientationDensity_ne_zero _
      (globalExteriorChart_extended_target_subset d a hv))
  | inr a =>
    obtain ⟨y, x⟩ := a
    obtain ⟨hzero, hsource⟩ := actual_local_regular_data d y x v hv hr
    change 0 < 1 * LinearMap.det (fderiv ℝ (selectedNormalizedBlowdown d y x) v).toLinearMap
    rw [one_mul]
    exact selectedNormalizedBlowdown_jacobian_pos d y x v hzero hsource

theorem actualOriginalAmbientChartBlowdown_det_ne_zero (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) (v : E4)
    (hv : v ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target)
    (hr : ((globalPieceChart d a).extend (𝓡∂ 4)).symm v ∈ globalRegularSource d) :
    LinearMap.det (fderiv ℝ (actualOriginalAmbientChartBlowdown d a) v).toLinearMap ≠ 0 := by
  intro hz
  have h := actualOriginalAmbientChartBlowdown_weighted_positive d a v hv hr
  rw [hz, mul_zero] at h
  exact (lt_irrefl (0 : ℝ)) h

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientBlowdownCoordinates
end
end AmbientFundamentalExactBody08

section AmbientFundamentalExactBody09

/-!
Actual regular comparison points for the SAME constructed ambient four-class.

For every original interior chart and every point in its actual source, an
actual small closed coordinate ball is chosen inside that same chart and a
neighborhood with the SAME original orientation-coefficient sign. The actual
original boundary misses this ball. The already proved compact-chart square
and closed-ball translation identity show that the constructed relative
four-class has constant normalized local values there. Actual density then
supplies a regular point in the same ball, with the same original sign.

No regular-point normalization, local degree, fundamental class, orientation,
nonempty site set or connectedness assumption is added. This supplies the
actual comparison point and value equality needed to propagate a separately
proved regular normalization to EVERY original intrinsic interior point.
The regular normalization, signed cube comparison and actual five-chain are
still separate obligations. UNEXECUTED; no SOURCE/strict/adoption claim.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Metric Manifold CategoryTheory ContinuousMap
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRegularDensity

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison

variable {K : Representative}

private theorem chart_source_interior (d : ImmersedDisk K) (a : GlobalBlowupPieces d)
    {q : GlobalBlowup d} (hq : q ∈ (actualOriginalAmbientInteriorChart d a).source) :
    (𝓡∂ 4).IsInteriorPoint q := by
  rw [actualOriginalAmbientInteriorChart_source] at hq
  exact hq.2

private theorem boundary_to_point (d : ImmersedDisk K) (q : GlobalBlowup d)
    (hq : (𝓡∂ 4).IsInteriorPoint q) :
    OriginalBoundary d ⊆ ({q}ᶜ : Set (GlobalBlowup d)) := by
  intro x hx he
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint q).mp hq (he ▸ hx)

/-- The original relative class, restricted to the SAME original point. -/
def actualOriginalAmbientLocalFourClass (d : ImmersedDisk K) (q : GlobalBlowup d)
    (hq : (𝓡∂ 4).IsInteriorPoint q) : integralLocalHomology 4 q :=
  integralRelativeHomologyMap 4 (ContinuousMap.id (GlobalBlowup d))
    (boundary_to_point d q hq) (actualOriginalAmbientRelativeFourClass d)

private def zeroNormalization (v : E4) :
    integralLocalHomology 4 v →ₗ[ℤ] integralLocalHomology 4 (0 : E4) :=
  integralRelativeHomologyMap 4 (toContinuousMap (Homeomorph.subRight v))
    (show MapsTo (Homeomorph.subRight v) ({v}ᶜ : Set E4) ({0}ᶜ : Set E4) from
      fun _ hz => sub_ne_zero.mpr hz)

/-- The literal original chart and original coordinate translation normalize
the local value of the single already constructed global relative class. -/
def actualOriginalAmbientChartFourValue (d : ImmersedDisk K) (a : GlobalBlowupPieces d)
    (q : GlobalBlowup d) (hq : q ∈ (actualOriginalAmbientInteriorChart d a).source) :
    integralLocalHomology 4 (0 : E4) :=
  zeroNormalization ((actualOriginalAmbientInteriorChart d a) q)
    ((integralLocalHomologyOpenPartialHomeomorphIso 4
      (actualOriginalAmbientInteriorChart d a) q hq).hom.hom
        (actualOriginalAmbientLocalFourClass d q (chart_source_interior d a hq)))

private theorem center_translation_mapsTo (c y : E4) :
    MapsTo (Homeomorph.addRight (c - y)) ({y}ᶜ : Set E4) ({c}ᶜ : Set E4) := by
  intro z hz h
  apply hz
  apply (Homeomorph.addRight (c - y)).injective
  have hy : Homeomorph.addRight (c - y) y = c := by
    change y + (c - y) = c
    abel
  exact h.trans hy.symm

private theorem zeroNormalization_center_translation (c y : E4) :
    (zeroNormalization c).comp
      (integralRelativeHomologyMap 4 (toContinuousMap (Homeomorph.addRight (c - y)))
        (center_translation_mapsTo c y)) = zeroNormalization y := by
  unfold zeroNormalization
  rw [← integralRelativeHomologyMap_comp]
  have hf : (toContinuousMap (Homeomorph.subRight c)).comp
      (toContinuousMap (Homeomorph.addRight (c - y))) =
        toContinuousMap (Homeomorph.subRight y) := by
    apply ContinuousMap.ext
    intro z
    change z + (c - y) - c = z - y
    abel
  simp only [hf]

/-- Every original point has an ACTUAL regular comparison point in the SAME
original chart, with equal normalized values of the SAME constructed class
and with exactly the original coefficient sign preserved. -/
theorem actualOriginalAmbientChartFourValue_eq_regular
    (d : ImmersedDisk K) (a : GlobalBlowupPieces d) (q : GlobalBlowup d)
    (hq : q ∈ (actualOriginalAmbientInteriorChart d a).source) :
    ∃ (x : GlobalBlowup d) (hx : x ∈ (actualOriginalAmbientInteriorChart d a).source),
      x ∈ globalRegularSource d ∧
      actualOriginalAmbientChartFourValue d a q hq =
        actualOriginalAmbientChartFourValue d a x hx ∧
      (if 0 < globalOrientationCoefficient d a
        (((globalPieceChart d a).extend (𝓡∂ 4)) q) then (1 : ℤ) else -1) =
      (if 0 < globalOrientationCoefficient d a
        (((globalPieceChart d a).extend (𝓡∂ 4)) x) then (1 : ℤ) else -1) := by
  let e := actualOriginalAmbientInteriorChart d a
  have hqt : e q ∈ e.target := e.map_source hq
  have hc : ContinuousAt (globalOrientationCoefficient d a) (e q) :=
    (globalOrientationCoefficient_continuousOn d a).continuousAt
      (mem_interior_iff_mem_nhds.mp hqt)
  have hc0 : globalOrientationCoefficient d a (e q) ≠ 0 :=
    globalOrientationCoefficient_ne_zero d a (interior_subset hqt)
  have hsign : ∀ᶠ v in 𝓝 (e q),
      (0 < globalOrientationCoefficient d a v ↔
        0 < globalOrientationCoefficient d a (e q)) := by
    rcases lt_or_gt_of_ne hc0 with hn | hp
    · filter_upwards [hc.eventually (Iio_mem_nhds hn)] with v hv
      simp only [not_lt_of_ge hv.le, not_lt_of_ge hn.le]
    · filter_upwards [hc.eventually (Ioi_mem_nhds hp)] with v hv
      exact ⟨fun _ => hp, fun _ => hv⟩
  obtain ⟨r, hr, hballall⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (e.open_target.mem_nhds hqt) hsign)
  have hball : closedBall (e q) r ⊆ e.target := fun _ hv => (hballall hv).1
  let L : Set E4 := closedBall (e q) r
  let C : Set (GlobalBlowup d) := e.symm '' L
  have hCs : C ⊆ e.source := by
    rintro y ⟨v, hv, rfl⟩
    exact e.map_target (hball hv)
  have hqC : q ∈ C := ⟨e q, mem_closedBall_self hr.le, e.left_inv hq⟩
  have hV : IsOpen (e.symm '' ball (e q) r) :=
    e.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hball)
  have hqV : q ∈ e.symm '' ball (e q) r :=
    ⟨e q, mem_ball_self hr, e.left_inv hq⟩
  obtain ⟨x, hxV, hxreg⟩ := (actualGlobalRegularSource_dense d).inter_open_nonempty
    _ hV ⟨q, hqV⟩
  have hxC : x ∈ C := (image_mono ball_subset_closedBall) hxV
  have hx : x ∈ e.source := hCs hxC
  have hBC : OriginalBoundary d ⊆ Cᶜ := by
    intro y hy hyC
    exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint y).mp
      (chart_source_interior d a (hCs hyC)) hy
  let cC : integralRelativeHomology 4 Cᶜ :=
    integralRelativeHomologyMap 4 (ContinuousMap.id (GlobalBlowup d)) hBC
      (actualOriginalAmbientRelativeFourClass d)
  let J := integralRelativeHomologyOpenPartialHomeomorphIso 4 e L
    (isCompact_closedBall (e q) r) hball
  let b := J.hom.hom cC
  have hyL : ∀ {y : GlobalBlowup d}, y ∈ C → e y ∈ L := by
    rintro y ⟨v, hv, rfl⟩
    simpa only [e.right_inv (hball hv)] using hv
  have hlocal : ∀ (y : GlobalBlowup d) (hy : y ∈ C),
      (integralLocalHomologyOpenPartialHomeomorphIso 4 e y (hCs hy)).hom.hom
        (actualOriginalAmbientLocalFourClass d y (chart_source_interior d a (hCs hy))) =
      integralRelativeHomologyMap 4 (ContinuousMap.id E4)
        (show Lᶜ ⊆ ({e y}ᶜ : Set E4) from
          fun _ hv he => hv (he.symm ▸ hyL hy)) b := by
    intro y hy
    have hsquare := LinearMap.congr_fun
      (integralRelativeHomologyOpenPartialHomeomorphIso_local_restriction
        4 e L (isCompact_closedBall (e q) r) hball y hy) cC
    have hR : integralRelativeHomologyMap 4 (ContinuousMap.id (GlobalBlowup d))
        (show Cᶜ ⊆ ({y}ᶜ : Set (GlobalBlowup d)) from
          fun _ hv he => hv (he.symm ▸ hy)) cC =
        actualOriginalAmbientLocalFourClass d y
          (chart_source_interior d a (hCs hy)) := by
      change ((integralRelativeHomologyMap 4 (ContinuousMap.id (GlobalBlowup d)) _).comp
        (integralRelativeHomologyMap 4 (ContinuousMap.id (GlobalBlowup d)) hBC))
        (actualOriginalAmbientRelativeFourClass d) = _
      rw [← integralRelativeHomologyMap_comp]
      rfl
    simp only [LinearMap.comp_apply] at hsquare
    rw [hR] at hsquare
    exact hsquare
  have hqx : actualOriginalAmbientChartFourValue d a q hq =
      actualOriginalAmbientChartFourValue d a x hx := by
    have hqN := congrArg (zeroNormalization (e q)) (hlocal q hqC)
    have hxN := congrArg (zeroNormalization (e x)) (hlocal x hxC)
    have htrans := LinearMap.congr_fun
      (integralRelativeHomologyMap_closedBall_translation 4 (e q) r (e x) (hyL hxC)) b
    have hnorm := LinearMap.congr_fun (zeroNormalization_center_translation (e q) (e x))
      (integralRelativeHomologyMap 4 (ContinuousMap.id E4)
        (show Lᶜ ⊆ ({e x}ᶜ : Set E4) from
          fun _ hv he => hv (he.symm ▸ hyL hxC)) b)
    simp only [LinearMap.comp_apply] at htrans hnorm
    exact hqN.trans ((congrArg (zeroNormalization (e q)) htrans).symm.trans
      (hnorm.trans hxN.symm))
  refine ⟨x, hx, hxreg, hqx, ?_⟩
  have hsame : 0 < globalOrientationCoefficient d a (e x) ↔
      0 < globalOrientationCoefficient d a (e q) := (hballall (hyL hxC)).2
  change (if 0 < globalOrientationCoefficient d a (e q) then (1 : ℤ) else -1) =
    (if 0 < globalOrientationCoefficient d a (e x) then (1 : ℤ) else -1)
  by_cases hp : 0 < globalOrientationCoefficient d a (e q)
  · simp only [if_pos hp, if_pos (hsame.mpr hp)]
  · simp only [if_neg hp, if_neg (fun h => hp (hsame.mp h))]

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison
end
end AmbientFundamentalExactBody09

section AmbientFundamentalExactBody10

/-!
An ACTUAL local blowdown homeomorphism and its original signed local H4 map.

At every regular point in every original interior chart target, the existing
actual blowdown formula has the original nonzero determinant. The standard
inverse function theorem constructs a genuine local homeomorphism with that
literal forward function and a genuine differentiable inverse. The already
qualified arbitrary-dimensional local-homology derivative theorem then gives
the exact original coefficient sign in degree four.

No local homeomorphism, inverse regularity, degree or orientation conclusion
is assumed. The original derivative comparison is reused, not re-proved in
four dimensions. This local map still has to be connected by actual naturality
to the single constructed global relative four-class. UNEXECUTED; the new
coordinate supplier requires actual SOURCE PASS before first execution.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold CategoryTheory ContinuousMap
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientBlowdownCoordinates

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientRegularLocalMap

variable {K : Representative}

/-- The actual same blowdown, with its actual local inverse and its exact
original coefficient sign; all original regular interior coordinates occur. -/
theorem exists_actualOriginalAmbientRegularLocalMap (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) (v : E4)
    (hv : v ∈ interior ((globalPieceChart d a).extend (𝓡∂ 4)).target)
    (hr : ((globalPieceChart d a).extend (𝓡∂ 4)).symm v ∈ globalRegularSource d) :
    ∃ e : OpenPartialHomeomorph E4 E4,
      (∀ w : E4, e w = actualOriginalAmbientChartBlowdown d a w) ∧
      ∃ he : v ∈ e.source,
        (integralRelativeHomologyMap 4 (toContinuousMap (Homeomorph.subRight (e v)))
          (show MapsTo (Homeomorph.subRight (e v)) ({e v}ᶜ : Set E4) ({0}ᶜ : Set E4)
            from fun _ hz => sub_ne_zero.mpr hz)).comp
          (integralLocalHomologyOpenPartialHomeomorphIso 4 e v he).hom.hom =
        (if 0 < globalOrientationCoefficient d a v then (1 : ℤ) else -1) •
          integralRelativeHomologyMap 4 (toContinuousMap (Homeomorph.subRight v))
            (show MapsTo (Homeomorph.subRight v) ({v}ᶜ : Set E4) ({0}ᶜ : Set E4)
              from fun _ hz => sub_ne_zero.mpr hz) := by
  let f := actualOriginalAmbientChartBlowdown d a
  have hc : ContDiffAt ℝ ∞ f v :=
    (actualOriginalAmbientChartBlowdown_smoothOn d a).contDiffAt
      (mem_interior_iff_mem_nhds.mp hv)
  have hD : LinearMap.det (fderiv ℝ f v).toLinearMap ≠ 0 :=
    actualOriginalAmbientChartBlowdown_det_ne_zero d a v (interior_subset hv) hr
  let A : E4 ≃L[ℝ] E4 := (fderiv ℝ f v).toContinuousLinearEquivOfDetNeZero hD
  have hA : (A : E4 →L[ℝ] E4) = fderiv ℝ f v :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  have hf : HasFDerivAt f (A : E4 →L[ℝ] E4) v := by
    rw [hA]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  let e := hc.toOpenPartialHomeomorph f hf (by simp)
  have he : v ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hf (by simp)
  have heq : (e : E4 → E4) = f := rfl
  have hfe : HasFDerivAt e (A : E4 →L[ℝ] E4) (e.symm (e v)) := by
    rw [e.left_inv he]
    exact hf
  have hei : DifferentiableAt ℝ e.symm (e v) :=
    (e.hasFDerivAt_symm (e.map_source he) hfe).differentiableAt
  have h := integralLocalHomologyOpenPartialHomeomorphIso_translation_eq_det_sign
    e v he hf.differentiableAt hei
  have hdim : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  rw [hdim] at h
  have hsign : (SignType.sign (LinearMap.det (fderiv ℝ f v).toLinearMap) : ℤ) =
      (if 0 < globalOrientationCoefficient d a v then (1 : ℤ) else -1) := by
    have hw := actualOriginalAmbientChartBlowdown_weighted_positive d a v
      (interior_subset hv) hr
    change 0 < globalOrientationCoefficient d a v *
      LinearMap.det (fderiv ℝ f v).toLinearMap at hw
    rcases mul_pos_iff.mp hw with hp | hn
    · simp only [sign_pos hp.2, SignType.coe_one, if_pos hp.1]
    · simp only [sign_neg hn.2, SignType.coe_neg_one, if_neg (not_lt_of_ge hn.1.le)]
  have hderiv : fderiv ℝ e v = fderiv ℝ f v := congrArg (fun g => fderiv ℝ g v) heq
  rw [hderiv, hsign] at h
  exact ⟨e, fun _ => rfl, he, h⟩

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientRegularLocalMap
end
end AmbientFundamentalExactBody10

section AmbientFundamentalExactBody11

/-!
Local normalization of the SAME actual original ambient relative four-class.

The original global blowdown, actual shell normalization and original pair-map
naturality first compute the physical local image at every regular point.
The actual local blowdown chart and its already constructed signed local map
then compute the original chart value. The actual regular comparison point,
in the same original chart with the same coefficient sign, propagates that
normalization to EVERY original intrinsic interior point.

No degree, fundamental cycle, local normalization, orientation or global
gluing hypothesis is an input. The one class and one representative chain
were already constructed in NativeActualAmbientRelativeFourClass. The final
literal radius-scaled 24-simplex cube comparison and extraction of the actual
original five-chain remain separate obligations. UNEXECUTED; all new source
dependencies must actually pass before first execution. No full Thom-Euler,
PD, cap/intersection, Euler or signature assertion is made.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold CategoryTheory ContinuousMap
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4
open KnotHolonomy.ContractRevision20261027.NativeActualShellLocalTransfer
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientBlowdownCoordinates
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRegularLocalMap

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization

variable {K : Representative}

private def physicalBlowdownMap (d : ImmersedDisk K) : C(GlobalBlowup d, E4) :=
  ⟨globalBlowdown d, globalBlowdown_continuous d⟩

private def normalization (v : E4) :
    integralLocalHomology 4 v →ₗ[ℤ] integralLocalHomology 4 (0 : E4) :=
  integralRelativeHomologyMap 4 (toContinuousMap (Homeomorph.subRight v))
    (show MapsTo (Homeomorph.subRight v) ({v}ᶜ : Set E4) ({0}ᶜ : Set E4) from
      fun _ hz => sub_ne_zero.mpr hz)

/-- Equality of the actual target point is transported before comparing the
relative map. This is proof transport only; the map and class are unchanged. -/
private theorem normalization_comp_eq {X : Type} [TopologicalSpace X]
    (A : Set X) (F : C(X, E4)) (p q : E4) (h : p = q)
    (hp : MapsTo F A ({p}ᶜ : Set E4)) (hq : MapsTo F A ({q}ᶜ : Set E4))
    (z : integralRelativeHomology 4 A) :
    normalization p (integralRelativeHomologyMap 4 F hp z) =
      normalization q (integralRelativeHomologyMap 4 F hq z) := by
  subst q
  rfl

private theorem regular_point_mapsTo (d : ImmersedDisk K) (q : GlobalBlowup d)
    (hr : q ∈ globalRegularSource d) :
    MapsTo (physicalBlowdownMap d) ({q}ᶜ : Set (GlobalBlowup d))
      ({globalBlowdown d q}ᶜ : Set E4) := by
  intro x hx he
  exact hx (globalBlowdown_injective_off_double d q x he.symm hr).symm

private theorem blowdown_interior (d : ImmersedDisk K) (q : GlobalBlowup d)
    (hq : (𝓡∂ 4).IsInteriorPoint q) :
    (𝓡∂ 4).IsInteriorPoint (globalBlowdownToShell d q) := by
  apply ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
  intro h
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint q).mp hq
    ((globalBlowdown_boundary_iff d q).mpr h)

/-- The actual global relative class has the original physical Euclidean
cube normalization at every original regular interior point. -/
theorem actualOriginalAmbientLocalFourClass_physical_normalization
    (d : ImmersedDisk K) (q : GlobalBlowup d)
    (hq : (𝓡∂ 4).IsInteriorPoint q) (hr : q ∈ globalRegularSource d) :
    normalization (globalBlowdown d q)
      (integralRelativeHomologyMap 4 (physicalBlowdownMap d) (regular_point_mapsTo d q hr)
        (actualOriginalAmbientLocalFourClass d q hq)) = actualOriginalCubeFourLocalClass := by
  let p := globalBlowdownToShell d q
  have hp : (𝓡∂ 4).IsInteriorPoint p := blowdown_interior d q hq
  have hBq : OriginalBoundary d ⊆ ({q}ᶜ : Set (GlobalBlowup d)) := by
    intro x hx he
    exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint q).mp hq (he ▸ hx)
  have hnat : (integralRelativeHomologyMap 4 (physicalBlowdownMap d)
      (regular_point_mapsTo d q hr)).comp
        (integralRelativeHomologyMap 4 (ContinuousMap.id (GlobalBlowup d)) hBq) =
      (integralRelativeHomologyMap 4 (singularSubspaceInclusion (PuncturedSpace d))
        (actualShellBoundary_to_EuclideanPoint d p hp)).comp
        (integralRelativeHomologyMap 4 (actualGlobalBlowdownToShellMap d)
          (actualGlobalBlowdown_intrinsicBoundary_mapsTo d)) := by
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    rfl
  have hval := LinearMap.congr_fun hnat (actualOriginalAmbientRelativeFourClass d)
  change integralRelativeHomologyMap 4 (physicalBlowdownMap d) (regular_point_mapsTo d q hr)
      (actualOriginalAmbientLocalFourClass d q hq) =
    integralRelativeHomologyMap 4 (singularSubspaceInclusion (PuncturedSpace d))
      (actualShellBoundary_to_EuclideanPoint d p hp)
      (integralRelativeHomologyMap 4 (actualGlobalBlowdownToShellMap d)
        (actualGlobalBlowdown_intrinsicBoundary_mapsTo d)
        (actualOriginalAmbientRelativeFourClass d)) at hval
  rw [actualOriginalAmbientRelativeFourClass_blowdown] at hval
  have h := actualOriginalShellRelativeFourClass_local_normalization d p hp
  have hmap : toContinuousMap (Homeomorph.addRight ((0 : E4) - p.val)) =
      toContinuousMap (Homeomorph.subRight p.val) := by
    apply ContinuousMap.ext
    intro x
    change x + (0 - p.val) = x - p.val
    abel
  simp only [hmap] at h
  exact (congrArg (normalization (globalBlowdown d q)) hval).trans h

/-- Actual signed normalization at every regular point, in EVERY original
interior chart containing it. All maps act on the same already chosen class. -/
theorem actualOriginalAmbientChartFourValue_regular_normalization
    (d : ImmersedDisk K) (a : GlobalBlowupPieces d) (q : GlobalBlowup d)
    (hq : q ∈ (actualOriginalAmbientInteriorChart d a).source)
    (hr : q ∈ globalRegularSource d) :
    actualOriginalAmbientChartFourValue d a q hq =
      (if 0 < globalOrientationCoefficient d a
        (((globalPieceChart d a).extend (𝓡∂ 4)) q) then (1 : ℤ) else -1) •
        actualOriginalCubeFourLocalClass := by
  let e := actualOriginalAmbientInteriorChart d a
  have hqo : q ∈ (globalPieceChart d a).source := by
    have h := hq
    rw [actualOriginalAmbientInteriorChart_source] at h
    exact h.1
  have hqi : (𝓡∂ 4).IsInteriorPoint q := by
    have h := hq
    rw [actualOriginalAmbientInteriorChart_source] at h
    exact h.2
  have hqinv : ((globalPieceChart d a).extend (𝓡∂ 4)).symm (e q) = q :=
    e.left_inv hq
  have hrv : ((globalPieceChart d a).extend (𝓡∂ 4)).symm (e q) ∈ globalRegularSource d := by
    rw [hqinv]
    exact hr
  obtain ⟨f, hf, hqf, hdegree⟩ := exists_actualOriginalAmbientRegularLocalMap
    d a (e q) (e.map_source hq) hrv
  let g := e.trans f
  have hqg : q ∈ g.source := ⟨hq, hqf⟩
  have hg : ∀ (x : GlobalBlowup d), x ∈ g.source → g x = globalBlowdown d x := by
    intro x hx
    change f (e x) = globalBlowdown d x
    rw [hf]
    apply actualOriginalAmbientChartBlowdown_at_source
    have h : x ∈ (actualOriginalAmbientInteriorChart d a).source := hx.1
    rw [actualOriginalAmbientInteriorChart_source] at h
    exact h.1
  have hgq : g q = globalBlowdown d q := hg q hqg
  have hF : MapsTo (physicalBlowdownMap d) ({q}ᶜ : Set (GlobalBlowup d))
      ({g q}ᶜ : Set E4) := by
    intro x hx he
    apply hx
    exact (globalBlowdown_injective_off_double d q x (he.trans hgq).symm hr).symm
  let I := integralLocalHomologyOpenPartialHomeomorphIso 4 g q hqg
  let J := integralLocalHomologyNeighborhoodIso 4 q g.source g.open_source hqg
  have hIsquare : I.hom.hom.comp J.hom.hom =
      (integralRelativeHomologyMap 4 (physicalBlowdownMap d) hF).comp J.hom.hom := by
    rw [integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
      4 g q g.source g.open_source hqg Subset.rfl]
    change integralRelativeHomologyMap 4 _ _ =
      (integralRelativeHomologyMap 4 (physicalBlowdownMap d) hF).comp
        (integralRelativeHomologyMap 4 (singularSubspaceInclusion g.source)
          (neighborhoodPointComplement_mapsTo q g.source hqg))
    rw [← integralRelativeHomologyMap_comp]
    have hmaps : (⟨fun x : g.source => g x, g.continuousOn.domRestrict⟩ : C(g.source, E4)) =
        (physicalBlowdownMap d).comp (singularSubspaceInclusion g.source) := by
      apply ContinuousMap.ext
      intro x
      exact hg x x.property
    simp only [hmaps]
  have hI : I.hom.hom = integralRelativeHomologyMap 4 (physicalBlowdownMap d) hF := by
    apply LinearMap.ext
    intro z
    have hz : J.hom.hom (J.inv.hom z) = z :=
      congrArg (fun k => k.hom z) J.inv_hom_id
    have h := LinearMap.congr_fun hIsquare (J.inv.hom z)
    simpa only [LinearMap.comp_apply, hz] using h
  let c := actualOriginalAmbientLocalFourClass d q hqi
  have hphysical : normalization (g q)
      (integralRelativeHomologyMap 4 (physicalBlowdownMap d) hF c) =
      actualOriginalCubeFourLocalClass := by
    exact (normalization_comp_eq ({q}ᶜ : Set (GlobalBlowup d))
      (physicalBlowdownMap d) (g q) (globalBlowdown d q) hgq hF
      (regular_point_mapsTo d q hr) c).trans
        (actualOriginalAmbientLocalFourClass_physical_normalization d q hqi hr)
  have htrans := congrArg (fun k => k.hom.hom c)
    (integralLocalHomologyOpenPartialHomeomorphIso_trans 4 e f q hq hqf)
  change I.hom.hom c =
    (integralLocalHomologyOpenPartialHomeomorphIso 4 f (e q) hqf).hom.hom
      ((integralLocalHomologyOpenPartialHomeomorphIso 4 e q hq).hom.hom c) at htrans
  have h := LinearMap.congr_fun hdegree
    ((integralLocalHomologyOpenPartialHomeomorphIso 4 e q hq).hom.hom c)
  change normalization (g q)
      ((integralLocalHomologyOpenPartialHomeomorphIso 4 f (e q) hqf).hom.hom
        ((integralLocalHomologyOpenPartialHomeomorphIso 4 e q hq).hom.hom c)) =
    (if 0 < globalOrientationCoefficient d a (e q) then (1 : ℤ) else -1) •
      actualOriginalAmbientChartFourValue d a q hq at h
  rw [← htrans, hI, hphysical] at h
  change actualOriginalAmbientChartFourValue d a q hq =
    (if 0 < globalOrientationCoefficient d a (e q) then (1 : ℤ) else -1) •
      actualOriginalCubeFourLocalClass
  by_cases hpos : 0 < globalOrientationCoefficient d a (e q)
  · simpa only [if_pos hpos, one_zsmul] using h.symm
  · have hn := congrArg (fun z : integralLocalHomology 4 (0 : E4) => -z) h
    simpa only [if_neg hpos, neg_one_zsmul, neg_neg] using hn.symm

/-- The actual regular comparison point discharges the remaining exceptional
point step for the SAME class, every original interior point and every original
chart. The original coefficient sign is retained literally. -/
theorem actualOriginalAmbientChartFourValue_normalization
    (d : ImmersedDisk K) (a : GlobalBlowupPieces d) (q : GlobalBlowup d)
    (hq : q ∈ (actualOriginalAmbientInteriorChart d a).source) :
    actualOriginalAmbientChartFourValue d a q hq =
      (if 0 < globalOrientationCoefficient d a
        (((globalPieceChart d a).extend (𝓡∂ 4)) q) then (1 : ℤ) else -1) •
        actualOriginalCubeFourLocalClass := by
  obtain ⟨x, hx, hr, hvalue, hsign⟩ := actualOriginalAmbientChartFourValue_eq_regular d a q hq
  rw [hvalue, actualOriginalAmbientChartFourValue_regular_normalization d a x hx hr, ← hsign]

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization
end
end AmbientFundamentalExactBody11

section AmbientFundamentalExactBody12

/-!
The original relative four-chain/class conversion, with an actual original
singular five-chain. The already qualified all-degree quotient projection
criterion and original module homology/cokernel theorems are reused.

The degree-four specialization below follows the validated degree-two
representative proof exactly, with the original differentials 5→4→3. It does
not add a representative-lifting certificate as an input. The public cycle
alias refers to the SAME cycle already constructed with the ambient class.
The actual map, canonical integer zsmul and literal 24-term cube chain are
retained for the final original AmbientFundamentalCycle comparison.

UNEXECUTED. No fundamental-cycle, strict/axiom, external restoration, formal
adoption, PD, cap/Q, Euler or signature completion is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory CategoryTheory.Limits ContinuousMap
open DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass

namespace KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Equality of the SAME original relative classes is equivalent to the
original predicate with an ACTUAL singular five-chain in the ambient space. -/
theorem originalRelativeFourClass_eq_iff (A : Set X) (c e : Chain 4 X)
    (hc : SupportedIn 3 A ((integralSingularChains X).d 4 3 c))
    (he : SupportedIn 3 A ((integralSingularChains X).d 4 3 e)) :
    originalRelativeFourClass A c hc = originalRelativeFourClass A e he ↔
      HomologousModulo 4 A c e := by
  have h := moduleHomologyClass_eq_iff ((integralRelativeChains A).sc 4)
    (originalRelativeFourCycle A c hc) (originalRelativeFourCycle A e he)
  change (originalRelativeFourClass A c hc = originalRelativeFourClass A e he ↔
    ∃ b : (integralRelativeChains A).X ((ComplexShape.down ℕ).prev 4),
      (integralRelativeChains A).d ((ComplexShape.down ℕ).prev 4) 4 b =
        (integralRelativeChainSequence A).g.f 4 c -
          (integralRelativeChainSequence A).g.f 4 e) at h
  have h3 := h.trans (congrArg (fun i =>
    ∃ b : (integralRelativeChains A).X i,
      (integralRelativeChains A).d i 4 b =
        (integralRelativeChainSequence A).g.f 4 c -
          (integralRelativeChainSequence A).g.f 4 e)
    (ChainComplex.prev ℕ 4)).to_iff
  rw [h3]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := chainCokernelπ_surjective
      (integralSingularChainMap (singularSubspaceInclusion A)) 5 b
    refine ⟨a, (originalRelativeProjection_eq_zero_iff 4 A _).mp ?_⟩
    have hcomm := congrArg (fun k : (integralSingularChains X).X 5 ⟶
        (integralRelativeChains A).X 4 => k a)
      ((integralRelativeChainSequence A).g.comm 5 4)
    change (integralRelativeChains A).d 5 4
        ((integralRelativeChainSequence A).g.f 5 a) =
      (integralRelativeChainSequence A).g.f 4 ((integralSingularChains X).d 5 4 a) at hcomm
    change (integralRelativeChainSequence A).g.f 5 a = b at ha
    rw [ha] at hcomm
    have hbound : (integralRelativeChainSequence A).g.f 4 c -
        (integralRelativeChainSequence A).g.f 4 e =
      (integralRelativeChainSequence A).g.f 4 ((integralSingularChains X).d 5 4 a) :=
      hb.symm.trans hcomm
    change (integralRelativeChainSequence A).g.f 4
      (c - e - (integralSingularChains X).d 5 4 a) = 0
    calc
      _ = (integralRelativeChainSequence A).g.f 4 c -
          (integralRelativeChainSequence A).g.f 4 e -
          (integralRelativeChainSequence A).g.f 4 ((integralSingularChains X).d 5 4 a) := by
        rw [map_sub, map_sub]
      _ = 0 := sub_eq_zero.mpr hbound
  · rintro ⟨a, ha⟩
    refine ⟨(integralRelativeChainSequence A).g.f 5 a, ?_⟩
    have hz := (originalRelativeProjection_eq_zero_iff 4 A _).mpr ha
    rw [map_sub, map_sub, sub_eq_zero] at hz
    have hcomm := congrArg (fun k : (integralSingularChains X).X 5 ⟶
        (integralRelativeChains A).X 4 => k a)
      ((integralRelativeChainSequence A).g.comm 5 4)
    change (integralRelativeChains A).d 5 4
        ((integralRelativeChainSequence A).g.f 5 a) =
      (integralRelativeChainSequence A).g.f 4 ((integralSingularChains X).d 5 4 a) at hcomm
    exact hcomm.trans hz.symm

/-- The actual image chain has boundary in the actual image subspace. -/
theorem originalRelativeFourChain_map_boundary_supported (f : C(X, Y))
    {A : Set X} {B : Set Y} (hf : MapsTo f A B) (c : Chain 4 X)
    (hc : SupportedIn 3 A ((integralSingularChains X).d 4 3 c)) :
    SupportedIn 3 B ((integralSingularChains Y).d 4 3
      ((integralSingularChainMap f).f 4 c)) := by
  obtain ⟨a, ha⟩ := hc
  refine ⟨(integralSingularChainMap (singularPairRestriction f hf)).f 3 a, ?_⟩
  have hp := congrArg (fun k : integralSingularChains A ⟶ integralSingularChains Y => k.f 3 a)
    (integralSingularChainMap_pair_square f hf)
  change (integralSingularChainMap f).f 3
      ((integralSingularChainMap (singularSubspaceInclusion A)).f 3 a) =
    (integralSingularChainMap (singularSubspaceInclusion B)).f 3
      ((integralSingularChainMap (singularPairRestriction f hf)).f 3 a) at hp
  have hcomm := congrArg (fun k : (integralSingularChains X).X 4 ⟶
      (integralSingularChains Y).X 3 => k c) ((integralSingularChainMap f).comm 4 3)
  change (integralSingularChains Y).d 4 3 ((integralSingularChainMap f).f 4 c) =
    (integralSingularChainMap f).f 3 ((integralSingularChains X).d 4 3 c) at hcomm
  exact hp.symm.trans ((congrArg ((integralSingularChainMap f).f 3) ha).trans hcomm.symm)

/-- Original relative homology maps act on the SAME original representative
chain, with the actual support proof supplied above. -/
theorem originalRelativeFourClass_map (f : C(X, Y))
    {A : Set X} {B : Set Y} (hf : MapsTo f A B) (c : Chain 4 X)
    (hc : SupportedIn 3 A ((integralSingularChains X).d 4 3 c)) :
    integralRelativeHomologyMap 4 f hf (originalRelativeFourClass A c hc) =
      originalRelativeFourClass B ((integralSingularChainMap f).f 4 c)
        (originalRelativeFourChain_map_boundary_supported f hf c hc) := by
  change ShortComplex.homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 4).map
      (integralRelativeChainMap f hf))
    (moduleHomologyClass ((integralRelativeChains A).sc 4) (originalRelativeFourCycle A c hc)) = _
  rw [moduleHomologyClass_map]
  apply congrArg (moduleHomologyClass ((integralRelativeChains B).sc 4))
  apply Subtype.ext
  change (integralRelativeChainMap f hf).f 4 ((integralRelativeChainSequence A).g.f 4 c) =
    (integralRelativeChainSequence B).g.f 4 ((integralSingularChainMap f).f 4 c)
  exact (congrArg (fun k : integralSingularChains X ⟶ integralRelativeChains B => k.f 4 c)
    (integralRelativeSequenceMap f hf).comm₂₃).symm


/-- The same original carrier is closed under its canonical integer action. -/
theorem originalRelativeFourChain_zsmul_boundary_supported
    (A : Set X) (c : Chain 4 X)
    (hc : SupportedIn 3 A ((integralSingularChains X).d 4 3 c)) (k : ℤ) :
    SupportedIn 3 A ((integralSingularChains X).d 4 3 (k • c)) := by
  rw [map_zsmul]
  exact (LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion A)).f 3).hom).toAddSubgroup.zsmul_mem hc k

/-- The original class preserves the SAME canonical integer coefficient. -/
theorem originalRelativeFourClass_zsmul
    (A : Set X) (c : Chain 4 X)
    (hc : SupportedIn 3 A ((integralSingularChains X).d 4 3 c)) (k : ℤ) :
    originalRelativeFourClass A (k • c)
      (originalRelativeFourChain_zsmul_boundary_supported A c hc k) =
        k • originalRelativeFourClass A c hc := by
  have he : originalRelativeFourCycle A (k • c)
      (originalRelativeFourChain_zsmul_boundary_supported A c hc k) =
        k • originalRelativeFourCycle A c hc := by
    apply Subtype.ext
    change (integralRelativeChainSequence A).g.f 4 (k • c) =
      k • (integralRelativeChainSequence A).g.f 4 c
    exact map_zsmul _ _ _
  change moduleHomologyClass ((integralRelativeChains A).sc 4)
    (originalRelativeFourCycle A (k • c) _) = _
  rw [he, map_zsmul]
  rfl

/-- The original 24 permutation coefficients commute with the actual chain
map, so the output is literally the required original cube family. -/
theorem originalCubeFourChain_map (f : C(X, Y))
    (g : Equiv.Perm (Fin 4) → C(Convexity.StdSimplex ℝ (Fin 5), X)) :
    (integralSingularChainMap f).f 4 (cubeChain 4 g) =
      cubeChain 4 (fun π => f.comp (g π)) := by
  classical
  unfold cubeChain
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [map_zsmul, integralSimplexChain_map]
  congr 2

end KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
end
end AmbientFundamentalExactBody12

section AmbientFundamentalExactBody13

/-!
The literal original signed 24-simplex cube is carried by the actual open
Euclidean four-ball of radius three. Its already proved boundary support is
reflected into that ball by the original subspace-carrier theorem. Neither
the 72 face cancellations nor the original integer orientation are reproved.

The original linear determinant/sign theorem supplies the local H4 identity
for every positive scalar. This identifies the SAME cube class after every
literal translation and positive scaling, using actual maps of punctured
pairs. No local degree, generator, orientation or chain lifting is an input.

The two norm estimates are retained from the unexecuted ambient local-cube
draft. This whole candidate is UNEXECUTED and has no strict/adoption credit.
The global signed chart-cube comparison remains a separate obligation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Metric CategoryTheory ContinuousMap
open scoped Topology BigOperators
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall

/-- Literal original vertices, in their original ordered E4 coordinates. -/
theorem actualAmbientCubeVertex_norm_le (π : Equiv.Perm (Fin 4)) (j : Fin 5) :
    ‖cubeVertex 4 π j‖ ≤ 2 := by
  have hs : ‖cubeVertex 4 π j‖ ^ 2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_four, cubeVertex, PiLp.toLp_apply]
    split_ifs <;> norm_num
  nlinarith [norm_nonneg (cubeVertex 4 π j)]

/-- Every barycentric point of every original permutation simplex. -/
theorem actualAmbientCubeSimplex_norm_le (π : Equiv.Perm (Fin 4))
    (t : Convexity.StdSimplex ℝ (Fin 5)) : ‖cubeSimplexValue 4 π t‖ ≤ 2 := by
  exact norm_sum_smul_le (fun i _ => t.weights_nonneg i) t.total_of_fintype
    (fun i _ => actualAmbientCubeVertex_norm_le π i)

abbrev ActualAmbientCubeBall := ↥(ball (0 : E4) 3)

def actualAmbientCubeBallOrigin : ActualAmbientCubeBall := ⟨0, by simp⟩

/-- The same original simplex, with only its actual open-ball carrier added. -/
def actualAmbientCubeBallSimplex (π : Equiv.Perm (Fin 4)) :
    C(Convexity.StdSimplex ℝ (Fin 5), ActualAmbientCubeBall) :=
  ⟨fun t => ⟨originalAmbientCubeSimplex π t, by
      change dist (cubeSimplexValue 4 π t) 0 < 3
      rw [dist_zero_right]
      exact lt_of_le_of_lt (actualAmbientCubeSimplex_norm_le π t) (by norm_num)⟩,
    (originalAmbientCubeSimplex π).continuous.subtype_mk _⟩

theorem actualAmbientCubeBallChain_inclusion :
    (integralSingularChainMap (singularSubspaceInclusion (ball (0 : E4) 3))).f 4
      (cubeChain 4 actualAmbientCubeBallSimplex) =
        cubeChain 4 originalAmbientCubeSimplex := by
  rw [originalCubeFourChain_map]
  rfl

/-- The previously proved original boundary support is reflected through
the literal subspace inclusion, without a second face cancellation proof. -/
theorem actualAmbientCubeBallChain_boundary_supported :
    SupportedIn 3 ({actualAmbientCubeBallOrigin}ᶜ : Set ActualAmbientCubeBall)
      ((integralSingularChains ActualAmbientCubeBall).d 4 3
        (cubeChain 4 actualAmbientCubeBallSimplex)) := by
  have hA : subspaceIntersection ({0}ᶜ : Set E4) (ball (0 : E4) 3) =
      ({actualAmbientCubeBallOrigin}ᶜ : Set ActualAmbientCubeBall) := by
    ext v
    change (v.val ≠ 0) ↔ v ≠ actualAmbientCubeBallOrigin
    constructor
    · intro h hv
      exact h (congrArg Subtype.val hv)
    · intro h hv
      exact h (Subtype.ext hv)
  change _ ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion ({actualAmbientCubeBallOrigin}ᶜ :
      Set ActualAmbientCubeBall))).f 3).hom
  rw [← integralSingularChainsIn_eq_range, ← hA,
    integralSingularChainsIn_subspace_iff, integralSingularChainMap_boundary,
    actualAmbientCubeBallChain_inclusion, integralSingularChainsIn_eq_range]
  exact originalAmbientCubeChain_boundary_supported

def actualAmbientCubeBallFourClass :
    integralLocalHomology 4 actualAmbientCubeBallOrigin :=
  originalRelativeFourClass ({actualAmbientCubeBallOrigin}ᶜ : Set ActualAmbientCubeBall)
    (cubeChain 4 actualAmbientCubeBallSimplex) actualAmbientCubeBallChain_boundary_supported

private theorem ball_inclusion_mapsTo :
    MapsTo (singularSubspaceInclusion (ball (0 : E4) 3))
      ({actualAmbientCubeBallOrigin}ᶜ : Set ActualAmbientCubeBall) ({0}ᶜ : Set E4) :=
  fun v hv h => hv (Subtype.ext h)

theorem actualAmbientCubeBallFourClass_inclusion :
    integralRelativeHomologyMap 4 (singularSubspaceInclusion (ball (0 : E4) 3))
      ball_inclusion_mapsTo actualAmbientCubeBallFourClass = actualOriginalCubeFourLocalClass := by
  rw [actualAmbientCubeBallFourClass, originalRelativeFourClass_map]
  simp only [actualAmbientCubeBallChain_inclusion] <;> rfl

/-- Literal normalization at the same physical Euclidean point. -/
def actualAmbientFourLocalNormalization (p : E4) :
    integralLocalHomology 4 p →ₗ[ℤ] integralLocalHomology 4 (0 : E4) :=
  integralRelativeHomologyMap 4 (toContinuousMap (Homeomorph.subRight p))
    (show MapsTo (Homeomorph.subRight p) ({p}ᶜ : Set E4) ({0}ᶜ : Set E4) from
      fun _ hv => sub_ne_zero.mpr hv)

theorem actualAmbientFourLocalNormalization_injective (p : E4) :
    Injective (actualAmbientFourLocalNormalization p) := by
  have hinv : MapsTo (Homeomorph.subRight p).symm
      ({0}ᶜ : Set E4) ({p}ᶜ : Set E4) := by
    intro v hv h
    apply hv
    change v + p = p at h
    exact add_right_cancel (h.trans (zero_add p).symm)
  exact (integralRelativeHomologyHomeomorphIso 4 (Homeomorph.subRight p)
    ({p}ᶜ : Set E4) ({0}ᶜ : Set E4)
    (fun _ hv => sub_ne_zero.mpr hv) hinv).toLinearEquiv.injective

private def positiveScale (r : ℝ) (hr : 0 < r) : E4 ≃L[ℝ] E4 :=
  (LinearEquiv.smulOfNeZero ℝ E4 r hr.ne').toContinuousLinearEquiv

private theorem positiveScale_mapsTo (r : ℝ) (hr : 0 < r) :
    MapsTo (positiveScale r hr) ({0}ᶜ : Set E4) ({0}ᶜ : Set E4) :=
  fun _ hv h => hv ((positiveScale r hr).injective
    (h.trans (map_zero (positiveScale r hr)).symm))

private theorem positiveScale_localH4_identity (r : ℝ) (hr : 0 < r) :
    integralRelativeHomologyMap 4 (toContinuousMap (positiveScale r hr))
      (positiveScale_mapsTo r hr) = LinearMap.id := by
  have h := integralRelativeHomologyMap_linearEquiv_eq_det_sign (positiveScale r hr)
  have hdim : Module.finrank ℝ E4 = 4 := by simp [E4]
  have hlin : (positiveScale r hr).toLinearMap = r • (LinearMap.id : E4 →ₗ[ℝ] E4) := by
    ext v
    rfl
  have hdet : LinearMap.det (positiveScale r hr).toLinearMap = r ^ 4 := by
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, hdim, mul_one]
  rw [hdim, hdet, sign_pos (pow_pos hr 4)] at h
  simpa using h

/-- The same positive scale and same center, on the whole actual open ball. -/
def actualAmbientScaledFourBallMap (p : E4) (r : ℝ) : C(ActualAmbientCubeBall, E4) :=
  ⟨fun v => p + r • v.val,
    continuous_const.add (continuous_subtype_val.const_smul r)⟩

theorem actualAmbientScaledFourBallMap_mapsTo (p : E4) (r : ℝ) (hr : 0 < r) :
    MapsTo (actualAmbientScaledFourBallMap p r)
      ({actualAmbientCubeBallOrigin}ᶜ : Set ActualAmbientCubeBall) ({p}ᶜ : Set E4) := by
  intro v hv h
  change p + r • v.val = p at h
  apply hv
  apply Subtype.ext
  have hs : r • v.val = (0 : E4) := by
    apply add_left_cancel (a := p)
    simpa only [add_zero] using h
  exact (smul_eq_zero.mp hs).resolve_left hr.ne'

/-- For every actual positive radius, the translated image of the SAME
original cube has its original integral local class. -/
theorem actualAmbientScaledFourBallFourClass_normalization
    (p : E4) (r : ℝ) (hr : 0 < r) :
    actualAmbientFourLocalNormalization p
      (integralRelativeHomologyMap 4 (actualAmbientScaledFourBallMap p r)
        (actualAmbientScaledFourBallMap_mapsTo p r hr) actualAmbientCubeBallFourClass) =
      actualOriginalCubeFourLocalClass := by
  have hmaps : (toContinuousMap (Homeomorph.subRight p)).comp
      (actualAmbientScaledFourBallMap p r) =
        (toContinuousMap (positiveScale r hr)).comp
          (singularSubspaceInclusion (ball (0 : E4) 3)) := by
    apply ContinuousMap.ext
    intro v
    change (p + r • v.val) - p = r • v.val
    abel
  have hmap : (actualAmbientFourLocalNormalization p).comp
      (integralRelativeHomologyMap 4 (actualAmbientScaledFourBallMap p r)
        (actualAmbientScaledFourBallMap_mapsTo p r hr)) =
      (integralRelativeHomologyMap 4 (toContinuousMap (positiveScale r hr))
        (positiveScale_mapsTo r hr)).comp
        (integralRelativeHomologyMap 4 (singularSubspaceInclusion (ball (0 : E4) 3))
          ball_inclusion_mapsTo) := by
    unfold actualAmbientFourLocalNormalization
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    simp only [hmaps]
  rw [positiveScale_localH4_identity, LinearMap.id_comp] at hmap
  exact (LinearMap.congr_fun hmap actualAmbientCubeBallFourClass).trans
    actualAmbientCubeBallFourClass_inclusion

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall
end
end AmbientFundamentalExactBody13

section AmbientFundamentalExactBody14

/-!
Actual small signed cube families in the SAME original ambient charts.
Every intrinsic interior point supplies its preferred original chart and an
actual positive radius ε/3. The whole ball of radius three maps into that
chart's literal interior target, so its inverse is an actual continuous map
on all original cube simplices.

The original subspace neighborhood square identifies the chart image of the
SAME cube class with its literal translated/scaled E4 image. The previously
constructed positive-scale normalization therefore supplies the exact local
H4 normalization, with all 24 original permutations and all barycentric
points retained. There is no chart-global-continuity assumption.

UNEXECUTED. The final comparison with the one ambient relative four-chain,
and the actual five-chain extracted from that equality, remain separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Metric Manifold CategoryTheory ContinuousMap
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientSmallCube

variable {K : Representative}

/-- The original preferred chart and an actual positive radius work for the
ENTIRE original radius-three ball, hence every original cube simplex. -/
theorem exists_actualOriginalAmbientCubeBallChart (d : ImmersedDisk K)
    (q : GlobalBlowup d) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    ∃ (a : GlobalBlowupPieces d) (r : ℝ),
      q ∈ (actualOriginalAmbientInteriorChart d a).source ∧ 0 < r ∧
      ∀ v : ActualAmbientCubeBall,
        (actualOriginalAmbientInteriorChart d a) q + r • v.val ∈
          (actualOriginalAmbientInteriorChart d a).target := by
  let a := globalBlowupRepresentative d q
  let e := actualOriginalAmbientInteriorChart d a
  have hsource : q ∈ (globalPieceChart d a).source :=
    mem_chart_source (EuclideanHalfSpace 4) q
  have heq : q ∈ e.source :=
    actualOriginalAmbientInteriorChart_mem_source d a q hsource hq
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp e.open_target (e q) (e.map_source heq)
  let r : ℝ := ε / 3
  have hr : 0 < r := div_pos hε (by norm_num)
  refine ⟨a, r, heq, hr, ?_⟩
  intro v
  apply hball
  change dist (e q + r • v.val) (e q) < ε
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hv : ‖v.val‖ < 3 := by simpa only [mem_ball, dist_zero_right] using v.property
  calc
    r * ‖v.val‖ < r * 3 := mul_lt_mul_of_pos_left hv hr
    _ = ε := by dsimp [r]; ring

private def inverseBallMap (d : ImmersedDisk K) (a : GlobalBlowupPieces d)
    (q : GlobalBlowup d) (r : ℝ)
    (hball : ∀ v : ActualAmbientCubeBall,
      (actualOriginalAmbientInteriorChart d a) q + r • v.val ∈
        (actualOriginalAmbientInteriorChart d a).target) :
    C(ActualAmbientCubeBall, GlobalBlowup d) :=
  ⟨fun v => (actualOriginalAmbientInteriorChart d a).symm
      ((actualOriginalAmbientInteriorChart d a) q + r • v.val),
    (actualOriginalAmbientInteriorChart d a).symm.continuousOn.comp_continuous
      (actualAmbientScaledFourBallMap ((actualOriginalAmbientInteriorChart d a) q) r).continuous
      hball⟩

private theorem inverseBallMap_mapsTo (d : ImmersedDisk K) (a : GlobalBlowupPieces d)
    (q : GlobalBlowup d) (r : ℝ) (hr : 0 < r)
    (hball : ∀ v : ActualAmbientCubeBall,
      (actualOriginalAmbientInteriorChart d a) q + r • v.val ∈
        (actualOriginalAmbientInteriorChart d a).target) :
    MapsTo (inverseBallMap d a q r hball)
      ({actualAmbientCubeBallOrigin}ᶜ : Set ActualAmbientCubeBall)
      ({q}ᶜ : Set (GlobalBlowup d)) := by
  intro v hv h
  apply actualAmbientScaledFourBallMap_mapsTo
    ((actualOriginalAmbientInteriorChart d a) q) r hr hv
  have he := congrArg (actualOriginalAmbientInteriorChart d a) h
  change (actualOriginalAmbientInteriorChart d a)
    ((actualOriginalAmbientInteriorChart d a).symm
      ((actualOriginalAmbientInteriorChart d a) q + r • v.val)) =
        (actualOriginalAmbientInteriorChart d a) q at he
  rwa [(actualOriginalAmbientInteriorChart d a).right_inv (hball v)] at he

/-- The family is LITERALLY the inverse original extended chart evaluated
at the original point plus the same radius times each original simplex. -/
def actualOriginalAmbientSmallCubeFamily (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) (q : GlobalBlowup d) (r : ℝ)
    (hball : ∀ v : ActualAmbientCubeBall,
      (actualOriginalAmbientInteriorChart d a) q + r • v.val ∈
        (actualOriginalAmbientInteriorChart d a).target)
    (π : Equiv.Perm (Fin 4)) : C(Convexity.StdSimplex ℝ (Fin 5), GlobalBlowup d) :=
  (inverseBallMap d a q r hball).comp (actualAmbientCubeBallSimplex π)

theorem actualOriginalAmbientSmallCube_boundary_supported
    (d : ImmersedDisk K) (a : GlobalBlowupPieces d) (q : GlobalBlowup d)
    (r : ℝ) (hr : 0 < r)
    (hball : ∀ v : ActualAmbientCubeBall,
      (actualOriginalAmbientInteriorChart d a) q + r • v.val ∈
        (actualOriginalAmbientInteriorChart d a).target) :
    SupportedIn 3 ({q}ᶜ : Set (GlobalBlowup d))
      ((integralSingularChains (GlobalBlowup d)).d 4 3
        (cubeChain 4 (actualOriginalAmbientSmallCubeFamily d a q r hball))) := by
  have h := originalRelativeFourChain_map_boundary_supported
    (inverseBallMap d a q r hball) (inverseBallMap_mapsTo d a q r hr hball)
    (cubeChain 4 actualAmbientCubeBallSimplex) actualAmbientCubeBallChain_boundary_supported
  rw [originalCubeFourChain_map] at h
  exact h

private theorem inverseBallMap_local_square (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) (q : GlobalBlowup d)
    (hq : q ∈ (actualOriginalAmbientInteriorChart d a).source)
    (r : ℝ) (hr : 0 < r)
    (hball : ∀ v : ActualAmbientCubeBall,
      (actualOriginalAmbientInteriorChart d a) q + r • v.val ∈
        (actualOriginalAmbientInteriorChart d a).target) :
    (integralLocalHomologyOpenPartialHomeomorphIso 4
      (actualOriginalAmbientInteriorChart d a) q hq).hom.hom.comp
      (integralRelativeHomologyMap 4 (inverseBallMap d a q r hball)
        (inverseBallMap_mapsTo d a q r hr hball)) =
      integralRelativeHomologyMap 4
        (actualAmbientScaledFourBallMap ((actualOriginalAmbientInteriorChart d a) q) r)
        (actualAmbientScaledFourBallMap_mapsTo ((actualOriginalAmbientInteriorChart d a) q) r hr) := by
  let e := actualOriginalAmbientInteriorChart d a
  let I := integralLocalHomologyOpenPartialHomeomorphIso 4 e q hq
  let J := integralLocalHomologyNeighborhoodIso 4 q e.source e.open_source hq
  let F : C(ActualAmbientCubeBall, e.source) :=
    ⟨fun v => ⟨inverseBallMap d a q r hball v, e.symm.map_source (hball v)⟩,
      (inverseBallMap d a q r hball).continuous.subtype_mk _⟩
  have hF : MapsTo F ({actualAmbientCubeBallOrigin}ᶜ : Set ActualAmbientCubeBall)
      ({(⟨q, hq⟩ : e.source)}ᶜ : Set e.source) := by
    intro v hv h
    exact inverseBallMap_mapsTo d a q r hr hball hv (congrArg Subtype.val h)
  have hJ : J.hom.hom.comp (integralRelativeHomologyMap 4 F hF) =
      integralRelativeHomologyMap 4 (inverseBallMap d a q r hball)
        (inverseBallMap_mapsTo d a q r hr hball) := by
    change (integralRelativeHomologyMap 4 (singularSubspaceInclusion e.source)
      (neighborhoodPointComplement_mapsTo q e.source hq)).comp
        (integralRelativeHomologyMap 4 F hF) = _
    rw [← integralRelativeHomologyMap_comp]
    rfl
  change I.hom.hom.comp _ = _
  rw [← hJ, ← LinearMap.comp_assoc,
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
      4 e q e.source e.open_source hq Subset.rfl,
    ← integralRelativeHomologyMap_comp]
  have hmaps : (⟨fun x : e.source => e x, e.continuousOn.domRestrict⟩ : C(e.source, E4)).comp F =
      actualAmbientScaledFourBallMap (e q) r := by
    apply ContinuousMap.ext
    intro v
    exact e.right_inv (hball v)
  simp only [hmaps] <;> rfl

/-- The original chart-local class of this ACTUAL small cube, translated
at its same center, is the SAME canonical signed cube class. -/
theorem actualOriginalAmbientSmallCube_local_normalization
    (d : ImmersedDisk K) (a : GlobalBlowupPieces d) (q : GlobalBlowup d)
    (hq : q ∈ (actualOriginalAmbientInteriorChart d a).source)
    (r : ℝ) (hr : 0 < r)
    (hball : ∀ v : ActualAmbientCubeBall,
      (actualOriginalAmbientInteriorChart d a) q + r • v.val ∈
        (actualOriginalAmbientInteriorChart d a).target) :
    actualAmbientFourLocalNormalization ((actualOriginalAmbientInteriorChart d a) q)
      ((integralLocalHomologyOpenPartialHomeomorphIso 4
        (actualOriginalAmbientInteriorChart d a) q hq).hom.hom
        (originalRelativeFourClass ({q}ᶜ : Set (GlobalBlowup d))
          (cubeChain 4 (actualOriginalAmbientSmallCubeFamily d a q r hball))
          (actualOriginalAmbientSmallCube_boundary_supported d a q r hr hball))) =
      actualOriginalCubeFourLocalClass := by
  have hrep : integralRelativeHomologyMap 4 (inverseBallMap d a q r hball)
      (inverseBallMap_mapsTo d a q r hr hball) actualAmbientCubeBallFourClass =
      originalRelativeFourClass ({q}ᶜ : Set (GlobalBlowup d))
        (cubeChain 4 (actualOriginalAmbientSmallCubeFamily d a q r hball))
        (actualOriginalAmbientSmallCube_boundary_supported d a q r hr hball) := by
    rw [actualAmbientCubeBallFourClass, originalRelativeFourClass_map]
    simp only [originalCubeFourChain_map] <;> rfl
  have h := LinearMap.congr_fun (inverseBallMap_local_square d a q hq r hr hball)
    actualAmbientCubeBallFourClass
  change (integralLocalHomologyOpenPartialHomeomorphIso 4
    (actualOriginalAmbientInteriorChart d a) q hq).hom.hom
      (integralRelativeHomologyMap 4 (inverseBallMap d a q r hball)
        (inverseBallMap_mapsTo d a q r hr hball) actualAmbientCubeBallFourClass) = _ at h
  rw [hrep] at h
  exact (congrArg (actualAmbientFourLocalNormalization
    ((actualOriginalAmbientInteriorChart d a) q)) h).trans
      (actualAmbientScaledFourBallFourClass_normalization
        ((actualOriginalAmbientInteriorChart d a) q) r hr)

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientSmallCube
end
end AmbientFundamentalExactBody14

section AmbientFundamentalExactBody15

/-!
The ONE actually constructed original ambient four-chain, compared with
every original signed small cube at every intrinsic interior point.

The global relative class and representative are already fixed before any
point or chart is selected. The actual all-point normalization of that same
class and the actual positive-scaled small-cube normalization are compared
through injective original chart and translation maps. The original relative
class equality then supplies an ACTUAL singular five-chain with the literal
original c - e - d b sign. No local degree, orientation, fundamental class,
bounding chain, generator or nonempty exceptional-site hypothesis is added.

UNEXECUTED. Every new dependency must actually pass SOURCE before this file
is run. Its theorem statement is the original AmbientFundamentalCycle, but
this draft is not evidence of its verification. Full Thom-Euler, PD/cap/Q,
normal/ambient Euler, signature, intersection and 03.06 remain separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Manifold CategoryTheory ContinuousMap
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientSmallCube

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientFundamentalCycle

variable {K : Representative}

private theorem boundary_subset_point (d : ImmersedDisk K) (q : GlobalBlowup d)
    (hq : (𝓡∂ 4).IsInteriorPoint q) :
    OriginalBoundary d ⊆ ({q}ᶜ : Set (GlobalBlowup d)) := by
  intro x hx he
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint q).mp hq (he ▸ hx)

private theorem chain_boundary_at_point (d : ImmersedDisk K) (q : GlobalBlowup d)
    (hq : (𝓡∂ 4).IsInteriorPoint q) :
    SupportedIn 3 ({q}ᶜ : Set (GlobalBlowup d))
      ((integralSingularChains (GlobalBlowup d)).d 4 3
        (actualOriginalAmbientBoundaryFourChain d)) := by
  have h := actualOriginalAmbientBoundaryFourChain_boundary_supported d
  change _ ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion (OriginalBoundary d))).f 3).hom at h
  rw [← integralSingularChainsIn_eq_range] at h
  change _ ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion ({q}ᶜ : Set (GlobalBlowup d)))).f 3).hom
  rw [← integralSingularChainsIn_eq_range]
  exact integralSingularChainsIn_mono 3 (boundary_subset_point d q hq) h

/-- The SAME chain represents the already constructed class at each point;
no point-dependent chain or replacement local class is selected. -/
theorem actualOriginalAmbientBoundaryFourChain_local_class
    (d : ImmersedDisk K) (q : GlobalBlowup d) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    originalRelativeFourClass ({q}ᶜ : Set (GlobalBlowup d))
      (actualOriginalAmbientBoundaryFourChain d) (chain_boundary_at_point d q hq) =
        actualOriginalAmbientLocalFourClass d q hq := by
  have h := originalRelativeFourClass_map (ContinuousMap.id (GlobalBlowup d))
    (boundary_subset_point d q hq) (actualOriginalAmbientBoundaryFourChain d)
    (actualOriginalAmbientBoundaryFourChain_boundary_supported d)
  have hz : originalRelativeFourClass (OriginalBoundary d)
      (actualOriginalAmbientBoundaryFourChain d)
      (actualOriginalAmbientBoundaryFourChain_boundary_supported d) =
        actualOriginalAmbientRelativeFourClass d :=
    actualOriginalAmbientBoundaryFourChain_represents d
  rw [hz] at h
  simpa only [actualOriginalAmbientLocalFourClass, integralSingularChainMap_id,
    HomologicalComplex.id_f, ModuleCat.id_apply] using h.symm

/-- The actual single global relative four-chain satisfies the literal
original contract at EVERY intrinsic interior point, with the original
orientation coefficient, all 24 permutations, and an actual five-chain. -/
theorem actualOriginalAmbientBoundaryFourChain_fundamental (d : ImmersedDisk K) :
    AmbientFundamentalCycle d (actualOriginalAmbientBoundaryFourChain d) := by
  refine ⟨actualOriginalAmbientBoundaryFourChain_boundary_supported d, ?_⟩
  intro q hq
  obtain ⟨a, r, hqa, hr, hball⟩ := exists_actualOriginalAmbientCubeBallChart d q hq
  let e := actualOriginalAmbientInteriorChart d a
  let g := actualOriginalAmbientSmallCubeFamily d a q r hball
  have hsource : q ∈ (globalPieceChart d a).source := by
    have h := hqa
    rw [actualOriginalAmbientInteriorChart_source] at h
    exact h.1
  refine ⟨a, r, g, hsource, hr, ?_, ?_, ?_⟩
  · intro π t
    exact interior_subset (hball (actualAmbientCubeBallSimplex π t))
  · intro π t
    rfl
  · let s : ℤ := if 0 < globalOrientationCoefficient d a
        (((globalPieceChart d a).extend (𝓡∂ 4)) q) then 1 else -1
    have hc : SupportedIn 3 ({q}ᶜ : Set (GlobalBlowup d))
        ((integralSingularChains (GlobalBlowup d)).d 4 3 (cubeChain 4 g)) :=
      actualOriginalAmbientSmallCube_boundary_supported d a q r hr hball
    have hsc := originalRelativeFourChain_zsmul_boundary_supported
      ({q}ᶜ : Set (GlobalBlowup d)) (cubeChain 4 g) hc s
    apply (originalRelativeFourClass_eq_iff
      ({q}ᶜ : Set (GlobalBlowup d)) (actualOriginalAmbientBoundaryFourChain d)
      (s • cubeChain 4 g) (chain_boundary_at_point d q hq) hsc).mp
    let I := integralLocalHomologyOpenPartialHomeomorphIso 4 e q hqa
    apply I.toLinearEquiv.injective
    apply actualAmbientFourLocalNormalization_injective (e q)
    have hz : actualAmbientFourLocalNormalization (e q)
        (I.hom.hom (originalRelativeFourClass ({q}ᶜ : Set (GlobalBlowup d))
          (actualOriginalAmbientBoundaryFourChain d) (chain_boundary_at_point d q hq))) =
        s • actualOriginalCubeFourLocalClass := by
      rw [actualOriginalAmbientBoundaryFourChain_local_class]
      exact actualOriginalAmbientChartFourValue_normalization d a q hqa
    have hs : actualAmbientFourLocalNormalization (e q)
        (I.hom.hom (originalRelativeFourClass ({q}ᶜ : Set (GlobalBlowup d))
          (s • cubeChain 4 g) hsc)) = s • actualOriginalCubeFourLocalClass := by
      rw [originalRelativeFourClass_zsmul
        ({q}ᶜ : Set (GlobalBlowup d)) (cubeChain 4 g) hc s, map_zsmul, map_zsmul]
      exact congrArg (fun c : integralLocalHomology 4 (0 : E4) => s • c)
        (actualOriginalAmbientSmallCube_local_normalization d a q hqa r hr hball)
    exact hz.trans hs.symm

/-- Actual existence for the original fixed ambient object. The witness is
chosen once from the constructed global relative class, before all points. -/
theorem exists_actualOriginalAmbientFundamentalCycle (d : ImmersedDisk K) :
    ∃ z : Chain 4 (GlobalBlowup d), AmbientFundamentalCycle d z :=
  ⟨actualOriginalAmbientBoundaryFourChain d,
    actualOriginalAmbientBoundaryFourChain_fundamental d⟩

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientFundamentalCycle
end
end AmbientFundamentalExactBody15

