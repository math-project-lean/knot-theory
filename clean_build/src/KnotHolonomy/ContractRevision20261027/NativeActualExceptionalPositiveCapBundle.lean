import KnotHolonomy.ContractRevision20261026.NativeActualAlexanderWhitneyCycle
import KnotHolonomy.ContractRevision20261027.NativeActualAmbientFundamentalCycleBundle
import KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCocyclesBundle

/-!
Exact original SOURCE bodies, ownership group 3: Actual same-chain cap descent and positive exceptional cap.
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
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport.originalCapTwoFive,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport.originalCapTwoFive_simplex,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport.originalCapTwoFive_boundary_on_simplex,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport.originalCapTwoFive_boundary_of_cocycle,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport.originalVertexFace_map,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport.originalCapTwoFour_natural,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport.originalCapTwoFour_vanishes_on_subspace,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport.originalCapTwoFour_relative_chain_difference,
    `KnotHolonomy.ContractRevision20261027.NativeActualCapCubeFactorization.actualCapCubeBaseProjection,
    `KnotHolonomy.ContractRevision20261027.NativeActualCapCubeFactorization.actualCapCubeNormalSlice,
    `KnotHolonomy.ContractRevision20261027.NativeActualCapCubeFactorization.ActualCapCubeNormalComplement,
    `KnotHolonomy.ContractRevision20261027.NativeActualCapCubeFactorization.actualCapCubeFront_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualCapCubeFactorization.actualCapCube_projected_factorization,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalAmbientFourChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalLocalFourClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.exists_actualExceptionalLocalFourChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalLocalFourChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalLocalFourChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalLocalFourChain_class,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalLocalFourChain_global_comparison,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalLocalFourChain_global_point_comparison,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalLocalCapTwoChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalLocalCapTwoChain_cycle,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.exists_actualExceptionalNormalizedCapComparison,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCubeProxy,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCubeProxy_complement_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCubeProxy_normalSquare,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCapCubeMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCapCubeSphereMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCapCubeMap_sphere_factorization,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCapCube_normalChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCapCube_sphereChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCapCube_projected_factorization,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.exists_actualExceptionalNormalizedProjectedCubeCap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.ActualCapCubeBaseComplement,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.actualExceptionalLocalSpherePuncture,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.actualExceptionalLocalSpherePuncture_isOpen,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.actualExceptionalLocalPuncture_union,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.actualExceptionalCapCubeMap_normal_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.actualExceptionalCapCubeMap_base_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.originalAmbientCubeBoundary_normalBase_small,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.actualExceptionalCapCubeBoundary_small,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.actualExceptionalCapCubeBoundary_point_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates.actualExceptionalCapCoordinateMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates.actualExceptionalCapCoordinateMap_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates.actualExceptionalCapCoordinateMap_eq_zero_iff,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates.actualExceptionalCapCoordinateMap_punctured_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates.actualExceptionalCapCoordinatePuncturedHomotopy,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates.actualExceptionalCapCoordinate_localMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates.actualExceptionalCapCube_north_coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalFourCube.actualExceptionalLocalFourChain_north_cube_comparison,
    `KnotHolonomy.ContractRevision20261027.NativeActualTwoSetCapDescent.exists_originalUnionCarrierSubdivision,
    `KnotHolonomy.ContractRevision20261027.NativeActualTwoSetCapDescent.exists_originalTwoSetCapDescentWitness,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapSphereDescent.actualExceptionalLocalCap_north_cube_comparison,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapSphereDescent.actualExceptionalLocalCap_projected_north_cube,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCap.actualExceptionalLocalCapKernelCycle,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCap.actualExceptionalLocalCapH2Class,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCap.actualExceptionalLocalCapH2Class_sphere,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCap.actualExceptionalLocalCapH2Class_eq_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCap.actualExceptionalGlobalCap_represents_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCap.exists_actualExceptionalPositiveCap
  ] do
    if env.contains name then
      throwError "Existing declaration cannot be replaced: {name}"

section ExceptionalOutputGroup3ExactBody01

/-!
Actual chain transport for the ORIGINAL degree-(2,4) cap.

The front [0,1,2] and back [2,3,4,5] of an original five-simplex give an
actual three-chain. Its original boundary is the original capTwoFour of
the same five-chain boundary, with the literal alternating signs. The
already qualified degree-(2,4) cap and its face/carrier suppliers are reused.

Naturality uses the SAME actual continuous map on both original chain
complexes and the literal integer pullback cochain. For an actual
c - e - d b carried by A, a cochain relative to that SAME A supplies the
explicit boundary between the two original caps, namely capTwoFive phi b.
No fundamental chain is changed or selected by these formulas.

UNEXECUTED. This is a new chain calculation, not a PD premise, cap-matrix
value, or intersection computation. In particular an arbitrary relative
ambient cocycle need not vanish on a puncture complement: the carrier
hypothesis cannot be transferred from one relative subspace to another.
Actual cap pairing, PD, normal/ambient Euler, signature and final
intersection remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory AlgebraicTopology ContinuousMap Module
open scoped Simplicial BigOperators Topology ContDiff Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualAlexanderWhitneyCycle

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport.originalCapTwoFive,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport.originalCapTwoFive_simplex,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport.originalCapTwoFive_boundary_on_simplex,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport.originalCapTwoFive_boundary_of_cocycle,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport.originalVertexFace_map,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport.originalCapTwoFour_natural,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport.originalCapTwoFour_vanishes_on_subspace,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport.originalCapTwoFour_relative_chain_difference
  ] do
    if env.contains name then
      throwError "Original cap chain transport already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The actual front-two/back-three cap of an original five-chain. -/
def originalCapTwoFive (φ : Cochain 2 X) : Chain 5 X →ₗ[ℤ] Chain 3 X :=
  (integralSingularChainBasis 5 X).constr ℕ (fun σ =>
    φ (integralSimplexChain 2 (originalVertexFace ![0, 1, 2] σ)) •
      integralSimplexChain 3 (originalVertexFace ![2, 3, 4, 5] σ))

theorem originalCapTwoFive_simplex (φ : Cochain 2 X)
    (σ : integralSingularSimplex 5 X) :
    originalCapTwoFive φ (integralSimplexChain 5 σ) =
      φ (integralSimplexChain 2 (originalVertexFace ![0, 1, 2] σ)) •
        integralSimplexChain 3 (originalVertexFace ![2, 3, 4, 5] σ) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 5 X).constr_basis ℕ _ σ

/-- The literal six-vertex boundary identity. The original cocycle equation
on [0,1,2,3] combines precisely the first three original boundary terms. -/
theorem originalCapTwoFive_boundary_on_simplex (φ : Cochain 2 X)
    (hφ : ∀ b : Chain 3 X, φ ((integralSingularChains X).d 3 2 b) = 0)
    (σ : integralSingularSimplex 5 X) :
    (integralSingularChains X).d 3 2
        (originalCapTwoFive φ (integralSimplexChain 5 σ)) =
      capTwoFour X φ
        ((integralSingularChains X).d 5 4 (integralSimplexChain 5 σ)) := by
  have hf0 : (TopCat.toSSet.obj (TopCat.of X)).δ 0
      (originalVertexFace ![0, 1, 2, 3] σ) = originalVertexFace ![1, 2, 3] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hf1 : (TopCat.toSSet.obj (TopCat.of X)).δ 1
      (originalVertexFace ![0, 1, 2, 3] σ) = originalVertexFace ![0, 2, 3] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hf2 : (TopCat.toSSet.obj (TopCat.of X)).δ 2
      (originalVertexFace ![0, 1, 2, 3] σ) = originalVertexFace ![0, 1, 3] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hf3 : (TopCat.toSSet.obj (TopCat.of X)).δ 3
      (originalVertexFace ![0, 1, 2, 3] σ) = originalVertexFace ![0, 1, 2] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hb0 : (TopCat.toSSet.obj (TopCat.of X)).δ 0
      (originalVertexFace ![2, 3, 4, 5] σ) = originalVertexFace ![3, 4, 5] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hb1 : (TopCat.toSSet.obj (TopCat.of X)).δ 1
      (originalVertexFace ![2, 3, 4, 5] σ) = originalVertexFace ![2, 4, 5] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hb2 : (TopCat.toSSet.obj (TopCat.of X)).δ 2
      (originalVertexFace ![2, 3, 4, 5] σ) = originalVertexFace ![2, 3, 5] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hb3 : (TopCat.toSSet.obj (TopCat.of X)).δ 3
      (originalVertexFace ![2, 3, 4, 5] σ) = originalVertexFace ![2, 3, 4] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hA0 : originalVertexFace ![0, 1, 2]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) = originalVertexFace ![1, 2, 3] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hB0 : originalVertexFace ![2, 3, 4]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) = originalVertexFace ![3, 4, 5] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hA1 : originalVertexFace ![0, 1, 2]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) = originalVertexFace ![0, 2, 3] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hB1 : originalVertexFace ![2, 3, 4]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) = originalVertexFace ![3, 4, 5] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hA2 : originalVertexFace ![0, 1, 2]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) = originalVertexFace ![0, 1, 3] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hB2 : originalVertexFace ![2, 3, 4]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) = originalVertexFace ![3, 4, 5] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hA3 : originalVertexFace ![0, 1, 2]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ) = originalVertexFace ![0, 1, 2] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hB3 : originalVertexFace ![2, 3, 4]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ) = originalVertexFace ![2, 4, 5] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hA4 : originalVertexFace ![0, 1, 2]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 4 σ) = originalVertexFace ![0, 1, 2] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hB4 : originalVertexFace ![2, 3, 4]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 4 σ) = originalVertexFace ![2, 3, 5] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hA5 : originalVertexFace ![0, 1, 2]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 5 σ) = originalVertexFace ![0, 1, 2] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hB5 : originalVertexFace ![2, 3, 4]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 5 σ) = originalVertexFace ![2, 3, 4] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 6 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hcoeff :
      φ (integralSimplexChain 2 (originalVertexFace ![1, 2, 3] σ)) -
        φ (integralSimplexChain 2 (originalVertexFace ![0, 2, 3] σ)) +
        φ (integralSimplexChain 2 (originalVertexFace ![0, 1, 3] σ)) =
      φ (integralSimplexChain 2 (originalVertexFace ![0, 1, 2] σ)) := by
    have h3 := hφ (integralSimplexChain 3 (originalVertexFace ![0, 1, 2, 3] σ))
    simp [integralSimplexChain_boundary, Fin.sum_univ_succ, hf0, hf1, hf2, hf3] at h3
    linarith
  rw [originalCapTwoFive_simplex, map_zsmul,
    integralSimplexChain_boundary 2 (originalVertexFace ![2, 3, 4, 5] σ),
    integralSimplexChain_boundary 4 σ]
  simp [Fin.sum_univ_succ, originalCapTwoFour_simplex, hb0, hb1, hb2, hb3,
    hA0, hA1, hA2, hA3, hA4, hA5, hB0, hB1, hB2, hB3, hB4, hB5, ← hcoeff,
    zsmul_add, zsmul_sub, add_zsmul, sub_zsmul]
  <;> abel

/-- The same literal boundary identity on EVERY original five-chain. -/
theorem originalCapTwoFive_boundary_of_cocycle (φ : Cochain 2 X)
    (hφ : ∀ b : Chain 3 X, φ ((integralSingularChains X).d 3 2 b) = 0)
    (b : Chain 5 X) :
    (integralSingularChains X).d 3 2 (originalCapTwoFive φ b) =
      capTwoFour X φ ((integralSingularChains X).d 5 4 b) := by
  have hm : ((integralSingularChains X).d 3 2).hom.comp (originalCapTwoFive φ) =
      (capTwoFour X φ).comp ((integralSingularChains X).d 5 4).hom := by
    apply (integralSingularChainBasis 5 X).ext
    intro σ
    rw [integralSingularChainBasis_apply]
    exact originalCapTwoFive_boundary_on_simplex φ hφ σ
  exact congrArg (fun f : Chain 5 X →ₗ[ℤ] Chain 2 X => f b) hm

/-- Literal vertex restriction commutes with the SAME actual continuous map. -/
theorem originalVertexFace_map (f : C(X, Y)) {n m : ℕ}
    (v : Fin (m + 1) → Fin (n + 1)) (σ : integralSingularSimplex n X) :
    originalVertexFace v (integralSingularSimplexMap n f σ) =
      integralSingularSimplexMap m f (originalVertexFace v σ) := by
  apply (integralSingularSimplexEquiv m Y).injective
  apply ContinuousMap.ext
  intro t
  rw [originalVertexFace_apply, integralSingularSimplexMap_apply,
    integralSingularSimplexMap_apply]
  simp only [ContinuousMap.comp_apply, originalVertexFace_apply]

/-- Original cap naturality, with the actual degree-two chain-map pullback
of the same literal integer cochain and the actual degree-four pushforward. -/
theorem originalCapTwoFour_natural (f : C(X, Y)) (φ : Cochain 2 Y)
    (c : Chain 4 X) :
    (integralSingularChainMap f).f 2
        (capTwoFour X (φ.comp ((integralSingularChainMap f).f 2).hom) c) =
      capTwoFour Y φ ((integralSingularChainMap f).f 4 c) := by
  have hm : ((integralSingularChainMap f).f 2).hom.comp
        (capTwoFour X (φ.comp ((integralSingularChainMap f).f 2).hom)) =
      (capTwoFour Y φ).comp ((integralSingularChainMap f).f 4).hom := by
    apply (integralSingularChainBasis 4 X).ext
    intro σ
    simp only [LinearMap.comp_apply, integralSingularChainBasis_apply,
      originalCapTwoFour_simplex, map_zsmul, integralSimplexChain_map,
      originalVertexFace_map]
  exact congrArg (fun g : Chain 4 X →ₗ[ℤ] Chain 2 Y => g c) hm

/-- An original cochain relative to A kills the original cap of EVERY
four-chain actually carried by that SAME A. -/
theorem originalCapTwoFour_vanishes_on_subspace (A : Set X) (φ : Cochain 2 X)
    (hφ : RelativeCochain 2 A φ) (c : Chain 4 X) (hc : SupportedIn 4 A c) :
    capTwoFour X φ c = 0 := by
  have hle : integralSingularChainsIn 4 A ≤ LinearMap.ker (capTwoFour X φ) := by
    apply Submodule.span_le.mpr
    rintro q ⟨σ, hσ, rfl⟩
    change capTwoFour X φ (integralSimplexChain 4 σ) = 0
    rw [originalCapTwoFour_simplex,
      hφ _ (originalVertexFace_supported A ![0, 1, 2] σ hσ), zero_smul]
  apply hle
  rw [integralSingularChainsIn_eq_range]
  exact hc

/-- The SAME supplied five-chain gives the explicit three-chain relating
caps of c and e. The original c - e - d b sign and original carrier are
retained; neither a duality theorem nor a new representative is assumed. -/
theorem originalCapTwoFour_relative_chain_difference (A : Set X)
    (φ : Cochain 2 X) (hφ : RelativeCocycleTwo A φ)
    (c e : Chain 4 X) (b : Chain 5 X)
    (hce : SupportedIn 4 A (c - e - (integralSingularChains X).d 5 4 b)) :
    (integralSingularChains X).d 3 2 (originalCapTwoFive φ b) =
      capTwoFour X φ c - capTwoFour X φ e := by
  have hz := originalCapTwoFour_vanishes_on_subspace A φ hφ.1 _ hce
  rw [map_sub, map_sub, sub_eq_zero] at hz
  exact (originalCapTwoFive_boundary_of_cocycle φ hφ.2 b).trans hz.symm

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport
end
end ExceptionalOutputGroup3ExactBody01

section ExceptionalOutputGroup3ExactBody02

/-!
Literal original 24-simplex cap calculation in base/normal coordinates.

The original E4 coordinates are (base0, base1, normal0, normal1). The
unchanged signed four-cube is capped with the original front012/back234
formula and projected to the first two coordinates. Twenty front faces
have one normal coordinate identically -1, so a cochain relative to the
actual nonzero-normal subspace kills them. The remaining four permutations
factor as the SIGNED SUM of the two original normal triangles times the
unchanged positive base square. No individual triangle is assigned value1.

The even 2+2 block permutation is calculated explicitly. No class, degree,
normalization, fundamental-chain or cap-matrix value is assumed. This is
the exact chain calculation subsequently used with the SAME physical
normal-disk map and SAME all-fiber normalized cocycle. The global4chain
localization and that actual substitution remain separate steps.

UNEXECUTED. No SOURCE, strict, restoration, adoption, PD, Q or Euler claim.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory AlgebraicTopology ContinuousMap
open scoped BigOperators
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare
open KnotHolonomy.ContractRevision20261026.NativeActualAlexanderWhitneyCycle
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualCapCubeFactorization.actualCapCubeBaseProjection,
    `KnotHolonomy.ContractRevision20261027.NativeActualCapCubeFactorization.actualCapCubeNormalSlice,
    `KnotHolonomy.ContractRevision20261027.NativeActualCapCubeFactorization.ActualCapCubeNormalComplement,
    `KnotHolonomy.ContractRevision20261027.NativeActualCapCubeFactorization.actualCapCubeFront_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualCapCubeFactorization.actualCapCube_projected_factorization
  ] do
    if env.contains name then
      throwError "Actual cap cube factorization already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualCapCubeFactorization

/-- The SAME first two real coordinates, in their original order. -/
def actualCapCubeBaseProjection : C(E4, E2) where
  toFun v := WithLp.toLp 2 ![v 0, v 1]
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> exact (EuclideanSpace.proj _).continuous

/-- The original normal square sits over the SAME base corner (-1,-1). -/
def actualCapCubeNormalSlice : C(E2, E4) where
  toFun v := WithLp.toLp 2 ![-1, -1, v 0, v 1]
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact (EuclideanSpace.proj 0).continuous
    · exact (EuclideanSpace.proj 1).continuous

def ActualCapCubeNormalComplement : Set E4 := {v | v 2 ≠ 0 ∨ v 3 ≠ 0}

private def p00 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
private def p01 : Equiv.Perm (Fin 4) := p00 * Equiv.swap 2 3
private def p10 : Equiv.Perm (Fin 4) := p00 * Equiv.swap 0 1
private def p11 : Equiv.Perm (Fin 4) := p00 * Equiv.swap 0 1 * Equiv.swap 2 3
private def surviving : Finset (Equiv.Perm (Fin 4)) := {p00, p01, p10, p11}

private theorem surviving_iff (π : Equiv.Perm (Fin 4)) :
    π ∈ surviving ↔ (π.symm 2).val < 2 ∧ (π.symm 3).val < 2 := by
  exact (show ∀ π : Equiv.Perm (Fin 4),
    π ∈ surviving ↔ (π.symm 2).val < 2 ∧ (π.symm 3).val < 2 by decide) π

private def simplex4 (π : Equiv.Perm (Fin 4)) : integralSingularSimplex 4 E4 :=
  affineSingularSimplex 4 (cubeVertex 4 π)

private def front (π : Equiv.Perm (Fin 4)) : integralSingularSimplex 2 E4 :=
  originalVertexFace ![0, 1, 2] (simplex4 π)

private def back (π : Equiv.Perm (Fin 4)) : integralSingularSimplex 2 E4 :=
  originalVertexFace ![2, 3, 4] (simplex4 π)

private theorem vertexFace_affine {n m : ℕ}
    (v : Fin (n + 1) → E4) (w : Fin (m + 1) → Fin (n + 1)) :
    originalVertexFace w (affineSingularSimplex n v) =
      affineSingularSimplex m (v ∘ w) := by
  apply (integralSingularSimplexEquiv m E4).injective
  apply ContinuousMap.ext
  intro t
  rw [originalVertexFace_apply]
  simp only [affineSingularSimplex, Equiv.apply_symm_apply, ContinuousMap.comp_apply]
  exact affineSimplexMap_map w v t

private theorem front_coordinate (π : Equiv.Perm (Fin 4)) (i : Fin 4)
    (hi : 2 ≤ (π.symm i).val) (t : Convexity.StdSimplex ℝ (Fin 3)) :
    integralSingularSimplexEquiv 2 E4 (front π) t i = -1 := by
  have hv (j : Fin 3) : cubeVertex 4 π (![0, 1, 2] j) i = -1 := by
    change (if (π.symm i).val < (![0, 1, 2] j : Fin 5).val then (1 : ℝ) else -1) = -1
    have hj : (![0, 1, 2] j : Fin 5).val ≤ 2 := by fin_cases j <;> decide
    rw [if_neg (by omega)]
  rw [front, simplex4, vertexFace_affine]
  simp only [affineSingularSimplex, Equiv.apply_symm_apply]
  calc
    affineSimplexMap (cubeVertex 4 π ∘ ![0, 1, 2]) t i =
        ∑ j : Fin 3, t.weights j * cubeVertex 4 π (![0, 1, 2] j) i := by
      simp [affineSimplexMap, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply]
    _ = -(∑ j : Fin 3, t.weights j) := by
      simp_rw [hv, mul_neg_one]
      rw [Finset.sum_neg_distrib]
    _ = -1 := congrArg Neg.neg t.total_of_fintype

/-- Every excluded front has an ACTUAL normal coordinate -1. Hence its
whole original simplex, rather than merely its vertices, misses the zero
normal plane. No value of the cochain is assumed here. -/
theorem actualCapCubeFront_supported (π : Equiv.Perm (Fin 4))
    (hπ : ¬ ((π.symm 2).val < 2 ∧ (π.symm 3).val < 2)) :
    SupportedIn 2 ActualCapCubeNormalComplement
      (integralSimplexChain 2 (originalVertexFace ![0, 1, 2]
        (affineSingularSimplex 4 (cubeVertex 4 π)))) := by
  rw [SupportedIn, ← integralSingularChainsIn_eq_range]
  apply Submodule.subset_span
  refine ⟨front π, ?_, rfl⟩
  rintro _ ⟨t, rfl⟩
  change integralSingularSimplexEquiv 2 E4 (front π) t 2 ≠ 0 ∨
    integralSingularSimplexEquiv 2 E4 (front π) t 3 ≠ 0
  have h : 2 ≤ (π.symm 2).val ∨ 2 ≤ (π.symm 3).val := by omega
  rcases h with h | h
  · left
    rw [front_coordinate π 2 h t]
    norm_num
  · right
    rw [front_coordinate π 3 h t]
    norm_num

private def plane (τ : Equiv.Perm (Fin 2)) : integralSingularSimplex 2 E2 :=
  (integralSingularSimplexEquiv 2 E2).symm (originalPlaneCubeSimplex 0 1 τ)

private theorem front_four :
    front p00 = integralSingularSimplexMap 2 actualCapCubeNormalSlice (plane 1) ∧
    front p01 = integralSingularSimplexMap 2 actualCapCubeNormalSlice (plane 1) ∧
    front p10 = integralSingularSimplexMap 2 actualCapCubeNormalSlice (plane (Equiv.swap 0 1)) ∧
    front p11 = integralSingularSimplexMap 2 actualCapCubeNormalSlice (plane (Equiv.swap 0 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply (integralSingularSimplexEquiv 2 E4).injective <;>
    apply ContinuousMap.ext <;> intro t <;>
    have ht : t.weights 0 + t.weights 1 + t.weights 2 = 1 := by
      have htotal : (∑ j : Fin 3, t.weights j) = 1 := t.total_of_fintype
      rw [Fin.sum_univ_three] at htotal
      exact htotal
  all_goals
    rw [front, simplex4, vertexFace_affine, integralSingularSimplexMap_apply]
    simp only [affineSingularSimplex, plane, Equiv.apply_symm_apply,
      ContinuousMap.comp_apply]
    ext i
    fin_cases i <;>
      simp [actualCapCubeNormalSlice, originalPlaneCubeSimplex, affineSimplexMap,
        cubeSimplexValue, cubeVertex, p00, p01, p10, p11,
        Equiv.Perm.mul_def, Equiv.swap_apply_def, Equiv.Perm.one_def,
        Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply] <;> linarith

private theorem back_four :
    integralSingularSimplexMap 2 actualCapCubeBaseProjection (back p00) = plane 1 ∧
    integralSingularSimplexMap 2 actualCapCubeBaseProjection (back p01) = plane (Equiv.swap 0 1) ∧
    integralSingularSimplexMap 2 actualCapCubeBaseProjection (back p10) = plane 1 ∧
    integralSingularSimplexMap 2 actualCapCubeBaseProjection (back p11) = plane (Equiv.swap 0 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply (integralSingularSimplexEquiv 2 E2).injective <;>
    apply ContinuousMap.ext <;> intro t
  all_goals
    rw [back, simplex4, vertexFace_affine, integralSingularSimplexMap_apply]
    simp only [affineSingularSimplex, plane, Equiv.apply_symm_apply,
      ContinuousMap.comp_apply]
    ext i
    fin_cases i <;>
      simp [actualCapCubeBaseProjection, originalPlaneCubeSimplex, affineSimplexMap,
        cubeSimplexValue, cubeVertex, p00, p01, p10, p11,
        Equiv.Perm.mul_def, Equiv.swap_apply_def, Equiv.Perm.one_def,
        Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply] <;> ring

/-- Exact factorization of the original cap as an equality of literal
integer chains. The single scalar is the value on the whole positive normal
square, and the remaining chain is the whole positive original base square. -/
theorem actualCapCube_projected_factorization (φ : Cochain 2 E4)
    (hφ : RelativeCochain 2 ActualCapCubeNormalComplement φ) :
    (integralSingularChainMap actualCapCubeBaseProjection).f 2
      (capTwoFour E4 φ (cubeChain 4 originalAmbientCubeSimplex)) =
      φ ((integralSingularChainMap actualCapCubeNormalSlice).f 2
        (cubeChain 2 (originalPlaneCubeSimplex 0 1))) •
          cubeChain 2 (originalPlaneCubeSimplex 0 1) := by
  classical
  let T (π : Equiv.Perm (Fin 4)) : Chain 2 E2 :=
    ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
      (φ (integralSimplexChain 2 (front π)) • integralSimplexChain 2
        (integralSingularSimplexMap 2 actualCapCubeBaseProjection (back π)))
  have hzero (π : Equiv.Perm (Fin 4)) (hπ : π ∉ surviving) : T π = 0 := by
    have hz := hφ _ (actualCapCubeFront_supported π
      (fun h => hπ ((surviving_iff π).mpr h)))
    change ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
      (φ (integralSimplexChain 2 (front π)) • _) = 0
    rw [show φ (integralSimplexChain 2 (front π)) = 0 from hz,
      zero_zsmul, zsmul_zero]
  have hsum : (∑ π : Equiv.Perm (Fin 4), T π) = ∑ π ∈ surviving, T π := by
    exact (Finset.sum_subset (Finset.subset_univ _) (fun π _ hπ => hzero π hπ)).symm
  have hdistinct : p00 ≠ p01 ∧ p00 ≠ p10 ∧ p00 ≠ p11 ∧
      p01 ≠ p10 ∧ p01 ≠ p11 ∧ p10 ≠ p11 := by decide
  have hsign :
      ((Equiv.Perm.sign p00 : ℤˣ) : ℤ) = 1 ∧
      ((Equiv.Perm.sign p01 : ℤˣ) : ℤ) = -1 ∧
      ((Equiv.Perm.sign p10 : ℤˣ) : ℤ) = -1 ∧
      ((Equiv.Perm.sign p11 : ℤˣ) : ℤ) = 1 := by
    norm_num [p00, p01, p10, p11, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (show (0 : Fin 4) ≠ 2 by decide),
      Equiv.Perm.sign_swap (show (1 : Fin 4) ≠ 3 by decide),
      Equiv.Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide),
      Equiv.Perm.sign_swap (show (0 : Fin 4) ≠ 1 by decide)]
  calc
    _ = ∑ π : Equiv.Perm (Fin 4), T π := by
      simp only [cubeChain, map_sum, map_zsmul, T,
        originalCapTwoFour_simplex, integralSimplexChain_map] <;> rfl
    _ = T p00 + (T p01 + (T p10 + T p11)) := by
      rw [hsum]
      simp [surviving, hdistinct.1, hdistinct.2.1, hdistinct.2.2.1,
        hdistinct.2.2.2.1, hdistinct.2.2.2.2.1, hdistinct.2.2.2.2.2]
    _ = _ := by
      simp only [T, hsign.1, hsign.2.1, hsign.2.2.1, hsign.2.2.2,
        front_four.1, front_four.2.1, front_four.2.2.1, front_four.2.2.2,
        back_four.1, back_four.2.1, back_four.2.2.1, back_four.2.2.2,
        originalCubeChain_two, map_sub, integralSimplexChain_map,
        one_zsmul, neg_one_zsmul, sub_zsmul, zsmul_sub, plane]
      abel

end KnotHolonomy.ContractRevision20261027.NativeActualCapCubeFactorization
end
end ExceptionalOutputGroup3ExactBody02

section ExceptionalOutputGroup3ExactBody03

/-!
Actual local four-chain and cap transport for the SAME ambient fundamental chain.

The already constructed all-degree excision is applied in degree four to the
SAME original zW, whose original boundary actually lies in C_y. Original
cycle/cokernel surjectivity supplies an actual local four-chain; the existing
relative-class equality criterion supplies an actual global five-chain.
Consequently zW minus this literal local image minus that five-chain boundary
is carried by C_y. The original AW cap transport uses this SAME carrier and
five-chain, with the SAME all-fiber normalized integer cocycle.

The local four-chain is chosen once, before the cocycle and every subsequent
fiber comparison. The same relation also holds modulo the complement of
EVERY point of the original exceptional sphere. Neither a local fundamental
class, a support decomposition, a bounding chain nor a Thom/cap identity is
introduced as a final assumption.

UNEXECUTED. The final local cap is an actual two-cycle and its global image
is homologous to the cap of the SAME zW. Identifying that local cap with the
positive exceptional generator is still OPEN. No cap-minus-identity, PD,
intersection Q, normal/ambient Euler, signature or whole Thom--Euler credit
is asserted. Source/strict/restore/adoption gates remain separate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function CategoryTheory CategoryTheory.Limits ContinuousMap
open scoped Topology
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualAlexanderWhitneyCycle
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientFundamentalCycle
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
open KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy
open KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeCocycles
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalAmbientFourChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalLocalFourClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.exists_actualExceptionalLocalFourChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalLocalFourChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalLocalFourChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalLocalFourChain_class,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalLocalFourChain_global_comparison,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalLocalFourChain_global_point_comparison,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalLocalCapTwoChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.actualExceptionalLocalCapTwoChain_cycle,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain.exists_actualExceptionalNormalizedCapComparison
  ] do
    if env.contains name then
      throwError "Actual exceptional local cap chain already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain

variable {K : Representative}

private theorem support_mono {X : Type} [TopologicalSpace X] (n : ℕ)
    {A B : Set X} (hAB : A ⊆ B) (c : Chain n X) (hc : SupportedIn n A c) :
    SupportedIn n B c := by
  change c ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion A)).f n).hom at hc
  change c ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion B)).f n).hom
  rw [← integralSingularChainsIn_eq_range] at hc ⊢
  exact integralSingularChainsIn_mono n hAB hc

/-- The SAME zW has boundary in the actual exceptional complement, because
its already supplied intrinsic-boundary carrier lies there. -/
theorem actualExceptionalAmbientFourChain_boundary_supported
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    SupportedIn 3 (ActualExceptionalComplement d y)
      ((integralSingularChains (GlobalBlowup d)).d 4 3
        (actualOriginalAmbientBoundaryFourChain d)) :=
  support_mono 3 (actualOriginalBoundary_subset_exceptionalComplement d y) _
    (actualOriginalAmbientBoundaryFourChain_boundary_supported d)

/-- The actual degree-four inverse of the SAME local-inclusion excision map. -/
def actualExceptionalLocalFourClass (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    integralRelativeHomology 4 (actualPuncturedLocal d y) :=
  (actualExceptionalPairExcisionEquiv 4 d y).symm
    (originalRelativeFourClass (ActualExceptionalComplement d y)
      (actualOriginalAmbientBoundaryFourChain d)
      (actualExceptionalAmbientFourChain_boundary_supported d y))

/-- Actual cycle and original quotient surjectivity produce a literal local
four-chain with the required punctured-local boundary and SAME class. -/
theorem exists_actualExceptionalLocalFourChain (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    ∃ (c : Chain 4 (globalLocalOpen d y))
      (hc : SupportedIn 3 (actualPuncturedLocal d y)
        ((integralSingularChains (globalLocalOpen d y)).d 4 3 c)),
      originalRelativeFourClass (actualPuncturedLocal d y) c hc =
        actualExceptionalLocalFourClass d y := by
  let A := actualPuncturedLocal d y
  obtain ⟨c, hc⟩ := moduleHomologyClass_surjective
    ((integralRelativeChains A).sc 4) (actualExceptionalLocalFourClass d y)
  obtain ⟨z, hz⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion A)) 4 c.val
  have hcycle : (integralRelativeChains A).d 4 3 c.val = 0 := by
    have h := c.property
    change (integralRelativeChains A).d 4 ((ComplexShape.down ℕ).next 4) c.val = 0 at h
    rwa [ChainComplex.next_nat_succ 3] at h
  have hcomm := congrArg (fun k : (integralSingularChains (globalLocalOpen d y)).X 4 ⟶
      (integralRelativeChains A).X 3 => k z) ((integralRelativeChainSequence A).g.comm 4 3)
  change (integralRelativeChains A).d 4 3 ((integralRelativeChainSequence A).g.f 4 z) =
    (integralRelativeChainSequence A).g.f 3
      ((integralSingularChains (globalLocalOpen d y)).d 4 3 z) at hcomm
  have hb : SupportedIn 3 A ((integralSingularChains (globalLocalOpen d y)).d 4 3 z) := by
    apply (originalRelativeProjection_eq_zero_iff 3 A _).mp
    exact hcomm.symm.trans ((congrArg ((integralRelativeChains A).d 4 3) hz).trans hcycle)
  refine ⟨z, hb, ?_⟩
  have he : originalRelativeFourCycle A z hb = c := Subtype.ext hz
  exact (congrArg (moduleHomologyClass ((integralRelativeChains A).sc 4)) he).trans hc

/-- One actual local chain is chosen BEFORE every cocycle or fiber parameter. -/
def actualExceptionalLocalFourChain (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Chain 4 (globalLocalOpen d y) :=
  Classical.choose (exists_actualExceptionalLocalFourChain d y)

theorem actualExceptionalLocalFourChain_boundary_supported
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    SupportedIn 3 (actualPuncturedLocal d y)
      ((integralSingularChains (globalLocalOpen d y)).d 4 3
        (actualExceptionalLocalFourChain d y)) :=
  Classical.choose (Classical.choose_spec (exists_actualExceptionalLocalFourChain d y))

theorem actualExceptionalLocalFourChain_class
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    originalRelativeFourClass (actualPuncturedLocal d y)
      (actualExceptionalLocalFourChain d y)
      (actualExceptionalLocalFourChain_boundary_supported d y) =
        actualExceptionalLocalFourClass d y :=
  Classical.choose_spec (Classical.choose_spec (exists_actualExceptionalLocalFourChain d y))

/-- The actual inverse class and the SAME inclusion map give an ACTUAL global
five-chain with the original zW - localImage - d b sign and SAME C_y carrier. -/
theorem actualExceptionalLocalFourChain_global_comparison
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    HomologousModulo 4 (ActualExceptionalComplement d y)
      (actualOriginalAmbientBoundaryFourChain d)
      ((integralSingularChainMap (actualLocalInclusionMap d y)).f 4
        (actualExceptionalLocalFourChain d y)) := by
  apply (originalRelativeFourClass_eq_iff (ActualExceptionalComplement d y) _ _
    (actualExceptionalAmbientFourChain_boundary_supported d y)
    (originalRelativeFourChain_map_boundary_supported (actualLocalInclusionMap d y)
      (actualPuncturedLocalInclusion_mapsTo d y) (actualExceptionalLocalFourChain d y)
      (actualExceptionalLocalFourChain_boundary_supported d y))).mp
  have h : integralRelativeHomologyMap 4 (actualLocalInclusionMap d y)
      (actualPuncturedLocalInclusion_mapsTo d y)
      (originalRelativeFourClass (actualPuncturedLocal d y)
        (actualExceptionalLocalFourChain d y)
        (actualExceptionalLocalFourChain_boundary_supported d y)) =
      originalRelativeFourClass (ActualExceptionalComplement d y)
        (actualOriginalAmbientBoundaryFourChain d)
        (actualExceptionalAmbientFourChain_boundary_supported d y) := by
    rw [← actualExceptionalPairExcisionEquiv_toLinearMap]
    change actualExceptionalPairExcisionEquiv 4 d y
      (originalRelativeFourClass (actualPuncturedLocal d y)
        (actualExceptionalLocalFourChain d y)
        (actualExceptionalLocalFourChain_boundary_supported d y)) = _
    rw [actualExceptionalLocalFourChain_class, actualExceptionalLocalFourClass,
      LinearEquiv.apply_symm_apply]
  exact h.symm.trans (originalRelativeFourClass_map (actualLocalInclusionMap d y)
    (actualPuncturedLocalInclusion_mapsTo d y) (actualExceptionalLocalFourChain d y)
    (actualExceptionalLocalFourChain_boundary_supported d y))

/-- The SAME chain comparison retains the original local orientation at
EVERY point of the exceptional sphere; its carrier is only enlarged here. -/
theorem actualExceptionalLocalFourChain_global_point_comparison
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (s : BlowupSphere) :
    HomologousModulo 4 ({globalExceptionalMap d y s}ᶜ : Set (GlobalBlowup d))
      (actualOriginalAmbientBoundaryFourChain d)
      ((integralSingularChainMap (actualLocalInclusionMap d y)).f 4
        (actualExceptionalLocalFourChain d y)) := by
  obtain ⟨b, hb⟩ := actualExceptionalLocalFourChain_global_comparison d y
  refine ⟨b, support_mono 4 ?_ _ hb⟩
  intro q hq he
  have he' : q = globalExceptionalMap d y s := he
  exact hq (he'.symm ▸ (show globalExceptionalMap d y s ∈
    range (globalExceptionalMap d y) from ⟨s, rfl⟩))

private def localPullback (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d)) : Cochain 2 (globalLocalOpen d y) :=
  φ.comp ((integralSingularChainMap (actualLocalInclusionMap d y)).f 2).hom

private theorem localPullback_relative (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d)) (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ) :
    RelativeCocycleTwo (actualPuncturedLocal d y) (localPullback d y φ) := by
  let f := actualLocalInclusionMap d y
  let hf := actualPuncturedLocalInclusion_mapsTo d y
  constructor
  · rintro c ⟨a, ha⟩
    change φ ((integralSingularChainMap f).f 2 c) = 0
    apply hφ.1
    refine ⟨(integralSingularChainMap (singularPairRestriction f hf)).f 2 a, ?_⟩
    have h := congrArg (fun k : integralSingularChains (actualPuncturedLocal d y) ⟶
      integralSingularChains (GlobalBlowup d) => k.f 2 a)
      (integralSingularChainMap_pair_square f hf)
    change (integralSingularChainMap f).f 2
      ((integralSingularChainMap (singularSubspaceInclusion (actualPuncturedLocal d y))).f 2 a) =
      (integralSingularChainMap (singularSubspaceInclusion (ActualExceptionalComplement d y))).f 2
        ((integralSingularChainMap (singularPairRestriction f hf)).f 2 a) at h
    exact h.symm.trans (congrArg ((integralSingularChainMap f).f 2) ha)
  · intro b
    change φ ((integralSingularChainMap f).f 2
      ((integralSingularChains (globalLocalOpen d y)).d 3 2 b)) = 0
    have h := congrArg (fun k : (integralSingularChains (globalLocalOpen d y)).X 3 ⟶
      (integralSingularChains (GlobalBlowup d)).X 2 => k b)
      ((integralSingularChainMap f).comm 3 2)
    change (integralSingularChains (GlobalBlowup d)).d 3 2
      ((integralSingularChainMap f).f 3 b) =
      (integralSingularChainMap f).f 2
        ((integralSingularChains (globalLocalOpen d y)).d 3 2 b) at h
    rw [← h]
    exact hφ.2 _

/-- Literal original local AW cap, with the actual pulled-back SAME cocycle. -/
def actualExceptionalLocalCapTwoChain (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d)) : Chain 2 (globalLocalOpen d y) :=
  capTwoFour (globalLocalOpen d y) (localPullback d y φ) (actualExceptionalLocalFourChain d y)

theorem actualExceptionalLocalCapTwoChain_cycle
    (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d)) (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ) :
    (integralSingularChains (globalLocalOpen d y)).d 2 1
      (actualExceptionalLocalCapTwoChain d y φ) = 0 :=
  originalCapTwoFour_cycle_of_relative (actualPuncturedLocal d y)
    (actualExceptionalLocalFourChain d y) (actualExceptionalLocalFourChain_boundary_supported d y)
    (localPullback d y φ) (localPullback_relative d y φ hφ)

/-- Actual JOINT supply: the SAME global fundamental chain, one actual local
four-chain, an actual five-chain, and the SAME all-fiber normalized cocycle.
Their original global/local caps differ by the displayed actual three-boundary.
No local cap class or intersection value is supplied as a hypothesis. -/
theorem exists_actualExceptionalNormalizedCapComparison
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ∃ (b : Chain 5 (GlobalBlowup d)) (φ : Cochain 2 (GlobalBlowup d)),
      AmbientFundamentalCycle d (actualOriginalAmbientBoundaryFourChain d) ∧
      RelativeCocycleTwo (ActualExceptionalComplement d y) φ ∧
      RelativeCocycleTwo (OriginalBoundary d) φ ∧
      (∀ (c : Chain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d)),
        RepresentsH2 c h → φ c = -actualGlobalH2ExceptionalCoordinates d h y) ∧
      (∀ (south : Bool) (a : ℂ) (rho : ℝ) (hrho : 0 < rho)
        (hrhoR : rho < (disjointDoublePointSites d y).radius),
        φ (actualExceptionalFiberDiskChain d y south a rho hrho hrhoR) = 1) ∧
      (integralSingularChains (globalLocalOpen d y)).d 2 1
        (actualExceptionalLocalCapTwoChain d y φ) = 0 ∧
      SupportedIn 4 (ActualExceptionalComplement d y)
        (actualOriginalAmbientBoundaryFourChain d -
          (integralSingularChainMap (actualLocalInclusionMap d y)).f 4
            (actualExceptionalLocalFourChain d y) -
          (integralSingularChains (GlobalBlowup d)).d 5 4 b) ∧
      (integralSingularChains (GlobalBlowup d)).d 3 2 (originalCapTwoFive φ b) =
        capTwoFour (GlobalBlowup d) φ (actualOriginalAmbientBoundaryFourChain d) -
          (integralSingularChainMap (actualLocalInclusionMap d y)).f 2
            (actualExceptionalLocalCapTwoChain d y φ) := by
  obtain ⟨b, hb⟩ := actualExceptionalLocalFourChain_global_comparison d y
  obtain ⟨φ, hC, hB, ha, _, hfiber⟩ := exists_actualExceptionalSupportedCocycle_allFibers_one d y
  refine ⟨b, φ, actualOriginalAmbientBoundaryFourChain_fundamental d, hC, hB, ha, hfiber,
    actualExceptionalLocalCapTwoChain_cycle d y φ hC, hb, ?_⟩
  have h := originalCapTwoFour_relative_chain_difference (ActualExceptionalComplement d y)
    φ hC (actualOriginalAmbientBoundaryFourChain d)
    ((integralSingularChainMap (actualLocalInclusionMap d y)).f 4
      (actualExceptionalLocalFourChain d y)) b hb
  exact h.trans (congrArg (fun c : Chain 2 (GlobalBlowup d) =>
    capTwoFour (GlobalBlowup d) φ (actualOriginalAmbientBoundaryFourChain d) - c)
    (originalCapTwoFour_natural (actualLocalInclusionMap d y) φ
      (actualExceptionalLocalFourChain d y)).symm)

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain
end
end ExceptionalOutputGroup3ExactBody03

section ExceptionalOutputGroup3ExactBody04

/-!
Actual substitution in the original signed 24-simplex cap calculation.

The SAME physical fiber proxy sends the original base coordinates through
the positive factor1/2 and the original normal coordinates through the
already constructed clipping map. Every point lands in the original local
radius R for every physical rho in (0,R). The sphere projection is exactly
the already qualified original sphere complex cube of radius1/2.

The pullback of the SAME C_y-relative cocycle supplies the actual nonzero-
normal carrier condition needed by the twenty vanishing front simplices.
The four remaining terms evaluate the WHOLE signed original normal square
at the actual base corner (-1-i)/2. That is literally one of the SAME
all-fiber disks, so its value is1. The resulting projected cap is an exact
integer-chain equality, not an assumed degree or local cap class.

The final joint result retains the SAME zW, actual c4, actual b5 and phi
from the existing local cap construction, before all south/rho quantifiers.
It does NOT yet identify this actual cube with that c4 modulo the puncture.
That actual local4 comparison and the necessary open-cover subdivision
remain separate. In particular no A-union-B carrier is silently treated
as a simplexwise A/B-small carrier. No PD/Q/Thom/Euler input is added.

UNEXECUTED. SOURCE, strict, restoration and adoption remain separate gates.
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
open KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalCubeChainTransport
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientFundamentalCycle
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
open KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy
open KnotHolonomy.ContractRevision20261027.NativeActualAxisDiskCaps
open KnotHolonomy.ContractRevision20261027.NativeActualAxisClippedSquare
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain
open KnotHolonomy.ContractRevision20261027.NativeActualCapCubeFactorization
open KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCubeProxy,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCubeProxy_complement_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCubeProxy_normalSquare,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCapCubeMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCapCubeSphereMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCapCubeMap_sphere_factorization,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCapCube_normalChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCapCube_sphereChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.actualExceptionalCapCube_projected_factorization,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap.exists_actualExceptionalNormalizedProjectedCubeCap
  ] do
    if env.contains name then
      throwError "Actual exceptional projected cube cap already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap

variable {K : Representative}

private def coordinateComplex (i j : Fin 4) : C(E4, ℂ) where
  toFun v := (v i : ℂ) + (v j : ℂ) * Complex.I
  continuous_toFun := by fun_prop

private theorem chain_comp_apply {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (n : ℕ)
    (f : C(X, Y)) (g : C(Y, Z)) (c : Chain n X) :
    (integralSingularChainMap (g.comp f)).f n c =
      (integralSingularChainMap g).f n ((integralSingularChainMap f).f n c) :=
  congrArg (fun k : integralSingularChains X ⟶ integralSingularChains Z => k.f n c)
    (integralSingularChainMap_comp f g)

private theorem supported_map {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (n : ℕ) (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : MapsTo f A B) (c : Chain n X) (hc : SupportedIn n A c) :
    SupportedIn n B ((integralSingularChainMap f).f n c) := by
  rw [SupportedIn, ← integralSingularChainsIn_eq_range] at hc ⊢
  exact integralSingularChainsIn_map n f hf hc

/-- Same ordered real coordinates. The positive base factor1/2 is exactly
the radius in the existing qualified SphereComplexOrientation supplier. -/
def actualExceptionalCubeProxy : C(E4, ActualExceptionalFiberProxy) where
  toFun v := ((1 / 2 : ℂ) * coordinateComplex 0 1 v,
    ⟨actualAxisClipValue (coordinateComplex 2 3 v), actualAxisClipValue_norm_le_one _⟩)
  continuous_toFun :=
    (continuous_const.mul (coordinateComplex 0 1).continuous).prodMk
      ((actualAxisClipValue_continuous.comp (coordinateComplex 2 3).continuous).subtype_mk _)

/-- The original punctured normal plane really lands in the proxy complement. -/
theorem actualExceptionalCubeProxy_complement_mapsTo :
    MapsTo actualExceptionalCubeProxy ActualCapCubeNormalComplement
      ActualExceptionalFiberProxyComplement := by
  intro v hv hz
  change actualAxisClipValue ((v 2 : ℂ) + (v 3 : ℂ) * Complex.I) = 0 at hz
  have h := (actualAxisClipValue_eq_zero_iff _).mp hz
  have hr : v 2 = 0 := by simpa using congrArg Complex.re h
  have hi : v 3 = 0 := by simpa using congrArg Complex.im h
  rcases hv with hv | hv
  · exact hv hr
  · exact hv hi

/-- The normal square is literally the original clipped square at the SAME
base corner. No triangle normalization or new representative is selected. -/
theorem actualExceptionalCubeProxy_normalSquare :
    (actualExceptionalCubeProxy.comp actualCapCubeNormalSlice).comp
        (originalPlaneSquareMap 0 1) =
      actualExceptionalFiberProxySquare ((1 / 2 : ℂ) * (-1 - Complex.I))
        1 zero_lt_one le_rfl := by
  apply ContinuousMap.ext
  intro q
  apply Prod.ext
  · change (1 / 2 : ℂ) * (((-1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) =
      (1 / 2 : ℂ) * (-1 - Complex.I)
    push_cast <;> ring
  · apply Subtype.ext
    change actualAxisClipValue
        (((originalPlaneSquareMap 0 1 q) 0 : ℂ) +
          ((originalPlaneSquareMap 0 1 q) 1 : ℂ) * Complex.I) =
      1 • actualAxisClipValue (actualAxisClippedSquareComplex q)
    rw [one_smul]
    apply congrArg actualAxisClipValue
    simp [originalPlaneSquareMap, actualAxisClippedSquareComplex]

/-- An actual map of the WHOLE E4 into the SAME original local piece for
every original physical rho<R. The normal clipping is identity near zero. -/
def actualExceptionalCapCubeMap (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (south : Bool) (rho : ℝ) (hrho : 0 < rho)
    (hR : rho < (disjointDoublePointSites d y).radius) :
    C(E4, globalLocalOpen d y) :=
  (actualExceptionalFiberLocalMap d y south rho hrho hR).comp actualExceptionalCubeProxy

def actualExceptionalCapCubeSphereMap (south : Bool) : C(E2, BlowupSphere) where
  toFun v := sphereComplexChartValue south
    ((1 / 2 : ℂ) * ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I))
  continuous_toFun := by
    have hc : Continuous (fun v : E2 =>
        (1 / 2 : ℂ) * ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)) := by fun_prop
    cases south
    · exact northSphere_continuous.comp hc
    · exact southSphere_continuous.comp hc

/-- Exact physical sphere projection, retaining both original complex charts. -/
theorem actualExceptionalCapCubeMap_sphere_factorization
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (south : Bool)
    (rho : ℝ) (hrho : 0 < rho) (hR : rho < (disjointDoublePointSites d y).radius) :
    (actualLocalSphereMap d y).comp (actualExceptionalCapCubeMap d y south rho hrho hR) =
      (actualExceptionalCapCubeSphereMap south).comp actualCapCubeBaseProjection := by
  apply ContinuousMap.ext
  intro v
  cases south <;> rfl

/-- The coefficient in the four surviving terms is the SAME actual normal
disk chain used by all-fiber normalization, at the explicit base corner. -/
theorem actualExceptionalCapCube_normalChain
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (south : Bool)
    (rho : ℝ) (hrho : 0 < rho) (hR : rho < (disjointDoublePointSites d y).radius) :
    (integralSingularChainMap ((actualLocalInclusionMap d y).comp
      (actualExceptionalCapCubeMap d y south rho hrho hR))).f 2
      ((integralSingularChainMap actualCapCubeNormalSlice).f 2
        (cubeChain 2 (originalPlaneCubeSimplex 0 1))) =
      actualExceptionalFiberDiskChain d y south
        ((1 / 2 : ℂ) * (-1 - Complex.I)) rho hrho hR := by
  let G := (actualLocalInclusionMap d y).comp
    (actualExceptionalCapCubeMap d y south rho hrho hR)
  have hm : (G.comp actualCapCubeNormalSlice).comp (originalPlaneSquareMap 0 1) =
      actualExceptionalFiberSquare d y south ((1 / 2 : ℂ) * (-1 - Complex.I))
        rho hrho hR := by
    apply ContinuousMap.ext
    intro q
    exact congrArg (actualExceptionalFiberGlobalMap d y south rho hrho hR)
      (congrArg (fun f : C(SquareZ, ActualExceptionalFiberProxy) => f q)
        actualExceptionalCubeProxy_normalSquare)
  calc
    _ = (integralSingularChainMap (G.comp actualCapCubeNormalSlice)).f 2
        (cubeChain 2 (originalPlaneCubeSimplex 0 1)) :=
      (chain_comp_apply 2 actualCapCubeNormalSlice G _).symm
    _ = (integralSingularChainMap (G.comp actualCapCubeNormalSlice)).f 2
        ((integralSingularChainMap (originalPlaneSquareMap 0 1)).f 2
          (square2ChainZ (ULift.up (1 : ℤ)))) := by
      rw [originalSquareChain_mapsTo_cubeChain]
    _ = (integralSingularChainMap
        ((G.comp actualCapCubeNormalSlice).comp (originalPlaneSquareMap 0 1))).f 2
          (square2ChainZ (ULift.up (1 : ℤ))) :=
      (chain_comp_apply 2 (originalPlaneSquareMap 0 1)
        (G.comp actualCapCubeNormalSlice) _).symm
    _ = actualExceptionalFiberDiskChain d y south
        ((1 / 2 : ℂ) * (-1 - Complex.I)) rho hrho hR := by
      rw [hm]
      rfl

/-- Literal equality with the already qualified positive sphere complex cube.
Its existing orientation proof is reused and is not reproved here. -/
theorem actualExceptionalCapCube_sphereChain (south : Bool) :
    (integralSingularChainMap (actualExceptionalCapCubeSphereMap south)).f 2
      (cubeChain 2 (originalPlaneCubeSimplex 0 1)) =
      cubeChain 2 (originalSphereComplexCube south 0) := by
  rw [originalCubeChain_two_map]
  apply congrArg (cubeChain 2)
  funext π
  apply ContinuousMap.ext
  intro t
  rw [originalSphereComplexCube_apply]
  change sphereComplexChartValue south
      ((1 / 2 : ℂ) * (((0 + (1 : ℝ) • cubeSimplexValue 2 π t) 0 : ℂ) +
        ((0 + (1 : ℝ) • cubeSimplexValue 2 π t) 1 : ℂ) * Complex.I)) =
    sphereComplexChartValue south
      (0 + (1 / 2 : ℂ) * ((cubeSimplexValue 2 π t 0 : ℂ) +
        (cubeSimplexValue 2 π t 1 : ℂ) * Complex.I))
  simp only [one_smul, zero_add]

/-- Actual substitution into the literal twenty-plus-four cap calculation.
The technical carrier condition is supplied from the SAME C_y-relative phi. -/
theorem actualExceptionalCapCube_projected_factorization
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (south : Bool)
    (rho : ℝ) (hrho : 0 < rho) (hR : rho < (disjointDoublePointSites d y).radius)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCochain 2 (ActualExceptionalComplement d y) φ) :
    (integralSingularChainMap (actualLocalSphereMap d y)).f 2
      (capTwoFour (globalLocalOpen d y)
        (φ.comp ((integralSingularChainMap (actualLocalInclusionMap d y)).f 2).hom)
        ((integralSingularChainMap (actualExceptionalCapCubeMap d y south rho hrho hR)).f 4
          (cubeChain 4 originalAmbientCubeSimplex))) =
      φ (actualExceptionalFiberDiskChain d y south
        ((1 / 2 : ℂ) * (-1 - Complex.I)) rho hrho hR) •
          cubeChain 2 (originalSphereComplexCube south 0) := by
  let g := actualExceptionalCapCubeMap d y south rho hrho hR
  let I := actualLocalInclusionMap d y
  let S := actualLocalSphereMap d y
  let G := I.comp g
  let ψ : Cochain 2 (globalLocalOpen d y) :=
    φ.comp ((integralSingularChainMap I).f 2).hom
  let χ : Cochain 2 E4 := φ.comp ((integralSingularChainMap G).f 2).hom
  have hcomp : ψ.comp ((integralSingularChainMap g).f 2).hom = χ := by
    ext c
    exact (congrArg φ (chain_comp_apply 2 g I c)).symm
  have hG : MapsTo G ActualCapCubeNormalComplement (ActualExceptionalComplement d y) :=
    (actualExceptionalFiberGlobalMap_complement_mapsTo d y south rho hrho hR).comp
      actualExceptionalCubeProxy_complement_mapsTo
  have hχ : RelativeCochain 2 ActualCapCubeNormalComplement χ := by
    intro c hc
    exact hφ _ (supported_map 2 G hG c hc)
  have hvalue : χ ((integralSingularChainMap actualCapCubeNormalSlice).f 2
      (cubeChain 2 (originalPlaneCubeSimplex 0 1))) =
      φ (actualExceptionalFiberDiskChain d y south
        ((1 / 2 : ℂ) * (-1 - Complex.I)) rho hrho hR) :=
    congrArg φ (actualExceptionalCapCube_normalChain d y south rho hrho hR)
  calc
    _ = (integralSingularChainMap S).f 2
        ((integralSingularChainMap g).f 2
          (capTwoFour E4 χ (cubeChain 4 originalAmbientCubeSimplex))) := by
      rw [← originalCapTwoFour_natural g ψ, hcomp]
    _ = (integralSingularChainMap (S.comp g)).f 2
        (capTwoFour E4 χ (cubeChain 4 originalAmbientCubeSimplex)) :=
      (chain_comp_apply 2 g S _).symm
    _ = (integralSingularChainMap
        ((actualExceptionalCapCubeSphereMap south).comp actualCapCubeBaseProjection)).f 2
        (capTwoFour E4 χ (cubeChain 4 originalAmbientCubeSimplex)) := by
      rw [actualExceptionalCapCubeMap_sphere_factorization d y south rho hrho hR]
    _ = (integralSingularChainMap (actualExceptionalCapCubeSphereMap south)).f 2
        ((integralSingularChainMap actualCapCubeBaseProjection).f 2
          (capTwoFour E4 χ (cubeChain 4 originalAmbientCubeSimplex))) :=
      chain_comp_apply 2 actualCapCubeBaseProjection (actualExceptionalCapCubeSphereMap south) _
    _ = χ ((integralSingularChainMap actualCapCubeNormalSlice).f 2
          (cubeChain 2 (originalPlaneCubeSimplex 0 1))) •
        (integralSingularChainMap (actualExceptionalCapCubeSphereMap south)).f 2
          (cubeChain 2 (originalPlaneCubeSimplex 0 1)) := by
      rw [actualCapCube_projected_factorization χ hχ, map_zsmul]
    _ = _ := by rw [hvalue, actualExceptionalCapCube_sphereChain]

/-- Actual JOINT supply with no additional final premise: the SAME phi and
five-chain retain their global/local comparison and normalize the projected
cap of EVERY actual physical cube in both charts and every rho in (0,R). -/
theorem exists_actualExceptionalNormalizedProjectedCubeCap
    (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ∃ (b : Chain 5 (GlobalBlowup d)) (φ : Cochain 2 (GlobalBlowup d)),
      AmbientFundamentalCycle d (actualOriginalAmbientBoundaryFourChain d) ∧
      RelativeCocycleTwo (ActualExceptionalComplement d y) φ ∧
      RelativeCocycleTwo (OriginalBoundary d) φ ∧
      (∀ (c : Chain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d)),
        RepresentsH2 c h → φ c = -actualGlobalH2ExceptionalCoordinates d h y) ∧
      (∀ (south : Bool) (a : ℂ) (rho : ℝ) (hrho : 0 < rho)
        (hR : rho < (disjointDoublePointSites d y).radius),
        φ (actualExceptionalFiberDiskChain d y south a rho hrho hR) = 1) ∧
      (integralSingularChains (globalLocalOpen d y)).d 2 1
        (actualExceptionalLocalCapTwoChain d y φ) = 0 ∧
      SupportedIn 4 (ActualExceptionalComplement d y)
        (actualOriginalAmbientBoundaryFourChain d -
          (integralSingularChainMap (actualLocalInclusionMap d y)).f 4
            (actualExceptionalLocalFourChain d y) -
          (integralSingularChains (GlobalBlowup d)).d 5 4 b) ∧
      (integralSingularChains (GlobalBlowup d)).d 3 2 (originalCapTwoFive φ b) =
        capTwoFour (GlobalBlowup d) φ (actualOriginalAmbientBoundaryFourChain d) -
          (integralSingularChainMap (actualLocalInclusionMap d y)).f 2
            (actualExceptionalLocalCapTwoChain d y φ) ∧
      ∀ (south : Bool) (rho : ℝ) (hrho : 0 < rho)
        (hR : rho < (disjointDoublePointSites d y).radius),
        (integralSingularChainMap (actualLocalSphereMap d y)).f 2
          (capTwoFour (globalLocalOpen d y)
            (φ.comp ((integralSingularChainMap (actualLocalInclusionMap d y)).f 2).hom)
            ((integralSingularChainMap
              (actualExceptionalCapCubeMap d y south rho hrho hR)).f 4
              (cubeChain 4 originalAmbientCubeSimplex))) =
          cubeChain 2 (originalSphereComplexCube south 0) := by
  obtain ⟨b, φ, hF, hC, hB, ha, hfiber, hcycle, hsupport, hcap⟩ :=
    exists_actualExceptionalNormalizedCapComparison d y
  refine ⟨b, φ, hF, hC, hB, ha, hfiber, hcycle, hsupport, hcap, ?_⟩
  intro south rho hrho hR
  rw [actualExceptionalCapCube_projected_factorization d y south rho hrho hR φ hC.1,
    hfiber south ((1 / 2 : ℂ) * (-1 - Complex.I)) rho hrho hR, one_smul]

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap
end
end ExceptionalOutputGroup3ExactBody04

section ExceptionalOutputGroup3ExactBody05

/-!
Actual two-set smallness of the SAME physical exceptional four-cube boundary.

The first member is the original nonzero physical blowdown locus. The second
is the inverse image of the original sphere minus its SAME chart-center pole.
Their union is exactly the original local piece minus that exceptional point.

The already checked twenty-four-simplex boundary cancellation is reused.
For each remaining whole face, its fixed nonzero coordinate places the whole
simplex in one member: normal coordinate in the first, base coordinate in the
second. This is a genuine simplexwise two-set small chain, not an assertion
that an arbitrary chain carried by the union is already small.

The same positive base factor1/2, original clipping, physical rho in (0,R),
both complex charts and all original permutation signs remain unchanged.
No local fundamental class or cap identity is a new input. The subsequent
actual c4 comparison and genuine subdivision of its union-carried difference
remain separate; this file does not claim cap=+E, PD, Q or Thom--Euler.

UNEXECUTED. SOURCE, strict, external restoration and adoption are separate.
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
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy
open KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberProxy
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualCapCubeFactorization
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.ActualCapCubeBaseComplement,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.actualExceptionalLocalSpherePuncture,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.actualExceptionalLocalSpherePuncture_isOpen,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.actualExceptionalLocalPuncture_union,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.actualExceptionalCapCubeMap_normal_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.actualExceptionalCapCubeMap_base_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.originalAmbientCubeBoundary_normalBase_small,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.actualExceptionalCapCubeBoundary_small,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary.actualExceptionalCapCubeBoundary_point_supported
  ] do
    if env.contains name then
      throwError "Actual exceptional two-set cube boundary already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary

variable {K : Representative}

/-- The actual nonzero base plane in the same ordered E4 coordinates. -/
def ActualCapCubeBaseComplement : Set E4 := {v | v 0 ≠ 0 ∨ v 1 ≠ 0}

/-- The second member is the actual sphere projection's inverse image of
the SAME sphere puncture. No new local topology is installed. -/
def actualExceptionalLocalSpherePuncture (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (south : Bool) : Set (globalLocalOpen d y) :=
  {q | actualLocalSphereMap d y q ≠ sphereComplexChartValue south 0}

theorem actualExceptionalLocalSpherePuncture_isOpen (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (south : Bool) :
    IsOpen (actualExceptionalLocalSpherePuncture d y south) :=
  isOpen_ne.preimage (actualLocalSphereMap d y).continuous

private theorem exceptional_center_iff (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (s : BlowupSphere) (q : globalLocalOpen d y) :
    q = globalExceptionalLocal d y s ↔
      realBlowdown q.val = 0 ∧ actualLocalSphereMap d y q = s := by
  constructor
  · rintro rfl
    constructor
    · change complexFour (0 : ℂ × ℂ) = 0
      exact map_zero _
    · rfl
  · rintro ⟨hz, hs⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change localBlowdown q.val = 0
      apply complexFour.injective
      change complexFour (localBlowdown q.val) = 0 at hz
      simpa only [map_zero] using hz
    · exact hs

/-- The two actual open carriers cover exactly the local point complement. -/
theorem actualExceptionalLocalPuncture_union (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (south : Bool) :
    actualPuncturedLocal d y ∪ actualExceptionalLocalSpherePuncture d y south =
      ({globalExceptionalLocal d y (sphereComplexChartValue south 0)}ᶜ :
        Set (globalLocalOpen d y)) := by
  classical
  ext q
  change (realBlowdown q.val ≠ 0 ∨
      actualLocalSphereMap d y q ≠ sphereComplexChartValue south 0) ↔
    q ≠ globalExceptionalLocal d y (sphereComplexChartValue south 0)
  rw [← not_and_or, ← exceptional_center_iff]

/-- The SAME clipped nonzero normal coordinates map into the actual first
member, for every admissible original physical radius and both charts. -/
theorem actualExceptionalCapCubeMap_normal_mapsTo (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (south : Bool) (rho : ℝ) (hrho : 0 < rho)
    (hR : rho < (disjointDoublePointSites d y).radius) :
    MapsTo (actualExceptionalCapCubeMap d y south rho hrho hR)
      ActualCapCubeNormalComplement (actualPuncturedLocal d y) := by
  intro v hv
  rw [actualPuncturedLocal_preimage]
  exact actualExceptionalFiberGlobalMap_complement_mapsTo d y south rho hrho hR
    (actualExceptionalCubeProxy_complement_mapsTo hv)

private theorem sphere_chart_injective (south : Bool) :
    Injective (sphereComplexChartValue south) := by
  cases south
  · intro a b h
    simpa [sphereComplexChartValue, northSlope_northSphere] using congrArg northSlope h
  · intro a b h
    simpa [sphereComplexChartValue, southSlope_southSphere] using congrArg southSlope h

/-- The SAME nonzero base coordinates map into the actual second member;
the positive factor1/2 never introduces an additional zero. -/
theorem actualExceptionalCapCubeMap_base_mapsTo (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (south : Bool) (rho : ℝ) (hrho : 0 < rho)
    (hR : rho < (disjointDoublePointSites d y).radius) :
    MapsTo (actualExceptionalCapCubeMap d y south rho hrho hR)
      ActualCapCubeBaseComplement (actualExceptionalLocalSpherePuncture d y south) := by
  intro v hv he
  have hp := congrArg (fun f : C(E4, BlowupSphere) => f v)
    (actualExceptionalCapCubeMap_sphere_factorization d y south rho hrho hR)
  change actualLocalSphereMap d y (actualExceptionalCapCubeMap d y south rho hrho hR v) =
    sphereComplexChartValue south
      ((1 / 2 : ℂ) * ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)) at hp
  have h := sphere_chart_injective south (hp.symm.trans he)
  have hz : (v 0 : ℂ) + (v 1 : ℂ) * Complex.I = 0 :=
    (mul_eq_zero.mp h).resolve_left (by norm_num)
  have h0 : v 0 = 0 := by simpa using congrArg Complex.re hz
  have h1 : v 1 = 0 := by simpa using congrArg Complex.im hz
  exact hv.elim (fun h => h h0) (fun h => h h1)

private theorem simplex_small (σ : C(Convexity.StdSimplex ℝ (Fin 4), E4))
    (i : Fin 4) (hi : ∀ t, σ t i ≠ 0) :
    integralSimplexChain 3 ((integralSingularSimplexEquiv 3 E4).symm σ) ∈
      integralSingularSmallChains 3
        (twoSetCover ActualCapCubeNormalComplement ActualCapCubeBaseComplement) := by
  have member (b : Bool)
      (h : ∀ t, σ t ∈ twoSetCover ActualCapCubeNormalComplement ActualCapCubeBaseComplement b) :
      integralSimplexChain 3 ((integralSingularSimplexEquiv 3 E4).symm σ) ∈
        integralSingularSmallChains 3
          (twoSetCover ActualCapCubeNormalComplement ActualCapCubeBaseComplement) := by
    apply Submodule.mem_iSup_of_mem b
    apply Submodule.subset_span
    refine ⟨(integralSingularSimplexEquiv 3 E4).symm σ, ?_, rfl⟩
    rintro _ ⟨t, rfl⟩
    simpa only [Equiv.apply_symm_apply] using h t
  fin_cases i
  · exact member true (fun t => Or.inl (hi t))
  · exact member true (fun t => Or.inr (hi t))
  · exact member false (fun t => Or.inl (hi t))
  · exact member false (fun t => Or.inr (hi t))

/-- The original first/last face families are genuinely small for the
two original coordinate complements; all interior cancellation is reused. -/
theorem originalAmbientCubeBoundary_normalBase_small :
    (integralSingularChains E4).d 4 3 (cubeChain 4 originalAmbientCubeSimplex) ∈
      integralSingularSmallChains 3
        (twoSetCover ActualCapCubeNormalComplement ActualCapCubeBaseComplement) := by
  classical
  rw [originalAmbientCubeChain_boundary]
  apply Submodule.add_mem
  · unfold originalAmbientCubeFaceSum
    apply Submodule.sum_mem
    intro π _
    refine (integralSingularSmallChains 3
      (twoSetCover ActualCapCubeNormalComplement ActualCapCubeBaseComplement)).toAddSubgroup.zsmul_mem
      ?_ ((Equiv.Perm.sign π : ℤˣ) : ℤ)
    apply simplex_small _ (π 0)
    intro t
    rw [originalAmbientCubeFirstFace_coordinate]
    exact one_ne_zero
  · unfold originalAmbientCubeFaceSum
    apply Submodule.sum_mem
    intro π _
    refine (integralSingularSmallChains 3
      (twoSetCover ActualCapCubeNormalComplement ActualCapCubeBaseComplement)).toAddSubgroup.zsmul_mem
      ?_ ((Equiv.Perm.sign π : ℤˣ) : ℤ)
    apply simplex_small _ (π 3)
    intro t
    rw [originalAmbientCubeLastFace_coordinate]
    norm_num

private theorem map_two_small {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (f : C(X, Y)) {A B : Set X} {A' B' : Set Y}
    (hA : MapsTo f A A') (hB : MapsTo f B B')
    (c : Chain n X) (hc : c ∈ integralSingularSmallChains n (twoSetCover A B)) :
    (integralSingularChainMap f).f n c ∈
      integralSingularSmallChains n (twoSetCover A' B') := by
  rw [integralSingularTwoSetSmallChains_eq] at hc ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hc
  exact Submodule.mem_sup.mpr ⟨_, integralSingularChainsIn_map n f hA ha,
    _, integralSingularChainsIn_map n f hB hb, (map_add _ a b).symm⟩

/-- Actual substitution gives smallness of the SAME physical cube's whole
boundary in A/B, with its original differential and all twenty-four signs. -/
theorem actualExceptionalCapCubeBoundary_small (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (south : Bool) (rho : ℝ) (hrho : 0 < rho)
    (hR : rho < (disjointDoublePointSites d y).radius) :
    (integralSingularChains (globalLocalOpen d y)).d 4 3
      ((integralSingularChainMap (actualExceptionalCapCubeMap d y south rho hrho hR)).f 4
        (cubeChain 4 originalAmbientCubeSimplex)) ∈
      integralSingularSmallChains 3 (twoSetCover (actualPuncturedLocal d y)
        (actualExceptionalLocalSpherePuncture d y south)) := by
  let g := actualExceptionalCapCubeMap d y south rho hrho hR
  have h := congrArg (fun k : (integralSingularChains E4).X 4 ⟶
      (integralSingularChains (globalLocalOpen d y)).X 3 =>
      k (cubeChain 4 originalAmbientCubeSimplex)) ((integralSingularChainMap g).comm 4 3)
  change (integralSingularChains (globalLocalOpen d y)).d 4 3
      ((integralSingularChainMap g).f 4 (cubeChain 4 originalAmbientCubeSimplex)) =
    (integralSingularChainMap g).f 3
      ((integralSingularChains E4).d 4 3 (cubeChain 4 originalAmbientCubeSimplex)) at h
  rw [h]
  exact map_two_small 3 g (actualExceptionalCapCubeMap_normal_mapsTo d y south rho hrho hR)
    (actualExceptionalCapCubeMap_base_mapsTo d y south rho hrho hR) _
    originalAmbientCubeBoundary_normalBase_small

/-- In particular the same physical cube is an actual relative4-cycle at
the original exceptional center, with no cycle premise assumed. -/
theorem actualExceptionalCapCubeBoundary_point_supported (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (south : Bool) (rho : ℝ) (hrho : 0 < rho)
    (hR : rho < (disjointDoublePointSites d y).radius) :
    SupportedIn 3
      ({globalExceptionalLocal d y (sphereComplexChartValue south 0)}ᶜ :
        Set (globalLocalOpen d y))
      ((integralSingularChains (globalLocalOpen d y)).d 4 3
        ((integralSingularChainMap (actualExceptionalCapCubeMap d y south rho hrho hR)).f 4
          (cubeChain 4 originalAmbientCubeSimplex))) := by
  rw [SupportedIn, ← integralSingularChainsIn_eq_range,
    ← actualExceptionalLocalPuncture_union]
  have hle : integralSingularSmallChains 3 (twoSetCover (actualPuncturedLocal d y)
      (actualExceptionalLocalSpherePuncture d y south)) ≤
      integralSingularChainsIn 3
        (actualPuncturedLocal d y ∪ actualExceptionalLocalSpherePuncture d y south) := by
    rw [integralSingularTwoSetSmallChains_eq]
    exact sup_le (integralSingularChainsIn_mono 3 subset_union_left)
      (integralSingularChainsIn_mono 3 subset_union_right)
  exact hle (actualExceptionalCapCubeBoundary_small d y south rho hrho hR)

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary

end
end ExceptionalOutputGroup3ExactBody05

section ExceptionalOutputGroup3ExactBody06

/-!
The actual positive Euclidean coordinates of the same physical north cube.

The first ordered complex plane is multiplied by the original positive 1/2.
The second is multiplied by rho/(sqrt(1+normSq(base))*max(1,norm(normal))).
Both factors are strictly positive for every original rho>0. Their straight
interpolations to1 therefore define an actual homotopy on the ENTIRE original
punctured E4 for ALL closed times. The original relative H4 map is the identity.

No replacement product norm, orientation sign, smaller time interval or
assumed degree is used. The last equation identifies these coordinates with
the SAME physical north cube map. Passing through the actual preferred
global chart and comparing the already chosen c4 remains the next step.
UNEXECUTED; no cap=+E, PD, Q or Thom-Euler conclusion is asserted here.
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
open KnotHolonomy.ContractRevision20261027.NativeActualAxisClippedSquare
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates.actualExceptionalCapCoordinateMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates.actualExceptionalCapCoordinateMap_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates.actualExceptionalCapCoordinateMap_eq_zero_iff,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates.actualExceptionalCapCoordinateMap_punctured_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates.actualExceptionalCapCoordinatePuncturedHomotopy,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates.actualExceptionalCapCoordinate_localMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates.actualExceptionalCapCube_north_coordinates
  ] do
    if env.contains name then
      throwError "Actual exceptional cap coordinates already have an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates

private def normalScale (rho : ℝ) (v : E4) : ℝ :=
  actualExceptionalFiberScale rho ((1 / 2 : ℝ) • (complexCoordinates v).1) /
    max 1 ‖(complexCoordinates v).2‖

private theorem normalScale_pos (rho : ℝ) (hrho : 0 < rho) (v : E4) :
    0 < normalScale rho v :=
  div_pos (actualExceptionalFiberScale_pos rho hrho _)
    (zero_lt_one.trans_le (le_max_left _ _))

private theorem normalScale_continuous (rho : ℝ) : Continuous (normalScale rho) := by
  have hb : Continuous (fun v : E4 => (1 / 2 : ℝ) • (complexCoordinates v).1) :=
    (continuous_const : Continuous (fun _ : E4 => (1 / 2 : ℝ))).smul
      complexCoordinates.continuous.fst
  exact ((actualExceptionalFiberScale_continuous rho).comp hb).div
    (continuous_const.max complexCoordinates.continuous.snd.norm)
    (fun v => (zero_lt_one.trans_le (le_max_left 1 ‖(complexCoordinates v).2‖)).ne')

/-- The original base/fiber order and their actual positive real factors. -/
def actualExceptionalCapCoordinateMap (rho : ℝ) : C(E4, E4) where
  toFun v := complexFour
    ((1 / 2 : ℝ) • (complexCoordinates v).1,
      normalScale rho v • (complexCoordinates v).2)
  continuous_toFun := complexFour.continuous.comp
    (((continuous_const : Continuous (fun _ : E4 => (1 / 2 : ℝ))).smul
      complexCoordinates.continuous.fst).prodMk
      ((normalScale_continuous rho).smul complexCoordinates.continuous.snd))

theorem actualExceptionalCapCoordinateMap_zero (rho : ℝ) :
    actualExceptionalCapCoordinateMap rho 0 = 0 := by
  simp [actualExceptionalCapCoordinateMap]

private theorem two_positive_blocks_eq_zero (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (v : E4) (h : complexFour (a • (complexCoordinates v).1,
      b • (complexCoordinates v).2) = 0) : v = 0 := by
  have hz : (a • (complexCoordinates v).1, b • (complexCoordinates v).2) = 0 :=
    complexFour.injective (h.trans (map_zero complexFour).symm)
  have ha0 : (complexCoordinates v).1 = 0 :=
    (smul_eq_zero.mp (congrArg Prod.fst hz)).resolve_left ha.ne'
  have hb0 : (complexCoordinates v).2 = 0 :=
    (smul_eq_zero.mp (congrArg Prod.snd hz)).resolve_left hb.ne'
  apply complexCoordinates.injective
  simpa only [map_zero] using (Prod.ext ha0 hb0 : complexCoordinates v = 0)

theorem actualExceptionalCapCoordinateMap_eq_zero_iff
    (rho : ℝ) (hrho : 0 < rho) (v : E4) :
    actualExceptionalCapCoordinateMap rho v = 0 ↔ v = 0 := by
  constructor
  · exact two_positive_blocks_eq_zero (1 / 2) (normalScale rho v)
      (by norm_num) (normalScale_pos rho hrho v) v
  · rintro rfl
    exact actualExceptionalCapCoordinateMap_zero rho

theorem actualExceptionalCapCoordinateMap_punctured_mapsTo (rho : ℝ) (hrho : 0 < rho) :
    MapsTo (actualExceptionalCapCoordinateMap rho) ({0}ᶜ : Set E4) ({0}ᶜ : Set E4) := by
  intro v hv he
  exact hv ((actualExceptionalCapCoordinateMap_eq_zero_iff rho hrho v).mp he)

private def blend (a : ℝ) (t : unitInterval) : ℝ := (1 - (t : ℝ)) * a + (t : ℝ)

private theorem blend_pos (a : ℝ) (ha : 0 < a) (t : unitInterval) : 0 < blend a t := by
  by_cases ht : (t : ℝ) = 0
  · simpa only [blend, ht, sub_zero, one_mul, add_zero] using ha
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr t.property.2) ha.le)
      (lt_of_le_of_ne t.property.1 (Ne.symm ht))

private def coordinateBlend (rho : ℝ) (t : unitInterval) (v : E4) : E4 :=
  complexFour (blend (1 / 2) t • (complexCoordinates v).1,
    blend (normalScale rho v) t • (complexCoordinates v).2)

/-- Both positive blocks are interpolated on the WHOLE original punctured
space and ALL times0<=t<=1; no local degree value is an assumption. -/
def actualExceptionalCapCoordinatePuncturedHomotopy (rho : ℝ) (hrho : 0 < rho) :
    (singularPairRestriction (actualExceptionalCapCoordinateMap rho)
      (actualExceptionalCapCoordinateMap_punctured_mapsTo rho hrho)).Homotopy
    (singularPairRestriction (ContinuousMap.id E4)
      (show MapsTo (ContinuousMap.id E4) ({0}ᶜ : Set E4) ({0}ᶜ : Set E4) from
        fun _ hv => hv)) where
  toFun p := ⟨coordinateBlend rho p.1 p.2.val, by
    intro h
    exact p.2.property (two_positive_blocks_eq_zero
      (blend (1 / 2) p.1) (blend (normalScale rho p.2.val) p.1)
      (blend_pos _ (by norm_num) p.1)
      (blend_pos _ (normalScale_pos rho hrho p.2.val) p.1) p.2.val h)⟩
  continuous_toFun := by
    have ht : Continuous (fun p : unitInterval × ({0}ᶜ : Set E4) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hv : Continuous (fun p : unitInterval × ({0}ᶜ : Set E4) => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have ha : Continuous (fun p : unitInterval × ({0}ᶜ : Set E4) =>
        blend (1 / 2) p.1) := ((continuous_const.sub ht).mul continuous_const).add ht
    have hb : Continuous (fun p : unitInterval × ({0}ᶜ : Set E4) =>
        blend (normalScale rho p.2.val) p.1) :=
      ((continuous_const.sub ht).mul ((normalScale_continuous rho).comp hv)).add ht
    exact (complexFour.continuous.comp
      ((ha.smul (complexCoordinates.continuous.comp hv).fst).prodMk
        (hb.smul (complexCoordinates.continuous.comp hv).snd))).subtype_mk _
  map_zero_left v := by
    apply Subtype.ext
    change coordinateBlend rho 0 v.val = actualExceptionalCapCoordinateMap rho v.val
    simp only [coordinateBlend, blend, Set.Icc.coe_zero, sub_zero, one_mul, add_zero]
    rfl
  map_one_left v := by
    apply Subtype.ext
    change coordinateBlend rho 1 v.val = v.val
    simpa only [coordinateBlend, blend, Set.Icc.coe_one, sub_self,
      zero_mul, zero_add, one_smul] using complexFour_complexCoordinates v.val

/-- Actual integral local H4 identity, from the same full punctured homotopy
and the already proved vanishing of absolute H4(E4). -/
theorem actualExceptionalCapCoordinate_localMap (rho : ℝ) (hrho : 0 < rho) :
    integralRelativeHomologyMap 4 (actualExceptionalCapCoordinateMap rho)
      (actualExceptionalCapCoordinateMap_punctured_mapsTo rho hrho) =
        LinearMap.id := by
  letI : Subsingleton (integralSingularHomology 4 E4) :=
    integralSingularHomology_subsingleton_of_contractible 4 (by decide) E4
  have h := integralRelativeHomologyMap_eq_of_restriction_homotopic 3
    (actualExceptionalCapCoordinateMap rho) (ContinuousMap.id E4)
    ({0}ᶜ : Set E4) ({0}ᶜ : Set E4)
    (actualExceptionalCapCoordinateMap_punctured_mapsTo rho hrho)
    (show MapsTo (ContinuousMap.id E4) ({0}ᶜ : Set E4) ({0}ᶜ : Set E4) from
      fun _ hv => hv) ⟨actualExceptionalCapCoordinatePuncturedHomotopy rho hrho⟩
  exact h.trans (integralRelativeHomologyMap_id 4 ({0}ᶜ : Set E4))

/-- These are literally the north coordinates of the SAME physical map,
including the original clipping and positive one-half base factor. -/
theorem actualExceptionalCapCube_north_coordinates {K : Representative}
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (rho : ℝ) (hrho : 0 < rho)
    (hR : rho < (disjointDoublePointSites d y).radius) (v : E4) :
    complexFour (northBlowupTo
      (actualExceptionalCapCubeMap d y false rho hrho hR v).val) =
        actualExceptionalCapCoordinateMap rho v := by
  change complexFour (northBlowupTo (northBlowupFrom
    ((1 / 2 : ℂ) * ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I),
      (actualExceptionalFiberScale rho
        ((1 / 2 : ℂ) * ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)) : ℂ) *
          actualAxisClipValue ((v 2 : ℂ) + (v 3 : ℂ) * Complex.I)))) = _
  rw [northBlowupTo_from]
  change complexFour _ = complexFour _
  apply congrArg complexFour
  simp only [complexCoordinates_apply, normalScale, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one, actualAxisClipValue, div_eq_mul_inv,
    Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc]
  norm_num

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates

end
end ExceptionalOutputGroup3ExactBody06

section ExceptionalOutputGroup3ExactBody07

/-!
The SAME actual local four-chain and the SAME positive physical north cube.

Use the original preferred chart of the original north exceptional point.
Its original global orientation coefficient is literally1. On its actual
source, its center translation cancels in the original zero-normalization.
The remaining Euclidean coordinate map is the actual positive-block map
whose entire punctured homotopy was constructed in the preceding file.

An actual open preimage of the chart source gives the original neighborhood
homology square. Thus no chart is assumed globally continuous. The already
qualified all-point normalization of the SAME zW and the already constructed
global/local c4 comparison identify their original point-relative classes.
The original class-equality criterion supplies an ACTUAL local five-chain.

All original sites, every physical rho in(0,R), the original ordered24-cube,
and the literal c4 - cube - d b sign remain. No local degree, orientation,
fundamental class, cap value or five-chain is a new final hypothesis.
UNEXECUTED. Actual cap descent and the final positive exceptional cap class
remain subsequent obligations, not conclusions of this file.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Manifold CategoryTheory ContinuousMap
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientFundamentalCycle
open KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapCoordinates
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualAxisClippedSquare

run_cmd do
  if (← Lean.getEnv).contains
      `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalFourCube.actualExceptionalLocalFourChain_north_cube_comparison then
    throwError "Actual exceptional local four-cube comparison already has an owner"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalFourCube

variable {K : Representative}

private def localOrigin (d : ImmersedDisk K) (y : ActualDoublePoint d) : globalLocalOpen d y :=
  globalExceptionalLocal d y (northSphere 0)

private def globalOrigin (d : ImmersedDisk K) (y : ActualDoublePoint d) : GlobalBlowup d :=
  actualLocalInclusionMap d y (localOrigin d y)

private def northPiece (d : ImmersedDisk K) (y : ActualDoublePoint d) : GlobalBlowupPieces d :=
  .inr ⟨y, localOrigin d y⟩

private def northChart (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    OpenPartialHomeomorph (GlobalBlowup d) E4 :=
  actualOriginalAmbientInteriorChart d (northPiece d y)

private theorem origin_interior (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    (𝓡∂ 4).IsInteriorPoint (globalOrigin d y) :=
  globalLocalSite_interior d y (localOrigin d y)

private theorem northChart_mem (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    globalOrigin d y ∈ (northChart d y).source :=
  actualOriginalAmbientInteriorChart_mem_source d (northPiece d y) (globalOrigin d y)
    (globalPieceChart_mem_source d (northPiece d y)) (origin_interior d y)

private theorem origin_coordinates (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    complexFour (northBlowupTo (localOrigin d y).val) = 0 := by
  change complexFour (northSlope (northSphere 0), (0 : ℂ)) = 0
  rw [northSlope_northSphere]
  exact map_zero complexFour

private theorem preferred_chart_coordinates (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y)
    (hx : actualLocalInclusionMap d y x ∈ (northChart d y).source) :
    northChart d y (actualLocalInclusionMap d y x) =
      selectedLocalChartShift (localOrigin d y).val + complexFour (northBlowupTo x.val) := by
  have hs : actualLocalInclusionMap d y x ∈
      (globalLocalChart d y (localOrigin d y)).source := by
    have h := hx
    rw [northChart, actualOriginalAmbientInteriorChart_source] at h
    exact h.1
  obtain ⟨a, ha, hax⟩ := hs
  have hax' : a = x := (globalLocalSiteInclusion_isOpenEmbedding d y).injective hax
  subst a
  rw [open_halfspace_chart_source] at ha
  have hlocal : x.val ∈ (localBlowupHalfspaceChart (localOrigin d y).val).source := ha
  change (𝓡∂ 4) (globalLocalChart d y (localOrigin d y)
    (globalLocalSiteInclusion d y x)) = _
  rw [globalLocalChart_apply, open_halfspace_chart_apply]
  change (𝓡∂ 4) (positiveHalfspaceChart (selectedLocalChartShift (localOrigin d y).val)
    (localBlowupEuclideanChart (localOrigin d y).val x.val)) = _
  rw [positiveHalfspaceChart_model_apply
    (selectedLocalChartShift (localOrigin d y).val)
    (localBlowupEuclideanChart (localOrigin d y).val x.val) hlocal.2]
  have hn : blowupHeight (localOrigin d y).val.val.2 ≠ -1 :=
    northSphere_height_ne_neg_one 0
  change selectedLocalChartShift (localOrigin d y).val +
    complexFour ((if blowupHeight (localOrigin d y).val.val.2 ≠ -1
      then northBlowupChart else southBlowupChart) x.val) = _
  rw [if_pos hn]
  rfl

private theorem preferred_chart_origin (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    northChart d y (globalOrigin d y) = selectedLocalChartShift (localOrigin d y).val := by
  change northChart d y (actualLocalInclusionMap d y (localOrigin d y)) = _
  rw [preferred_chart_coordinates d y (localOrigin d y) (northChart_mem d y),
    origin_coordinates, add_zero]

private theorem physical_cube_origin (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (rho : ℝ) (hrho : 0 < rho) (hR : rho < (disjointDoublePointSites d y).radius) :
    actualExceptionalCapCubeMap d y false rho hrho hR 0 = localOrigin d y := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · change
      ((actualExceptionalFiberScale rho ((1 / 2 : ℂ) * (0 + 0 * Complex.I)) : ℂ) *
          actualAxisClipValue (0 + 0 * Complex.I),
        ((actualExceptionalFiberScale rho ((1 / 2 : ℂ) * (0 + 0 * Complex.I)) : ℂ) *
          actualAxisClipValue (0 + 0 * Complex.I)) * ((1 / 2 : ℂ) * (0 + 0 * Complex.I))) = (0, 0)
    simp [actualAxisClipValue]
  · change northSphere ((1 / 2 : ℂ) * (0 + 0 * Complex.I)) = northSphere 0
    simp

private theorem physical_cube_puncture (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (rho : ℝ) (hrho : 0 < rho) (hR : rho < (disjointDoublePointSites d y).radius) :
    MapsTo (actualExceptionalCapCubeMap d y false rho hrho hR)
      ({0}ᶜ : Set E4) ({localOrigin d y}ᶜ : Set (globalLocalOpen d y)) := by
  intro v hv he
  have h : actualExceptionalCapCoordinateMap rho v = 0 := by
    rw [← actualExceptionalCapCube_north_coordinates d y rho hrho hR v, he]
    exact origin_coordinates d y
  exact hv ((actualExceptionalCapCoordinateMap_eq_zero_iff rho hrho v).mp h)

private theorem inclusion_puncture (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (p : globalLocalOpen d y) :
    MapsTo (actualLocalInclusionMap d y) ({p}ᶜ : Set (globalLocalOpen d y))
      ({actualLocalInclusionMap d y p}ᶜ : Set (GlobalBlowup d)) :=
  fun _ hx => (globalLocalSiteInclusion_isOpenEmbedding d y).injective.ne hx

private theorem inclusion_local_injective (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (p : globalLocalOpen d y) :
    Injective (integralRelativeHomologyMap 4 (actualLocalInclusionMap d y)
      (inclusion_puncture d y p)) := by
  let E := actualExceptionalNeighborhoodHomeomorph d y
  let M := integralLocalHomologyHomeomorphIso 4 E p
  have hp : actualLocalInclusionMap d y p ∈ ActualExceptionalNeighborhood d y := ⟨p, rfl⟩
  let N := integralLocalHomologyNeighborhoodIso 4 (actualLocalInclusionMap d y p)
    (ActualExceptionalNeighborhood d y) (actualExceptionalNeighborhood_isOpen d y) hp
  have hm : integralRelativeHomologyMap 4 (actualLocalInclusionMap d y)
      (inclusion_puncture d y p) = N.hom.hom.comp M.hom.hom := by
    change integralRelativeHomologyMap 4 _ _ =
      (integralRelativeHomologyMap 4 (singularSubspaceInclusion
        (ActualExceptionalNeighborhood d y)) _).comp
        (integralRelativeHomologyMap 4 (toContinuousMap E)
          (fun _ hx => E.injective.ne hx))
    rw [← integralRelativeHomologyMap_comp]
    rfl
  rw [hm]
  exact N.toLinearEquiv.injective.comp M.toLinearEquiv.injective

private theorem normalized_chart_square {X : Type} [TopologicalSpace X] [T1Space X]
    (e : OpenPartialHomeomorph X E4) (G : C(E4, X)) (q : X) (h0 : G 0 = q)
    (hq : q ∈ e.source)
    (hG : MapsTo G ({0}ᶜ : Set E4) ({q}ᶜ : Set X))
    (F : C(E4, E4)) (hF : MapsTo F ({0}ᶜ : Set E4) ({0}ᶜ : Set E4))
    (hcoords : ∀ v, G v ∈ e.source → e (G v) - e q = F v) :
    (actualAmbientFourLocalNormalization (e q)).comp
      ((integralLocalHomologyOpenPartialHomeomorphIso 4 e q hq).hom.hom.comp
        (integralRelativeHomologyMap 4 G hG)) = integralRelativeHomologyMap 4 F hF := by
  subst q
  let U : Set E4 := G ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage G.continuous
  have h0U : (0 : E4) ∈ U := hq
  have hUs : MapsTo G U e.source := fun _ hv => hv
  let GR := singularPairRestriction G hUs
  have hGR : MapsTo GR ({(⟨0, h0U⟩ : U)}ᶜ : Set U)
      ({(⟨G 0, hq⟩ : e.source)}ᶜ : Set e.source) := by
    intro x hx he
    exact hG (show x.val ≠ 0 from fun hz => hx (Subtype.ext hz))
      (congrArg (fun z : e.source => z.val) he)
  let J := integralLocalHomologyNeighborhoodIso 4 (0 : E4) U hU h0U
  let Js := integralLocalHomologyNeighborhoodIso 4 (G 0) e.source e.open_source hq
  let I := integralLocalHomologyOpenPartialHomeomorphIso 4 e (G 0) hq
  let E : C(e.source, E4) := ⟨fun x => e x, e.continuousOn.domRestrict⟩
  have hE : MapsTo E ({(⟨G 0, hq⟩ : e.source)}ᶜ : Set e.source)
      ({e (G 0)}ᶜ : Set E4) :=
    fun x hx he => hx (Subtype.ext (e.injOn x.property hq he))
  have hGJ : (integralRelativeHomologyMap 4 G hG).comp J.hom.hom =
      Js.hom.hom.comp (integralRelativeHomologyMap 4 GR hGR) :=
    integralLocalHomologyNeighborhoodIso_map 4 G 0 hG U e.source hU e.open_source hUs h0U
  have hIJs : I.hom.hom.comp Js.hom.hom = integralRelativeHomologyMap 4 E hE :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
      4 e (G 0) e.source e.open_source hq Subset.rfl
  have hcoord : (actualAmbientFourLocalNormalization (e (G 0))).comp
      ((integralRelativeHomologyMap 4 E hE).comp (integralRelativeHomologyMap 4 GR hGR)) =
        (integralRelativeHomologyMap 4 F hF).comp J.hom.hom := by
    change (integralRelativeHomologyMap 4 (toContinuousMap (Homeomorph.subRight (e (G 0)))) _).comp
      ((integralRelativeHomologyMap 4 E hE).comp (integralRelativeHomologyMap 4 GR hGR)) =
        (integralRelativeHomologyMap 4 F hF).comp
          (integralRelativeHomologyMap 4 (singularSubspaceInclusion U) _)
    rw [← LinearMap.comp_assoc, ← integralRelativeHomologyMap_comp,
      ← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    have hm : ((toContinuousMap (Homeomorph.subRight (e (G 0)))).comp E).comp GR =
        F.comp (singularSubspaceInclusion U) := by
      apply ContinuousMap.ext
      intro x
      exact hcoords x.val x.property
    simp only [hm]
  have hfull : ((actualAmbientFourLocalNormalization (e (G 0))).comp
      (I.hom.hom.comp (integralRelativeHomologyMap 4 G hG))).comp J.hom.hom =
        (integralRelativeHomologyMap 4 F hF).comp J.hom.hom := by
    simp only [LinearMap.comp_assoc]
    rw [hGJ, ← LinearMap.comp_assoc (integralRelativeHomologyMap 4 GR hGR)
      Js.hom.hom I.hom.hom, hIJs]
    exact hcoord
  apply LinearMap.ext
  intro z
  have hz : J.hom.hom (J.inv.hom z) = z :=
    congrArg (fun k => k.hom z) J.inv_hom_id
  have h := LinearMap.congr_fun hfull (J.inv.hom z)
  simpa only [LinearMap.comp_apply, hz] using h

private def globalCubeMap (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (rho : ℝ) (hrho : 0 < rho) (hR : rho < (disjointDoublePointSites d y).radius) :
    C(E4, GlobalBlowup d) :=
  (actualLocalInclusionMap d y).comp (actualExceptionalCapCubeMap d y false rho hrho hR)

private theorem globalCubeMap_puncture (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (rho : ℝ) (hrho : 0 < rho) (hR : rho < (disjointDoublePointSites d y).radius) :
    MapsTo (globalCubeMap d y rho hrho hR) ({0}ᶜ : Set E4)
      ({globalOrigin d y}ᶜ : Set (GlobalBlowup d)) :=
  (inclusion_puncture d y (localOrigin d y)).comp (physical_cube_puncture d y rho hrho hR)

private theorem globalCubeMap_normalization (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (rho : ℝ) (hrho : 0 < rho) (hR : rho < (disjointDoublePointSites d y).radius) :
    (actualAmbientFourLocalNormalization (northChart d y (globalOrigin d y))).comp
      ((integralLocalHomologyOpenPartialHomeomorphIso 4 (northChart d y)
        (globalOrigin d y) (northChart_mem d y)).hom.hom.comp
          (integralRelativeHomologyMap 4 (globalCubeMap d y rho hrho hR)
            (globalCubeMap_puncture d y rho hrho hR))) = LinearMap.id := by
  have h0 : globalCubeMap d y rho hrho hR 0 = globalOrigin d y :=
    congrArg (actualLocalInclusionMap d y) (physical_cube_origin d y rho hrho hR)
  have hc : ∀ v, globalCubeMap d y rho hrho hR v ∈ (northChart d y).source →
      northChart d y (globalCubeMap d y rho hrho hR v) -
        northChart d y (globalOrigin d y) = actualExceptionalCapCoordinateMap rho v := by
    intro v hv
    change northChart d y (actualLocalInclusionMap d y
      (actualExceptionalCapCubeMap d y false rho hrho hR v)) -
        northChart d y (globalOrigin d y) = actualExceptionalCapCoordinateMap rho v
    rw [preferred_chart_coordinates d y
      (actualExceptionalCapCubeMap d y false rho hrho hR v) hv, preferred_chart_origin,
      actualExceptionalCapCube_north_coordinates d y rho hrho hR v]
    abel
  exact (normalized_chart_square (northChart d y) (globalCubeMap d y rho hrho hR)
    (globalOrigin d y) h0 (northChart_mem d y) (globalCubeMap_puncture d y rho hrho hR)
    (actualExceptionalCapCoordinateMap rho)
    (actualExceptionalCapCoordinateMap_punctured_mapsTo rho hrho) hc).trans
      (actualExceptionalCapCoordinate_localMap rho hrho)

private theorem support_mono {X : Type} [TopologicalSpace X] (n : ℕ)
    {A B : Set X} (hAB : A ⊆ B) (c : Chain n X) (hc : SupportedIn n A c) :
    SupportedIn n B c := by
  rw [SupportedIn, ← integralSingularChainsIn_eq_range] at hc ⊢
  exact integralSingularChainsIn_mono n hAB hc

private theorem local_boundary_point (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    SupportedIn 3 ({localOrigin d y}ᶜ : Set (globalLocalOpen d y))
      ((integralSingularChains (globalLocalOpen d y)).d 4 3
        (actualExceptionalLocalFourChain d y)) := by
  apply support_mono 3 _ _ (actualExceptionalLocalFourChain_boundary_supported d y)
  intro x hx he
  change realBlowdown x.val ≠ 0 at hx
  subst x
  apply hx
  change complexFour (0 : ℂ × ℂ) = 0
  exact map_zero complexFour

private theorem global_boundary_point (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    SupportedIn 3 ({globalOrigin d y}ᶜ : Set (GlobalBlowup d))
      ((integralSingularChains (GlobalBlowup d)).d 4 3 (actualOriginalAmbientBoundaryFourChain d)) := by
  apply support_mono 3 _ _ (actualOriginalAmbientBoundaryFourChain_boundary_supported d)
  intro x hx he
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint (globalOrigin d y)).mp
    (origin_interior d y) (he ▸ hx)

/-- Actual point-relative equality with an actual local five-chain, for the
SAME chosen c4 and every original admissible physical north cube. The positive
sign is supplied by the original local coefficient1 and actual full homotopy. -/
theorem actualExceptionalLocalFourChain_north_cube_comparison
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (rho : ℝ) (hrho : 0 < rho)
    (hR : rho < (disjointDoublePointSites d y).radius) :
    HomologousModulo 4
      ({globalExceptionalLocal d y (northSphere 0)}ᶜ : Set (globalLocalOpen d y))
      (actualExceptionalLocalFourChain d y)
      ((integralSingularChainMap (actualExceptionalCapCubeMap d y false rho hrho hR)).f 4
        (cubeChain 4 originalAmbientCubeSimplex)) := by
  let A : Set (globalLocalOpen d y) := {localOrigin d y}ᶜ
  let B : Set (GlobalBlowup d) := {globalOrigin d y}ᶜ
  let c := actualExceptionalLocalFourChain d y
  let g := actualExceptionalCapCubeMap d y false rho hrho hR
  let k := (integralSingularChainMap g).f 4 (cubeChain 4 originalAmbientCubeSimplex)
  let I := actualLocalInclusionMap d y
  let hI := inclusion_puncture d y (localOrigin d y)
  let hg := physical_cube_puncture d y rho hrho hR
  have hc : SupportedIn 3 A ((integralSingularChains (globalLocalOpen d y)).d 4 3 c) :=
    local_boundary_point d y
  have hk : SupportedIn 3 A ((integralSingularChains (globalLocalOpen d y)).d 4 3 k) :=
    actualExceptionalCapCubeBoundary_point_supported d y false rho hrho hR
  apply (originalRelativeFourClass_eq_iff A c k hc hk).mp
  apply inclusion_local_injective d y (localOrigin d y)
  let J := integralLocalHomologyOpenPartialHomeomorphIso 4 (northChart d y)
    (globalOrigin d y) (northChart_mem d y)
  apply J.toLinearEquiv.injective
  apply actualAmbientFourLocalNormalization_injective (northChart d y (globalOrigin d y))
  let z := actualOriginalAmbientBoundaryFourChain d
  let hz := global_boundary_point d y
  let hIc := originalRelativeFourChain_map_boundary_supported I hI c hc
  have hZc : originalRelativeFourClass B z hz =
      integralRelativeHomologyMap 4 I hI (originalRelativeFourClass A c hc) := by
    have h := (originalRelativeFourClass_eq_iff B z
      ((integralSingularChainMap I).f 4 c) hz hIc).mpr
        (actualExceptionalLocalFourChain_global_point_comparison d y (northSphere 0))
    exact h.trans (originalRelativeFourClass_map I hI c hc).symm
  have hZn : actualAmbientFourLocalNormalization (northChart d y (globalOrigin d y))
      (J.hom.hom (originalRelativeFourClass B z hz)) = actualOriginalCubeFourLocalClass := by
    rw [actualOriginalAmbientBoundaryFourChain_local_class d (globalOrigin d y) (origin_interior d y)]
    change actualOriginalAmbientChartFourValue d (northPiece d y) (globalOrigin d y)
      (northChart_mem d y) = actualOriginalCubeFourLocalClass
    have h := actualOriginalAmbientChartFourValue_normalization d (northPiece d y)
      (globalOrigin d y) (northChart_mem d y)
    simpa only [northPiece, globalOrientationCoefficient_local,
      if_pos zero_lt_one, one_smul] using h
  have hCn : actualAmbientFourLocalNormalization (northChart d y (globalOrigin d y))
      (J.hom.hom (integralRelativeHomologyMap 4 I hI (originalRelativeFourClass A c hc))) =
        actualOriginalCubeFourLocalClass := by
    rw [← hZc]
    exact hZn
  have hμ : originalRelativeFourClass ({0}ᶜ : Set E4)
      (cubeChain 4 originalAmbientCubeSimplex) originalAmbientCubeChain_boundary_supported =
        actualOriginalCubeFourLocalClass := rfl
  have hK : originalRelativeFourClass A k hk =
      integralRelativeHomologyMap 4 g hg actualOriginalCubeFourLocalClass := by
    simpa only [hμ] using
      (originalRelativeFourClass_map g hg (cubeChain 4 originalAmbientCubeSimplex)
        originalAmbientCubeChain_boundary_supported).symm
  have hKn : actualAmbientFourLocalNormalization (northChart d y (globalOrigin d y))
      (J.hom.hom (integralRelativeHomologyMap 4 I hI (originalRelativeFourClass A k hk))) =
        actualOriginalCubeFourLocalClass := by
    rw [hK]
    change actualAmbientFourLocalNormalization (northChart d y (globalOrigin d y))
      (J.hom.hom (((integralRelativeHomologyMap 4 I hI).comp
        (integralRelativeHomologyMap 4 g hg)) actualOriginalCubeFourLocalClass)) = _
    rw [← integralRelativeHomologyMap_comp]
    exact LinearMap.congr_fun (globalCubeMap_normalization d y rho hrho hR)
      actualOriginalCubeFourLocalClass
  exact hCn.trans hKn.symm

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalFourCube

end
end ExceptionalOutputGroup3ExactBody07

section ExceptionalOutputGroup3ExactBody08

/-!
Actual finite subdivision and the original AW comparison chain.

For a four-chain carried by A union B, compactness of the original singular
simplices gives an ACTUAL finite subdivision count. Its original boundary
is assumed small only where that has separately been proved, as it has for
the actual exceptional cube. The original iterated homotopy then makes
the difference small while retaining the SAME boundary correction.

The displayed cap witness is literally capTwoFive phi (b + H_N(error)).
The same phi, original c - e - d b sign and original d5,4/d3,2 are retained.
The proof does not assume a relative cap map, a cap matrix or a Thom/PD
identity. In particular union-carried does NOT mean already A/B-small.

These are the two actual chain-construction steps needed by the subsequent
exceptional specialization. The point-relative c4/cube equality and its
physical orientation must still be supplied there; no final cap=+E or PD
claim is made here. UNEXECUTED: source and all later gates remain separate.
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
open KnotHolonomy.ContractRevision20261026.NativeActualAlexanderWhitneyCycle
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualTwoSetCapDescent.exists_originalUnionCarrierSubdivision,
    `KnotHolonomy.ContractRevision20261027.NativeActualTwoSetCapDescent.exists_originalTwoSetCapDescentWitness
  ] do
    if env.contains name then
      throwError "Actual two-set cap descent already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualTwoSetCapDescent

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private theorem map_two_small (n : ℕ) (f : C(X, Y))
    {A B : Set X} {A' B' : Set Y}
    (hA : MapsTo f A A') (hB : MapsTo f B B')
    (c : Chain n X) (hc : c ∈ integralSingularSmallChains n (twoSetCover A B)) :
    (integralSingularChainMap f).f n c ∈
      integralSingularSmallChains n (twoSetCover A' B') := by
  rw [integralSingularTwoSetSmallChains_eq] at hc ⊢
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hc
  rw [← hab, map_add]
  exact Submodule.mem_sup.mpr ⟨_, integralSingularChainsIn_map n f hA ha,
    _, integralSingularChainsIn_map n f hB hb, rfl⟩

/-- Restrict the SAME actual union-carried chain to the union subspace,
subdivide for its actual open cover, and include that SAME subdivision.
This supplies a finite count rather than assuming smallness of the input. -/
theorem exists_originalUnionCarrierSubdivision (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (c : Chain n X)
    (hc : SupportedIn n (A ∪ B) c) :
    ∃ N : ℕ, integralSingularSubdivisionIterate n N c ∈
      integralSingularSmallChains n (twoSetCover A B) := by
  let I := singularSubspaceInclusion (A ∪ B)
  let A' : Set ↥(A ∪ B : Set X) := I ⁻¹' A
  let B' : Set ↥(A ∪ B : Set X) := I ⁻¹' B
  change c ∈ LinearMap.range ((integralSingularChainMap I).f n).hom at hc
  obtain ⟨a, ha⟩ := hc
  have hopen : ∀ i, IsOpen (twoSetCover A' B' i) := by
    intro i
    cases i
    · exact hA.preimage I.continuous
    · exact hB.preimage I.continuous
  have hcover : ∀ x : ↥(A ∪ B), ∃ i, x ∈ twoSetCover A' B' i := by
    intro x
    rcases x.property with hx | hx
    · exact ⟨false, hx⟩
    · exact ⟨true, hx⟩
  obtain ⟨N, hN⟩ := exists_integralSingularSubdivisionIterate_small
    n (twoSetCover A' B') hopen hcover a
  refine ⟨N, ?_⟩
  rw [← ha, integralSingularSubdivisionIterate_map]
  exact map_two_small n I (fun _ hx => hx) (fun _ hx => hx) _ (hN N le_rfl)

private theorem cap_preserves_carrier (B : Set X) (φ : Cochain 2 X)
    (c : Chain 4 X) (hc : SupportedIn 4 B c) :
    SupportedIn 2 B (capTwoFour X φ c) := by
  have hle : integralSingularChainsIn 4 B ≤
      Submodule.comap (capTwoFour X φ) (integralSingularChainsIn 2 B) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    change capTwoFour X φ (integralSimplexChain 4 σ) ∈ integralSingularChainsIn 2 B
    rw [originalCapTwoFour_simplex]
    have hb : integralSimplexChain 2 (originalVertexFace ![2, 3, 4] σ) ∈
        integralSingularChainsIn 2 B := by
      rw [integralSingularChainsIn_eq_range]
      exact originalVertexFace_supported B ![2, 3, 4] σ hσ
    exact (integralSingularChainsIn 2 B).toAddSubgroup.zsmul_mem hb _
  rw [SupportedIn, ← integralSingularChainsIn_eq_range] at hc ⊢
  exact hle hc

private theorem cap_small_supported (A B : Set X) (φ : Cochain 2 X)
    (hφ : RelativeCochain 2 A φ) (c : Chain 4 X)
    (hc : c ∈ integralSingularSmallChains 4 (twoSetCover A B)) :
    SupportedIn 2 B (capTwoFour X φ c) := by
  rw [integralSingularTwoSetSmallChains_eq] at hc
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hc
  have hsa : SupportedIn 4 A a := by
    rwa [SupportedIn, ← integralSingularChainsIn_eq_range]
  have hsb : SupportedIn 4 B b := by
    rwa [SupportedIn, ← integralSingularChainsIn_eq_range]
  rw [← hab, map_add, originalCapTwoFour_vanishes_on_subspace A φ hφ a hsa, zero_add]
  exact cap_preserves_carrier B φ b hsb

/-- The actual finite count and the literal corrected five-chain jointly
produce an original cap comparison modulo B. The correction uses the SAME
error, phi and b; it neither replaces phi after subdivision nor omits H(d error).

Both boundary smallness inputs are explicit intermediate chain facts, to be
discharged by the actual local boundary and the actual signed cube faces.
The output is an actual three-chain witness, not a postulated cap map. -/
theorem exists_originalTwoSetCapDescentWitness (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (φ : Cochain 2 X)
    (hφ : RelativeCocycleTwo A φ) (c e : Chain 4 X) (b : Chain 5 X)
    (hc : (integralSingularChains X).d 4 3 c ∈
      integralSingularSmallChains 3 (twoSetCover A B))
    (he : (integralSingularChains X).d 4 3 e ∈
      integralSingularSmallChains 3 (twoSetCover A B))
    (herror : SupportedIn 4 (A ∪ B)
      (c - e - (integralSingularChains X).d 5 4 b)) :
    ∃ N : ℕ,
      integralSingularSubdivisionIterate 4 N
        (c - e - (integralSingularChains X).d 5 4 b) ∈
          integralSingularSmallChains 4 (twoSetCover A B) ∧
      SupportedIn 2 B
        (capTwoFour X φ c - capTwoFour X φ e -
          (integralSingularChains X).d 3 2
            (originalCapTwoFive φ
              (b + integralSingularSubdivisionIterateHomotopy 4 N
                (c - e - (integralSingularChains X).d 5 4 b)))) := by
  let error := c - e - (integralSingularChains X).d 5 4 b
  obtain ⟨N, hN⟩ := exists_originalUnionCarrierSubdivision 4 A B hA hB error herror
  have hdd : (integralSingularChains X).d 4 3
      ((integralSingularChains X).d 5 4 b) = 0 := by
    exact congrArg (fun f : (integralSingularChains X).X 5 ⟶
      (integralSingularChains X).X 3 => f b) ((integralSingularChains X).d_comp_d 5 4 3)
  have hde : (integralSingularChains X).d 4 3 error ∈
      integralSingularSmallChains 3 (twoSetCover A B) := by
    change (integralSingularChains X).d 4 3
      (c - e - (integralSingularChains X).d 5 4 b) ∈ _
    rw [map_sub, map_sub, hdd, sub_zero]
    exact Submodule.sub_mem _ hc he
  let H4 := integralSingularSubdivisionIterateHomotopy 4 N error
  let H3 := integralSingularSubdivisionIterateHomotopy 3 N
    ((integralSingularChains X).d 4 3 error)
  let sd := integralSingularSubdivisionIterate 4 N error
  have hH3 : H3 ∈ integralSingularSmallChains 4 (twoSetCover A B) :=
    integralSingularSubdivisionIterateHomotopy_small 3 N (twoSetCover A B) hde
  have hsum : sd + H3 ∈ integralSingularSmallChains 4 (twoSetCover A B) :=
    Submodule.add_mem _ hN hH3
  have hH4 : (integralSingularChains X).d 5 4 H4 = error - sd - H3 :=
    integralSingularSubdivisionIterateHomotopy_boundary 3 N error
  have hcorrected : (integralSingularChains X).d 5 4 (b + H4) = c - e - (sd + H3) := by
    rw [map_add, hH4]
    change (integralSingularChains X).d 5 4 b +
      (c - e - (integralSingularChains X).d 5 4 b - sd - H3) = _
    abel
  have hcap : capTwoFour X φ c - capTwoFour X φ e -
      (integralSingularChains X).d 3 2 (originalCapTwoFive φ (b + H4)) =
        capTwoFour X φ (sd + H3) := by
    rw [originalCapTwoFive_boundary_of_cocycle φ hφ.2, hcorrected, map_sub, map_sub]
    abel
  refine ⟨N, hN, ?_⟩
  change SupportedIn 2 B (capTwoFour X φ c - capTwoFour X φ e -
    (integralSingularChains X).d 3 2 (originalCapTwoFive φ (b + H4)))
  rw [hcap]
  exact cap_small_supported A B φ hφ.1 _ hsum

end KnotHolonomy.ContractRevision20261027.NativeActualTwoSetCapDescent

end
end ExceptionalOutputGroup3ExactBody08

section ExceptionalOutputGroup3ExactBody09

/-!
Actual specialization of the two-set cap descent to the SAME local c4.

The original local four-chain, physical north cube and actual local five-chain
are fixed by the preceding geometric construction. Its point complement is
the actual union of the physical punctured local piece and the sphere-pole
preimage. The local c4 boundary is carried by the first member; the SAME
signed24-cube boundary is genuinely simplexwise small for these two members.

The original subdivision supplies an actual finite N and the literal cap
three-chain of b+H_N(c4-cube-db). Project this SAME witness to the original
punctured sphere. The original projected cube factorization and the value of
the SAME phi on its SAME normal square identify the other two-chain with the
qualified original positive complex sphere cube. No phi is selected here.

The relative-cocycle and disk-value arguments are precisely the actual joint
phi facts already constructed upstream, not new cap/degree/PD assumptions.
They will be discharged simultaneously in the final joint construction.
UNEXECUTED. Absolute local cap=+E, global cap, PD/Q/Euler remain subsequent.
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
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy
open KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalProjectedCubeCap
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalFourCube
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport
open KnotHolonomy.ContractRevision20261027.NativeActualTwoSetCapDescent
open KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapSphereDescent.actualExceptionalLocalCap_north_cube_comparison,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapSphereDescent.actualExceptionalLocalCap_projected_north_cube
  ] do
    if env.contains name then
      throwError "Actual exceptional sphere cap descent already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapSphereDescent

variable {K : Representative}

private theorem supported_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (c : Chain n X) (hc : SupportedIn n A c) :
    SupportedIn n B ((integralSingularChainMap f).f n c) := by
  rw [SupportedIn, ← integralSingularChainsIn_eq_range] at hc ⊢
  exact integralSingularChainsIn_map n f hf hc

private theorem local_phi_relative (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ) :
    RelativeCocycleTwo (actualPuncturedLocal d y)
      (φ.comp ((integralSingularChainMap (actualLocalInclusionMap d y)).f 2).hom) := by
  constructor
  · intro c hc
    exact hφ.1 _ (supported_map 2 (actualLocalInclusionMap d y)
      (actualPuncturedLocalInclusion_mapsTo d y) c hc)
  · intro b
    have h := congrArg (fun k : (integralSingularChains (globalLocalOpen d y)).X 3 ⟶
        (integralSingularChains (GlobalBlowup d)).X 2 => k b)
      ((integralSingularChainMap (actualLocalInclusionMap d y)).comm 3 2)
    change (integralSingularChains (GlobalBlowup d)).d 3 2
      ((integralSingularChainMap (actualLocalInclusionMap d y)).f 3 b) =
        (integralSingularChainMap (actualLocalInclusionMap d y)).f 2
          ((integralSingularChains (globalLocalOpen d y)).d 3 2 b) at h
    change φ ((integralSingularChainMap (actualLocalInclusionMap d y)).f 2
      ((integralSingularChains (globalLocalOpen d y)).d 3 2 b)) = 0
    rw [← h]
    exact hφ.2 _

private theorem homologous_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (c e : Chain 2 X) (h : HomologousModulo 2 A c e) :
    HomologousModulo 2 B ((integralSingularChainMap f).f 2 c)
      ((integralSingularChainMap f).f 2 e) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨(integralSingularChainMap f).f 3 b, ?_⟩
  have ht := supported_map 2 f hf _ hb
  have hd := congrArg (fun k : (integralSingularChains X).X 3 ⟶
      (integralSingularChains Y).X 2 => k b) ((integralSingularChainMap f).comm 3 2)
  change (integralSingularChains Y).d 3 2 ((integralSingularChainMap f).f 3 b) =
    (integralSingularChainMap f).f 2 ((integralSingularChains X).d 3 2 b) at hd
  simpa only [map_sub, ← hd] using ht

/-- The actual local five-chain and actual finite subdivision produce the
original cap comparison modulo the SAME sphere-pole preimage. The phi in
both caps is the given SAME phi and is never reselected after subdivision. -/
theorem actualExceptionalLocalCap_north_cube_comparison
    (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ)
    (rho : ℝ) (hrho : 0 < rho) (hR : rho < (disjointDoublePointSites d y).radius) :
    HomologousModulo 2 (actualExceptionalLocalSpherePuncture d y false)
      (actualExceptionalLocalCapTwoChain d y φ)
      (capTwoFour (globalLocalOpen d y)
        (φ.comp ((integralSingularChainMap (actualLocalInclusionMap d y)).f 2).hom)
        ((integralSingularChainMap (actualExceptionalCapCubeMap d y false rho hrho hR)).f 4
          (cubeChain 4 originalAmbientCubeSimplex))) := by
  let A := actualPuncturedLocal d y
  let B := actualExceptionalLocalSpherePuncture d y false
  let c := actualExceptionalLocalFourChain d y
  let e := (integralSingularChainMap
    (actualExceptionalCapCubeMap d y false rho hrho hR)).f 4
      (cubeChain 4 originalAmbientCubeSimplex)
  let ψ := φ.comp ((integralSingularChainMap (actualLocalInclusionMap d y)).f 2).hom
  have hc : (integralSingularChains (globalLocalOpen d y)).d 4 3 c ∈
      integralSingularSmallChains 3 (twoSetCover A B) := by
    rw [integralSingularTwoSetSmallChains_eq]
    have h := actualExceptionalLocalFourChain_boundary_supported d y
    rw [SupportedIn, ← integralSingularChainsIn_eq_range] at h
    exact (show integralSingularChainsIn 3 A ≤
      integralSingularChainsIn 3 A ⊔ integralSingularChainsIn 3 B from le_sup_left) h
  have he : (integralSingularChains (globalLocalOpen d y)).d 4 3 e ∈
      integralSingularSmallChains 3 (twoSetCover A B) :=
    actualExceptionalCapCubeBoundary_small d y false rho hrho hR
  obtain ⟨b, hb⟩ := actualExceptionalLocalFourChain_north_cube_comparison d y rho hrho hR
  have herror : SupportedIn 4 (A ∪ B)
      (c - e - (integralSingularChains (globalLocalOpen d y)).d 5 4 b) := by
    rw [show A ∪ B = ({globalExceptionalLocal d y (northSphere 0)}ᶜ :
      Set (globalLocalOpen d y)) from actualExceptionalLocalPuncture_union d y false]
    exact hb
  obtain ⟨N, _, hN⟩ := exists_originalTwoSetCapDescentWitness A B
    (actualPuncturedLocal_isOpen d y) (actualExceptionalLocalSpherePuncture_isOpen d y false)
    ψ (local_phi_relative d y φ hφ) c e b hc he herror
  refine ⟨originalCapTwoFive ψ
    (b + integralSingularSubdivisionIterateHomotopy 4 N
      (c - e - (integralSingularChains (globalLocalOpen d y)).d 5 4 b)), ?_⟩
  exact hN

/-- Projection of that SAME actual cap three-chain compares the SAME local
cap with the qualified positive sphere cube. The sole disk value consumed
is the value already supplied for the SAME phi, north chart and same radius. -/
theorem actualExceptionalLocalCap_projected_north_cube
    (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ)
    (rho : ℝ) (hrho : 0 < rho) (hR : rho < (disjointDoublePointSites d y).radius)
    (hfiber : φ (actualExceptionalFiberDiskChain d y false
      ((1 / 2 : ℂ) * (-1 - Complex.I)) rho hrho hR) = 1) :
    HomologousModulo 2 ({northSphere 0}ᶜ : Set BlowupSphere)
      ((integralSingularChainMap (actualLocalSphereMap d y)).f 2
        (actualExceptionalLocalCapTwoChain d y φ))
      (cubeChain 2 (originalSphereComplexCube false 0)) := by
  have h := homologous_map (actualLocalSphereMap d y)
    (show MapsTo (actualLocalSphereMap d y) (actualExceptionalLocalSpherePuncture d y false)
      ({northSphere 0}ᶜ : Set BlowupSphere) from fun _ hx => hx) _ _
    (actualExceptionalLocalCap_north_cube_comparison d y φ hφ rho hrho hR)
  rw [actualExceptionalCapCube_projected_factorization d y false rho hrho hR φ hφ.1,
    hfiber, one_smul] at h
  exact h

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapSphereDescent

end
end ExceptionalOutputGroup3ExactBody09

section ExceptionalOutputGroup3ExactBody10

/-!
Actual positive exceptional cap for the SAME zW, local c4, b and phi.

The preceding explicit subdivision cap witness identifies the projected
local cap with the literal positive sphere cube in original local H2.
The already qualified sphere normalization and actual global-to-local H2
isomorphism identify its absolute class with the original positive equator
generator. The SAME original local-sphere homotopy equivalence then gives
the original positive exceptional local class, with no assumed cap value.

The existing actual global/local cap boundary uses the SAME b and phi.
The original cycle-class criterion and original RepresentsH2 bridge turn
that very boundary into the global positive exceptional representative.
The final joint existential reuses one already constructed pair (b,phi),
retaining all original cycle evaluations and ALL south/a/physical-rho fiber
normalizations. It does not reselect a cochain for each comparison.

UNEXECUTED. This is an actual-construction candidate, not a qualification,
adoption or a completed general PD/Q/normal Euler/ambient Euler/signature
result. Its full SOURCE dependency chain remains subject to actual gates.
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
open KnotHolonomy.Handoff20261011
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalization
open KnotHolonomy.ContractRevision20261026.NativeActualAlexanderWhitneyCycle
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation
open KnotHolonomy.ContractRevision20261027.NativeActualComplexSphereOutwardCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientFundamentalCycle
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
open KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCapSphereDescent

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCap.actualExceptionalLocalCapKernelCycle,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCap.actualExceptionalLocalCapH2Class,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCap.actualExceptionalLocalCapH2Class_sphere,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCap.actualExceptionalLocalCapH2Class_eq_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCap.actualExceptionalGlobalCap_represents_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCap.exists_actualExceptionalPositiveCap
  ] do
    if env.contains name then
      throwError "Actual positive exceptional cap already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCap

variable {K : Representative}

private theorem sc_two_boundary {X : Type} [TopologicalSpace X]
    (c : LinearMap.ker ((integralSingularChains X).sc 2).g.hom) :
    (integralSingularChains X).d 2 1 c.val = 0 := by
  have h := c.property
  change (integralSingularChains X).d 2 ((ComplexShape.down ℕ).next 2) c.val = 0 at h
  rwa [ChainComplex.next_nat_succ 1] at h

/-- The literal local cap of the SAME phi and SAME chosen c4, with its
actual already supplied boundary zero. -/
def actualExceptionalLocalCapKernelCycle (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ) :
    LinearMap.ker ((integralSingularChains (globalLocalOpen d y)).sc 2).g.hom :=
  ⟨actualExceptionalLocalCapTwoChain d y φ, by
    change (integralSingularChains (globalLocalOpen d y)).d 2
      ((ComplexShape.down ℕ).next 2) (actualExceptionalLocalCapTwoChain d y φ) = 0
    rw [ChainComplex.next_nat_succ 1]
    exact actualExceptionalLocalCapTwoChain_cycle d y φ hφ⟩

def actualExceptionalLocalCapH2Class (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ) :
    integralSingularHomology 2 (globalLocalOpen d y) :=
  moduleHomologyClass ((integralSingularChains (globalLocalOpen d y)).sc 2)
    (actualExceptionalLocalCapKernelCycle d y φ hφ)

/-- Actual local comparison, actual sphere normalization and actual sphere
localization injectivity identify the original positive absolute generator.
All fiber values refer to this SAME already given phi. -/
theorem actualExceptionalLocalCapH2Class_sphere
    (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ)
    (hfiber : ∀ (south : Bool) (a : ℂ) (rho : ℝ) (hrho : 0 < rho)
      (hR : rho < (disjointDoublePointSites d y).radius),
      φ (actualExceptionalFiberDiskChain d y south a rho hrho hR) = 1) :
    integralSingularHomologyMap 2 (actualLocalSphereMap d y)
      (actualExceptionalLocalCapH2Class d y φ hφ) = sphere2EquatorGeneratorZ := by
  let A : Set BlowupSphere := {northSphere 0}ᶜ
  let F : (integralSingularChains (globalLocalOpen d y)).sc 2 ⟶
      (integralSingularChains BlowupSphere).sc 2 :=
    (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
      (integralSingularChainMap (actualLocalSphereMap d y))
  let c := moduleCycleMap F (actualExceptionalLocalCapKernelCycle d y φ hφ)
  have hmap : integralSingularHomologyMap 2 (actualLocalSphereMap d y)
      (actualExceptionalLocalCapH2Class d y φ hφ) =
        moduleHomologyClass ((integralSingularChains BlowupSphere).sc 2) c :=
    moduleHomologyClass_map F (actualExceptionalLocalCapKernelCycle d y φ hφ)
  have hc : SupportedIn 1 A ((integralSingularChains BlowupSphere).d 2 1 c.val) := by
    rw [sc_two_boundary c]
    exact Submodule.zero_mem _
  let rho := (disjointDoublePointSites d y).radius / 2
  have hrho : 0 < rho := half_pos (disjointDoublePointSites d y).radius_pos
  have hR : rho < (disjointDoublePointSites d y).radius :=
    half_lt_self (disjointDoublePointSites d y).radius_pos
  have hrel : HomologousModulo 2 A c.val
      (cubeChain 2 (originalSphereComplexCube false 0)) :=
    actualExceptionalLocalCap_projected_north_cube d y φ hφ rho hrho hR
      (hfiber false ((1 / 2 : ℂ) * (-1 - Complex.I)) rho hrho hR)
  have hclass := (originalRelativeTwoClass_eq_iff A c.val
    (cubeChain 2 (originalSphereComplexCube false 0)) hc
    (originalSphereComplexCube_boundary_supported false 0)).mpr hrel
  apply (spherePointGlobalToLocalZ (northSphere 0)).injective
  change integralAbsoluteToRelative 2 A
      (integralSingularHomologyMap 2 (actualLocalSphereMap d y)
        (actualExceptionalLocalCapH2Class d y φ hφ)) =
    integralAbsoluteToRelative 2 A sphere2EquatorGeneratorZ
  rw [hmap, originalAbsoluteTwoCycle_relative_class]
  apply originalSphereLocalNormalization_injective false 0
  rw [hclass]
  exact (originalSphereComplexCube_normalized false 0).trans
    (originalComplexSpherePoint_outwardClass false 0).symm

/-- The actual local-sphere equivalence gives the original local exceptional
class with coefficient +1, without imposing a cap matrix as a hypothesis. -/
theorem actualExceptionalLocalCapH2Class_eq_exceptional
    (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ)
    (hfiber : ∀ (south : Bool) (a : ℂ) (rho : ℝ) (hrho : 0 < rho)
      (hR : rho < (disjointDoublePointSites d y).radius),
      φ (actualExceptionalFiberDiskChain d y south a rho hrho hR) = 1) :
    actualExceptionalLocalCapH2Class d y φ hφ = actualLocalExceptionalClass d y := by
  have hcoordinate : actualGlobalLocalH2Coordinates d y
      (actualExceptionalLocalCapH2Class d y φ hφ) = 1 := by
    change sphere2EquatorCoordinatesZ
      (integralSingularHomologyMap 2 (actualLocalSphereMap d y)
        (actualExceptionalLocalCapH2Class d y φ hφ)) = 1
    rw [actualExceptionalLocalCapH2Class_sphere d y φ hφ hfiber,
      sphere2EquatorCoordinatesZ_generator]
  have h := actualLocalExceptionalClass_spans d y (actualExceptionalLocalCapH2Class d y φ hφ)
  rw [hcoordinate, one_smul] at h
  exact h.symm

/-- The SAME actual global cap comparison boundary now supplies the original
RepresentsH2 statement. Its b and phi are explicit and unchanged; the final
joint theorem supplies their displayed boundary from the actual construction. -/
theorem actualExceptionalGlobalCap_represents_exceptional
    (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ)
    (hB : RelativeCocycleTwo (OriginalBoundary d) φ)
    (hfiber : ∀ (south : Bool) (a : ℂ) (rho : ℝ) (hrho : 0 < rho)
      (hR : rho < (disjointDoublePointSites d y).radius),
      φ (actualExceptionalFiberDiskChain d y south a rho hrho hR) = 1)
    (b : Chain 5 (GlobalBlowup d))
    (hcap : (integralSingularChains (GlobalBlowup d)).d 3 2 (originalCapTwoFive φ b) =
      capTwoFour (GlobalBlowup d) φ (actualOriginalAmbientBoundaryFourChain d) -
        (integralSingularChainMap (actualLocalInclusionMap d y)).f 2
          (actualExceptionalLocalCapTwoChain d y φ)) :
    RepresentsH2 (capTwoFour (GlobalBlowup d) φ (actualOriginalAmbientBoundaryFourChain d))
      (exceptionalClass d y) := by
  let G : LinearMap.ker ((integralSingularChains (GlobalBlowup d)).sc 2).g.hom :=
    ⟨capTwoFour (GlobalBlowup d) φ (actualOriginalAmbientBoundaryFourChain d), by
      change (integralSingularChains (GlobalBlowup d)).d 2 ((ComplexShape.down ℕ).next 2) _ = 0
      rw [ChainComplex.next_nat_succ 1]
      exact originalCapTwoFour_cycle_of_relative (OriginalBoundary d)
        (actualOriginalAmbientBoundaryFourChain d)
        (actualOriginalAmbientBoundaryFourChain_boundary_supported d) φ hB⟩
  let F : (integralSingularChains (globalLocalOpen d y)).sc 2 ⟶
      (integralSingularChains (GlobalBlowup d)).sc 2 :=
    (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
      (integralSingularChainMap (actualLocalInclusionMap d y))
  let L := moduleCycleMap F (actualExceptionalLocalCapKernelCycle d y φ hφ)
  have hL : moduleHomologyClass ((integralSingularChains (GlobalBlowup d)).sc 2) L =
      exceptionalClass d y := by
    have h := moduleHomologyClass_map F (actualExceptionalLocalCapKernelCycle d y φ hφ)
    change integralSingularHomologyMap 2 (actualLocalInclusionMap d y)
      (actualExceptionalLocalCapH2Class d y φ hφ) =
      moduleHomologyClass ((integralSingularChains (GlobalBlowup d)).sc 2) L at h
    rw [actualExceptionalLocalCapH2Class_eq_exceptional d y φ hφ hfiber,
      actualLocalExceptionalClass_global_image] at h
    exact h.symm
  have hGL : moduleHomologyClass ((integralSingularChains (GlobalBlowup d)).sc 2) G =
      moduleHomologyClass ((integralSingularChains (GlobalBlowup d)).sc 2) L := by
    have h := moduleHomologyClass_eq_iff ((integralSingularChains (GlobalBlowup d)).sc 2) G L
    change (_ = _ ↔ ∃ a : (integralSingularChains (GlobalBlowup d)).X ((ComplexShape.down ℕ).prev 2),
      (integralSingularChains (GlobalBlowup d)).d ((ComplexShape.down ℕ).prev 2) 2 a =
        G.val - L.val) at h
    have h3 := h.trans (congrArg (fun i =>
      ∃ a : (integralSingularChains (GlobalBlowup d)).X i,
        (integralSingularChains (GlobalBlowup d)).d i 2 a = G.val - L.val)
      (ChainComplex.prev ℕ 2)).to_iff
    exact h3.mpr ⟨originalCapTwoFive φ b, hcap⟩
  have hr := originalAbsoluteTwoCycle_class_represents G
  rw [hGL, hL] at hr
  exact hr

/-- Actual joint supply, with NO final cap, degree or orientation premise:
one SAME b and phi retain the original zW, all representing-cycle values,
all physical fibers, actual global/local comparison, and positive cap class. -/
theorem exists_actualExceptionalPositiveCap (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ∃ (b : Chain 5 (GlobalBlowup d)) (φ : Cochain 2 (GlobalBlowup d)),
      AmbientFundamentalCycle d (actualOriginalAmbientBoundaryFourChain d) ∧
      RelativeCocycleTwo (ActualExceptionalComplement d y) φ ∧
      RelativeCocycleTwo (OriginalBoundary d) φ ∧
      (∀ (c : Chain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d)),
        RepresentsH2 c h → φ c = -actualGlobalH2ExceptionalCoordinates d h y) ∧
      (∀ (south : Bool) (a : ℂ) (rho : ℝ) (hrho : 0 < rho)
        (hR : rho < (disjointDoublePointSites d y).radius),
        φ (actualExceptionalFiberDiskChain d y south a rho hrho hR) = 1) ∧
      (integralSingularChains (globalLocalOpen d y)).d 2 1
        (actualExceptionalLocalCapTwoChain d y φ) = 0 ∧
      SupportedIn 4 (ActualExceptionalComplement d y)
        (actualOriginalAmbientBoundaryFourChain d -
          (integralSingularChainMap (actualLocalInclusionMap d y)).f 4
            (actualExceptionalLocalFourChain d y) -
          (integralSingularChains (GlobalBlowup d)).d 5 4 b) ∧
      (integralSingularChains (GlobalBlowup d)).d 3 2 (originalCapTwoFive φ b) =
        capTwoFour (GlobalBlowup d) φ (actualOriginalAmbientBoundaryFourChain d) -
          (integralSingularChainMap (actualLocalInclusionMap d y)).f 2
            (actualExceptionalLocalCapTwoChain d y φ) ∧
      RepresentsH2 (capTwoFour (GlobalBlowup d) φ (actualOriginalAmbientBoundaryFourChain d))
        (exceptionalClass d y) := by
  obtain ⟨b, φ, hF, hC, hB, ha, hfiber, hcycle, hsupport, hcap⟩ :=
    exists_actualExceptionalNormalizedCapComparison d y
  exact ⟨b, φ, hF, hC, hB, ha, hfiber, hcycle, hsupport, hcap,
    actualExceptionalGlobalCap_represents_exceptional d y φ hC hB hfiber b hcap⟩

end KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCap

end
end ExceptionalOutputGroup3ExactBody10

