import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeZero
import Mathlib.Analysis.Convex.Contractible
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalLinearMaps
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCharts
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import KnotHolonomy.ContractRevision20261026.NativeActualSourceTopologyBundle
import KnotHolonomy.FullContracts20261013.ExceptionalPairing
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreOrientationBundle
import KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
import KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
import KnotHolonomy.ContractRevision20261026.NativeActualEulerBoundarySourceHomologyBundle
import Mathlib.Analysis.Convex.PathConnected

/-!
Actual original annulus chain, cap and local-chain prerequisites.

This new owner contains nine exact non-import SOURCE bodies. Each source,
SOURCE receipt, body hash, byte range, import decision and file-end scope
closure is recorded in BODY_PROVENANCE.json. Existing cap006 and exact32
remain external qualified imports. The two previously missing-native
LocalDerivative inputs are NEW owned declarations of this bundle.

Whole-bundle SOURCE, all-owned recursive axioms, same-source strict checks,
external restoration and formal adoption are distinct later events. Earlier
fragment comments describe their original creation-time status; the pinned
receipts govern the subsequent validation history.

The fixed prism's HomologousModulo comparison with the literal positive
local-square chain at EVERY original interior point remains OPEN. No full
SourceFundamentalCycle, Thom, normal/ambient Euler, signature, final Q, full
03.06, or full 6-10 conclusion is asserted by this bundle.
-/

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism.originalPositiveCircleChain,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism.originalPositiveCircleChain_cycle,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism.originalPositiveCircleClass_coordinate,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism.originalInnerCircleMap,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism.originalOuterCircleMap,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism.originalSourceAnnulusHomotopy,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism.originalSourceAnnulusChainHomotopy,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism.originalSourceAnnulusTwoChain,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism.originalSourceAnnulusTwoChain_boundary,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism.originalInnerCircleChain_supported,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism.originalOuterCircleChain_supported,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism.originalSourceAnnulusTwoChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusOrientation.originalAnnulusTimeAngleMap,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusOrientation.originalAnnulusTimeAngleMap_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusOrientation.originalAnnulusTimeAngleMap_eq_radial,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusOrientation.originalAnnulusTimeAngleMap_contDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusOrientation.originalAnnulusTimeAngleMap_fderiv_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusOrientation.originalAnnulusTimeAngleMap_jacobian,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusOrientation.originalAnnulusTimeAngleMap_jacobian_pos,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusOrientation.originalAnnulusTimeAngleMap_mem,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusOrientation.exists_originalAnnulusTimeAngleChart,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalHomology.originalSourcePlaneLocalTranslation,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalHomology.exists_originalAnnulusPositiveLocalHomologyChart,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusCappedClass.exists_originalAnnulusBoundaryCappedClass,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusCappedClass.existsUnique_originalAnnulusSurfaceClass,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare.originalCubeChain_two,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare.originalPlaneCubeSimplex,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare.originalPlaneSquareMap,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare.originalPlaneSquareMap_triangleA,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare.originalPlaneSquareMap_triangleB,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare.originalSquareChain_mapsTo_cubeChain,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare.originalCubeVertex_two_norm_le,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare.originalCubeSimplex_two_norm_le,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare.exists_originalSourcePositiveLocalSquare,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation.originalSourceAnnulusSquare,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation.originalSourceAnnulusTriangleA,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation.originalSourceAnnulusTriangleB,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation.originalSourceAnnulusSquareTwoChain,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation.originalSourceAnnulusSquareTwoChain_eq_map,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation.originalSourceAnnulusTriangleB_face_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation.originalSourceAnnulusTriangleA_face_two,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation.originalSourceAnnulusTriangle_diagonal,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation.originalSourceAnnulusTriangle_seam,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation.originalSourceAnnulusSquareTwoChain_boundary,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation.originalSourceAnnulusSquareTwoChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation.exists_originalAnnulusPrismSquareFiller,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation.originalAnnulusPrismSquare_homologousModulo,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceInteriorAnnulus.originalAnnulusParametrization_boundary_iff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceInteriorAnnulus.originalAnnulusParametrization_isInterior_iff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceInteriorAnnulus.OriginalSourceInterior,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceInteriorAnnulus.OriginalOpenAnnulusTime,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceInteriorAnnulus.originalSourceInteriorParametrization,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceInteriorAnnulus.originalSourceInteriorParametrization_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceInteriorAnnulus.originalSourceInteriorParametrization_surjective,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceInteriorAnnulus.originalSourceInterior_pathConnectedSpace
  ] do
    if env.contains name then
      throwError "Existing declaration cannot be replaced: {name}"

section EulerExactBody03

/-!
An actual integral two-chain in the SAME original PuncturedSource d whose
boundary is the original positive outgoing circle minus the original positive
incoming circle.  The chain is constructed by the genuine singular-chain
homotopy applied to the already constructed original annulus parametrization.

The actual circle generator and both boundary parametrizations are unchanged.
This proves the boundary-support part of SourceFundamentalCycle for a displayed
chain.  Its positive local square normalization at EVERY interior point remains
a separate obligation.  No fundamental-cycle or Thom/Euler claim is made here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory AlgebraicTopology ContinuousMap
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

namespace KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism

variable {K : Representative}

/-- The literal one-simplex of the already normalized counterclockwise loop. -/
def originalPositiveCircleChain : Chain 1 Circle :=
  integralSimplexChain 1 (pathSimplex positiveLoop)

theorem originalPositiveCircleChain_cycle :
    (integralSingularChains Circle).d 1 0 originalPositiveCircleChain = 0 := by
  exact congrArg
    (fun f : integerCoefficient ⟶ (chainComplexZ Circle).X 0 => f (ULift.up (1 : ℤ)))
    (loopChainZ_cycle positiveLoop)

/-- The original sign is fixed by the existing integral Hurewicz computation. -/
theorem originalPositiveCircleClass_coordinate :
    circleH1CoordinatesZ (loopClassZ positiveLoop) = 1 :=
  circleH1CoordinatesZ_positive

def originalInnerCircleMap (d : ImmersedDisk K) : C(Circle, PuncturedSource d) :=
  ⟨innerSourceCircle d, by
    simpa only [Function.comp_def, id_eq, actualSourceAnnulusParametrization_inner] using
      (actualSourceAnnulusParametrization_continuous d).comp
        (continuous_id.prodMk (continuous_const : Continuous
          (fun _ : Circle => closedAnnulusTimeZero)))⟩

def originalOuterCircleMap (d : ImmersedDisk K) : C(Circle, PuncturedSource d) :=
  ⟨outerSourceCircle d, by
    simpa only [Function.comp_def, id_eq, actualSourceAnnulusParametrization_outer] using
      (actualSourceAnnulusParametrization_continuous d).comp
        (continuous_id.prodMk (continuous_const : Continuous
          (fun _ : Circle => closedAnnulusTimeOne)))⟩

/-- This is the same actual closed radial interpolation, with inner time0
and outer time1.  No assumed annulus certificate is supplied as an input. -/
def originalSourceAnnulusHomotopy (d : ImmersedDisk K) :
    ContinuousMap.Homotopy (originalInnerCircleMap d) (originalOuterCircleMap d) where
  toFun z := actualSourceAnnulusParametrization d (z.2, z.1)
  continuous_toFun := (actualSourceAnnulusParametrization_continuous d).comp
    (continuous_snd.prodMk continuous_fst)
  map_zero_left c := actualSourceAnnulusParametrization_inner d c
  map_one_left c := actualSourceAnnulusParametrization_outer d c

/-- The proved singular homotopy supplies components in the unchanged
integer chain complexes of Circle and the actual punctured source. -/
def originalSourceAnnulusChainHomotopy (d : ImmersedDisk K) :
    _root_.Homotopy (integralSingularChainMap (originalInnerCircleMap d))
      (integralSingularChainMap (originalOuterCircleMap d)) :=
  TopCat.Homotopy.singularChainComplexFunctorObjMap
    (show TopCat.Homotopy (TopCat.ofHom (originalInnerCircleMap d))
      (TopCat.ofHom (originalOuterCircleMap d)) from originalSourceAnnulusHomotopy d)
    integralSingularCoefficients

/-- Mathlib's chain-homotopy convention has inner-outer = dH+Hd.
The negative component therefore gives exactly outer-minus-inner. -/
def originalSourceAnnulusTwoChain (d : ImmersedDisk K) : Chain 2 (PuncturedSource d) :=
  -((originalSourceAnnulusChainHomotopy d).hom 1 2 originalPositiveCircleChain)

theorem originalSourceAnnulusTwoChain_boundary (d : ImmersedDisk K) :
    (integralSingularChains (PuncturedSource d)).d 2 1
      (originalSourceAnnulusTwoChain d) =
      (integralSingularChainMap (originalOuterCircleMap d)).f 1 originalPositiveCircleChain -
        (integralSingularChainMap (originalInnerCircleMap d)).f 1 originalPositiveCircleChain := by
  let H := originalSourceAnnulusChainHomotopy d
  have hm := H.comm 1
  rw [dNext_eq H.hom (show (ComplexShape.down ℕ).Rel 1 0 by simp),
    prevD_eq H.hom (show (ComplexShape.down ℕ).Rel 2 1 by simp)] at hm
  have he := congrArg
    (fun f : (integralSingularChains Circle).X 1 ⟶
      (integralSingularChains (PuncturedSource d)).X 1 => f originalPositiveCircleChain) hm
  change (integralSingularChainMap (originalInnerCircleMap d)).f 1 originalPositiveCircleChain =
    H.hom 0 1 ((integralSingularChains Circle).d 1 0 originalPositiveCircleChain) +
      (integralSingularChains (PuncturedSource d)).d 2 1
        (H.hom 1 2 originalPositiveCircleChain) +
      (integralSingularChainMap (originalOuterCircleMap d)).f 1 originalPositiveCircleChain at he
  rw [originalPositiveCircleChain_cycle, map_zero, zero_add] at he
  have hd : (integralSingularChains (PuncturedSource d)).d 2 1
      (H.hom 1 2 originalPositiveCircleChain) =
      (integralSingularChainMap (originalInnerCircleMap d)).f 1 originalPositiveCircleChain -
        (integralSingularChainMap (originalOuterCircleMap d)).f 1 originalPositiveCircleChain :=
    eq_sub_iff_add_eq.mpr he.symm
  change (integralSingularChains (PuncturedSource d)).d 2 1
      (-(H.hom 1 2 originalPositiveCircleChain)) = _
  rw [map_neg, hd, neg_sub]

theorem originalInnerCircleChain_supported (d : ImmersedDisk K) :
    SupportedIn 1 ((𝓡∂ 2).boundary (PuncturedSource d))
      ((integralSingularChainMap (originalInnerCircleMap d)).f 1 originalPositiveCircleChain) := by
  change _ ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion ((𝓡∂ 2).boundary (PuncturedSource d)))).f 1).hom
  rw [← integralSingularChainsIn_eq_range]
  apply integralSingularChainsIn_map 1 (originalInnerCircleMap d) (A := Set.univ)
  · intro c _
    rw [← source_boundary_parametrizations d]
    exact Or.inr ⟨c, rfl⟩
  · rw [integralSingularChainsIn_univ]
    exact Submodule.mem_top

theorem originalOuterCircleChain_supported (d : ImmersedDisk K) :
    SupportedIn 1 ((𝓡∂ 2).boundary (PuncturedSource d))
      ((integralSingularChainMap (originalOuterCircleMap d)).f 1 originalPositiveCircleChain) := by
  change _ ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion ((𝓡∂ 2).boundary (PuncturedSource d)))).f 1).hom
  rw [← integralSingularChainsIn_eq_range]
  apply integralSingularChainsIn_map 1 (originalOuterCircleMap d) (A := Set.univ)
  · intro c _
    rw [← source_boundary_parametrizations d]
    exact Or.inl ⟨c, rfl⟩
  · rw [integralSingularChainsIn_univ]
    exact Submodule.mem_top

/-- The displayed actual two-chain satisfies the boundary-support conjunct
of the original SourceFundamentalCycle, without assuming such a cycle exists. -/
theorem originalSourceAnnulusTwoChain_boundary_supported (d : ImmersedDisk K) :
    SupportedIn 1 ((𝓡∂ 2).boundary (PuncturedSource d))
      ((integralSingularChains (PuncturedSource d)).d 2 1
        (originalSourceAnnulusTwoChain d)) := by
  rw [originalSourceAnnulusTwoChain_boundary]
  exact (LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion ((𝓡∂ 2).boundary (PuncturedSource d)))).f 1).hom).sub_mem
      (originalOuterCircleChain_supported d) (originalInnerCircleChain_supported d)

end KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
end
end EulerExactBody03

section EulerExactBody04

/-!
The same original annulus parametrization has a positive actual Jacobian
in time/angle order, at every point of the original closed radial interval.
This constructs genuine smooth local inverse charts in the original E2.

The original center and radius stay fixed.  Positivity uses their actual
strict margin norm(center) + radius < 1, not an orientation hypothesis.
This is a differential-chart supplier.  The comparison with the literal
singular local-square fundamental cycle is a separate open obligation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotBoundaryTorus KnotHolonomy.Family.KnotTubeOrientation
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus
open KnotHolonomy.ContractRevision20261026.NativeOriginalRadialSourceOrientation

namespace KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusOrientation

variable {K : Representative}

/-- Literal real extension of the same original annulus map, with source
coordinates (time displacement, positive angle displacement). -/
def originalAnnulusTimeAngleMap (d : ImmersedDisk K) (c : Circle) (t : ℝ)
    (u : E2) : E2 :=
  actualSourceAnnulusPoint d (c * Circle.exp (u 1)) (t + u 0)

theorem originalAnnulusTimeAngleMap_zero (d : ImmersedDisk K) (c : Circle) (t : ℝ) :
    originalAnnulusTimeAngleMap d c t 0 = actualSourceAnnulusPoint d c t := by
  simp [originalAnnulusTimeAngleMap]

/-- Exact comparison with the previously proved actual radial differential;
the moving original center contributes precisely the displayed linear term. -/
theorem originalAnnulusTimeAngleMap_eq_radial (d : ImmersedDisk K)
    (c : Circle) (t : ℝ) :
    originalAnnulusTimeAngleMap d c t = fun u =>
      radialSource ((1 - t) • (punctureGeometry d).center) c
        (actualSourceAnnulusRadius d t) (1 - (punctureGeometry d).radius) u -
      u 0 • (punctureGeometry d).center := by
  funext u
  ext i
  simp only [originalAnnulusTimeAngleMap, actualSourceAnnulusPoint,
    actualSourceAnnulusRadius, radialSource, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

theorem originalAnnulusTimeAngleMap_contDiff (d : ImmersedDisk K)
    (c : Circle) (t : ℝ) : ContDiff ℝ ∞ (originalAnnulusTimeAngleMap d c t) := by
  rw [originalAnnulusTimeAngleMap_eq_radial]
  let L : E2 →L[ℝ] E2 :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (punctureGeometry d).center
  have hL : ContDiff ℝ ∞ (fun u : E2 => u 0 • (punctureGeometry d).center) := by
    change ContDiff ℝ ∞ (L : E2 → E2)
    exact L.contDiff
  exact (radialSource_contDiff _ _ _ _).sub hL

theorem originalAnnulusTimeAngleMap_fderiv_zero (d : ImmersedDisk K)
    (c : Circle) (t : ℝ) (v : E2) :
    fderiv ℝ (originalAnnulusTimeAngleMap d c t) 0 v =
      ((1 - (punctureGeometry d).radius) * v 0) • circlePoint c +
        (actualSourceAnnulusRadius d t * v 1) • circleAngularCoordinates c -
        v 0 • (punctureGeometry d).center := by
  let L : E2 →L[ℝ] E2 :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (punctureGeometry d).center
  have h := ((radialSource_contDiff ((1 - t) • (punctureGeometry d).center) c
      (actualSourceAnnulusRadius d t) (1 - (punctureGeometry d).radius)).differentiable
      (by simp) (0 : E2)).hasFDerivAt.sub L.hasFDerivAt
  rw [originalAnnulusTimeAngleMap_eq_radial]
  have he := congrArg (fun A : E2 →L[ℝ] E2 => A v) h.fderiv
  have hf :
      (radialSource ((1 - t) • (punctureGeometry d).center) c
        (actualSourceAnnulusRadius d t) (1 - (punctureGeometry d).radius) - (L : E2 → E2)) =
      (fun u : E2 => radialSource ((1 - t) • (punctureGeometry d).center) c
        (actualSourceAnnulusRadius d t) (1 - (punctureGeometry d).radius) u -
          u 0 • (punctureGeometry d).center) := by
    funext u
    rfl
  rw [hf] at he
  simpa only [ContinuousLinearMap.sub_apply, radialSource_fderiv_zero_apply,
    L, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply] using he

/-- Exact determinant in the original source plane.  It is the original
positive radius times the actual radial advance seen from the moving center. -/
theorem originalAnnulusTimeAngleMap_jacobian (d : ImmersedDisk K)
    (c : Circle) (t : ℝ) :
    LinearMap.det (fderiv ℝ (originalAnnulusTimeAngleMap d c t) 0).toLinearMap =
      actualSourceAnnulusRadius d t * (1 - (punctureGeometry d).radius -
        ((punctureGeometry d).center 0 * circlePoint c 0 +
          (punctureGeometry d).center 1 * circlePoint c 1)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  have hm : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ (originalAnnulusTimeAngleMap d c t) 0).toLinearMap =
      ![![(1 - (punctureGeometry d).radius) * circlePoint c 0 - (punctureGeometry d).center 0,
           -(actualSourceAnnulusRadius d t * circlePoint c 1)],
        ![(1 - (punctureGeometry d).radius) * circlePoint c 1 - (punctureGeometry d).center 1,
           actualSourceAnnulusRadius d t * circlePoint c 0]] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (fderiv ℝ (originalAnnulusTimeAngleMap d c t) 0
      ((EuclideanSpace.basisFun (Fin 2) ℝ) j)) i = _
    rw [originalAnnulusTimeAngleMap_fderiv_zero, circleAngularCoordinates_eq]
    fin_cases i <;> fin_cases j <;>
      simp [EuclideanSpace.basisFun_apply, circlePoint, PiLp.smul_apply]
  rw [hm, Matrix.det_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    ((1 - (punctureGeometry d).radius) * circlePoint c 0 - (punctureGeometry d).center 0) *
        (actualSourceAnnulusRadius d t * circlePoint c 0) -
        (-(actualSourceAnnulusRadius d t * circlePoint c 1)) *
          ((1 - (punctureGeometry d).radius) * circlePoint c 1 - (punctureGeometry d).center 1) =
      actualSourceAnnulusRadius d t *
        ((1 - (punctureGeometry d).radius) * ((circlePoint c 0)^2 + (circlePoint c 1)^2) -
          ((punctureGeometry d).center 0 * circlePoint c 0 +
            (punctureGeometry d).center 1 * circlePoint c 1)) := by ring
    _ = _ := by rw [circleCoordinates_sq_sum, mul_one]

/-- Positivity holds on the WHOLE original closed radial interval and every
original circle point, including both endpoints. -/
theorem originalAnnulusTimeAngleMap_jacobian_pos (d : ImmersedDisk K)
    (c : Circle) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < LinearMap.det (fderiv ℝ (originalAnnulusTimeAngleMap d c t) 0).toLinearMap := by
  rw [originalAnnulusTimeAngleMap_jacobian]
  have hinner : (punctureGeometry d).center 0 * circlePoint c 0 +
      (punctureGeometry d).center 1 * circlePoint c 1 ≤ ‖(punctureGeometry d).center‖ := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, circlePoint_norm, mul_comm] using
      real_inner_le_norm (punctureGeometry d).center (circlePoint c)
  exact mul_pos (actualSourceAnnulusRadius_pos d ht)
    (by linarith [(punctureGeometry d).margin])

/-- The displayed map is literally in the original source whenever its
original radial time lies in the original interval. -/
theorem originalAnnulusTimeAngleMap_mem (d : ImmersedDisk K) (c : Circle)
    (t : ℝ) (u : E2) (hu : t + u 0 ∈ Icc (0 : ℝ) 1) :
    originalAnnulusTimeAngleMap d c t u ∈ PuncturedSource d :=
  actualSourceAnnulusPoint_mem d (c * Circle.exp (u 1)) hu

/-- Genuine smooth local inverse charts of this same real coordinate map;
their derivative invertibility follows from the proved positive Jacobian. -/
theorem exists_originalAnnulusTimeAngleChart (d : ImmersedDisk K) (c : Circle)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ e : OpenPartialHomeomorph E2 E2,
      (∀ u, e u = originalAnnulusTimeAngleMap d c t u) ∧ (0 : E2) ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hn := (originalAnnulusTimeAngleMap_jacobian_pos d c ht).ne'
  have hi : Injective (fderiv ℝ (originalAnnulusTimeAngleMap d c t) 0).toLinearMap :=
    LinearMap.ker_eq_bot.mp (by
      by_contra h
      exact hn (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h))
  have hb : Bijective (fderiv ℝ (originalAnnulusTimeAngleMap d c t) 0) :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  let L : E2 ≃L[ℝ] E2 :=
    (LinearEquiv.ofBijective
      (fderiv ℝ (originalAnnulusTimeAngleMap d c t) 0).toLinearMap hb).toContinuousLinearEquiv
  exact KnotHolonomy.Unknotting.DiagramEquivalence.exists_smooth_inverse_chart
    (originalAnnulusTimeAngleMap_contDiff d c t) L
    ((originalAnnulusTimeAngleMap_contDiff d c t).differentiable (by simp) 0).hasFDerivAt

end KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusOrientation
end
end EulerExactBody04

section EulerExactBody05

/-!
The actual positive local homology action of the SAME original source
annulus chart.  The smooth chart and its positive determinant are constructed
from the original puncture geometry, not assumed as additional certificates.

VALIDATION BOUNDARY: the two original missing-native derivative modules and
the new annulus orientation module must first be SOURCE/strict qualified.
This file is an unexecuted candidate until its own receipts say otherwise.
The displayed integral local-homology action still does not identify the
global annulus prism with every original literal local-square chain.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter ContinuousMap
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusOrientation

namespace KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalHomology

variable {K : Representative}

/-- Original integral relative homology under literal translation to zero. -/
def originalSourcePlaneLocalTranslation (a : E2) :
    integralLocalHomology 2 a →ₗ[ℤ] integralLocalHomology 2 (0 : E2) :=
  integralRelativeHomologyMap 2 (toContinuousMap (Homeomorph.subRight a))
    (show MapsTo (Homeomorph.subRight a) ({a}ᶜ : Set E2) ({0}ᶜ : Set E2)
      from fun _ hx => sub_ne_zero.mpr hx)

/-- There exists an actual smooth chart for every original time and circle
point, and its ORIGINAL integral local-homology map is positive after the
literal source/target translations.  No local orientation hypothesis enters. -/
theorem exists_originalAnnulusPositiveLocalHomologyChart (d : ImmersedDisk K)
    (c : Circle) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ (e : OpenPartialHomeomorph E2 E2) (h0 : (0 : E2) ∈ e.source),
      (∀ u, e u = originalAnnulusTimeAngleMap d c t u) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (originalSourcePlaneLocalTranslation (e 0)).comp
          (integralLocalHomologyOpenPartialHomeomorphIso 2 e 0 h0).hom.hom =
        originalSourcePlaneLocalTranslation 0 := by
  obtain ⟨e, he, h0, hs, hi⟩ := exists_originalAnnulusTimeAngleChart d c ht
  have heq : (e : E2 → E2) = originalAnnulusTimeAngleMap d c t := funext he
  have hd : DifferentiableAt ℝ e (0 : E2) := by
    rw [heq]
    exact (originalAnnulusTimeAngleMap_contDiff d c t).differentiable (by simp) 0
  have hdi : DifferentiableAt ℝ e.symm (e 0) :=
    (hi.differentiableOn (by simp)).differentiableAt
      (e.open_target.mem_nhds (e.map_source h0))
  have hpos : 0 < LinearMap.det (fderiv ℝ e 0).toLinearMap := by
    rw [heq]
    exact originalAnnulusTimeAngleMap_jacobian_pos d c ht
  have htransfer :=
    integralLocalHomologyOpenPartialHomeomorphIso_translation_eq_det_sign e 0 h0 hd hdi
  have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
  rw [hdim] at htransfer
  have hsign : (SignType.sign (LinearMap.det (fderiv ℝ e 0).toLinearMap) : ℤ) = 1 := by
    rw [sign_pos hpos]
    rfl
  refine ⟨e, h0, he, hs, hi, ?_⟩
  simpa only [originalSourcePlaneLocalTranslation, hsign, one_smul] using htransfer

end KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalHomology
end
end EulerExactBody05

section EulerExactBody06

/-!
The actual annulus prism now supplies the source chain to the actual boundary
cap construction.  Its original boundary-support hypothesis is proved by the
same prism, not added as an input.  The original proper-transform map, intrinsic
ambient boundary, integral H2 and RepresentsSurfaceClass predicate are retained.

The original EVERY-interior-point local-square normalization of this source
chain remains open.  Thus this produces the displayed actual chain's unique
absolute class without claiming a full SourceFundamentalCycle, a Poincare-dual
pairing, or an Euler/intersection-number conclusion.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism

namespace KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusCappedClass

variable {K : Representative}

/-- An actual boundary cap and absolute class for the SAME constructed
annulus chain, with the original relative-cochain evaluation unchanged. -/
theorem exists_originalAnnulusBoundaryCappedClass (d : ImmersedDisk K) :
    ∃ (a : Chain 2 (OriginalBoundary d)) (c : Chain 2 (GlobalBlowup d))
      (s : integralSingularHomology 2 (GlobalBlowup d)),
      c = (integralSingularChainMap (globalProperTransform d)).f 2
          (originalSourceAnnulusTwoChain d) -
        (integralSingularChainMap (singularSubspaceInclusion (OriginalBoundary d))).f 2 a ∧
      RepresentsH2 c s ∧
      RepresentsSurfaceClass d (originalSourceAnnulusTwoChain d) s ∧
      ∀ φ : Cochain 2 (GlobalBlowup d),
        RelativeCochain 2 ((𝓡∂ 4).boundary (GlobalBlowup d)) φ →
        φ c = φ ((integralSingularChainMap (globalProperTransform d)).f 2
          (originalSourceAnnulusTwoChain d)) := by
  obtain ⟨a, c, s, hc, hs, hrelative, heval⟩ :=
    exists_originalSourceClass_with_boundary_cap d (originalSourceAnnulusTwoChain d)
      (originalSourceAnnulusTwoChain_boundary_supported d)
  exact ⟨a, c, s, hc, hs, ⟨c, hs, hrelative⟩, heval⟩

/-- The original representation predicate determines a unique class for
this actual source chain; no source-chain existence assumption is used. -/
theorem existsUnique_originalAnnulusSurfaceClass (d : ImmersedDisk K) :
    ∃! s : integralSingularHomology 2 (GlobalBlowup d),
      RepresentsSurfaceClass d (originalSourceAnnulusTwoChain d) s := by
  obtain ⟨_, _, s, _, _, hs, _⟩ := exists_originalAnnulusBoundaryCappedClass d
  exact ⟨s, hs, fun t ht =>
    originalRepresentsSurfaceClass_unique d (originalSourceAnnulusTwoChain d) ht hs⟩

end KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusCappedClass
end
end EulerExactBody06

section EulerExactBody07

/-!
Literal local squares for the ORIGINAL SourceFundamentalCycle predicate.
The permutation signs, the Euclidean coordinates p + r * cubeSimplexValue,
and the B-minus-A triangulation are compared as actual integral chains.
Every original intrinsic interior point has such a positive-radius family
lying in the original punctured source; no local-square existence input is
assumed.  Comparing its local class with the global annulus prism remains
an additional obligation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory AlgebraicTopology ContinuousMap
open scoped Topology ContDiff Manifold BigOperators
open DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle

namespace KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare

variable {K : Representative}

/-- The exact finite two-dimensional permutation formula in the original
cubeChain, with the positive identity simplex followed by the negative swap. -/
theorem originalCubeChain_two {X : Type} [TopologicalSpace X]
    (g : Equiv.Perm (Fin 2) → C(Convexity.StdSimplex ℝ (Fin 3), X)) :
    cubeChain 2 g =
      integralSimplexChain 2 ((integralSingularSimplexEquiv 2 X).symm (g 1)) -
      integralSimplexChain 2 ((integralSingularSimplexEquiv 2 X).symm
        (g (Equiv.swap 0 1))) := by
  classical
  have hp : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [cubeChain, hp, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  simp [Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), sub_eq_add_neg]

/-- The same affine local cube simplex in the original plane. -/
def originalPlaneCubeSimplex (p : E2) (r : ℝ) (π : Equiv.Perm (Fin 2)) :
    C(Convexity.StdSimplex ℝ (Fin 3), E2) :=
  ⟨fun t => p + r • cubeSimplexValue 2 π t, by
    have hV : Continuous (fun t : Convexity.StdSimplex ℝ (Fin 3) =>
        cubeSimplexValue 2 π t) := (affineSimplexMap (cubeVertex 2 π)).continuous
    exact (continuous_const : Continuous
      (fun _ : Convexity.StdSimplex ℝ (Fin 3) => p)).add (hV.const_smul r)⟩

/-- The original square is sent to the literal square centered at p with
radius r in both original ordered source coordinates. -/
def originalPlaneSquareMap (p : E2) (r : ℝ) : C(SquareZ, E2) where
  toFun q := p + r • WithLp.toLp 2 ![2 * (q.1 : ℝ) - 1, 2 * (q.2 : ℝ) - 1]
  continuous_toFun := by
    have hV : Continuous (fun q : SquareZ =>
        (WithLp.toLp 2 ![2 * (q.1 : ℝ) - 1, 2 * (q.2 : ℝ) - 1] : E2)) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const
      · exact (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const
    exact (continuous_const : Continuous (fun _ : SquareZ => p)).add (hV.const_smul r)

theorem originalPlaneSquareMap_triangleA (p : E2) (r : ℝ) :
    (originalPlaneSquareMap p r).comp triangleSquareA =
      originalPlaneCubeSimplex p r (Equiv.swap 0 1) := by
  apply ContinuousMap.ext
  intro t
  change p + r • WithLp.toLp 2
      ![2 * (t.weights 2) - 1, 2 * (t.weights 1 + t.weights 2) - 1] =
    p + r • cubeSimplexValue 2 (Equiv.swap 0 1) t
  apply congrArg (fun v : E2 => p + r • v)
  have ht : t.weights 0 + t.weights 1 + t.weights 2 = 1 := by
    simpa only [Fin.sum_univ_three] using t.total_of_fintype
  ext i
  fin_cases i <;>
    simp [cubeSimplexValue, cubeVertex, Equiv.Perm.one_def, Fin.sum_univ_three, PiLp.smul_apply] <;>
    linarith

theorem originalPlaneSquareMap_triangleB (p : E2) (r : ℝ) :
    (originalPlaneSquareMap p r).comp triangleSquareB =
      originalPlaneCubeSimplex p r 1 := by
  apply ContinuousMap.ext
  intro t
  change p + r • WithLp.toLp 2
      ![2 * (t.weights 1 + t.weights 2) - 1, 2 * (t.weights 2) - 1] =
    p + r • cubeSimplexValue 2 1 t
  apply congrArg (fun v : E2 => p + r • v)
  have ht : t.weights 0 + t.weights 1 + t.weights 2 = 1 := by
    simpa only [Fin.sum_univ_three] using t.total_of_fintype
  ext i
  fin_cases i <;>
    simp [cubeSimplexValue, cubeVertex, Equiv.Perm.one_def, Fin.sum_univ_three, PiLp.smul_apply] <;>
    linarith

/-- The independently defined B-minus-A chain is exactly the ORIGINAL
permutation-sign cube chain after the displayed literal affine map. -/
theorem originalSquareChain_mapsTo_cubeChain (p : E2) (r : ℝ) :
    (integralSingularChainMap (originalPlaneSquareMap p r)).f 2
        (square2ChainZ (ULift.up (1 : ℤ))) =
      cubeChain 2 (originalPlaneCubeSimplex p r) := by
  change (integralSingularChainMap (originalPlaneSquareMap p r)).f 2
      (integralSimplexChain 2 squareSimplexBZ - integralSimplexChain 2 squareSimplexAZ) = _
  rw [map_sub, integralSimplexChain_map, integralSimplexChain_map, originalCubeChain_two]
  have hB : integralSingularSimplexMap 2 (originalPlaneSquareMap p r) squareSimplexBZ =
      (integralSingularSimplexEquiv 2 E2).symm (originalPlaneCubeSimplex p r 1) := by
    apply (integralSingularSimplexEquiv 2 E2).injective
    change (originalPlaneSquareMap p r).comp triangleSquareB =
      integralSingularSimplexEquiv 2 E2
        ((integralSingularSimplexEquiv 2 E2).symm (originalPlaneCubeSimplex p r 1))
    rw [Equiv.apply_symm_apply]
    exact originalPlaneSquareMap_triangleB p r
  have hA : integralSingularSimplexMap 2 (originalPlaneSquareMap p r) squareSimplexAZ =
      (integralSingularSimplexEquiv 2 E2).symm
        (originalPlaneCubeSimplex p r (Equiv.swap 0 1)) := by
    apply (integralSingularSimplexEquiv 2 E2).injective
    change (originalPlaneSquareMap p r).comp triangleSquareA =
      integralSingularSimplexEquiv 2 E2
        ((integralSingularSimplexEquiv 2 E2).symm
          (originalPlaneCubeSimplex p r (Equiv.swap 0 1)))
    rw [Equiv.apply_symm_apply]
    exact originalPlaneSquareMap_triangleA p r
  rw [hB, hA]

theorem originalCubeVertex_two_norm_le (π : Equiv.Perm (Fin 2)) (j : Fin 3) :
    ‖cubeVertex 2 π j‖ ≤ 2 := by
  have hs : ‖cubeVertex 2 π j‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, cubeVertex, PiLp.toLp_apply]
    split_ifs <;> norm_num
  nlinarith [norm_nonneg (cubeVertex 2 π j)]

theorem originalCubeSimplex_two_norm_le (π : Equiv.Perm (Fin 2))
    (t : Convexity.StdSimplex ℝ (Fin 3)) : ‖cubeSimplexValue 2 π t‖ ≤ 2 := by
  exact norm_sum_smul_le (fun i _ => t.weights_nonneg i) t.total_of_fintype
    (fun i _ => originalCubeVertex_two_norm_le π i)

/-- The actual original intrinsic interior condition supplies all literal
local simplices, with a strictly positive radius and no extra geometric input. -/
theorem exists_originalSourcePositiveLocalSquare (d : ImmersedDisk K)
    (p : PuncturedSource d) (hp : (𝓡∂ 2).IsInteriorPoint p) :
    ∃ (r : ℝ)
      (g : Equiv.Perm (Fin 2) → C(Convexity.StdSimplex ℝ (Fin 3), PuncturedSource d)),
      0 < r ∧ (∀ π t, (g π t : E2) = (p : E2) + r • cubeSimplexValue 2 π t) := by
  have hpI := (puncturedSource_isInteriorPoint_iff d p).mp hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (p : E2) hpI
  let r : ℝ := ε / 3
  have hr : 0 < r := div_pos hε (by norm_num)
  have hmem (π : Equiv.Perm (Fin 2)) (t : Convexity.StdSimplex ℝ (Fin 3)) :
      (p : E2) + r • cubeSimplexValue 2 π t ∈ PuncturedSource d := by
    apply interior_subset
    apply hball
    change dist ((p : E2) + r • cubeSimplexValue 2 π t) (p : E2) < ε
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    calc
      r * ‖cubeSimplexValue 2 π t‖ ≤ r * 2 :=
        mul_le_mul_of_nonneg_left (originalCubeSimplex_two_norm_le π t) hr.le
      _ < ε := by dsimp [r]; linarith
  let g : Equiv.Perm (Fin 2) → C(Convexity.StdSimplex ℝ (Fin 3), PuncturedSource d) :=
    fun π => ⟨fun t => ⟨(p : E2) + r • cubeSimplexValue 2 π t, hmem π t⟩,
      (originalPlaneCubeSimplex (p : E2) r π).continuous.subtype_mk _⟩
  exact ⟨r, g, hr, fun _ _ => rfl⟩

end KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare
end
end EulerExactBody07

section EulerExactBody08

/-!
Two explicit original singular simplices for the SAME annulus trace.
The domain order is radial time, positive circle angle.  The B-minus-A
chain has exactly the original outgoing-minus-incoming boundary: its
common diagonal and the two actual equal seam edges cancel.

The already qualified original source H2=0 is reused to construct an
actual three-chain whose boundary is the existing prism minus this
explicit triangulation.  Consequently the same two chains agree modulo
EVERY subspace, including every punctured local pair.  This is not yet
the comparison with every literal local square required by the original
SourceFundamentalCycle, nor a Thom/Euler assertion.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory AlgebraicTopology ContinuousMap
open scoped Topology ContDiff Manifold BigOperators
open DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceEuler

namespace KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation

variable {K : Representative}

/-- The literal original annulus map on the ordered time/angle square. -/
def originalSourceAnnulusSquare (d : ImmersedDisk K) : C(SquareZ, PuncturedSource d) :=
  (originalSourceAnnulusHomotopy d).toContinuousMap.comp
    ⟨fun q => (q.1, positiveLoop q.2),
      continuous_fst.prodMk (positiveLoop.continuous.comp continuous_snd)⟩

def originalSourceAnnulusTriangleA (d : ImmersedDisk K) :
    integralSingularSimplex 2 (PuncturedSource d) :=
  singularSimplex ((originalSourceAnnulusSquare d).comp triangleSquareA)

def originalSourceAnnulusTriangleB (d : ImmersedDisk K) :
    integralSingularSimplex 2 (PuncturedSource d) :=
  singularSimplex ((originalSourceAnnulusSquare d).comp triangleSquareB)

/-- Exactly the positive B-minus-A chain in the original source. -/
def originalSourceAnnulusSquareTwoChain (d : ImmersedDisk K) : Chain 2 (PuncturedSource d) :=
  integralSimplexChain 2 (originalSourceAnnulusTriangleB d) -
    integralSimplexChain 2 (originalSourceAnnulusTriangleA d)

/-- This is the image of the already defined literal integer square chain. -/
theorem originalSourceAnnulusSquareTwoChain_eq_map (d : ImmersedDisk K) :
    originalSourceAnnulusSquareTwoChain d =
      (integralSingularChainMap (originalSourceAnnulusSquare d)).f 2
        (square2ChainZ (ULift.up (1 : ℤ))) := by
  change _ = (integralSingularChainMap (originalSourceAnnulusSquare d)).f 2
    (integralSimplexChain 2 squareSimplexBZ - integralSimplexChain 2 squareSimplexAZ)
  rw [map_sub, integralSimplexChain_map, integralSimplexChain_map]
  rfl

theorem originalSourceAnnulusTriangleB_face_zero (d : ImmersedDisk K) :
    (singularSet (PuncturedSource d)).δ 0 (originalSourceAnnulusTriangleB d) =
      integralSingularSimplexMap 1 (originalOuterCircleMap d) (pathSimplex positiveLoop) := by
  rw [originalSourceAnnulusTriangleB, singularSimplex_face]
  change singularSimplex _ =
    singularSimplex ((originalOuterCircleMap d).comp
      (positiveLoop.toContinuousMap.comp
        (⟨oneSimplexHomeomorph, oneSimplexHomeomorph.continuous⟩ :
          C(Convexity.StdSimplex ℝ (Fin 2), unitInterval))))
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro t
  change originalSourceAnnulusSquare d (triangleSquareB (faceMap 0 t)) = _
  rw [triangleSquareB_face_zero]
  exact (originalSourceAnnulusHomotopy d).map_one_left (positiveLoop (oneSimplexHomeomorph t))

theorem originalSourceAnnulusTriangleA_face_two (d : ImmersedDisk K) :
    (singularSet (PuncturedSource d)).δ 2 (originalSourceAnnulusTriangleA d) =
      integralSingularSimplexMap 1 (originalInnerCircleMap d) (pathSimplex positiveLoop) := by
  rw [originalSourceAnnulusTriangleA, singularSimplex_face]
  change singularSimplex _ =
    singularSimplex ((originalInnerCircleMap d).comp
      (positiveLoop.toContinuousMap.comp
        (⟨oneSimplexHomeomorph, oneSimplexHomeomorph.continuous⟩ :
          C(Convexity.StdSimplex ℝ (Fin 2), unitInterval))))
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro t
  change originalSourceAnnulusSquare d (triangleSquareA (faceMap 2 t)) = _
  rw [triangleSquareA_face_two]
  exact (originalSourceAnnulusHomotopy d).map_zero_left (positiveLoop (oneSimplexHomeomorph t))

theorem originalSourceAnnulusTriangle_diagonal (d : ImmersedDisk K) :
    (singularSet (PuncturedSource d)).δ 1 (originalSourceAnnulusTriangleB d) =
      (singularSet (PuncturedSource d)).δ 1 (originalSourceAnnulusTriangleA d) := by
  rw [originalSourceAnnulusTriangleB, originalSourceAnnulusTriangleA,
    singularSimplex_face, singularSimplex_face]
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro t
  change originalSourceAnnulusSquare d (triangleSquareB (faceMap 1 t)) =
    originalSourceAnnulusSquare d (triangleSquareA (faceMap 1 t))
  rw [triangleSquareB_face_one, triangleSquareA_face_one]

/-- The two actual seam edges coincide because positiveLoop is a closed
loop, with identical original endpoint values. -/
theorem originalSourceAnnulusTriangle_seam (d : ImmersedDisk K) :
    (singularSet (PuncturedSource d)).δ 2 (originalSourceAnnulusTriangleB d) =
      (singularSet (PuncturedSource d)).δ 0 (originalSourceAnnulusTriangleA d) := by
  rw [originalSourceAnnulusTriangleB, originalSourceAnnulusTriangleA,
    singularSimplex_face, singularSimplex_face]
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro t
  change originalSourceAnnulusSquare d (triangleSquareB (faceMap 2 t)) =
    originalSourceAnnulusSquare d (triangleSquareA (faceMap 0 t))
  rw [triangleSquareB_face_two, triangleSquareA_face_zero]
  change originalSourceAnnulusHomotopy d (oneSimplexHomeomorph t, positiveLoop 0) =
    originalSourceAnnulusHomotopy d (oneSimplexHomeomorph t, positiveLoop 1)
  simp only [Path.source, Path.target]

/-- The original sign is outgoing minus incoming, with no residual seam. -/
theorem originalSourceAnnulusSquareTwoChain_boundary (d : ImmersedDisk K) :
    (integralSingularChains (PuncturedSource d)).d 2 1
        (originalSourceAnnulusSquareTwoChain d) =
      (integralSingularChainMap (originalOuterCircleMap d)).f 1 originalPositiveCircleChain -
        (integralSingularChainMap (originalInnerCircleMap d)).f 1 originalPositiveCircleChain := by
  rw [originalSourceAnnulusSquareTwoChain, map_sub,
    integralSimplexChain_boundary_two, integralSimplexChain_boundary_two,
    originalSourceAnnulusTriangleB_face_zero, originalSourceAnnulusTriangleA_face_two,
    originalSourceAnnulusTriangle_diagonal, originalSourceAnnulusTriangle_seam]
  rw [originalPositiveCircleChain, integralSimplexChain_map, integralSimplexChain_map]
  abel

theorem originalSourceAnnulusSquareTwoChain_boundary_supported (d : ImmersedDisk K) :
    SupportedIn 1 ((𝓡∂ 2).boundary (PuncturedSource d))
      ((integralSingularChains (PuncturedSource d)).d 2 1
        (originalSourceAnnulusSquareTwoChain d)) := by
  rw [originalSourceAnnulusSquareTwoChain_boundary, ← originalSourceAnnulusTwoChain_boundary]
  exact originalSourceAnnulusTwoChain_boundary_supported d

/-- An ACTUAL three-chain identifies the existing prism with the explicit
triangulation. The original source H2=0 is reused after its new strict event;
no homology-vanishing hypothesis is introduced into this theorem. -/
theorem exists_originalAnnulusPrismSquareFiller (d : ImmersedDisk K) :
    ∃ b : Chain 3 (PuncturedSource d),
      (integralSingularChains (PuncturedSource d)).d 3 2 b =
        originalSourceAnnulusTwoChain d - originalSourceAnnulusSquareTwoChain d := by
  apply (integralSingularHomology_vanishing_iff 1 (PuncturedSource d)).mp
    (originalSourceHigherHomology_subsingleton d 2 (by omega))
  rw [map_sub, originalSourceAnnulusTwoChain_boundary,
    originalSourceAnnulusSquareTwoChain_boundary, sub_self]

/-- This same filler works for every actual relative subspace, so no
interior point or punctured pair can change the chain comparison. -/
theorem originalAnnulusPrismSquare_homologousModulo (d : ImmersedDisk K)
    (A : Set (PuncturedSource d)) :
    HomologousModulo 2 A (originalSourceAnnulusTwoChain d)
      (originalSourceAnnulusSquareTwoChain d) := by
  obtain ⟨b, hb⟩ := exists_originalAnnulusPrismSquareFiller d
  refine ⟨b, ?_⟩
  rw [hb, sub_self]
  exact Submodule.zero_mem _

end KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation
end
end EulerExactBody08

section EulerExactBody09

/-!
The original intrinsic source interior is the image of the SAME annulus
parametrization restricted to the actual open radial interval.  Its boundary
is detected exactly at the original time-zero and time-one endpoints.
Consequently its actual intrinsic interior is path connected.  This provides
the connected domain needed by a subsequent local-class constancy argument;
no local fundamental class or such constancy is assumed or concluded here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus

namespace KnotHolonomy.ContractRevision20261026.NativeActualSourceInteriorAnnulus

variable {K : Representative}

theorem originalAnnulusParametrization_boundary_iff (d : ImmersedDisk K)
    (c : Circle) (t : ClosedAnnulusTime) :
    actualSourceAnnulusParametrization d (c, t) ∈
        (𝓡∂ 2).boundary (PuncturedSource d) ↔
      t = closedAnnulusTimeZero ∨ t = closedAnnulusTimeOne := by
  rw [← source_boundary_parametrizations]
  constructor
  · rintro (⟨e, he⟩ | ⟨e, he⟩)
    · right
      have hp := actualSourceAnnulusParametrization_injective d
        ((actualSourceAnnulusParametrization_outer d e).trans he)
      exact (congrArg Prod.snd hp).symm
    · left
      have hp := actualSourceAnnulusParametrization_injective d
        ((actualSourceAnnulusParametrization_inner d e).trans he)
      exact (congrArg Prod.snd hp).symm
  · rintro (rfl | rfl)
    · exact Or.inr ⟨c, (actualSourceAnnulusParametrization_inner d c).symm⟩
    · exact Or.inl ⟨c, (actualSourceAnnulusParametrization_outer d c).symm⟩

theorem originalAnnulusParametrization_isInterior_iff (d : ImmersedDisk K)
    (c : Circle) (t : ClosedAnnulusTime) :
    (𝓡∂ 2).IsInteriorPoint (actualSourceAnnulusParametrization d (c, t)) ↔
      (t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
  change (¬ actualSourceAnnulusParametrization d (c, t) ∈
    (𝓡∂ 2).boundary (PuncturedSource d)) ↔ _
  rw [originalAnnulusParametrization_boundary_iff, not_or]
  constructor
  · rintro ⟨h0, h1⟩
    have hn0 : (t : ℝ) ≠ 0 := fun h => h0 (Subtype.ext h)
    have hn1 : (t : ℝ) ≠ 1 := fun h => h1 (Subtype.ext h)
    exact ⟨lt_of_le_of_ne t.property.1 hn0.symm, lt_of_le_of_ne t.property.2 hn1⟩
  · intro ht
    constructor
    · intro h
      have hv : (t : ℝ) = 0 := congrArg Subtype.val h
      exact ht.1.ne' hv
    · intro h
      have hv : (t : ℝ) = 1 := congrArg Subtype.val h
      exact ht.2.ne hv

abbrev OriginalSourceInterior (d : ImmersedDisk K) :=
  (𝓡∂ 2).interior (PuncturedSource d)

abbrev OriginalOpenAnnulusTime := Ioo (0 : ℝ) 1

/-- Restriction of the SAME original annulus map, with its intrinsic
interior membership proved rather than supplied as a new certificate. -/
def originalSourceInteriorParametrization (d : ImmersedDisk K)
    (q : Circle × OriginalOpenAnnulusTime) : OriginalSourceInterior d :=
  ⟨actualSourceAnnulusParametrization d
      (q.1, ⟨q.2.val, q.2.property.1.le, q.2.property.2.le⟩),
    (originalAnnulusParametrization_isInterior_iff d q.1 _).mpr q.2.property⟩

theorem originalSourceInteriorParametrization_continuous (d : ImmersedDisk K) :
    Continuous (originalSourceInteriorParametrization d) := by
  apply Continuous.subtype_mk
  exact (actualSourceAnnulusParametrization_continuous d).comp
    (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))

theorem originalSourceInteriorParametrization_surjective (d : ImmersedDisk K) :
    Surjective (originalSourceInteriorParametrization d) := by
  intro p
  obtain ⟨⟨c, t⟩, h⟩ := actualSourceAnnulusParametrization_surjective d p.val
  have hp : (𝓡∂ 2).IsInteriorPoint (actualSourceAnnulusParametrization d (c, t)) :=
    h.symm ▸ p.property
  have ht := (originalAnnulusParametrization_isInterior_iff d c t).mp hp
  refine ⟨(c, ⟨t.val, ht⟩), ?_⟩
  apply Subtype.ext
  exact h

/-- Path connectedness of the actual intrinsic interior, not just the
already known connectedness of the compact source including its boundary. -/
theorem originalSourceInterior_pathConnectedSpace (d : ImmersedDisk K) :
    PathConnectedSpace (OriginalSourceInterior d) := by
  letI : PathConnectedSpace OriginalOpenAnnulusTime :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by constructor <;> norm_num⟩)
  exact (originalSourceInteriorParametrization_surjective d).pathConnectedSpace
    (originalSourceInteriorParametrization_continuous d)

end KnotHolonomy.ContractRevision20261026.NativeActualSourceInteriorAnnulus
end
end EulerExactBody09

