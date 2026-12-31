import KnotHolonomy.Handoff20261011.IntegralHurewiczGraph
import KnotHolonomy.Handoff20261011.TargetSeifertPairing

/-!
# Primitive integral classes of the actual physical Seifert carrier

The same constructed surface-graph maps and homotopies transport genuine
`ULift ℤ` singular homology. The original first-to-last physical band loops
give an integral basis; the target order is exactly the existing `Fin.rev`
order. Integral coordinate functionals prove that the actual loop classes
are primitive. No rational scalar restriction or basis certificate is used.
-/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Handoff20261011.IntegralHurewiczPhysicalBasis
open KnotHolonomy.Topology
open KnotHolonomy.Geometry
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open IntegralSingularLoopClass IntegralHurewiczGraph
attribute [local instance] Classical.propDecidable

/-- Path connectedness is produced by the actual surface-graph homotopy equivalence. -/
theorem actualCarrier_pathConnectedSpace (m : ℕ) (hm : 0 < m) :
    PathConnectedSpace (PositiveCarrier m hm) := by
  classical
  let : PathConnectedSpace Graph :=
    FiniteMultigraphHomology.treeGraph_pathConnectedSpace source target bouquetTree
  let e := surfaceGraphEquiv m hm
  let H := e.left_inv.some
  refine ⟨⟨surfaceBase m hm⟩, fun x y => ?_⟩
  exact ⟨(H.evalAt x).symm.trans
    (((PathConnectedSpace.somePath (e.toFun x) (e.toFun y)).map
      e.invFun.continuous).trans (H.evalAt y))⟩

/-- Integral graph coordinates retain the two actual physical band labels. -/
def graphH1PhysicalZ : H1Z Graph ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (graphH1CoordinatesZ source target bouquetTree PUnit.unit).trans
    (FiniteFreeHomologyAlgebra.coordinateReindex ℤ physicalNonTreeEquiv)

@[simp] theorem graphH1PhysicalZ_generator (p : Fin 2) (n : ℤ) :
    graphH1PhysicalZ (n • loopClassZ (graphGeneratorLoop p)) = Pi.single p n := by
  change FiniteFreeHomologyAlgebra.coordinateReindex ℤ physicalNonTreeEquiv
    (graphH1CoordinatesZ source target bouquetTree PUnit.unit
      (n • loopClassZ (FiniteMultigraphTreeCover.generatorLoop
        source target bouquetTree PUnit.unit (physicalNonTreeEquiv.symm p)))) = _
  rw [graphH1CoordinatesZ_smul_loop, FiniteFreeHomologyAlgebra.coordinateReindex_single]
  simp only [Equiv.apply_symm_apply]

@[simp] theorem graphH1PhysicalZ_symm_single (p : Fin 2) (n : ℤ) :
    graphH1PhysicalZ.symm (Pi.single p n) = n • loopClassZ (graphGeneratorLoop p) := by
  apply graphH1PhysicalZ.injective
  rw [LinearEquiv.apply_symm_apply, graphH1PhysicalZ_generator]

/-- Integral singular H₁ coordinates induced by the actual surface-graph equivalence. -/
def surfaceH1CoordinatesZ (m : ℕ) (hm : 0 < m) :
    H1Z (PositiveCarrier m hm) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (homotopyEquivHnZLinearEquiv 1 (surfaceGraphEquiv m hm)).trans graphH1PhysicalZ

@[simp] theorem surfaceH1CoordinatesZ_symm_single (m : ℕ) (hm : 0 < m)
    (p : Fin 2) (n : ℤ) :
    (surfaceH1CoordinatesZ m hm).symm (Pi.single p n) =
      n • loopClassZ (surfaceGeneratorLoop m hm p) := by
  change ((HnFunctorZ 1).map (TopCat.ofHom (surfaceI m hm))).hom
    (graphH1PhysicalZ.symm (Pi.single p n)) = _
  rw [graphH1PhysicalZ_symm_single, map_zsmul, loopClassZ_map]
  rfl

@[simp] theorem surfaceH1CoordinatesZ_generator (m : ℕ) (hm : 0 < m)
    (p : Fin 2) (n : ℤ) :
    surfaceH1CoordinatesZ m hm (n • loopClassZ (surfaceGeneratorLoop m hm p)) =
      Pi.single p n := by
  rw [← surfaceH1CoordinatesZ_symm_single, LinearEquiv.apply_symm_apply]

/-- A genuine integral basis on the exact physical surface carrier. -/
def surfaceIntegralBasis (m : ℕ) (hm : 0 < m) :
    Module.Basis (Fin 2) ℤ (H1Z (PositiveCarrier m hm)) :=
  (Pi.basisFun ℤ (Fin 2)).map (surfaceH1CoordinatesZ m hm).symm

@[simp] theorem surfaceIntegralBasis_apply (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    surfaceIntegralBasis m hm p = loopClassZ (surfaceGeneratorLoop m hm p) := by
  rw [surfaceIntegralBasis, Module.Basis.map_apply, Pi.basisFun_apply,
    surfaceH1CoordinatesZ_symm_single, one_smul]

/-- The integer basis is represented by the literal physical core loops with their Bowl paths. -/
theorem surfaceIntegralBasis_physicalCoreLoop (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    surfaceIntegralBasis m hm p = loopClassZ (physicalCoreLoop m hm p) := by
  rw [surfaceIntegralBasis_apply]
  exact loopClassZ_homotopic (surfaceGeneratorLoop_physicalCoreLoop m hm p)

/-- The target basis uses exactly the existing reversed physical band order. -/
def targetCarrierIntegralBasis (m : ℕ) (hm : 0 < m) :
    Module.Basis (Fin 2) ℤ (H1Z (PositiveCarrier m hm)) :=
  (surfaceIntegralBasis m hm).reindex Fin.revPerm

/-- Literal consumer of the unchanged target physical carrier loops. -/
theorem targetCarrierIntegralBasis_loopClass (m : ℕ) (hm : 0 < m) (i : Fin 2) :
    targetCarrierIntegralBasis m hm i = loopClassZ (TargetSeifertPairing.carrierLoop m hm i) := by
  simpa only [targetCarrierIntegralBasis, Module.Basis.reindex_apply, Fin.revPerm_symm,
    Fin.revPerm_apply, TargetSeifertPairing.carrierLoop] using
      surfaceIntegralBasis_physicalCoreLoop m hm (Fin.rev i)

/-- An actual integer coordinate functional on the target carrier's integral homology. -/
def targetCarrierIntegralCoordinate (m : ℕ) (hm : 0 < m) (i : Fin 2) :
    H1Z (PositiveCarrier m hm) →ₗ[ℤ] ℤ :=
  (targetCarrierIntegralBasis m hm).coord i

@[simp] theorem targetCarrierIntegralCoordinate_loop (m : ℕ) (hm : 0 < m) (i j : Fin 2) :
    targetCarrierIntegralCoordinate m hm i
      (loopClassZ (TargetSeifertPairing.carrierLoop m hm j)) = if j = i then 1 else 0 := by
  rw [← targetCarrierIntegralBasis_loopClass]
  exact (targetCarrierIntegralBasis m hm).repr_self_apply j i

/-- The literal positive physical class is nonzero in genuine integer singular homology. -/
theorem targetCarrierLoopZ_ne_zero (m : ℕ) (hm : 0 < m) (i : Fin 2) :
    loopClassZ (TargetSeifertPairing.carrierLoop m hm i) ≠ 0 := by
  intro h
  have hc := congrArg (targetCarrierIntegralCoordinate m hm i) h
  simp only [targetCarrierIntegralCoordinate_loop, ite_true, map_zero, one_ne_zero] at hc

/-- Every integer divisor of an actual physical loop class is a unit: the class is primitive. -/
theorem targetCarrierLoopZ_primitive (m : ℕ) (hm : 0 < m) (i : Fin 2)
    (n : ℤ) (h : H1Z (PositiveCarrier m hm))
    (he : n • h = loopClassZ (TargetSeifertPairing.carrierLoop m hm i)) : IsUnit n := by
  have hc := congrArg (targetCarrierIntegralCoordinate m hm i) he
  rw [map_zsmul, targetCarrierIntegralCoordinate_loop, if_pos rfl] at hc
  change n * targetCarrierIntegralCoordinate m hm i h = 1 at hc
  exact isUnit_iff_exists_inv.mpr ⟨targetCarrierIntegralCoordinate m hm i h, hc⟩

/-- Bind the same integral basis to the exact named native charted and manifold instances. -/
def native_targetCarrierIntegralBasis (m : ℕ) (hm : 0 < m) :
    letI := positiveChartedSpace m hm
    letI := positive_isManifold m hm
    Module.Basis (Fin 2) ℤ (H1Z (PositiveCarrier m hm)) :=
  targetCarrierIntegralBasis m hm

/-- Actual naturality for the original target normal offset and the actual integral core class. -/
theorem targetOffsetLoop_integralHomology (m : ℕ) (hm : 0 < m) (ε : ℝ) (i : Fin 2) :
    letI := positiveChartedSpace m hm
    letI := positive_isManifold m hm
    ((HnFunctorZ 1).map (TopCat.ofHom
      (⟨TargetSeifertPairing.targetNormalOffset m hm ε,
        (TargetSeifertPairing.targetNormalOffset_contMDiff m hm ε).continuous⟩ :
          C(PositiveCarrier m hm, KnotHolonomy.Unknotting.KnotType.S3)))).hom
            (targetCarrierIntegralBasis m hm i) =
      loopClassZ (TargetSeifertPairing.targetOffsetLoop m hm ε i) := by
  letI := positiveChartedSpace m hm
  letI := positive_isManifold m hm
  rw [targetCarrierIntegralBasis_loopClass]
  exact loopClassZ_map _ _

end KnotHolonomy.Handoff20261011.IntegralHurewiczPhysicalBasis
