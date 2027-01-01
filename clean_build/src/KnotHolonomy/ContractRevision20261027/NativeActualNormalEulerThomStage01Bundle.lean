import KnotHolonomy.Dots.SharedGeometry
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Relative
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import KnotHolonomy.Topology.CircleFundamentalGroup
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality
import KnotHolonomy.ContractRevision20261027.NativeActualFullCoverGeometryBundle
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.MeasureTheory.Integral.CircleIntegral
import KnotHolonomy.ContractRevision20261027.NativeActualMetricNormalAnalyticBundle

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory CategoryTheory.Limits ContinuousMap
open CategoryTheory.MonoidalCategory
open scoped Topology Simplicial
open DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalRelativePrismNaturality

private def intervalInclusion (X : Type) [TopologicalSpace X] (t : unitInterval) :
    C(X, unitInterval × X) := ⟨fun x => (t,x), continuous_const.prodMk continuous_id⟩

private def intervalHomotopy (X : Type) [TopologicalSpace X] :
    (intervalInclusion X 0).Homotopy (intervalInclusion X 1) where
  toFun x := x
  continuous_toFun := continuous_id
  map_zero_left _ := rfl
  map_one_left _ := rfl
/-- The positive interval prism from the SAME pinned singular-chain
homotopy, with boundary end minus start. -/
def actualOriginalIntervalPrism (X : Type) [TopologicalSpace X] (n : ℕ) :
    (integralSingularChains X).X n →ₗ[ℤ]
      (integralSingularChains (unitInterval × X)).X (n+1) :=
  -((TopCat.Homotopy.singularChainComplexFunctorObjMap
    (show TopCat.Homotopy (TopCat.ofHom (intervalInclusion X 0))
      (TopCat.ofHom (intervalInclusion X 1)) from intervalHomotopy X)
    integralSingularCoefficients).hom n (n+1)).hom

theorem actualOriginalIntervalPrism_boundary (X : Type) [TopologicalSpace X] (n : ℕ)
    (c : (integralSingularChains X).X (n+1)) :
    (integralSingularChains (unitInterval × X)).d (n+2) (n+1)
        (actualOriginalIntervalPrism X (n+1) c) +
      actualOriginalIntervalPrism X n ((integralSingularChains X).d (n+1) n c) =
      (integralSingularChainMap (intervalInclusion X 1)).f (n+1) c -
        (integralSingularChainMap (intervalInclusion X 0)).f (n+1) c := by
  let h := TopCat.Homotopy.singularChainComplexFunctorObjMap
    (show TopCat.Homotopy (TopCat.ofHom (intervalInclusion X 0))
      (TopCat.ofHom (intervalInclusion X 1)) from intervalHomotopy X)
    integralSingularCoefficients
  have hm := h.comm (n+1)
  rw [dNext_eq h.hom (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
    prevD_eq h.hom (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)] at hm
  have hc := congrArg
    (fun L : (integralSingularChains X).X (n+1) ⟶
      (integralSingularChains (unitInterval × X)).X (n+1) => L c) hm
  change (integralSingularChainMap (intervalInclusion X 0)).f (n+1) c =
    h.hom n (n+1) ((integralSingularChains X).d (n+1) n c) +
      (integralSingularChains (unitInterval × X)).d (n+2) (n+1)
        (h.hom (n+1) (n+2) c) +
      (integralSingularChainMap (intervalInclusion X 1)).f (n+1) c at hc
  change (integralSingularChains (unitInterval × X)).d (n+2) (n+1)
      (-(h.hom (n+1) (n+2) c)) +
    -(h.hom n (n+1) ((integralSingularChains X).d (n+1) n c)) = _
  rw [map_neg, hc]
  abel
end KnotHolonomy.ContractRevision20261027.NativeActualOriginalRelativePrismNaturality
end
