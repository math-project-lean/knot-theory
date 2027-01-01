import P040ReuseRelative740OriginalPair
import P040ReuseCoefficient730Homology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Relative740
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup
open Gauss730Coefficient
/-- This is the ORIGINAL integral sphere shift, at the ORIGINAL e2 pole;
no new rational-cover normalization is smuggled into its definition. -/
def originalShiftedIntegralGenerator :=
  DifferentialGeometry.Topology.integralSphereHomologyShiftEquiv 0 standardNorthPoleZ
    sphere2EquatorGeneratorZ

/-- Genuine coefficient-change naturality on the native equator-to-circle map:
its value is the coefficient image of the actual positive integral circle loop.
This does NOT identify the separately constructed rational cover boundary. -/
theorem originalShiftedIntegralGenerator_coefficient_circle :
    SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv.toFun))
      rationalCoefficient 1
      (integerRationalHomologyMap _ 1 originalShiftedIntegralGenerator) =
    integerRationalHomologyMap (singularSet Circle) 1 (loopClassZ positiveLoop) := by
  have h := congrArg (fun f => f originalShiftedIntegralGenerator)
    (integerRationalHomologyMap_naturality
      (TopCat.toSSet.map (TopCat.ofHom northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv.toFun)) 1)
  have hb := sphere2EquatorGeneratorZ_boundary
  change ((HnFunctorZ 1).map
    (TopCat.ofHom northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv.toFun)).hom
      originalShiftedIntegralGenerator = loopClassZ positiveLoop at hb
  change integerRationalHomologyMap (singularSet Circle) 1
    (((HnFunctorZ 1).map
      (TopCat.ofHom northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv.toFun)).hom
        originalShiftedIntegralGenerator) = _ at h
  rw [hb] at h
  exact h.symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Relative740
