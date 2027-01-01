import P040ReuseLoop743Coefficient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Loop743
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup
open Gauss730Coefficient Relative740
/-- The native e2-pole integral connecting/shift class, after genuine coefficient
change and native equator-circle map, is the ACTUAL rational positive-loop class. -/
theorem originalShiftedGenerator_actual_rational_positive :
    SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv.toFun))
      rationalCoefficient 1
      (integerRationalHomologyMap _ 1 originalShiftedIntegralGenerator) =
    loopClass positiveLoop := by
  rw [originalShiftedIntegralGenerator_coefficient_circle,positiveLoop_coefficient]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Loop743
