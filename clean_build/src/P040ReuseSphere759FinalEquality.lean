import P040ReuseSphere759RelativeEquality
import P040ReuseSphere759LocalCycle
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere759
open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.ContractRevision20261109.SourceSphereMembraneCycle001
open Sphere754 Relative740 Gauss730Actual

/-- FINAL actual original e2 outward integral generator's Q coefficient image
is the ORIGINAL historical e0 north-minus-south membrane unit, with POSITIVE sign.
All maps are actual original quotient/excision/retraction maps. -/
theorem originalOutwardCoefficient_eq_historicalUnit :
    originalOutwardSphereCoefficientQ = sphereMembraneClass (ULift.up (1:ℚ)) := by
  let : ContractibleSpace actualLocalPair.snd := spherePuncture_contractible standardNorthPoleZ
  let : IsIso (actualLocalPair.singularHomologyπ rationalCoefficient 2) :=
    TopPair.isIso_singularHomologyπ_of_contractibleSpace actualLocalPair rationalCoefficient 1
  apply (asIso (actualLocalPair.singularHomologyπ rationalCoefficient 2)).toLinearEquiv.injective
  have hlocal := congrArg (fun f => f (ULift.up (1:ℚ))) literalNorthClass_local
  calc
    _ = TopPair.singularHomologyMap actualExcision rationalCoefficient 2 originalNorthGeneratorQ :=
      originalNorthGeneratorQ_local.symm
    _ = TopPair.singularHomologyMap actualExcision rationalCoefficient 2
        (actualNorthRelativeClass (ULift.up (1:ℚ))) :=
      congrArg (fun z => TopPair.singularHomologyMap actualExcision rationalCoefficient 2 z)
        originalNorthGeneratorQ_eq_literal
    _ = actualLocalPair.singularHomologyπ rationalCoefficient 2
        (rotationQ (sphereMembraneClass (ULift.up (1:ℚ)))) := hlocal
    _ = _ := congrArg (fun z => actualLocalPair.singularHomologyπ rationalCoefficient 2 z)
      historical_unit_rotation_fixed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere759
