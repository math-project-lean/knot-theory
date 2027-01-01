import P040ReuseSphere754AbsoluteBoundary
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere754
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup
open Gauss730Coefficient Delta750 Loop743

def originalNorthGeneratorQ :=
  relativeCoefficientHomology (originalPair (DifferentialGeometry.Topology.subspaceIntersection manuscriptA manuscriptB)) 2
    originalNorthGenerator

/-- Actual original absolute generator's native-excised class, under REAL
relative coefficient change and the REAL Q connecting map/retraction, is the
literal positive rational loop class. No relative orientation premise. -/
theorem originalNorthGeneratorQ_positive_boundary :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom originalEquatorRetraction)) rationalCoefficient 1
      ((originalPair (DifferentialGeometry.Topology.subspaceIntersection manuscriptA manuscriptB)).singularHomologyδ
        rationalCoefficient 2 1 rfl originalNorthGeneratorQ) = loopClass positiveLoop := by
  let P := originalPair (DifferentialGeometry.Topology.subspaceIntersection manuscriptA manuscriptB)
  have hc := congrArg (fun f => f originalNorthGenerator) (originalPair_coefficient_delta P)
  have hn := congrArg (fun f => f (P.singularHomologyδ integerCoefficient 2 1 rfl originalNorthGenerator))
    (integerRationalHomologyMap_naturality (TopCat.toSSet.map (TopCat.ofHom originalEquatorRetraction)) 1)
  change integerRationalHomologyMap (singularSet Circle) 1
    (((HnFunctorZ 1).map (TopCat.ofHom originalEquatorRetraction)).hom
      (P.singularHomologyδ integerCoefficient 2 1 rfl originalNorthGenerator)) = _ at hn
  rw [originalNorthGenerator_positive_boundary,positiveLoop_coefficient] at hn
  have he := congrArg (fun z => SSet.homologyMap
    (TopCat.toSSet.map (TopCat.ofHom originalEquatorRetraction)) rationalCoefficient 1 z) hc
  exact he.symm.trans hn.symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere754
