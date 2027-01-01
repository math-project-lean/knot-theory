import KnotHolonomy.ContractRevision20261021.EndpointIndexContracts
import KnotHolonomy.ContractRevision20261028.CanonicalReferenceStage06Bundle
import KnotHolonomy.ContractRevision20261027.NativeActualNormalEulerThomStage05Bundle
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Integral.Prod
import KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientationBundle
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261028.EndpointIndexContracts
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
universe u

export KnotHolonomy.FullContracts20261013.EndpointIndexContracts
  (SurfaceCurvature AxisCurvatureRelation monopoleDensity surfaceEndParam
   endParameterRegion endMonopoleDensity fullSurfaceMonopoleIntegral
   SurfaceIntegrability TopologyData AbelianBoundary withWeight)

namespace TopologyData
variable {K : Representative} {d : ImmersedDisk K} (T : TopologyData d)
export KnotHolonomy.FullContracts20261013.EndpointIndexContracts.TopologyData (Conditions surfaceEuler bulk)

/-- Exact existing E21 physical-curvature relation; no new curvature or integral. -/
abbrev PhysicalNumbersRelation :=
  @KnotHolonomy.ContractRevision20261021.EndpointIndexContracts.TopologyData.PhysicalNumbersRelation

/-- Exact existing true-index minus physical-bulk relation. -/
abbrev DefectRelation :=
  @KnotHolonomy.ContractRevision20261021.EndpointIndexContracts.TopologyData.DefectRelation

end TopologyData

end KnotHolonomy.ContractRevision20261028.EndpointIndexContracts
end
