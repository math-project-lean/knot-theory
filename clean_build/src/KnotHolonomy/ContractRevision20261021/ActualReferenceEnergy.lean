import KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
import KnotHolonomy.ContractRevision20261020.NativeReferenceGlobalScalarEnergy

/-!
Source candidate. The same reference curvature recovered from the actual E21
solution has finite scalar energy. The original all-Raw geometry and actual
flat boundary supply this result. Only pointwise scalar norms are compared;
no old preferred-coordinate MemLp or vector measurability is inferred.
This is reference energy, not the complete solution's curvature energy.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261021.ActualReferenceEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261020.NativeReferenceCoverEnergy
open KnotHolonomy.ContractRevision20261020.NativeReferenceGlobalScalarEnergy
universe u

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance actualReferenceEnergyMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem newReferenceScalarEnergy_eq
    (Fref : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm S.bundle) :
    (fun q => ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun p => (Fref p).toContinuousMultilinearMap) q‖ ^ 2) =
      actualReferenceScalarEnergy S Fref := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  funext q
  change ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
      (fun p => (Fref p).toContinuousMultilinearMap) q‖ ^ 2 =
    ‖KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
      ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1)
      (fun p => (Fref p).toContinuousMultilinearMap) q‖ ^ 2
  rw [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original]

include hS in
theorem actualReferenceScalarEnergy_integrable_of_new_solution
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Integrable (fun q => ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun p => (referenceCurvature S u p).toContinuousMultilinearMap) q‖ ^ 2)
        S.measure := by
  have hflat : S.BoundaryIsFlat := fun side => (hAbelian side).1
  rw [newReferenceScalarEnergy_eq]
  exact actualReferenceScalarEnergy_integrable S hS hflat
    (referenceCurvature S u) (referenceCurvature_represents S u)

#print axioms newReferenceScalarEnergy_eq
#print axioms actualReferenceScalarEnergy_integrable_of_new_solution
end KnotHolonomy.ContractRevision20261021.ActualReferenceEnergy
