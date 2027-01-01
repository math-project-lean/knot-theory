import KnotHolonomy.ContractRevision20261021.ActualCurvatureSobolevTwo
import KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature

/-! A genuine finite-energy first weak covariant derivative of the SAME
actual curvature.  The original H2 realization is proved, not requested
as an input.  Its literal canonical first jet serves both the fixed weak
curvature and its already constructed continuous regular representative.
No smoothness of either representative is asserted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureFirstJet
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261021.ActualCurvatureSobolevTwo
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CompletedDerivative

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

def actualCurvatureSobolevTwo
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2 :=
  Classical.choose (actualCurvature_exists_same_sobolev_two S hS hAbelian u)

theorem actualCurvatureSobolevTwo_realizes
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2 (fun _ => 1)
      (actualCurvatureSobolevTwo S hS hAbelian u)
      (fun q => (actualCurvature S hS u q).toContinuousMultilinearMap) :=
  Classical.choose_spec (actualCurvature_exists_same_sobolev_two S hS hAbelian u)

theorem actualCurvatureSobolevTwo_realizes_regular
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2 (fun _ => 1)
      (actualCurvatureSobolevTwo S hS hAbelian u)
      (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap) := by
  apply originalPhysical_congr S 2 2 (fun _ => 1)
    (actualCurvatureSobolevTwo S hS hAbelian u)
    (fun q => (actualCurvature S hS u q).toContinuousMultilinearMap)
    (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)
    (actualCurvatureSobolevTwo_realizes S hS hAbelian u)
  filter_upwards [actualRegularCurvature_ae S hS u] with q hq
  exact congrArg (fun F => F.toContinuousMultilinearMap) hq

/-- Literal first tensor of the proved SAME original H2 element. -/
def actualWeakCurvatureDerivative
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ASDAdjoint.CovariantTensor S.bundle 3 :=
  (originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume 2 2
    (actualCurvatureSobolevTwo S hS hAbelian u)).val ⟨1,by omega⟩

/-- Actual original weak derivative of the fixed weak curvature. -/
theorem actualWeakCurvatureDerivative_weak
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    WeakCovariantDerivative ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (fun q => (actualCurvature S hS u q).toContinuousMultilinearMap)
      (actualWeakCurvatureDerivative S hS hAbelian u) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact originalPhysical_weakDerivative_canonicalFirst S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume 2 2
    (by omega) (actualCurvatureSobolevTwo S hS hAbelian u)
    (fun q => (actualCurvature S hS u q).toContinuousMultilinearMap)
    (actualCurvatureSobolevTwo_realizes S hS hAbelian u)

/-- The SAME first tensor differentiates the already fixed regular F. -/
theorem actualWeakCurvatureDerivative_regular_weak
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    WeakCovariantDerivative ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)
      (actualWeakCurvatureDerivative S hS hAbelian u) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact originalPhysical_weakDerivative_canonicalFirst S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume 2 2
    (by omega) (actualCurvatureSobolevTwo S hS hAbelian u)
    (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)
    (actualCurvatureSobolevTwo_realizes_regular S hS hAbelian u)

/-- Global original metric L2 of that SAME derivative, retaining the
literal unweighted coefficient convention and original physical measure. -/
theorem actualWeakCurvatureDerivative_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    MemLp (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
      (actualWeakCurvatureDerivative S hS hAbelian u)) 2 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact (originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume 2 2
    (actualCurvatureSobolevTwo S hS hAbelian u)).property.2.2 ⟨1,by omega⟩

/-- Its H1 realization is also derived from the same original H2 array. -/
theorem actualWeakCurvatureDerivative_exists_same_sobolev_one
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∃ w : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 3 1,
      PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 3 1 (fun _ => 1) w
        (actualWeakCurvatureDerivative S hS hAbelian u) := by
  obtain ⟨w,hw,_,_⟩ := originalSobolevDerivative_exists_physical_weak_bound S hS 2 1
    (actualCurvatureSobolevTwo S hS hAbelian u)
    (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)
    (actualCurvatureSobolevTwo_realizes_regular S hS hAbelian u)
  exact ⟨w,hw⟩

#print axioms actualWeakCurvatureDerivative_weak
#print axioms actualWeakCurvatureDerivative_regular_weak
#print axioms actualWeakCurvatureDerivative_memLp_two
#print axioms actualWeakCurvatureDerivative_exists_same_sobolev_one
end KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureFirstJet
end
