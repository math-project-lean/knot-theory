import KnotHolonomy.ContractRevision20261021.ActualSolutionASD
import KnotHolonomy.ContractRevision20261020.NativeKappaEnergyIdentity

/-!
Source candidate. The existing physical trace/Hodge normalization is compared
to the E21 pointwise scalar norm for the SAME actual curvature. No vector
measurability is inferred by the norm identity. The remaining global scalar
energy theorem is explicit and is not a new field of the contract Input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureEnergyIdentity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualSolutionASD
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261020.NativeKappaEnergyIdentity
universe u

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance actualCurvatureEnergyMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem actualKappaDensity_eq_newEnergy_of_ASD
    (F : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm S.bundle)
    (q : ASDGeometry.Complement S.completion)
    (hF : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart
      S.bundle S.metricData.metric F q = 0) :
    KnotHolonomy.FullContracts20261013.ASDClosedGraph.curvatureKappaDensity
      S.bundle S.metricData.metric F q =
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun p => (F p).toContinuousMultilinearMap) q‖ ^ 2 / (8 * Real.pi ^ 2) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  rw [curvatureKappaDensity_eq_energy_of_ASD S.bundle S.adjoint S.metricData.metric F q hF]
  change _ =
    ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
      (fun p => (F p).toContinuousMultilinearMap) q‖ ^ 2 / (8 * Real.pi ^ 2)
  rw [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original]

theorem actualCurvature_kappa_eq_newEnergy_ae
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∀ᵐ q ∂S.measure,
      KnotHolonomy.FullContracts20261013.ASDClosedGraph.curvatureKappaDensity
        S.bundle S.metricData.metric (actualCurvature S hS u) q =
        ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
          (fun p => (actualCurvature S hS u p).toContinuousMultilinearMap) q‖ ^ 2 /
          (8 * Real.pi ^ 2) := by
  filter_upwards [actualCurvature_asd S hS u] with q hq
  exact actualKappaDensity_eq_newEnergy_of_ASD S (actualCurvature S hS u) q hq

/-- Conditional assembly of the same F's kappa integrability. The scalar-energy
premise must still be proved from the actual geometry and revised Sobolev core. -/
theorem actualCurvature_kappa_integrable_of_scalarEnergy
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (henergy : Integrable (fun q =>
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun p => (actualCurvature S hS u p).toContinuousMultilinearMap) q‖ ^ 2)
          S.measure) :
    Integrable (KnotHolonomy.FullContracts20261013.ASDClosedGraph.curvatureKappaDensity
      S.bundle S.metricData.metric (actualCurvature S hS u)) S.measure := by
  apply (henergy.div_const (8 * Real.pi ^ 2)).congr
  filter_upwards [actualCurvature_kappa_eq_newEnergy_ae S hS u] with q hq
  exact hq.symm

#print axioms actualKappaDensity_eq_newEnergy_of_ASD
#print axioms actualCurvature_kappa_eq_newEnergy_ae
#print axioms actualCurvature_kappa_integrable_of_scalarEnergy
end KnotHolonomy.ContractRevision20261021.ActualCurvatureEnergyIdentity
