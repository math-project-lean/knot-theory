import KnotHolonomy.ContractRevision20261020.NativeOriginalContinuousCurvature
import KnotHolonomy.ContractRevision20261020.NativeOriginalRegularCurvatureTransport
import KnotHolonomy.ContractRevision20261020.NativeOriginalUniformSobolev
import KnotHolonomy.ContractRevision20261020.NativeReferenceGlobalScalarEnergy

/-! The ONE actual regular curvature has the original physical curvature
relation, ASD equation and finite original kappa integral. The global L4
and reference-energy estimates are supplied by the unchanged original
geometry and flat-end conditions, for the SAME original solution. No
extra regularity or integrability premise is introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalRegularPhysicalPayload
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open NativeCanonicalSolutionCurvature NativeOriginalContinuousCurvature
open NativeOriginalRegularCurvatureTransport NativeOriginalUniformSobolev
open NativeReferenceGlobalScalarEnergy

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeOriginalRegularPayloadMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
/-- The actual global regular representative is used in all four clauses.
Its integral is precisely that of the original weak-curvature class. -/
theorem canonicalOriginalRegularCurvature_physical_payload
    (hflat : S.BoundaryIsFlat) (u : S.Solution) :
    let F := canonicalOriginalRegularCurvature S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint
      hS.volume S.order hS.order_admissible u
    ASDClosedGraph.OriginalCurvatureRepresents S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order u.val F ∧
      (∀ᵐ q ∂S.measure, ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q = 0) ∧
      Integrable (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F) S.measure ∧
      (∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F q ∂S.measure) =
        ∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
          (canonicalOriginalSolutionCurvature S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint hS.volume S.order
              (le_trans (by decide : 2 ≤ 4) hS.order_admissible) u) q ∂S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact originalRegularCurvature_same_physical_payload
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint
    S.order hS.volume (le_trans (by decide : 2 ≤ 4) hS.order_admissible) u
    (canonicalOriginalRegularCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint hS.volume S.order hS.order_admissible u)
    (canonicalOriginalRegularCurvature_ae S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint hS.volume S.order hS.order_admissible u)
    (originalPhysicalRepresentative_global_L4 S hS u.val)
    (originalSolution_referenceCurvature_scalarEnergy_integrable S hS hflat u)

theorem originalAbelianBoundary_isFlat (hAbelian : AbelianBoundary S) : S.BoundaryIsFlat := by
  intro side
  exact (hAbelian side).1

include hS in
/-- Direct specialization to the original boundary premise in the full
03.06 contract. The actual boundary connection and its frame are kept. -/
theorem canonicalOriginalRegularCurvature_abelian_physical_payload
    (hAbelian : AbelianBoundary S) (u : S.Solution) :
    let F := canonicalOriginalRegularCurvature S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint
      hS.volume S.order hS.order_admissible u
    ASDClosedGraph.OriginalCurvatureRepresents S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order u.val F ∧
      (∀ᵐ q ∂S.measure, ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q = 0) ∧
      Integrable (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F) S.measure ∧
      (∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F q ∂S.measure) =
        ∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
          (canonicalOriginalSolutionCurvature S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint hS.volume S.order
              (le_trans (by decide : 2 ≤ 4) hS.order_admissible) u) q ∂S.measure :=
  canonicalOriginalRegularCurvature_physical_payload S hS (originalAbelianBoundary_isFlat S hAbelian) u

#print axioms canonicalOriginalRegularCurvature_physical_payload
#print axioms originalAbelianBoundary_isFlat
#print axioms canonicalOriginalRegularCurvature_abelian_physical_payload

end KnotHolonomy.ContractRevision20261020.NativeOriginalRegularPhysicalPayload
