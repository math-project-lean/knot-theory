import ReferenceFields
import P044GlobalKad

/-! Original PH02 transport for the fixed reference scalar representative.
The support fact is proved from the literal late reference curvature and
same paired retained geometry, with no newly assumed tail-zero premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044ReferenceAmbientIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeOriginalSolutionCurvature
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open P037SameWitness P044AmbientTransport P044GlobalKad P044Reference
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : MeasurableSpace (Completion.Ambient d.disk) := borel _
local instance : BorelSpace (Completion.Ambient d.disk) := ⟨rfl⟩
local instance : MeasurableSpace (Complement S.completion) := borel _
local instance : BorelSpace (Complement S.completion) := ⟨rfl⟩
variable (w : Paired x d n S hn anchor)
include hS hAb

theorem each_original_kappa_omitted_zero (a : (Knot036.ReferenceFields.Solution S))
    (q : Complement S.completion)
    (hq : q.val ∉ P044Retained.retainedAmbient x d n hn S anchor w) :
    ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
      (Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order a) q = 0 := by
  have hz := original_reference_omitted_zero x d n hn S hS hAb anchor w a q hq
  unfold ASDClosedGraph.curvatureKappaDensity
  simp [ASDClosedGraph.traceWedgeCoefficient, ASDAdjoint.AdjointFiber.toEnd, hz]

theorem canonical_ambient_extension_omitted_zero (a : (Knot036.ReferenceFields.Solution S))
    (q : Completion.Ambient d.disk)
    (hq : q ∉ P044Retained.retainedAmbient x d n hn S anchor w) :
    originalScalarExtension x d n S (canonicalKappa S) q = 0 := by
  classical
  by_cases hr : q ∈ range (Subtype.val : Complement S.completion → Completion.Ambient d.disk)
  · obtain ⟨r,rfl⟩ := hr
    rw [originalScalarExtension_on,canonicalKappa_eq_each_original_solution S a]
    exact each_original_kappa_omitted_zero x d n hn S hS hAb anchor w a r hq
  · exact Function.extend_apply' _ _ q hr

theorem representative_integral_eq_each_original (a : (Knot036.ReferenceFields.Solution S)) :
    (∫ q, k_ad x d n hn S anchor w q ∂w.Q.mu) =
      ∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
        (Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order a) q ∂S.measure := by
  unfold k_ad
  rw [retainedScalarExtension_integral x d n hn S anchor w _
    (canonical_ambient_extension_omitted_zero x d n hn S hS hAb anchor w a)]
  rw [originalScalarExtension_integral,canonicalKappa_eq_each_original_solution S a]

theorem representative_both_integrabilities_and_integral (a : (Knot036.ReferenceFields.Solution S)) :
    Integrable (k_ad x d n hn S anchor w) w.Q.mu ∧
    Integrable (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
      (Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order a)) S.measure ∧
    (∫ q, k_ad x d n hn S anchor w q ∂w.Q.mu) =
      ∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
        (Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order a) q ∂S.measure :=
  ⟨k_ad_integrable x d n hn S anchor w hS hAb a,
    P044ReferenceKappa.eachOriginalSolution_referenceKappa_integrable_of_abelian S hS hAb a,
    representative_integral_eq_each_original x d n hn S hS hAb anchor w a⟩
#print axioms representative_both_integrabilities_and_integral
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044ReferenceAmbientIntegral
