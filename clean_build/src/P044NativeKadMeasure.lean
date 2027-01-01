import ReferenceFields
import P044NativeKadTransport

/-! The actual native invariant and its transported measurable
representative agree off the original physical divisor. All integrals use
the same paired Q.mu; the divisor is discarded only in the AE proof. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeKadMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261020
open NativeOriginalSolutionCurvature PositiveWeightSupply
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapShrunkCover SourceActualTwoCapPieceDiffeomorph001
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open KnotHolonomy.ContractRevision20261111 SourceActualTwoCapMeasureTransport001
  SourceActualOriginalNormalFiniteMeasure001
open Geometry.GG02.Reentry1002 Geometry.GG02.Reentry983
open Geometry.GG02 Geometry.GG02.G5R812 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Outgoing809
open P026OriginalContext P026FullOriginalRead
open P037SameWitness P044AmbientTransport P044GlobalKad P044ReferenceAmbientIntegral
open P044Reference P044NativeKad
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : MeasurableSpace (Completion.Ambient d.disk) := borel _
local instance : BorelSpace (Completion.Ambient d.disk) := ⟨rfl⟩
local instance : MeasurableSpace (Complement S.completion) := borel _
local instance : BorelSpace (Complement S.completion) := ⟨rfl⟩
variable (w : Paired x d n S hn anchor) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)

/-- The two cap chart projections land in the literal two cap inclusions. -/
theorem outgoing_projection_range (q : actual962FullPiece x d n) (z : E4) :
    (outgoing809NormalizedChart x d n S hn q).projection z ∈
      range (Geometry.GP942.Rescue809.outgoingInclusion x d S.completion) := by
  let gb := retained950NativeGauge
    (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)
  change (actual966ChartAt x d n S hn q).projection (gb.symm z) ∈ _
  rw [actual950_family_projection]
  exact ⟨_,rfl⟩

theorem incoming_projection_range (q : incomingCapBall) (z : E4) :
    (Incoming809.incoming949Chart x d n S hn q).projection z ∈
      range (Geometry.GP942.Rescue809.incomingInclusion x d S.completion) :=
  ⟨_,rfl⟩

include hS hAb in
theorem representative_cap_chart_zero (a : (Knot036.ReferenceFields.Solution S))
    (i : Q.D7.native.Chart)
    (hi : P026Curvature.isCapIndex x d S (Q.D7.charts.finite.index i)) (z : E4) :
    transportRepresentative x d n hn S anchor w (Q.D7.native.projection i z) = 0 := by
  classical
  rw [nativeProjection_eq_original]
  rcases hidx : Q.D7.charts.finite.index i with q | q | ⟨p,v⟩ | ⟨p,v⟩
  · obtain ⟨c,hc⟩ := outgoing_projection_range x d n hn S q z
    change transportRepresentative x d n hn S anchor w
      ((outgoing809NormalizedChart x d n S hn q).projection z) = 0
    rw [← hc]
    exact representative_outgoing_zero x d n hn S hS hAb anchor w a c
  · obtain ⟨c,hc⟩ := incoming_projection_range x d n hn S q z
    change transportRepresentative x d n hn S anchor w
      ((Incoming809.incoming949Chart x d n S hn q).projection z) = 0
    rw [← hc]
    exact representative_incoming_zero x d n hn S hS hAb anchor w a c
  · simp [P026Curvature.isCapIndex,hidx] at hi
  · simp [P026Curvature.isCapIndex,hidx] at hi

/-- The actual invariant agrees with the transported representative at
every point off the literal physical divisor. -/
theorem native_chart_eq_representative (a : (Knot036.ReferenceFields.Solution S))
    (i : Q.D7.native.Chart) (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (hr : Q.D7.native.projection i z ∉
      SourceActualTwoCapDivisor001.actualTwoCapDivisor x d S.completion) :
    P044NativeKad.k_ad x d n S hS hAb pos anchor hn Q hReduction
        (Q.D7.native.projection i z) =
      transportRepresentative x d n hn S anchor w (Q.D7.native.projection i z) := by
  classical
  rw [k_ad_each_original_chart x d n S hS hAb pos anchor hn Q hReduction a i z hz]
  by_cases hi : P026Curvature.isCapIndex x d S (Q.D7.charts.finite.index i)
  · rw [chartDensity_cap x d n S hS hAb pos anchor hn Q hReduction i hi z,
      representative_cap_chart_zero x d n hn S hS hAb anchor w Q a i hi z]
  · have hnc : P026FullRegularity.Noncap x d n S (Q.D7.charts.finite.index i) := by
      rcases hidx : Q.D7.charts.finite.index i with q | q | p
      · simp [P026Curvature.isCapIndex,hidx] at hi
      · simp [P026Curvature.isCapIndex,hidx] at hi
      · exact ⟨p,rfl⟩
    have hd := hz
    rw [nativeDomain_eq_original] at hd
    have hreg : P026FullRegularity.Regular x d n S hn Q.D7.charts.beta
        (Q.D7.charts.finite.index i) z := by
      unfold P026FullRegularity.Regular
      rw [← nativeProjection_eq_original]
      exact hr
    obtain ⟨q,hq⟩ := P026FullRegularity.noncap_lift x d n S hn Q.D7.charts.beta
      (Q.D7.charts.finite.index i) hnc z hd hreg
    rw [← nativeProjection_eq_original] at hq
    rw [chartDensity_regular_original x d n S hS hAb pos anchor hn Q hReduction _
      (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order a) i hi z hz hr,
      originalPoint_eq x d n S hS hAb anchor hq]
    exact (representative_at_original_lift x d n hn S hS hAb anchor w a _ q hq).symm

theorem k_ad_eq_representative_off_axis (a : (Knot036.ReferenceFields.Solution S))
    (y : ActualTwoCapAttachment x d S.completion)
    (hy : y ∉ SourceActualTwoCapDivisor001.actualTwoCapDivisor x d S.completion) :
    P044NativeKad.k_ad x d n S hS hAb pos anchor hn Q hReduction y =
      transportRepresentative x d n hn S anchor w y := by
  obtain ⟨i,z,hz,hpi⟩ := Q.D7.native.covers y
  rw [← hpi] at hy ⊢
  exact native_chart_eq_representative x d n hn S hS hAb pos anchor w Q hReduction a i z hz hy

theorem k_ad_ae_representative (a : (Knot036.ReferenceFields.Solution S)) :
    P044NativeKad.k_ad x d n S hS hAb pos anchor hn Q hReduction =ᵐ[w.Q.mu]
      transportRepresentative x d n hn S anchor w := by
  have hae : ∀ᵐ y ∂w.Q.mu,
      y ∉ SourceActualTwoCapDivisor001.actualTwoCapDivisor x d S.completion := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using w.Q.D11.native.physicalAxisNull
  filter_upwards [hae] with y hy
  exact k_ad_eq_representative_off_axis x d n hn S hS hAb pos anchor w Q hReduction a y hy

theorem actual_k_ad_integrable (a : (Knot036.ReferenceFields.Solution S)) :
    Integrable (P044NativeKad.k_ad x d n S hS hAb pos anchor hn Q hReduction) w.Q.mu :=
  (P044GlobalKad.k_ad_integrable x d n hn S anchor w hS hAb a).congr
    (k_ad_ae_representative x d n hn S hS hAb pos anchor w Q hReduction a).symm

theorem actual_integral_eq_each_original (a : (Knot036.ReferenceFields.Solution S)) :
    (∫ y, P044NativeKad.k_ad x d n S hS hAb pos anchor hn Q hReduction y ∂w.Q.mu) =
      ∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
        (Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order a) q ∂S.measure := by
  calc
    _ = ∫ y, transportRepresentative x d n hn S anchor w y ∂w.Q.mu :=
      integral_congr_ae (k_ad_ae_representative x d n hn S hS hAb pos anchor w Q hReduction a)
    _ = _ := representative_integral_eq_each_original x d n hn S hS hAb anchor w a

/-- The original PH02 terminal equality and both actual integrabilities,
with no measurability, support, tail-flatness, or axis-zero assumption. -/
theorem actual_both_integrabilities_and_integral (a : (Knot036.ReferenceFields.Solution S)) :
    Integrable (P044NativeKad.k_ad x d n S hS hAb pos anchor hn Q hReduction) w.Q.mu ∧
    Integrable (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
      (Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order a)) S.measure ∧
    (∫ y, P044NativeKad.k_ad x d n S hS hAb pos anchor hn Q hReduction y ∂w.Q.mu) =
      ∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
        (Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order a) q ∂S.measure :=
  ⟨actual_k_ad_integrable x d n hn S hS hAb pos anchor w Q hReduction a,
    P044ReferenceKappa.eachOriginalSolution_referenceKappa_integrable_of_abelian S hS hAb a,
    actual_integral_eq_each_original x d n hn S hS hAb pos anchor w Q hReduction a⟩

#print axioms k_ad_eq_representative_off_axis
#print axioms k_ad_ae_representative
#print axioms actual_both_integrabilities_and_integral


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeKadMeasure
