import ReferenceFields
import P044NativeKad
import P044ReferenceAmbientIntegral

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
variable (w : Paired x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)

/-- The zero extension is named as a transport representative, separately
from the pointwise native invariant on the divisor. -/
def transportRepresentative : ActualTwoCapAttachment x d S.completion → ℝ :=
  P044GlobalKad.k_ad x d n hn S anchor w

include hS hAb in
theorem representative_at_original_lift (a : (Knot036.ReferenceFields.Solution S))
    (y : ActualTwoCapAttachment x d S.completion) (q : Complement S.completion)
    (hq : OriginalLift x d n S y q) :
    transportRepresentative x d n hn S anchor w y = canonicalKappa S q := by
  classical
  obtain ⟨r,hr,hy⟩ := hq
  subst y
  by_cases hret : r ∈ retainedOriginalOpen x d S.completion w.Q.beta
  · let t : retainedOriginalOpen x d S.completion w.Q.beta := ⟨r,hret⟩
    change P044GlobalKad.k_ad x d n hn S anchor w
      (retainedOriginalInclusion x d S.completion w.Q.beta t) = _
    unfold P044GlobalKad.k_ad
    rw [retainedScalarExtension_on]
    change originalScalarExtension x d n S (canonicalKappa S) r.val = _
    rw [hr,originalScalarExtension_on]
  · have hnot : rightInclusion (actualTwoCapOverlap x d S.completion) r ∉
        range (retainedOriginalInclusion x d S.completion w.Q.beta) := by
      rintro ⟨t,ht⟩
      change rightInclusion (actualTwoCapOverlap x d S.completion) t.val =
        rightInclusion (actualTwoCapOverlap x d S.completion) r at ht
      have he := rightInclusion_injective _ ht
      exact hret (he ▸ t.property)
    have hqnot : q.val ∉ P044Retained.retainedAmbient x d n hn S anchor w := by
      rintro ⟨r',hr',hret'⟩
      have he : r' = r := Subtype.ext (hr'.trans hr.symm)
      exact hret (he ▸ hret')
    change P044GlobalKad.k_ad x d n hn S anchor w _ = _
    unfold P044GlobalKad.k_ad
    rw [retainedScalarExtension_off x d n hn S anchor w _ _ hnot,
      canonicalKappa_eq_each_original_solution S a,
      each_original_kappa_omitted_zero x d n hn S hS hAb anchor w a q hqnot]

include hS hAb in
theorem canonicalKappa_strict_tail_zero (a : (Knot036.ReferenceFields.Solution S))
    (q : Complement S.completion) (ht : 1 < actualAttachedTime d.disk q.val) :
    canonicalKappa S q = 0 := by
  rw [canonicalKappa_eq_each_original_solution S a]
  have hz := original_reference_strict_tail_zero S hS hAb a q ht
  unfold ASDClosedGraph.curvatureKappaDensity
  simp [ASDClosedGraph.traceWedgeCoefficient,ASDAdjoint.AdjointFiber.toEnd,hz]

/-- The literal outgoing gluing equality places every original point in
the strict flat tail; the same statement holds on the incoming side. -/
theorem outgoing_lift_strict_tail
    (c : capAttachmentBall x d) (q : Complement S.completion)
    (hq : OriginalLift x d n S (Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c) q) :
    1 < actualAttachedTime d.disk q.val := by
  obtain ⟨r,hr,hpi⟩ := hq
  obtain ⟨b,_hc,hb,hlo,_hhi⟩ := actual950_outgoing_cross_parameter x d S.completion c r hpi.symm
  have hval := hr.symm.trans (congrArg Subtype.val hb)
  rw [hval]
  change 1 < actualAttachedTime d.disk (openEndMap true (b.1,capAttachmentShift x d b.2))
  rw [actualAttachedTime_openEnd_all]
  change 1 < 2 + b.2.val
  linarith

theorem incoming_lift_strict_tail
    (c : incomingCapBall) (q : Complement S.completion)
    (hq : OriginalLift x d n S (Geometry.GP942.Rescue809.incomingInclusion x d S.completion c) q) :
    1 < actualAttachedTime d.disk q.val := by
  obtain ⟨r,hr,hpi⟩ := hq
  obtain ⟨b,_hc,hb,hlo,_hhi⟩ := actual950_incoming_cross_parameter x d S.completion c r hpi.symm
  have hval := hr.symm.trans (congrArg Subtype.val hb)
  rw [hval]
  change 1 < actualAttachedTime d.disk (openEndMap false (b.1,capAttachmentShift x d b.2))
  rw [actualAttachedTime_openEnd_all]
  change 1 < 2 + b.2.val
  linarith

/-- A cap value of the transport representative vanishes either outside
the retained image, on the original axis, or by the actual strict-tail theorem. -/
theorem representative_zero_of_all_original_lifts_zero
    (y : ActualTwoCapAttachment x d S.completion)
    (hz : ∀ q : Complement S.completion, OriginalLift x d n S y q → canonicalKappa S q = 0) :
    transportRepresentative x d n hn S anchor w y = 0 := by
  classical
  by_cases hr : y ∈ range (retainedOriginalInclusion x d S.completion w.Q.beta)
  · obtain ⟨r,rfl⟩ := hr
    change P044GlobalKad.k_ad x d n hn S anchor w _ = 0
    unfold P044GlobalKad.k_ad
    rw [retainedScalarExtension_on]
    by_cases hq : retainedOriginalAmbientPoint x d S.completion w.Q.beta r ∈
        range (Subtype.val : Complement S.completion → Completion.Ambient d.disk)
    · obtain ⟨q,hq⟩ := hq
      rw [← hq,originalScalarExtension_on]
      exact hz q ⟨r.val,hq.symm,rfl⟩
    · exact Function.extend_apply' _ _ _ hq
  · exact retainedScalarExtension_off x d n hn S anchor w _ y hr

include hS hAb in
theorem representative_outgoing_zero (a : (Knot036.ReferenceFields.Solution S)) (c : capAttachmentBall x d) :
    transportRepresentative x d n hn S anchor w
      (Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c) = 0 := by
  apply representative_zero_of_all_original_lifts_zero
  intro q hq
  exact canonicalKappa_strict_tail_zero x d n S hS hAb a q
    (outgoing_lift_strict_tail x d n S c q hq)

include hS hAb in
theorem representative_incoming_zero (a : (Knot036.ReferenceFields.Solution S)) (c : incomingCapBall) :
    transportRepresentative x d n hn S anchor w
      (Geometry.GP942.Rescue809.incomingInclusion x d S.completion c) = 0 := by
  apply representative_zero_of_all_original_lifts_zero
  intro q hq
  exact canonicalKappa_strict_tail_zero x d n S hS hAb a q
    (incoming_lift_strict_tail x d n S c q hq)

#print axioms representative_at_original_lift
#print axioms outgoing_lift_strict_tail
#print axioms incoming_lift_strict_tail
#print axioms representative_outgoing_zero
#print axioms representative_incoming_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeKadMeasure
