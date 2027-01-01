import ReferenceFields
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Heat.PH04

/-! C0306-372, original PH05. Both original retained sides and literal
finite transition bands use the single unchanged paired Q/B witness.
The ambient and compensated-axis zeros for each actual a consume PH04's
proved representation and axis relation. No all-positive-time flatness
or separate vanishing of compensating Thom summands is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalSolutionCurvature PositiveWeightSupply
open P037SameWitness P037OriginalSourceBands
open P044Retained P044Recovery P044Compensated P044ReferenceAxis

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (paired : Paired x d n S hn anchor)
local notation "OriginalA" => Knot036.ReferenceFields.OriginalSolution S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint S.order
local notation "Fref" => Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference S.nativeAdjoint S.order

/-- The whole original PH05 retained-band and per-a tail contract. -/
structure PH05Data : Prop where
  sameCut : paired.Q.beta = paired.B.gamma
  positiveGamma : 0 < paired.B.gamma
  bothCoreRetained : ∀ q : Completion.Ambient d.disk, actualAttachedTime d.disk q ≤ 2 →
    q ∈ retainedAmbient x d n hn S anchor paired
  commonFiniteBand : ∀ r : capAttachmentOriginalPiece x d S.completion,
    actualAttachedTime d.disk r.val ∈ Ioo (2 + paired.B.gamma / 3) (2 + 2 * paired.B.gamma / 3) →
      r ∈ retainedOriginalOpen x d S.completion paired.Q.beta
  bothSideBands : ∀ side : Bool,
    retainedSideBand x d n hn S anchor paired.B side ⊆
      (retainedOriginalOpen x d S.completion paired.Q.beta : Set _)
  actualSourceBandReadback :
    incomingSourceBand x d n hn S anchor paired.B =
      rightInclusion (actualTwoCapOverlap x d S.completion) ''
        retainedSideBand x d n hn S anchor paired.B false ∧
    outgoingSourceBand x d n hn S anchor paired.B =
      rightInclusion (actualTwoCapOverlap x d S.completion) ''
        retainedSideBand x d n hn S anchor paired.B true
  omittedStrictTime : ∀ q : Completion.Ambient d.disk,
    q ∉ retainedAmbient x d n hn S anchor paired → 1 < actualAttachedTime d.disk q
  originalAmbientStrictTail : ∀ (a : OriginalA) (q : Complement S.completion),
    1 < actualAttachedTime d.disk q.val → Fref a q = 0
  originalCompensatedAxisStrictTail : ∀ (a : OriginalA) (p : Completion.Surface d.disk),
    1 < actualAttachedTime d.disk (Completion.surfaceMap d.disk p) →
      referenceAxisCurvature S hS p = 0
  originalAmbientOmitted : ∀ (a : OriginalA) (q : Complement S.completion),
    q.val ∉ retainedAmbient x d n hn S anchor paired → Fref a q = 0
  originalCompensatedAxisOmitted : ∀ (a : OriginalA) (p : Completion.Surface d.disk),
    Completion.surfaceMap d.disk p ∉ retainedAmbient x d n hn S anchor paired →
      referenceAxisCurvature S hS p = 0

/-- The actual PH04→PH05 producer call. Its curvature fields are obtained
from PH04's same-a representation and proved compensated-axis relation. -/
def PH05Data.ofPH04 (hAb : AbelianBoundary S) (D4 : PH04Data x d n S hS) :
    PH05Data x d n hn S hS anchor paired where
  sameCut := paired.beta_eq
  positiveGamma := same_gamma_positive x d n hn S anchor paired
  bothCoreRetained := original_core_retained x d n hn S anchor paired
  commonFiniteBand := literal_common_band_retained x d n hn S anchor paired
  bothSideBands := literal_side_band_retained x d n hn S anchor paired
  actualSourceBandReadback := (both_literal_source_bands x d n hn S anchor paired).2
  omittedStrictTime := omitted_original_strict_tail x d n hn S anchor paired
  originalAmbientStrictTail := fun a q ht =>
    P044Reference.represented_reference_strict_tail_zero S hS hAb (Fref a)
      (D4.represented a) q ht
  originalCompensatedAxisStrictTail := fun a p ht =>
    represented_axis_strict_tail_zero S hS hAb (Fref a) (D4.represented a)
      (referenceAxisCurvature S hS) (D4.axisExists a) p ht
  originalAmbientOmitted := fun a q hq =>
    P044Reference.represented_reference_strict_tail_zero S hS hAb (Fref a)
      (D4.represented a) q (omitted_original_strict_tail x d n hn S anchor paired q.val hq)
  originalCompensatedAxisOmitted := fun a p hp =>
    represented_axis_strict_tail_zero S hS hAb (Fref a) (D4.represented a)
      (referenceAxisCurvature S hS) (D4.axisExists a) p
      (omitted_original_strict_tail x d n hn S anchor paired (Completion.surfaceMap d.disk p) hp)

def PH05Data.ofOriginal (hAb : AbelianBoundary S) : PH05Data x d n hn S hS anchor paired :=
  PH05Data.ofPH04 x d n hn S hS anchor paired hAb (PH04Data.ofOriginal x d n S hS)

/-- The literal complete original PH05 producer on the fixed single Q/B. -/
theorem both_retained_band_tail_control (hAb : AbelianBoundary S) :
    PH05Data x d n hn S hS anchor paired := PH05Data.ofOriginal x d n hn S hS anchor paired hAb

#print axioms PH05Data.ofPH04
#print axioms PH05Data.ofOriginal
#print axioms both_retained_band_tail_control
end KnotHolonomy.ContractRevision20261117.SourceForward0306
