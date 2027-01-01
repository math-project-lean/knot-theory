import P037ClosedSourceArrowRetargetIncidence

/-! A normal-chart witness for the literal SOURCE lift at an actual divisor
point. The chart, point, lift and coefficient family are free parameters.
Only geometric incidence is assumed; no frame, clock or coefficient law is
supplied as a hypothesis. The same chosen arrow is retargeted, never replaced.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SourceLiftRetargetWitness
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG01 Geometry.GG02 Geometry.GG02.Incoming809
open Geometry.GG41Original Geometry.GG41Product
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809 Geometry.GG06.Rescue809
open Geometry.GG02.Reentry983
open P026FullBundle P026FullFamilyGroupoid P037OriginalSourceSections
open P037ClosedSourceArrowRetarget
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001

universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0 < n} {β : ℝ}

local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment
      x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- The original SOURCE lift at a divisor point has an actual retained
normal target. Retargeting preserves its base and every coefficient value,
and the same source point still lies in its true domain. -/
theorem normal_retarget_witness
    (D : Family x d n S hn β)
    (i : Normalized809Index x d n S) (y : E4)
    (L : SourceLiftAt (hn := hn) (β := β)
      (index := allRetainedIndex x d n S) i y)
    (axis : (normalized809Family x d n S hn β i).projection y ∈
      actualTwoCapDivisor x d S.completion) :
    ∃ (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
      (h : allRetainedIndex x d n S L.sourceIndex =
        .inr (.inr (.inl (Sigma.mk p a)))),
      (retarget L.arrow h).base = L.arrow.base ∧
      (∀ z : E4, D.E (retarget L.arrow h) z = D.E L.arrow z) ∧
      y ∈ (retarget L.arrow h).base.source ∧
      (retained809NormalizedChart x d n S hn β p a).projection
        ((retarget L.arrow h).base y) ∈ actualTwoCapDivisor x d S.completion := by
  have targetAxis :
      (normalized809Family x d n S hn β
        (allRetainedIndex x d n S L.sourceIndex)).projection (L.arrow.base y) ∈
        actualTwoCapDivisor x d S.completion := by
    exact (congrArg
      (fun t : KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment
        x d S.completion => t ∈ actualTwoCapDivisor x d S.completion)
      (L.arrow.projection y L.mem)).mpr axis
  obtain ⟨p, a, h⟩ := allRetained_axis_normal x d n S hn β
    L.sourceIndex (L.arrow.base y)
    (L.arrow.target (L.arrow.base.map_source L.mem)) targetAxis
  have hm : y ∈ (retarget L.arrow h).base.source := by
    exact (congrArg (fun e : OpenPartialHomeomorph E4 E4 => y ∈ e.source)
      (retarget_base L.arrow h)).mpr L.mem
  have ha : (retained809NormalizedChart x d n S hn β p a).projection
      ((retarget L.arrow h).base y) ∈ actualTwoCapDivisor x d S.completion := by
    exact (congrArg
      (fun t : KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment
        x d S.completion => t ∈ actualTwoCapDivisor x d S.completion)
      (retarget_projection L.arrow h y)).mpr targetAxis
  exact ⟨p, a, h, retarget_base L.arrow h,
    (fun z => retarget_coefficient D L.arrow h z), hm, ha⟩

#print axioms normal_retarget_witness
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SourceLiftRetargetWitness
