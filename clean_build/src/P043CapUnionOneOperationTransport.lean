import P043RotationCapSources


noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CapUnionOneOperationTransport
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Outgoing809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open P037OriginalSourceSections P026FullBundle P026FullFamilyGroupoid

universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β : ℝ}

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (D : Family x d n S hn β)
  (outgoing0 outgoing1 outgoing2 :
    SourceSection x d n S hn β D (actual962FullPiece x d n) Sum.inl)
  (incoming0 incoming1 incoming2 :
    SourceSection x d n S hn β D incomingCapBall (fun q => Sum.inr (Sum.inl q)))

/-- Transport a pointwise binary operation through the unchanged cap union.
All six sections use the same original family; the output operation is explicit.
The conclusion retains nominal union projections instead of a Sum.elim expansion. -/
theorem one_op
    (op : (E4 →L[ℝ] AdjointModel) → (E4 →L[ℝ] AdjointModel) →
      (E4 →L[ℝ] AdjointModel))
    (hOutgoing : ∀ q z, outgoing0.one q z =
      op (outgoing1.one q z) (outgoing2.one q z))
    (hIncoming : ∀ q z, incoming0.one q z =
      op (incoming1.one q z) (incoming2.one q z))
    (i : P043RotationCapSources.Index x d n) (z : E4) :
    (P043RotationCapSources.union D outgoing0 incoming0).one i z =
      op ((P043RotationCapSources.union D outgoing1 incoming1).one i z)
        ((P043RotationCapSources.union D outgoing2 incoming2).one i z) := by
  cases i with
  | inl q => exact hOutgoing q z
  | inr q => exact hIncoming q z

#print axioms one_op

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CapUnionOneOperationTransport
end

