import Mathlib.Algebra.Notation.Prod
import P043CapUnionOneOperationTransport


noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CapProductUnionOneOperationTransport
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Outgoing809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open P037OriginalSourceSections P026FullBundle P026FullFamilyGroupoid

universe u uA uB
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β : ℝ}

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- Transport the two original whole addition laws through the nominal union.
The product projection conversion is discharged for abstract A and B here.
The same D, both section functions, and the output operation stay explicit. -/
theorem addAt {A : Type uA} {B : Type uB} [addA : Add A] [addB : Add B]
    (D : Family x d n S hn β)
    (outgoing : B → SourceSection x d n S hn β D (actual962FullPiece x d n) Sum.inl)
    (incoming : A → SourceSection x d n S hn β D incomingCapBall
      (fun q => Sum.inr (Sum.inl q)))
    (op : (E4 →L[ℝ] AdjointModel) → (E4 →L[ℝ] AdjointModel) →
      (E4 →L[ℝ] AdjointModel))
    (hOutgoing : ∀ b₁ b₂ q z, (outgoing (b₁ + b₂)).one q z =
      op ((outgoing b₁).one q z) ((outgoing b₂).one q z))
    (hIncoming : ∀ a₁ a₂ q z, (incoming (a₁ + a₂)).one q z =
      op ((incoming a₁).one q z) ((incoming a₂).one q z))
    (a b : A × B) (i : P043RotationCapSources.Index x d n) (z : E4) :
    (P043RotationCapSources.union D (outgoing ((a + b).2))
      (incoming ((a + b).1))).one i z =
      op ((P043RotationCapSources.union D (outgoing a.2) (incoming a.1)).one i z)
        ((P043RotationCapSources.union D (outgoing b.2) (incoming b.1)).one i z) := by
  exact P043CapUnionOneOperationTransport.one_op D
    (outgoing ((a + b).2)) (outgoing a.2) (outgoing b.2)
    (incoming ((a + b).1)) (incoming a.1) (incoming b.1)
    op (hOutgoing a.2 b.2) (hIncoming a.1 b.1) i z

#print axioms addAt

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CapProductUnionOneOperationTransport
end
