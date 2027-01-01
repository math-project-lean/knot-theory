import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapPhysicalSeam

/-!
The actual outgoing associated cap bundle is identified with the original
physical adjoint fibers over the actual collar.  The preferred fiber
coordinate is the existing VectorBundleCore coordinate.  Independence
from that choice is proved by the full deck law, and every local cap
trivialization has an exact physical end-frame readback.

This file supplies a concrete seam fiber map.  Smooth bundle gluing,
the incoming cap, and the closed operator remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapAssociatedSeam
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint FloerObjects
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceActualCapInteriorCollar SourceActualCapOriginalCollar
open SourceActualCapAssociatedAdjoint SourceActualCapAssociatedAdjointCore
open SourceActualTwoCapComplement SourceActualTwoCapCollarGaugeReadback
open SourceActualTwoCapAdjointParallelGauge SourceActualTwoCapPhysicalSeam
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

/-- The seam is an actual open subset of the already constructed
ordinary outgoing piece of the SAME two-cap complement. -/
def actualOutgoingSeamOpen : TopologicalSpace.Opens (outgoingComplementOpen x d) :=
  ⟨{q | q.val.val ∈ capInteriorCollarOpen x d},
    (capInteriorCollarOpen x d).isOpen.preimage
      (continuous_subtype_val.comp continuous_subtype_val)⟩

abbrev ActualOutgoingSeam := actualOutgoingSeamOpen x d

def actualOutgoingSeamToCap : C(ActualOutgoingSeam x d,SourceCapComplement x d) :=
  (outgoingComplementToCap x d).comp
    ⟨Subtype.val,continuous_subtype_val⟩

universe u
variable (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))

theorem capAdjointCore_indexAt_projection (y : SourceCapComplement x d) :
    capCyclicCoverProjection x d n ((capAdjointCore x d n S).indexAt y) = y :=
  Function.surjInv_eq (capCyclicCoverProjection_surjective x d n) y

/-- The same point selected by the existing associated VectorBundleCore,
restricted to the actual collar preimage. -/
def actualOutgoingSeamPreferredLift (q : ActualOutgoingSeam x d) : ActualCapInteriorCover x d n :=
  ⟨(capAdjointCore x d n S).indexAt (actualOutgoingSeamToCap x d q),by
    change ((capCyclicCoverProjection x d n
      ((capAdjointCore x d n S).indexAt (actualOutgoingSeamToCap x d q))).val : E4) ∈
        capInteriorCollarOpen x d
    rw [capAdjointCore_indexAt_projection]
    exact q.property⟩

theorem actualOutgoingSeamPreferredLift_projection (q : ActualOutgoingSeam x d) :
    capCyclicCoverProjection x d n (actualOutgoingSeamPreferredLift x d n S q).val =
      actualOutgoingSeamToCap x d q := capAdjointCore_indexAt_projection x d n S _

def actualOutgoingSeamOriginalPoint (q : ActualOutgoingSeam x d) :
    ASDGeometry.Complement S.completion :=
  actualCapInteriorOriginalPoint x d n S.completion (actualOutgoingSeamPreferredLift x d n S q)

/-- Its ambient value is exactly the previously constructed geometric
cap-to-original collar map at q, independent of any sheet choice. -/
theorem actualOutgoingSeamOriginalPoint_readback (q : ActualOutgoingSeam x d) :
    (actualOutgoingSeamOriginalPoint x d n S q).val =
      ((capOriginalCollarDiffeomorph x d S.completion
        ⟨q.val.val.val,q.property⟩).val).val := by
  have h : actualCapInteriorPoint x d n (actualOutgoingSeamPreferredLift x d n S q) =
      ⟨q.val.val.val,q.property⟩ := by
    apply Subtype.ext
    exact congrArg (fun p : SourceCapComplement x d => (p.val : E4))
      (actualOutgoingSeamPreferredLift_projection x d n S q)
  exact congrArg (fun p => ((capOriginalCollarDiffeomorph x d S.completion p).val).val) h
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapAssociatedSeam
