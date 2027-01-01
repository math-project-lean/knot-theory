import NativePacketGlue
import LocalPair
import P053E29OriginalIncomingPhysicalAtlas
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus


open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open P037NativeAtlas P037ActualNative P037OriginalFlat P037IncomingGeometry P037IncomingAuxiliary
open Geometry.GG41Original GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open SourcePositiveMetricGram
open Manifold
open scoped Manifold

open P037IncomingDeckOrientation P038NativePacket
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingBallNative001
open P037IncomingGeometry
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
local notation "A₁" => P043IncomingPhysicalAtlas.atlas x d n

open SourceActualIncomingUnknotCollar001
include x d in
theorem in_action_injective (a b : ZMod n) (z : Plane)
    (h : ⇑(originalLinearAction n a) =ᶠ[𝓝 z] ⇑(originalLinearAction n b)) :
    a = b := by
  have heq : (originalLinearAction n a).toContinuousLinearMap =
      (originalLinearAction n b).toContinuousLinearMap :=
    ((originalLinearAction n a).toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq
      h.symm).unique (originalLinearAction n b).toContinuousLinearMap.hasFDerivAt
  let u := incomingNormalEmbedding (1 : ℂ)
  let c : ℝ := 1 + ‖u‖
  have hc : 0 < c := by dsimp [c]; positivity
  let p : incomingCapBall := ⟨c⁻¹ • u,by
    change c⁻¹ • u ∈ Metric.ball (0 : E4) 1
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),
      inv_mul_eq_div,div_lt_one hc]
    dsimp [c]; linarith⟩
  have hp : incomingNormalCoordinate p.val ≠ 0 := by
    change incomingNormalCoordinate (c⁻¹ • incomingNormalEmbedding (1 : ℂ)) ≠ 0
    rw [map_smul,incomingNormalCoordinate_embedding]
    exact smul_ne_zero (inv_pos.mpr hc).ne' one_ne_zero
  apply sub_eq_zero.mp
  apply P026GG28CapAssociated.incomingAction_free n (NeZero.pos n) p hp
  apply Subtype.ext
  rw [← P043IncomingPhysicalProjection.linearAction_ball]
  have h₁ : originalLinearAction n a p.val = originalLinearAction n b p.val :=
    congrArg (fun M : Plane →L[ℝ] Plane => M p.val) heq
  apply (originalLinearAction n b).injective
  rw [← P043IncomingPhysicalAtlas.linearAction_add x d n b (a-b),
    show b + (a-b) = a by abel,h₁]

theorem in_local : P038NativePacket.DeckLocal (A₁) := by
  intro i j a b z _ _
  let ka : ZMod n := a.val
  let kb : ZMod n := b.val
  refine ⟨ka-kb, Eventually.of_forall fun y => ?_⟩
  change originalLinearAction n ka y = originalLinearAction n (ka-kb) (originalLinearAction n kb y)
  rw [← P043IncomingPhysicalAtlas.linearAction_add x d n, sub_add_cancel]

#print axioms in_action_injective
#print axioms in_local
end Knot036.Tail
end
