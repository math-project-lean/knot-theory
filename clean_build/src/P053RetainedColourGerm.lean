import P053RetainedColourGermGeometry
import P053RawPacketOrdered

/-! The original physical adjoint transition is determined by the coordinate
arrow germ. Equality on the original complement extends across the retained
axis by the original full-chart density theorem. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
namespace P053.RetainedPacket
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega)

variable [T2Space (Completion.Ambient d)]
theorem colour_germ : P053RawPacket.GermLocal (originalNativeAtlas S) (OriginalNativeColour S)
    (P053RawPacket.colourTransport (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S)) := by
  intro i j a b x ha hb he
  have hc := arrow_colour_germ S a.val b.val (a.source.trans b.source.symm)
    (a.target.trans b.target.symm) x ha hb he
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun f : AdjointModel →L[ℝ] AdjointModel => f v) hc
  simpa only [P053RawPacket.Arrow.hom_apply,colour_cast,P053RawPacket.colourTransport,
    originalNativeAdjoint,ContinuousLinearEquiv.coe_coe] using hv

#print axioms colour_germ
end P053.RetainedPacket
