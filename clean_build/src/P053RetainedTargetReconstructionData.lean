import P053RetainedTargetPacketStage
import P053RawTargetCurryInverse
import P053RetainedTargetInverse
/-! Actual retained full-axis packet construction. Original native compact
stages and genuine self-duality are retained, with all raw packet laws
constructed from the literal original geometry. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeCompactTestStages NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion
open P038Geometry
namespace P053.RetainedTargetReconstruction
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
/-- Literal product of the original scalar-0 and alternating-2 transports. -/
def reconstructionTransport := RawTargetReconstructionData.transport
  (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S)

def reconstructionTransportLaws := RawTargetReconstructionData.transportLaws
  (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S)
  (RetainedPacket.atlasLaws S) (RetainedPacket.adjointLaws S)

def reconstructionTransport_smooth (a : (originalNativeAtlas S).Arrow) :=
  RawTargetReconstructionData.transport_smooth
    (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) a

/-- The same actual inverse frame, with only the scalar-0 curry map added. -/
def reconstructionInverse (i : (originalNativeAtlas S).Chart) :=
  RawTargetReconstructionData.inverse (RetainedFrame.originalPhysicalTargetInverse S hS i)

def reconstructionInverse_smooth (i : (originalNativeAtlas S).Chart) :=
  RawTargetReconstructionData.inverse_smooth
    (RetainedFrame.originalPhysicalTargetInverse S hS i)
    (RetainedFrame.originalPhysicalTargetInverse_smooth S hS i)

theorem reconstructionInverse_selfDual (i : ((originalNativeAtlas S)).Chart) (z : (NativeE 4)) (hz : z ∈ ((originalNativeAtlas S)).domain i) (w : NativeE 12) :
    ((RetainedHodge.hodgeTwo S hS)).star i z (reconstructionInverse S hS i z w).2 =
      (reconstructionInverse S hS i z w).2 :=
  RetainedFrame.originalPhysicalTargetInverse_selfDual S hS i z hz w

/-- Exact inverse on the genuine original scalar/selfdual field. -/
def reconstructionInverse_physicalCore (i : (originalNativeAtlas S).Chart) (K : Set (NativeE 4))
    (s : P038.TargetChartCore.Stage (RetainedPacket.ordered S 0) (RetainedPacket.alternating S)
      (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i K)
    (z : NativeE 4) (hz : z ∈ (originalNativeAtlas S).domain i) :=
  RawTargetReconstructionData.inverse_ordered
    (RetainedFrame.originalPhysicalTargetInverse S hS i)
    (RetainedFrame.originalPhysicalTarget S hS i) z (s.val.1.val i z) (s.val.2.val.val i z)
    (RetainedFrame.originalPhysicalTarget_inverse_target S hS i ⟨z,hz⟩
      (s.val.1.val i z 0,⟨s.val.2.val.val i z,s.val.2.property i z hz⟩))

#print axioms reconstructionTransportLaws
#print axioms reconstructionInverse_selfDual
#print axioms reconstructionInverse_physicalCore
end P053.RetainedTargetReconstruction
