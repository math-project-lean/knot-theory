import NativeLowGraph
import CorePiece

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Knot036.NativeGraph
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalTargetDensity P043NativeChannelCores P039OriginalChannelDensity
open P053N12OriginalChannelDifferential
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
universe u v
variable (A : OriginalNativeAnalyticChannel.{u,v})
  (B : NativeAdjointLaws A.atlas A.atlasLaws A.colour A.adjoint)


attribute [local instance] complete

def piece : Excision.Piece A.SourceCore A.TargetCore where
  X := source A B
  H := A.SourceSpace 0
  Y := A.TargetSpace 0
  src := insert A B
  tgt := targetInsertionLinear A 0
  J := value A B
  D := output A B
  d := nativeCore A B
  source_dense := graph_dense A B
  target_dense := P043NativeChannelCores.targetInsertion_denseRange A 0
  control := graph_control A B
  read := output_core A B

theorem piece_value (a : A.SourceCore) :
    (piece A B).J ((piece A B).src a) = A.sourceInsertion 0 a := rfl

theorem piece_target (a : A.TargetCore) :
    (piece A B).tgt a = A.targetInsertion 0 a := rfl

#print axioms piece
#print axioms piece_value
#print axioms piece_target
end Knot036.NativeGraph
end
