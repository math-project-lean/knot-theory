import P053N12OriginalChannelCoreInsertions

/-! Completeness supplied by the already verified P039 channel transport
and P036 original source equivalence. No geometry or N11 proof is redone. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option maxHeartbeats 250000
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalCompletionInstances
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open P036OriginalTargetDensity P043NativeChannelCores P039OriginalChannelDensity
universe u v w

def nativeSourceComplete (N : OriginalNativeAnalyticChannel.{v,w}) (m : ℕ) :
    CompleteSpace (N.SourceSpace m) :=
  (sourceCompletionTransport N m).symm.toIsometryEquiv.completeSpace

def nativeTargetComplete (N : OriginalNativeAnalyticChannel.{v,w}) (m : ℕ) :
    CompleteSpace (N.TargetSpace m) :=
  (targetCompletionTransport N m).symm.toIsometryEquiv.completeSpace

#print axioms nativeSourceComplete
#print axioms nativeTargetComplete
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalCompletionInstances
